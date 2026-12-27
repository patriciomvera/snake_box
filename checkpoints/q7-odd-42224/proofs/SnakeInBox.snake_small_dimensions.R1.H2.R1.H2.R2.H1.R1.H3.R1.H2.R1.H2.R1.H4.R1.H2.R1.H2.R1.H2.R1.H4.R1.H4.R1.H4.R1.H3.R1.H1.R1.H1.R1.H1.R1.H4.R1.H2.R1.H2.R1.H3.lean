import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2461438 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683672) (lf 286725) (lf 286725)) (lf 10847144907794593103878) (lf 1958095) (lf 69826572574767)) (node (node (lf 918828891648401540) (lf 12483231802) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 1794139) (lf 7986798647)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 17248821465) (lf 3211535)) (node (lf 12819095703) (lf 98531217821735768159698950) (lf 15638257865) (lf 3342687))) (node (node (node (lf 1409359877) (lf 10469965852) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 1695919) (lf 17046683712) (lf 1695919) (lf 1695919)) (lf 11879686289) (lf 16980336797) (lf 8389607532)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 96114251527134608856825886) (lf 15772442787) (lf 3326235)) (node (lf 53330676293657) (lf 128107668906183) (lf 16040943843) (lf 442375))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 11879456905) (lf 983107) (lf 11879456905) (lf 11879456905)) (lf 1351829) (lf 53332690034775) (lf 141304358756543)) (node (lf 120409073901723) (lf 811075) (lf 61029808365607) (lf 3195197)) (node (lf 15235063971) (lf 1695949) (lf 68726792429645) (lf 14362402902))) (node (node (node (lf 9731907717) (lf 16107044918) (lf 9731907717) (lf 9731907717)) (lf 1062946280693907596) (lf 531472590289027094) (lf 2023651)) (node (node (lf 12013756563) (lf 14362992726) (lf 12013756563) (lf 12013756563)) (lf 105015911211163) (lf 140202833862815) (lf 3187075)) (node (lf 720662262378037388) (lf 125907840344261) (lf 1908841) (lf 3195211)) (node (lf 15369281699) (lf 1712333) (lf 132507057627309) (lf 442392)))) (node (node (node (node (lf 1106053) (lf 10469507100) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 385055) (lf 1597504) (lf 385055) (lf 385055)) (lf 35737416622125) (lf 6107586587) (lf 16577781975)) (node (node (lf 30238247673875) (lf 14228062292) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956091) (lf 1859683) (lf 3326223)) (node (lf 1318945) (lf 8486466157489704943750) (lf 16175145161) (lf 3285391))) (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 58827831877675) (lf 6107603027) (lf 62129856716849)) (node (node (lf 5435957261) (lf 1695939) (lf 5435957261) (lf 5435957261)) (lf 1466419) (lf 16980385997) (lf 69827243663455)) (node (node (lf 17593863946248) (lf 138553766936676) (lf 17593863946248) (lf 17593863946248)) (lf 105015844126878) (lf 486445941139456068) (lf 3309861)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 1941613) (lf 524295))) (node (node (node (lf 188423) (lf 12482723894) (lf 188423) (lf 188423)) (lf 3288703019) (lf 46734747664404) (lf 9445818463007429755056)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 53332690001951) (lf 1153061708849987774)) (node (lf 1286173) (lf 1859779) (lf 4353927054535982596134) (lf 3277119)) (node (lf 15235113123) (lf 1794255) (lf 110016824881924623630434348) (lf 15301927012))) (node (node (node (lf 42334217805837) (lf 12482773050) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 15944596496403) (lf 15302516836) (lf 15944596496403) (lf 15944596496403)) (lf 4362559533) (lf 8265145767599913156766) (lf 3260675)) (node (lf 6375612447) (lf 125907571875973) (lf 66528037642343) (lf 3342667)) (node (lf 1351813) (lf 13758931085) (lf 139104127393965) (lf 1597464)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 1368201) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 1187975) (lf 14227767360) (lf 1187975) (lf 1187975)) (lf 62126769446957) (lf 1794203) (lf 8389615675)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956079) (lf 7181492323) (lf 3277077)) (node (lf 53330676293663) (lf 57729259986953) (lf 7315742763) (lf 3187075))) (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 508967238012370992)) (node (node (lf 5436088337) (lf 14362894422) (lf 5436088337) (lf 5436088337)) (lf 3959840803) (lf 14295867549) (lf 572024230805094494)) (node (node (lf 10404368998033204142098) (lf 16107110512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592305) (lf 130307497681093) (lf 3260711)) (node (lf 1335331) (lf 8560262142083443753096) (lf 68726792478821) (lf 1597575))) (node (node (node (lf 1368199) (lf 13422362678) (lf 1368199) (lf 1368199)) (lf 3020201997) (lf 14564368533) (lf 974899)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 531458844581576726) (lf 69825364418591) (lf 141304359002337)) (node (lf 88521223397525) (lf 55531042054213) (lf 131407143526599) (lf 3227973)) (node (lf 55528357404677) (lf 1925339) (lf 139104127639781) (lf 983047))) (node (node (node (lf 86321394720901) (lf 12482895930) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 9076798001593970114710) (lf 8523817079)) (node (node (lf 46731190542357) (lf 16107823216) (lf 46731190542357) (lf 46731190542357)) (lf 8389091373) (lf 6510329936) (lf 3350935)) (node (lf 6375596055) (lf 7822338331541218279556) (lf 62129454227529) (lf 3342673)) (node (lf 15369347237) (lf 1695823) (lf 9298240007368015970476) (lf 14227767320)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 1450121) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 1302663) (lf 15435874368) (lf 1302663) (lf 1302663)) (lf 11216124826914795126800) (lf 16980386011) (lf 8255266875)) (node (node (lf 86871553228934) (lf 125359358771296) (lf 86871553228934) (lf 86871553228934)) (lf 69823216705591) (lf 15772459235) (lf 3326231)) (node (lf 53328528777233) (lf 468414498119122952) (lf 4501501009324950700074) (lf 10469212167))) (node (node (node (lf 10000375941) (lf 117659287601196) (lf 10000375941) (lf 10000375941)) (lf 129204227498147) (lf 14698602707) (lf 141303419363537)) (node (node (lf 10805715085) (lf 15302418532) (lf 10805715085) (lf 10805715085)) (lf 1466515) (lf 1008926177527169180) (lf 572022031244836926)) (node (node (lf 102815008792731) (lf 17046683768) (lf 102815008792731) (lf 102815008792731)) (lf 1597507) (lf 1044961022799544484) (lf 3211569)) (node (lf 3422871587) (lf 745551) (lf 62129722662957) (lf 1695879))) (node (node (node (lf 40133852209157) (lf 14362001462) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 1761367) (lf 811091)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 4228341811) (lf 105785658223678075989245982) (lf 141304291885280)) (node (lf 10537361557) (lf 46734412128261) (lf 8781695141208057757862) (lf 3260743)) (node (lf 1351843) (lf 7315529805) (lf 132507057823949) (lf 17046683655))) (node (node (node (lf 95118293049477) (lf 123157785346106) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 123709622493385) (lf 8523800679)) (node (node (lf 10182981046450943836164) (lf 16913129596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8389140509) (lf 6510215200) (lf 3326217)) (node (lf 12819112095) (lf 1630279) (lf 128108608659657) (lf 3211615)) (node (lf 30239724199971) (lf 909391) (lf 62129856929895) (lf 15435874328))))) (node (node (node (node (node (lf 286727) (lf 94568469331996) (lf 286727) (lf 286727)) (lf 10847144912193109417990) (lf 1712209) (lf 69826438324327)) (node (node (lf 253969) (lf 138550948364346) (lf 253969) (lf 253969)) (lf 16040583343) (lf 6376087635) (lf 7986667575)) (node (node (lf 14295408773) (lf 125358553464916) (lf 14295408773) (lf 14295408773)) (lf 35738356244535) (lf 17248821457) (lf 3244303)) (node (lf 14966579351) (lf 127008023060679) (lf 132506789388489) (lf 3309933))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 58827026571307) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 927837191354318982) (lf 13423370312) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 15101239501) (lf 17249050861)) (node (node (lf 18143619751945) (lf 139653010145376) (lf 18143619751945) (lf 18143619751945)) (lf 96114251522628260181950494) (lf 8634112179769926238370) (lf 3178785)) (node (lf 53330676293649) (lf 119310502125705) (lf 16040943787) (lf 1105974))) (node (node (node (lf 7231862348606289805445) (lf 11543707692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430763) (lf 46734814781461) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 1597560) (lf 11879587985) (lf 11879587985)) (lf 11946721428) (lf 69825498701915) (lf 140203773386943)) (node (lf 120409073868947) (lf 1614019) (lf 56631493189671) (lf 3244349)) (node (lf 11476983971) (lf 1679555) (lf 68726792429613) (lf 15033171975))) (node (node (node (lf 13490004101) (lf 983094) (lf 13490004101) (lf 13490004101)) (lf 1062944631225090188) (lf 531476438915268630) (lf 2023635)) (node (node (lf 14161240211) (lf 15033172047) (lf 14161240211) (lf 14161240211)) (lf 104466155454634) (lf 140202699612375) (lf 3195139)) (node (lf 1302559) (lf 112713432342661) (lf 62129454243941) (lf 3244363)) (node (lf 1417381) (lf 14027432077) (lf 139104127590605) (lf 12482723864)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1368229) (lf 53331750395921) (lf 110620845065368920025317422)) (node (node (lf 647199) (lf 13422362688) (lf 647199) (lf 647199)) (lf 62125695688749) (lf 549490837693284378) (lf 8523849851)) (node (node (lf 47830433718291) (lf 138552693194836) (lf 47830433718291) (lf 47830433718291)) (lf 35738356211759) (lf 6913040483) (lf 3178773)) (node (lf 18144022470681) (lf 1646665) (lf 1925227) (lf 3309935))) (node (node (node (lf 4630683653) (lf 11543248940) (lf 4630683653) (lf 4630683653)) (lf 58827831861283) (lf 5704933395) (lf 62129722499121)) (node (node (lf 2214731785) (lf 14227767363) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 15101173917) (lf 69827243663423)) (node (node (lf 17593863929864) (lf 131956831289446) (lf 17593863929864) (lf 17593863929864)) (lf 139650796044462) (lf 486445941139456036) (lf 3326245)) (node (lf 123156108132508) (lf 8560226109437932765320) (lf 62129722712165) (lf 1105984))) (node (node (node (lf 319495) (lf 524342) (lf 319495) (lf 319495)) (lf 3020251173) (lf 5704810516) (lf 1007735)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 18143888236565) (lf 1613893) (lf 4353900032388126785574) (lf 3350935)) (node (lf 8338730055520019054755) (lf 1925327) (lf 132507057873125) (lf 15436144742))) (node (node (node (lf 9887797112474236461060) (lf 12482797626) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 46730922074131) (lf 15435874383) (lf 46730922074131) (lf 46730922074131)) (lf 4362559517) (lf 9371954918371161129118) (lf 3285391)) (node (lf 2080595991) (lf 125908377247941) (lf 62129454243913) (lf 3178833)) (node (lf 1876133) (lf 1941709) (lf 9298240007368016167116) (lf 13422362648)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 1908903) (lf 101553310987325458780586000) (lf 140203907735787)) (node (node (lf 1302673) (lf 14362001472) (lf 1302673) (lf 1302673)) (lf 62125695672337) (lf 14967070875) (lf 8523833451)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956063) (lf 6913024035) (lf 3211543)) (node (lf 18143888220177) (lf 44535120437257) (lf 7449960547) (lf 3219847))) (node (node (node (lf 10000343173) (lf 11543371820) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 14430150867) (lf 508966138500743216)) (node (node (lf 5436219409) (lf 15033172035) (lf 5436219409) (lf 5436219409)) (lf 3959840787) (lf 16980287645) (lf 572024230805094462)) (node (node (lf 10404369013426501156891) (lf 138554572243056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362592289) (lf 130307766132933) (lf 3309863)) (node (lf 2617548835) (lf 647245) (lf 59930565189677) (lf 13422878792))) (node (node (node (lf 1630343) (lf 647222) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 119311307415701) (lf 1007715)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 531454995955236886) (lf 105784551419033653416149022) (lf 141304358904033)) (node (lf 88521223397517) (lf 46734143692805) (lf 131407143526567) (lf 3162439)) (node (lf 1315075282931302404) (lf 1053962173398220994) (lf 130307900350637) (lf 1106040))) (node (node (node (lf 95117487743109) (lf 13893058618) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 123709622509781) (lf 8121147495)) (node (node (lf 46730922074117) (lf 983119) (lf 46730922074117) (lf 46730922074117)) (lf 8389091357) (lf 53332622835744) (lf 3178761)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 66527500738633) (lf 3227987)) (node (lf 125905692565637) (lf 663631) (lf 9298226494919463764140) (lf 14362001432)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 1908913) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 1433735) (lf 16107044928) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 15101288605) (lf 8255135803)) (node (node (lf 117658348609670) (lf 126458870415456) (lf 117658348609670) (lf 117658348609670)) (lf 69823216705583) (lf 15369789603) (lf 3195163)) (node (lf 53330676293661) (lf 468418346611163144) (lf 16040960235) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 14430134419) (lf 141303419363505)) (node (node (lf 11879456909) (lf 15436636262) (lf 11879456909) (lf 11879456909)) (lf 12550824099) (lf 1135030266031145116) (lf 141304358953151)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 565315) (lf 1062975421309026468) (lf 3309873)) (node (lf 6644097059) (lf 876623) (lf 68727060930637) (lf 14227767303))) (node (node (node (lf 40133852274697) (lf 15033172022) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125901) (lf 52232641372183) (lf 811059)) (node (node (lf 12013707411) (lf 14227767375) (lf 12013707411) (lf 12013707411)) (lf 8254906427) (lf 123710025195735) (lf 141304291786976)) (node (lf 10537361549) (lf 55531042021381) (lf 9076843046387410583718) (lf 3293511)) (node (lf 15369281699) (lf 7315496973) (lf 132507057823917) (lf 17046757502))) (node (node (node (lf 112711552835717) (lf 125356808634426) (lf 112711552835717) (lf 112711552835717)) (lf 12819226795) (lf 123159866687700) (lf 8523800663)) (node (node (lf 10537312403) (lf 17046683727) (lf 10537312403) (lf 10537312403)) (lf 8388976669) (lf 15101321433) (lf 3178765)) (node (lf 10671579287) (lf 56630687899719) (lf 15638257893) (lf 3244383)) (node (lf 56628540137507) (lf 1712335) (lf 69826572574827) (lf 16107044888))))) (node (node (node (node (node (lf 286739) (lf 10469425180) (lf 286739) (lf 286739)) (lf 15503515811) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 385041) (lf 139650460008506) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 8255168603) (lf 17114783975)) (node (node (lf 954848892909928580) (lf 126458065109076) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356244527) (lf 141302345441441) (lf 3260687)) (node (lf 14966841503) (lf 7896134315035445444742) (lf 16175145189) (lf 3211631))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 1728595) (lf 1974385)) (node (node (lf 1187857) (lf 1695811) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 16980386005) (lf 17181941996)) (node (node (lf 17593863946260) (lf 131956697071716) (lf 17593863946260) (lf 17593863946260)) (lf 140200551866543) (lf 1876069) (lf 3195173)) (node (lf 87046200935750735069642768) (lf 114912455598217) (lf 15772442795) (lf 12482723847))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 5704925252) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (lf 34638307680295) (lf 53332690034719) (lf 1153061708850118878)) (node (lf 981871590655615122) (lf 1630403) (lf 61029808136231) (lf 3277117)) (node (lf 15235080355) (lf 1794253) (lf 59930162339885) (lf 15033491552))) (node (node (node (lf 13490069641) (lf 16912449590) (lf 13490069641) (lf 13490069641)) (lf 1062946280693858444) (lf 135804250415255) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 15034081376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104466155454618) (lf 122610245099679) (lf 3227907)) (node (lf 2214846487) (lf 125908377215173) (lf 66527500755045) (lf 3260747)) (node (lf 11611185285) (lf 1679557) (lf 139104127590573) (lf 524312)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 11208532105) (lf 62128917192777) (lf 110621361578709332567638062)) (node (node (lf 647215) (lf 647232) (lf 647215) (lf 647215)) (lf 62126769446959) (lf 1827035) (lf 8389615723)) (node (node (lf 30238650343447) (lf 139652204838996) (lf 30238650343447) (lf 30238650343447)) (lf 35738356211743) (lf 7181475939) (lf 3195157)) (node (lf 35736342749209) (lf 44535120453701) (lf 7449976939) (lf 3342703))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (lf 10994520702001000833058) (lf 6107619411) (lf 508967238281003088)) (node (node (lf 3288473609) (lf 14228676692) (lf 3288473609) (lf 3288473609)) (lf 3691405347) (lf 16980385949) (lf 69827243532351)) (node (node (lf 1269787) (lf 15436021862) (lf 1269787) (lf 1269787)) (lf 139650796044446) (lf 468429893160960036) (lf 3211559)) (node (lf 123156108132496) (lf 8560262138234951729288) (lf 68727060930667) (lf 1597447))) (node (node (node (lf 581639) (lf 548918) (lf 581639) (lf 581639)) (lf 3288703013) (lf 14295916693) (lf 974947)) (node (node (lf 1812111379) (lf 13422420040) (lf 1812111379) (lf 1812111379)) (lf 279253416822489110) (lf 69825364451415) (lf 1148553160883421374)) (node (lf 2214830101) (lf 46734412161093) (lf 4353927053985891008550) (lf 3178821)) (node (lf 1351717) (lf 1794243) (lf 139104396091627) (lf 16107044871))) (node (node (node (lf 9887797121270329483268) (lf 13087752250) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 9076770979996205891734) (lf 135255098540210)) (node (node (lf 46731190509587) (lf 15436734566) (lf 46731190509587) (lf 46731190509587)) (lf 8389140539) (lf 1843297) (lf 3293443)) (node (lf 6375596059) (lf 125908377182341) (lf 66527500755017) (lf 3211601)) (node (lf 15369281669) (lf 1679501) (lf 9298240007368016167084) (lf 647192)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 1351817) (lf 101553901283135817486237712) (lf 140203907735783)) (node (node (lf 1433745) (lf 15033172032) (lf 1433745) (lf 1433745)) (lf 62126769446929) (lf 14698569883) (lf 8523833435)) (node (node (lf 84023517438318590189256710) (lf 14362280022) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638576148527) (lf 7181459491) (lf 3227927)) (node (lf 35736342732825) (lf 57729796874249) (lf 8255299691) (lf 196615))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 129204361732267) (lf 14698586323) (lf 141303419363565)) (node (node (lf 2951695242168969035784) (lf 15033983072) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1532083) (lf 16980222109) (lf 572024230804963390)) (node (node (lf 10404369013426501148690) (lf 139654083887216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362477601) (lf 1062977070778040516) (lf 3309867)) (node (lf 3422855203) (lf 745549) (lf 68727060930661) (lf 1695751))) (node (node (node (lf 1122313) (lf 1695798) (lf 1122313) (lf 1122313)) (lf 3984712917445207425036) (lf 14295802005) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 125357748158536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 531458844581478422) (lf 105785658228184424664121374) (lf 141304224686305)) (node (lf 10805813403) (lf 55530236715013) (lf 9076870068535266394310) (lf 3211591)) (node (lf 1315106069726666786) (lf 1679437) (lf 139104127639725) (lf 16912449543))) (node (node (node (lf 95118293082253) (lf 116560715481146) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 119311441764553) (lf 8121147479)) (node (node (lf 46731190509573) (lf 1695864) (lf 46731190509573) (lf 46731190509573)) (lf 4362444829) (lf 6510329888) (lf 3211529)) (node (lf 3468267126628559306774) (lf 8412670170696942895236) (lf 66528037642313) (lf 3277139)) (node (lf 15369281669) (lf 647239) (lf 9298240007367613317292) (lf 15033171992)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 1908873) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 1433759) (lf 983104) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 16980336853) (lf 2072701)) (node (node (lf 18143619768341) (lf 131956428636256) (lf 18143619768341) (lf 18143619768341)) (lf 69823216672815) (lf 15772475619) (lf 3244315)) (node (lf 35736342700049) (lf 468418346611146760) (lf 15906726115) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 102816082649251) (lf 14698569875) (lf 141303419347177)) (node (node (lf 14026940557) (lf 16107044931) (lf 14026940557) (lf 14026940557)) (lf 12550824083) (lf 1135030265628426396) (lf 141304358887647)) (node (lf 120409073885339) (lf 581699) (lf 1062977070777794724) (lf 3326257)) (node (lf 3615787041520735256611) (lf 876635) (lf 68727060930605) (lf 14228185172))) (node (node (node (lf 9739988966106397196292) (lf 15301640246) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 792728653582860428) (lf 531476438915366982) (lf 679987)) (node (node (lf 14161191059) (lf 14228774996) (lf 14161191059) (lf 14161191059)) (lf 4501284809600976371738) (lf 140202833862875) (lf 141304157569248)) (node (lf 88521223348365) (lf 97926090784102505085681668) (lf 9076870068535266164902) (lf 3342663)) (node (lf 11611185315) (lf 486432745389064204) (lf 139104396091597) (lf 10469212184))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 123159866687688) (lf 8523800631)) (node (node (lf 14295408787) (lf 17047347326) (lf 14295408787) (lf 14295408787)) (lf 1423172670513840156) (lf 15101321425) (lf 3195149)) (node (lf 12819095707) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3277151)) (node (lf 56628540203047) (lf 1695943) (lf 69826572574823) (lf 983064))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503581351) (lf 62127843418185) (lf 69826438324271)) (node (node (lf 647185) (lf 548928) (lf 647185) (lf 647185)) (lf 1450033) (lf 6376087579) (lf 17114783959)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 35738356244511) (lf 9445746397715736690848) (lf 3293455)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 15638241481) (lf 3244399))) (node (node (node (lf 4630618117) (lf 11543167020) (lf 4630618117) (lf 4630618117)) (lf 58826892337187) (lf 5839167571) (lf 62129856946225)) (node (node (lf 1140957193) (lf 1597519) (lf 1140957193) (lf 1140957193)) (lf 16174686353) (lf 15101239453) (lf 2089087)) (node (node (lf 13745371906056) (lf 15301804132) (lf 13745371906056) (lf 13745371906056)) (lf 140200551866527) (lf 59930162274341) (lf 3227941)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 12483354682))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 1417261) (lf 5704925204) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680279) (lf 69825498701911) (lf 1153061708850118846)) (node (lf 981886983952621714) (lf 1728707) (lf 4353927054535982596166) (lf 3326269)) (node (lf 12013887651) (lf 1925325) (lf 110016382146554406048989228) (lf 15301640199))) (node (node (node (lf 1155085) (lf 17046683702) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 102816283967642) (lf 140202699579551) (lf 3252619)) (node (lf 4228128799) (lf 117111478853765) (lf 57731273498697) (lf 3293515)) (node (lf 15369347237) (lf 15906480325) (lf 130307497500845) (lf 548888)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 1450151) (lf 53331750363153) (lf 110621361574202983892762670)) (node (node (lf 9961593105864873607174) (lf 1695808) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 1794259) (lf 8389615707)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956087) (lf 6778806307) (lf 3227925)) (node (lf 53328528793625) (lf 44535120453641) (lf 7315742819) (lf 3252619))) (node (node (node (lf 2508919334607006007301) (lf 13087637548) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10994736874783114616866) (lf 5839151123) (lf 508967238281003056)) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 3691405331) (lf 16980287693) (lf 69826438225983)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139650795946142) (lf 486445941139210276) (lf 3227943)) (node (lf 123156108116112) (lf 8560262142083443769480) (lf 62129722712109) (lf 1105987))) (node (node (node (lf 1237127) (lf 1597494) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 117112149942421) (lf 974931)) (node (node (lf 5570207763) (lf 13893173320) (lf 5570207763) (lf 5570207763)) (lf 531458844581576742) (lf 69825364451359) (lf 141304359002353)) (node (lf 144131132739452940) (lf 55530505183301) (lf 131407277777123) (lf 3195205)) (node (lf 55528357404707) (lf 1925315) (lf 132507057873069) (lf 16107233392))) (node (node (node (lf 9887797121271134814221) (lf 109963645616186) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7449468967) (lf 9076798002144061472918) (lf 2023543)) (node (node (lf 15944596496389) (lf 16107044943) (lf 15944596496389) (lf 15944596496389)) (lf 3959791645) (lf 53332689952801) (lf 3326211)) (node (lf 4228112407) (lf 8412670172896167502018) (lf 66528037642341) (lf 3244369)) (node (lf 11611185285) (lf 15906480269) (lf 8855504637150434525356) (lf 1695768)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 1908901) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 1695889) (lf 15301640256) (lf 1695889) (lf 1695889)) (lf 11215908654132681342992) (lf 15101288661) (lf 8523833403)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638576148511) (lf 15504023779) (lf 3277079)) (node (lf 53328528777241) (lf 468418346611163204) (lf 7449960491) (lf 1105944))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 14295916691) (lf 141303419363561)) (node (node (lf 9731940489) (lf 15301640259) (lf 9731940489) (lf 9731940489)) (lf 1466531) (lf 1135030266031145164) (lf 572024230268092478)) (node (node (lf 87421711769747) (lf 16912449656) (lf 87421711769747) (lf 87421711769747)) (lf 35738289045536) (lf 1062977070778040484) (lf 3178801)) (node (lf 2886000675) (lf 876621) (lf 62129722662989) (lf 1105999))) (node (node (node (lf 13745036271621) (lf 14227767350) (lf 13745036271621) (lf 13745036271621)) (lf 130304007577771) (lf 972894631594852500) (lf 1007667)) (node (node (lf 10134659219) (lf 13422755912) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 105785658228184424395685918) (lf 141304291885296)) (node (lf 86322065875085) (lf 55531042086981) (lf 9076870068535266394278) (lf 3227975)) (node (lf 11611185315) (lf 5436448837) (lf 139104396091621) (lf 16912539772))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 123709622509769) (lf 8121147447)) (node (node (lf 10182728842672787832836) (lf 16912449615) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8389140525) (lf 53332622835744) (lf 3227913)) (node (lf 10805829787) (lf 8412670172895966150788) (lf 132506789404901) (lf 3162463)) (node (lf 1368103) (lf 778319) (lf 1957999) (lf 15301640216)))) (node (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (lf 1044931881714614408) (lf 132505178546321) (lf 8855513644349823500462)) (node (node (lf 1695903) (lf 16912449600) (lf 1695903) (lf 1695903)) (lf 16174686383) (lf 14698586269) (lf 8389615725)) (node (node (lf 13745439023113) (lf 15033368672) (lf 13745439023113) (lf 13745439023113)) (lf 69823216672799) (lf 15504007331) (lf 3277083)) (node (lf 53328528744465) (lf 119310502125765) (lf 15906726059) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (lf 129205167022243) (lf 8043744303020015894674) (lf 9445818464107210014928)) (node (node (lf 10805715081) (lf 16107724912) (lf 10805715081) (lf 10805715081)) (lf 1466517) (lf 1826911) (lf 141304358887615)) (node (lf 102815008776339) (lf 680003) (lf 1892455) (lf 3178813)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 62129722466349) (lf 14362001415))) (node (node (node (lf 9740205138888510980100) (lf 15435874358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1062946280693907620) (lf 531476438915366934) (lf 549504032302579762)) (node (node (lf 10403111059) (lf 14362001487) (lf 10403111059) (lf 10403111059)) (lf 105015911276699) (lf 140202833862871) (lf 3162371)) (node (lf 10537312397) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 3162443)) (node (lf 125905692565667) (lf 14027432133) (lf 139104396091565) (lf 11543085080))) (node (node (node (lf 918820095555379332) (lf 131953878499386) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 123159866671304) (lf 7986798679)) (node (node (lf 10537312389) (lf 117661971955796) (lf 10537312389) (lf 10537312389)) (lf 1423205655862673436) (lf 17248821471) (lf 3162383)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 16175145191) (lf 3318163)) (node (lf 10846928735012479320070) (lf 1827023) (lf 62129856897071) (lf 16912449560))))))
set_option maxRecDepth 524288 in
private def p2461438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c1df408f8e0e023a37fc6ff011d1bb6381808e800f1bb400346e98dd2001a4bdca6312f529060248a40928f1a0c4a3476187f21d82289c3410a2525c60238970835f1a240d749498d022522436c87310d928362ea8a0c93eb15944fa49ef868a27ba4dec2b7137927a615589e883ff012c0ff420180960802101c04b040510c619f84308c1b0fe4306441587e610521afc33b06bd182e1fc860a8c1f0fe430744d987ee1362269c3f709a513561fb84d486bb0cec1ae405f808e017a02ec04700b90e06026838086ff01341bf437d809a0df2209c3f30825135e1fb84d6822f012408b41158092045252cc40114b10dc61a1837088470fec2114119809e046208dc04f023525ae13c896a8c3f100430f420980a20822275c3ff09d510fe1a3843e86df0d0c1b7437386860dca1bac34306e9188620086208a470d2429144e987fe13a21c4c34507110e161a283848c4710043114387868a0e1a52bc27d14ad281e0ac8a0681bf013c06f4aa790fa15b44374aa58d120e0c2aa4aa3884e043c22f47058e0a023a4dcc57b13712a8628b8536953f134c4c3c3bf130e1de2371c6e3000d2a761a88398953708e412f49a9897e1b32061c0c313512a6628d81ca853b0a9414e80a2952f08dc171471d8472072a372c2a101450cb609880070dca1c72195c32d013a0caa3b0c3bf0c161d843c98784952b12343644a9387d60fb413047a790e61e9a548c23b05c52a3e34586a0951b176c29e4a8b8b36167c363866505c5133626884cd13112a262218444950f1a1c3664a858cca11c2237c5db03ce14f2234c4690cc611ba392c7930e492816344838308dd0c861908a05011d1c163c48704950716a43504a278ce2289a540c3eb096d29fe24882e494fb0f041e484b694e721e444284c710ed29b603a816092f729b4539437786860dda436c86d12f6201a53dc57d0c2a191a53cc065018d29de02a83ae88871964221852c94eb079c4dc4a738c8e19241f5859b07a529c6247848d08cd29be2c0855492ff17dc4bf4a6d86860d141d34a6b820e061a534c58514cf172c532c5190a6d298e20083fb0c8d298632a844494bf109c23044bd87a212da25dc4bd078a12ea52ec10708d51e9e3d380a294b7041c25f846a94b3145c28c862294af168c1204a5583ae08dc12e4a53846e072a528c42d09821172527c68b0d691b7e3c886df000d1d463c787508def1e3c37b47698ed20efa526c2b50585292e207839a9493168c3214a4788ae19ac1614a458cce157a289c5110a26257a521c655088d2906086810912c5288e1a88a22947f10341ce4a3d869616a429d4a3b897e11c251cc10f0d060b4251bc37b0a95256614b8959011d28d60cb84f89467043c09247018e02023a518c37b145f142c2a34a2d811e1dac3c886fe945707c41614a29881a13e2513c67710cd1d8e3b183be944b109c2224a238a1614a2510c3ed04c9287e1a885710a5d28760d0812494370d4450cc99d0a59285e1a889a0942b0d4422547658696112a375c3bf0dd61d92509c07d04c928462dc8254941f0da429c4a0d8476098a505c5170d120e0c2bc855a9413012402582d2940f03642488144940b1c143c487489407030c0514a018a2e0d942bc853893ff07b41b6853893fb184428e8554853f0a7c05149fb8b9627e628c853493ef0d2c4d0475f8b121922370c6e10ebe0efa4fac50b0a5527ce14a89f1882218ca4f7c3890b020e120d7c3831366199c2ad41ab8356024c0d749ed815a02ac19b46b9884e117a35bc6b90c961ada4f5c6510cae1ad24f4c67d06320b424f3c6d513492796212846a93c717f431649e1870611c24efc51b0a6d27763b083be93b707ac16149d985d2220a4ebc92105ee20ea4eac325064e028a4e9c6d113a3137c34386c8939f08dc17349cd86020b924e5c32f05c9272626386b493830b9417381791381271e11b825e938b177c4e1c6cf0d49270613d80a2937f145c29a49bd83ba0b0a4ddc1f10bca14da4dcc5170a7126de2eb8536936b0a8c2ef86488eb31e243ac49b387061a2423649b1935a225a4d7c3650a7126b628585650a5926ae12e825f07de01fa4d4c27502f2028a4d3c3fb07fa0eba4d2c5df0d49268e1b2853a9343109c224499f8d0e11aa38dc7930e35267632c8448933720ac151889a9333179435248ad915a006a4cbc7bd11ba028a4cac43701c9264e43687a70035264634386c48e631e24398498f82fe05124c6c3190d69262e2ff85f91313023c1df8701130f1e4c3b0498588660d2c22b4983833613d20bdc5170af6155a06fc17b01be04624c0c4c709e925fe25f86b092fb10cc235497b8956126c1e9497985ee222a4bbc43308cd25d6212865e92e7109c2234971811e017c37f87910de525be08082c292db01d413247098eba1bc604786f10e1125ae0e1820892d30d2c22449678bb607c429b496584ca09840df824492c7001c04786e30f261c02373c0070dcb1b9c372496181ce0b0a4afc007077e1b943c787628ddf001c37886ee92bb0a8c320495b811e0a644acc6ff0f221cda4abc1e304c92556170826092a706a40d380a292a30d4422243cf879e006a4a7c5490cb60b3a4a6c6831297043c230494983fa17fc2a4494782261324186894588be19741684943881213e24a0c4c109e924fe42f856910c124f642e856f10c1) (q (ReplayFast.packedGroup 6 0x2ece28d89669753207407f8ba89763201407f880c975f03ec1614bad85720adc41745938b26197a4c5c6330c5e1044204898a9757039c224443d887a0ae43364ba9903a03ec3c94ba78a2e259a565c4bf09be2b2a0b2c16502e213d238cc7190f012e960738b7497470b0413248bb81fe03ec3d642b1856222ea159c2b3174310ac32f4b9f84d61d825cec50d0a510c5e155810d062d2d7e30986c491d70fe41fa85090a2e2d7c4754b9b81f603fc3b94b9981e61b9a5cbc7630a1e1b9a5cac799101626225c9c767169e2c5c4c44b91821a04925c5c0e717162d325c7c2ab0f052e3618c86b28f070c6416e45c78b8e0efe1df87829717146c5ba4b89885211125c3c6070d652e160c7810d02512e0e2fd86b29703206407d80ff11112dfe2dd86a096fb0fcc1fb84f096f70ae44064b79867e0cec2224a0994121e825bbc3f307f218b25bac5a90eca14ea5b9c5170af214da5b8caf7164a26225b7c8330f3a20b44c44b6d91ce22dc3e3898896d710e43364b6980b604aa4f0c68913c12d9e2fc854696cb06743764b638a3614ea5b0c9f5160a183a5afc6730a8d0c5e18b82d0962b2c1458a85b70ecd28b6317863304de28b42094b5d91f200640078017109d22a646e88a895af2d5c56b4b5b95a6177444d4b598bbe17a45aa4b578bae178c5aac8f10032003c00b801a95af249447485dd0032003c56b4b378bbe2cda35cc6750d712d4e42085d710792d4640f85d710352d3e18f831d0e012d3607d80ff13252d2e0c78b4982de04920ccc19909f12d1e238846b070611fa5a2c1dd142600625a1c0fb01fe1fa25a0c26b0d652c6658c82ab10992cfe024804702512cf636886cf12392cee1f983f90c612ce61eb844a966f17944924b35868e0d243364b33856222ec1af4b3187e60fdc27b4b2f8b26163c3174b2d881213c2595cb010e0a1df44b984d296531b8c3964b279602134a592c33f06761122591c8a10d9e226a590c77909a52c7e0c6817102492c7621484c30915034624380d0865b1c0456a86e282d3059c0b486b481a303441964b1b87f20fdc3584b19867e0d0432f431b8d2e0c6c58bc6010d652c56582852f06ae1d9a589c5f70aad2c462db8762961f0c2435a4b0d86122ba2585c40d0c612c262fe86790d612c1e27b86290d6d2c162d5850d0a552c0e0838124960310a422344ef8c6213bc35b453586c215e429a4aff8a1214aa57ec055025522a600788a895f7200c57c883895a7223c5694af9884e2bb255dc00f15752bde0248047024d2bd618883130dd92bce20a86e10ed52bc60d0819510312bbe42a8019001e005c4064aed81e2111a575c015001a0412574c69715c12b9e207840515b52b9628b86330c6216a42fb85350aaa0d2c571c379072d272633d89c895c319e42fe86b295bf1bb43ab837e95bb142c2a54abd801e2af255cc00f157108be04787050e6a1c7c117813105b92b6e26184cb13112916522847081ab10ac08480d495b320d442085dd1583003c5604ad7802e1e3a56ac42b088d2b4e00c8017001e1ef2568c6b5090e04c2567c7410e012b3607f80fb105d2b2e3e78876943f16e450f4ac9890e04c426987210f012b1e047878b0c152b162048988958712fc1bc84689583005c00c877e957f199c2334abd8032005c4c94abb8032005c3c848a9803222a255cc019002e20ba55bc35308951c261fa870907012ad61488632955f2abc4018ab385d2201a558c5390a6e0f9c1b84aaf85d60bd44144aad8cfa0b3a555c6850c361552554c07504b9258e45988e30f86258a4f7c28d0b5a26224eec6f10f01265630d851d0b4d25ae15e8a91002d232e234846b0d120e1a463c5190cd9230e15e82bb079922c645882e4917f143432f48bb8a1e197a45cc2bd132922d615d82e68ab31564330855c9163050c1e648ad91ba08dc11d800f1153005c3d648a7846608dc3ba80a29147223c11d800f111e08dc11d80170f791f3e3418aa280371f3c00d48898f8a228a427c7d711111fa63cb87e8905f1f4c427480d8f4620ba3dec7ab10191eb63de88ac8f371f043d647938f961e4a3c8c79b0f211e3e3e4878e8f131f6c3c4477f8f3e1dfa3bbc7b30eed1ec61fe89ee87a71ee41e947738f6e1dca3a5c0450e950d16029834486731ebc19c405180a225aa1c4c3fd07110e161fe8384870f0ff41c347758f721dd21c0c3f507010dfe1fa837e86fb0fd41be4381867a0e021bfc33d06fd0df619e837c87a71ec41e9401980320f4a007c00f07a5005e00b83d2803722fc00d48a3916a006a444c8c700351fa63f4801a909f230c00d482f909e006a406c88900351eb6458801a8f2722ec00d4791901a006a3c7c8b900351e26465801a8eff20bc00d47779146006a3bac8a900351dce453801a8e971eb400d43cd879a006a1a2c34500350ce619c801a868f0d1c00d43c38786006a1a1c34300350d261a4801a8e8f1d2c3a3473d8e961cf2395c74b0e551c863a587208e331d2c38c46f98e961be21dfc77f077d023e3bf808e800f1dfc003475b8efe1d6a374c7890dd110c63c784308e5f1e3c39747278f1e1c9a38ac78f0e291c3e3c7870e8eaf1e3c3ab47678f262772371c7930dc51d3e3c9874e8e831e4c3a0470d8f261c3237ec7930df91bfe3c886fe8ea71e443bb47078f221d4a218c77308611c0e3ba8430877f) (ReplayFast.packedGroup 6 0x2eba58ec695163914d628b85348e1301343844ad996ae2b62539c57d14e526fe2eb89be9177040445d4b578baa2d625a9c5d116ad2cde59b8b52955714745554ac1906a2b0255ec87315792ae647a8ab8985b0ad461647b180a61ec21c4c05307110e1e02983869537077c54d4c5b8cc209ec14185a696cf23f40078c5a8ddf10a421586ef0eba1da41be8b66994708ec1734ca1833628a264fc5d50d492f760878bdc993b0a8c3214c9b85f224ea62dc8fd0032005c3c44c538c56314a458c143057a005400583d11162316c1734c9984fa097264bc471074211aa5e1c4c709862f0a64ac5b9051618ba4fcc3650b0e27e25e9c57b17a5324e2e886a49923142432c89690a710e160298384991f147c102855695bb159c56e4c8d85f21e42645c40f034613e251bc5670a1628da644c34f06aa257a643c4c71392195422e4c85807e0dc2641c68b0d6131ae40d80ff18d52f5e36486c505062f5a640c37b0a8d2f5e5eb861e98ff07640f4834698fb04ec45c437388ae0f941b94c7b85ee1dfa4bfc383154a25fc2334c798cf20c4430486b298ef07640f4878898eb295c3664c73839a07ac62b891898e3209c637c2f710c931b617a882498d71e3c07d881a98d30bd43ee49b783d626da633c2f7106d319617b883898c70f9c1bb4c6191260a4441c4c5f91220a4441b4c5d912e0a4441e4ae986322ba262dc27b0481316633e8b4f0e02132c35a4c578a16158c2954c5585721ef201bc3c107f60ff401b83a698a72b143148598806f00dc1bb4c51856a0b9255dc8131575280e338830f0d6905de0bb8a02989f23d42ee85cd15711576344858107061572626c27b04fe072a5b5c68716d5312e1ff8401132131261e9801700320d1c1a2879b09be1a1c08c8470988f173c54d4c4594861a82620c4490cb214a261fc65b0a5530f626184f4984b10342784b978a1a2e5a5fac14d09f12f865f08828979f1b7c3a6835c979b09ac1348548937f15dc4df4ba78aee2e9a553c26504ba173c1224a738c22147455246398c22083628e8556835f22040d78677109106be2b08881035e220c4348aa710f615bc2b9856510fe08342ef85cd136a2aba106c87d10fe0834334851d0d4a2f3c36a86cf10ea21e444289b5100e2abc0cd84f903c60b0c20180e7148618e24dac873094230fa383c2a3142518e655782a3184a190a106c87f0c720f841f684b5155e0a8c132820d136918e6352887d10de21fc43986d50d9e221431c8875187a1c1c40384a1157a1844552887714e62fd422e83790ab11c1e57687e28c731b5443c86cf179e12cc3088807154a066c5e6420d90fe1b3c36a820d10ea12cc0f18aae841b221443c887d10de21fc61e844506960d5c106887714e613d4278845d034610541bf87070ed508363448383154a156c31c820d075530f632a842710ee2a94612c5f70d660c3c4244aa790d206bc4418561154e21fc440856910fa145c2ba886f0ac207ac4dd8539140230f4557834b10ea30b416180e7169a26841028a0b10ed2a9e2eb81eb179614f43348519179e0d2c161887501ce112a0d7cc2510fe21a4440856f10f615a443e8517154e158417c82f7100e20a40f88c3d0a6e30b416188490fc62d340d7820504ae072a612c86905ee20a417c8807154e158444081e3054621243f18c2510f6159443e81af83c6310410282b7043e0b0c02a80e7024e04ac083810f034221dc43c8477035d31060f18b4d058630b46068063040e087a612c2f710520be44038c4117663092621c16107da0202553c561110221bc55385730aea21ec43f851710d2310617b8967105130fe25a8abc987b22042b085750a720da44374c3b89be1b4c36240ab815e02ac27b4c398b12191a61bc065075527be14a85bb13dd30d61bd846298671de426a4c3183060462617c681021e0dec230865d05a530b615b82b9132530ae0d084f498532ef43804c278cba1182612c669169a0b0a611c681021e0dec52f4c21824e307e07580f30dc530762c6895e9837198c22b4c19899213044c44c1786f6118260ac5b50c65304e600852898230c441898988981f18042fd89888ad710342b589e2981b079403c826504ba167c1224c0b832e13d2604c56b180f0dec1cd4c058ac619e42fe8a2e946319ec2fe8a30980716d443d4c018ca61a825ffc46d08ce060c06b811897fb2b8432985468df718a456286930d6501ae37f86fb00d52fee20684f697db1a4c5f64bf98eba1d5c3788af50c021ada5fbc42708b92fd60fb88490cfa0c3c5f9c9eb059d2fc6188828d066d2c462d58b1097df17f457086b70d262b6a5f6c69513112fae380874105fd2fa628e866c97cf1a543584ac588222b1213bc6490c7e09dc3114be58b7218ba5f1c0f114292f8635285d5179d2f7e4a48a40979f21cc24e8bce97bb065c0924bdb8bae1a925ecc3e50a792f5e2cd86a497ab07a40ec899297a7145c2ad4bd1820e12fc4654bcf895e2af25e6ca7309e92f2e2c289b684f321243488864838709e40e14a9785762a5a5e4c2bd02760b920e1c1c304810a7e153829e978f1a5c4414bc583020462036c06d0dfa1c025e1c37d17831d5c3b14a5b824a296c27a4a6f8cca19a45374bbf8cae1aca216c42d085e257a5dec2ad055e1b8a5ddc35d0e9e1bd25dcc66708ad2ede33d84c70d612ed629486590889))) (q (ReplayFast.packedGroup 6 0x83c12e48a586f61172322c3fd07fe100452245f58d261a541ec8a9e829b053422343fb83c207d421b8346834b131c4c1408383d62f2a018c1a511f217d4478808300620fec2008c9c834b020c01888f107f61004321863f0d9e1b5447288fd111e0a1c3f781a1066e0c3c42a4083810623e40d2803111e21b5435241a5810623e4447864503491ed60f18a4c8e6f078c12f4645813e028447883fb0062100442a873711ca1fbc0d08337050e1914367832f11fa0f241e583c109ea1ed455d84b905d62af454b81e319c91ed647284c711c221541fe83c9013e0f2c1ff83c10966162423f8469020e04644f48bc915791cde1ff840106020c3c47e86cf0d951c8e19986b4834b223c478808311f200c41e480a1013e0f2c1e0883505d22af435286cf065e021615a80a1013e0f2c17182e50482281c0df82c28107223c47889ab11ca21540d282f7106a021404141a587fe1004180830f11fa1b4c36540858caa0212041c3cb07920f0444788f5135621541768abd05f22aec55683f111d21a840d285c101050fc60f88a4c834b26ac472888f11ea23c4108803107f610041f88a4f03490fc6241808587960f241e082ed157a16142c481e311d2233c66f895111b9020e472824711e2084401888a507e20fec20080850112020c3918337050e191436988fd0d661634370873705311c8e0c687ee810b2394478821100620fec2008b9f010a069647e86d305461912042c337114a0fc435a86b30b1a1b8437587230efa134c3da808504de069408782cc8f6b0cdc45287b507e226240ce87ee973f23c447282110ac200c445287b507e20fec20082870c8a1b4c47e86b50d6616341358b9f13121bac05980ad0efa134c2c48c07119d2ab644780fb01fe33543ba81dd006223c43dc809f012e229c151825e935726ac4474a7d83461bc24d5c4ed0d3a0f241e583c105ee0bb441a8abd03c6337c53e41e583ca32da372c1e50c7b00e4132425985562ab2108c67710a900de1a8852e806323d4478825907922d5c62982110bb623a466b88ed0b5227d40e68031111e23c4151840107f6191c1e483cb07820bb46718abc806300dc47882590546073412e821107922d5c629809707960f0431e821f006226ac44782ed157a298c0ab8a4c842323c437288f104b20f245ab8c53006e18f42ed82a319b6078c1e4809f012e097410889ab001605145314211856a078c47485a907fa0fec4b7807911ba318c531813b0eea081410888ed0756269c4674a63856a0b9a12cc8f104b223d453180370bea23e436788fd0ce207dc47e888f0792028404f83cb07822154197830f059e0aa415582e31579298e12c88f10dcb084c1078a6284b320d4372825911f11b964788cd711da00dc1e483cb15ae1b9443982e9111d1b962d488f50a16159415a82e70dca027c50382c2838f1a9c197403791e20f2405083cb006e2d5c56b82430482070c0e381bf19b2028404f8cdd0c7a162446788f50ce60b0c50382e510aa1fbc180832f1896238451c810f182d337647a83fb0a1616a41fe80a1013e19cc2b2852906960b0c42a87ef19ba0b944e6832f0d9e298c625821911c20eac51c810f119e305e32e8c1699bb027c503403791f200dc2fac83504b30bdc44740378bea23c4673825714c623e412c8cdd111e337c01b4ce5856a339201bc5db11ba23a42d489a7119e00dc28083c91501339e47c88f10bb623a412c8cdd0bea16a4671888e99cb0b0c07e81030ee9338e4788589119e269c46e8cdf856a337a670c2af02120b4a2fac8f510aa23e447688f10b5215fc2fa8a8f11f917d62fa81f70cee0ffc20086850d9a0c0427d86a099bf0f241e583c105f225bc55d4a458d12291266ec8f919b733544474cd991da335e2bf85f499ab0bb44394cd3896a128400c465183ae004c00680a30272310a27dc657059d0b5627d85010d890b3616a86510599252e213894a999f196c32682ce89df13bc19b4a53840a294a0ebc1d7152d1b960e6852a83af004c0eb8275116a05f43724aa98d16272245ac2371169273e2e98cce83af08dc009800d139e0aec0eb8a55155201f400c8521116a31340be80a299a317a42ea8018999f179c00c4ccd87d61a92556c319155912f61e384bc999712742578aee939f04f446189ce9993161c1b84cc7856a2a4256ac0eb15a93316212844699872f0c2a34ba382ae2e8a660c27b04b932fe11f88b4997b15cc65dc351188132e60f082c2996f01e41324b7b856e2dea65ac6b504e21ac2659cc2d058532c6047878a995f07a44064cad827a0b92655c59f05c532a61b78042994f1a9425a84a10b9a2bba652c5cd0d4932263828717022d321e2ec85cb16b9294e15d851f03ae294a589c1f71625314e2f085cf16b91bee1f986fa972719f45c94a2d809628b25e1c33d1785035607580d49163004445845f587fa10042ac45ed8bda0f1c2fa432d964a0cb25c9cb1b172530ee1f98c52945b2cec5164b2b87ee2caa4bfc68912fd262e59d898a98330cec6444ae787ee2b9a33dc67b190d303e1fc8c0e958b0fcc5624c0d87ee30624a2c683128913361fb84cc95b70fdc56d4bc387ee2f0a5e7c33b179d2e560068c0c885b0cfc2164a9b90222e52518c56314611c1e2f0870681ab0abc06a4a238ba62a6a4d3c567144500de01b89a6975f1a1c61d4b598572) (q (ReplayFast.packedGroup 6 0x26da563c565145d2a262b98a88822b0c3c6a58d25158e2de45e08d27022a0bd45964ac7958e0cec5124b2d861e349c5e082cf022a066c61e8337165a13e2563c30f098e2b1c5f94115859e045416846e98cba0ab4223844506b61ba25e0c4cb19c91cee19b84f904d61cea596c2690e752b1e1878d4b1a4a131c6a28bc1128e33ac35b81a306f609bc5968ac69a4f068c19b80b309f12f0618784c7178233ac35b89eb0a8a0b3a386c2f51041094e1298528822b352c08a84470caa34ec359871704de1c1208acd4b0196045438987170e1a1c1407b826f0056349a6a5c3f907ee1ada657c1d9195d35262638c2497a32f4435a4d3985c634e41734d47857619b26a2c4c7061e280c32b86550d261a54167894708ba1adc27b826f0a8a1d86562860b0ec21e3420586f09a87211417688289a8307bc1e743bf87b20efa1b4c3690a7934fe6078bed0d6534f635b86b50d2a303a596c6b70d6a18045968bec9a77109c21581149a7305f40a24d37999a1a9425085cd115134d62e68ad89a670af409d8ca3002d34c625084b500f207cc506800e938f09a41358bbf059d1cee059808f0df61cec14c471183ba271a354c32f0e22024c04081608b93142c2b284c3135a0d441ab86a90d662b8467f86030b9234be0d18cc3851e0cda354c6930d52330a696c66514bb0aa43358a5d05a12f1e1878a4f178e280a695c1ef058517264fa89ad06ae0efe1df85c8968b12745a24d298af226ee28b89ba94fb064453e4d2794c21aca692c04900960b32388c179065d1ba6374871101ed348e1eb84449a430ad43364d1f8baa209a68ecae7072d346e2228763005210ac38780f699d317dc0fb8558978311646748ceb07ea2f02563ca0313d61adc3498a0907f22b1a1f2c07902c2010c24883e49a3320f41a8883086e70c3c184884880830dcc020845691bb127446e4d17892a10fa68ac3650b060e9a689c09f1029344620184f89a1f10bc06584609a1b131c67b4d0b83b207a44444d098dc61cb40ff4d0783b207a43de4d0583b207a43d64d0383b207a43cd4d0185f2205267fc6b318f2180c56d4cfd8d2e2c3a67dcccd123a17342508a4499f30a741324cf7949e33d619984f499e70cf419f88af098e1172678c049009a118a536c011027629b40514cef8e2a2bd2676c14702fa05823adc75b0e6533ae2638bf695bf0fd456f4ce9867a19ec4574ce78092013452f87be9783131c4e4867b144a13c4349869506fe0f5c5e04a8986a22a2450a4ce5832213d2633cc671215338e65a87610d61337e0ec81e9105d337607e81031669336e01f8538996f003c00c8cb699b3174c29d4cd789c61b321f2c3e5096d33561b681f30a7525762bf895c99a7210c2f085cf1571334627186c4996f005c3f44c9d801e005c00c878e989708ec4ca4873801e21ca624c83b0baa2912062c63f018a1902618c5b51035305e27486cc8c8b333435288250c8a211a3d8c55f0f62155a55fc4770b020e0c55f855a944f186c28e855e9273289c49c4c07894212d45774ac3820e2b0a5e5c4a1173f12d455c4b5b8ba214ea5a2c4af14892cde2ba856f11a92c36220809f01412c0e257849d16cd2ab621d866c953f11dc2834a63801e005c00c879a948b005c00780191111275620a84f0939f0db41b583d3002e00641a149cb802e006400787929383146c33649ab86d6179c29e499181ce049a4b5cccd093a2ae24a9c615175d254636886d312651dde00c877691fb226c2e68b5a91f3013c029846c91eb2404256881491e3248c476c4ad104923a62ea88e5894222a2470c6150aad23762578ad2919f1e0426c48b59862119a018c03119a519460188650914f00c4668488f8062273a0ebc03103ad05de018817690e700c4624429f80620a7a42ac0311689003e018800e802f00c400b4835806225aa00cc0310031030e01880c2902700c44ea429d80620a723f7c0311381028e01880a28f7300c44a94645894217545b3414782c212440a34401900a1a0c40b43ff8796210a1fec49d095e2ae21e5c4a90932327c55c43c9966e21142ed89328783242441084b3126d084638a81168143242c41184b1093e2d7204fc4b3093a12bc55d403191ea084401840978b6e2b6a042c02512e100c6447808510e600c4174883480630214439888f00620ff4050809f07fe10041e086690552199442a832906060b3c36681f711fa157c04b43c183c6021443988a711ba223c01880a1013e0b0c0738855065225cc18182ab11c20b4416787b9020e07dc47e8645012f2c344764085914e23741e588f9111e028404f83ff08020ad4042883503c6025c52686a301ce281c4b982e511c22644197408580620a440424097879623e41e086a5056a0f24050809f03c6025c52684b9140e1b444e54085879623e4123808506020cdc17a8813095a23940d087ee914f0f2c47c84b31026223c45382eb10e5229e1e588f90966204c44788a705ea20d2453c09f03c629346728a0711691ee61ff8401150d066620881988eeb2c0c23447298b6a1a821e5c3cb111d001e003872903a50f2e3ba80310c4a0f2c1e0869d0bd60bb417b82f910e620d4409809783c60ad43dc809f012e2d6416180ff114e298c0ab82628eeb0bb443987b9013e025c17b82f9106a204c0f582b5145603ec07f88a70eea298c28d81570396) (ReplayFast.packedGroup 6 0x2cfc49b82e9110634bc19b82b50522068461e8249178213e40548a8901ce276c494495d85ee1ffa1acc35903422cfc4ae868b12c71ad426183f716f2258a4aec1a1167e26fa1acc7e70f2a1ffc3ef868b05da0be435087e30fba16a415a81d7149e1acc6938a4717822d0c2fb8d5f14561fec3fb895d0b820d62108cc3d09f233fc2e085b1015e1d8c108812899ff1a2c61e8cdf131233be2d886a099bf1704350496397823512196c2eb10f1025e04b832d12c626de48f819501e2049409587c311c6111c52189730cba10a442d830f021a280c16789ed0d66134c13789dc92c7025c48f832d0f8626dc42d830f14ba06740c6896314861acc35a8beb965609bc1678b478cba111a4b1c0f301d6047416882cd0cae0ab4359826f12c5297642d830f048e20643e188b311c60cdc144828f05d221e425a8a5d01ce2e040958125036204345208b2b004a280c32a844894bb0ad41618d0b0d5307a409d8bc905ce09ec35449b7812e0cb43e1883b10b60c3c49688790d2e0aac18b89e904b21acc35a8a39020e07dc137890f03c60e8c0ce811d16550e8e25f87c3066e0a1c1d182c301ce04ac4f68b2a874719943358a5d08e211fc1d083a3043d24b615a88190f8a075c25a8b8109420b0c5228d331a8114560f481d90035123e07d80ff0035102e14a833684e704ac113c025089506962d2824081532cfc6a5812b0896290c59c833b034901ae00f806a812f123c1968097048e068459f831106260c24187830116f22b545988c3d09ea13e426386af080624b4645840b051e02bc054812b025203cc08b87130e2e1d3c3b38c1f0e621d642c582270a2a06c41be82550b5216cc1af84450cba06f41398547040509ce2b081af056a1a9417186db14ae09041398642925b068427a86af098e13e45988ad516f20c44189830f15ea1c0438a872f022e287409480f3183e25c41c98ae7071e0e5422282270a2a1cea3e8c2b505c51cee2a3865d040606f2247c32d03422cfc04b869d06260c3c0d08ad5166213d427c84c7091e03c4092812b022e02bc677448f834213d426384f915aa0c4c184830f091e02bc094811705fe1d04389448f83422cc4188831306122faa04bc73b136e208417a8096834b0e4c6a78d62812f26dc66f89310db6210c39d832d10421f4446088f303420cdc1758bf1052a220415a8999199a249c25c81a5012e123453f8491091e245449682e70d1208cc1978181168d2e7e135895a936f1cec19681a10d3a2cfc19b89b7137e0bd4148881e937f068461e8d4b16f213e45cf8409137d26de19681a1066e2cfc39d8cdf05ea0a24147880b0c4a352c0d08bc109ea13e41248a89080a206c5f689b719fe207266fc625065a068459f869d173f068461e8d4b16f22e7c5e084f91a4e03c42258b3902560e4c6b1473b865a1cec36d8cdf1262348c4218d678522068419b4d23993e2f2a66fc6db03422cfc0d0833702921a745bc84f509f22e7c148828904922b9c54484a10b162b5c3524b9f834213e45e08b79187a352c6a28b4196f219546918d6695fb039c57e821e8e770cb45a081a1167e189412443b799be0b0a124cd2703420cdc27a84c709f22f0461e8d4b15aa2de46b183b707ae2ce422280f30cba195432c86b304d61cec376876112e2092438a86e7025206f40fd811696830cb40d08b3f187a2d040d084f5118213e42028d4b02921a7419b8d6905122b9c250858b173d2d0627c8405080613d46458bc11a9618940a4869d15120cdc5bc828716820a245738bed0b161acc2fb8d6b094212d464e4d6b8bae16143214b419ace2d044ad4d6997821cec3598d678d2e1a4c34a82ff0e8e1da26b1c4150eda1dac3b386ff0d262e1a6b0c5191795009e013844a960f0a4419b4027804e1be2524c313061e06845f884f509f22b5451484c708222bd438a8117025204940108970937f0cdc14a8b068dd303c42e4c44b0256009437c44ef8b9a29221acccff0ff10cb627787fb0fea1ff41ac8d6301ce1e543f387ed0d3a349c223832d0cba195421387f70d6a1acc3f98a890b9217dc3f587f90aba07dc16787e086b31fd43ca87e71ac227543fb81d903c607a43ef87e905ea03243f086e902290cb607384470caa1ad4225834b17821e543f387ed137e1fe467f8c7916720d6427c832d033606c46b2cb430fb913be3fa84ef1ac70c3c3f044ef8f2a1f9c69384ef1602111c2258655084e1acc5708d4f0fe617dc3fc8357069a1fdc3f585170b022a92277c7fd1a4e2f043ca87e701ce358c3fb856f08862c1422283571a7a130c56d8c0f09dd358e3fe8d6183d6275616182a9022a1f823b8c6f115b61dc44ea4d5f8b76303a136c26d0a9135762f48ad28df3112c27c812b015e2ce41c9841500be1be43b84d5b896a12845694d4f8d66353c35a4d59815604a26abc2f9103113be14684ee812f17f42b18ae117de102434986b7012e18b26a9cccd1aa535562ea823b04bd354e53f84b89aa309a44ad4d3f86ae112a583cbf1066e34fc2658b069a9f132c60746fb97821bec27c4d4d884e197a6a2c73b0d6533d634a84c30d69291e34a84c319ea1ad21fdc365148e0fec22b4bfd8bfa2ff25adc51916b533ae2ea823b141a097c150807e936f15fc4db4c6598ca245a672c82305ee200a5f9c93705ee210a596c5710b72103455a49b78a2e)))) (q (q (ReplayFast.packedGroup 6 0x314e1ab85b7188126ee2bd89ba8ddf109c377440b8346102a607c573006d01ae023806a8ee32df43b846ef8c9e1bba3b0c3f90ec12ff64cc8c6a97f31b5468643bf87e60efa5f5c3c719d52f1e33c8bfc80d7029c0354b9786822e5a5c8c4b31a6d0e8e33f83a295bf013456f4a378cfe28da53ac57b14e92d162528b4496ff1a1c66b4b378d0e3342513c685144d0f2629283c8957f177c62945d78bae321a52ec62f0c620f6420945f5895233fa1edc7050efa290c59386b10916303c59c814f07b618ca245c4290915133652186b5163e35b2091c4cd14ba24cc47b88c50faa0d646b988650bea03cc091810f1472251432b8bbd09a21acc300870082471f5446288f7126e0d644a785f501e635cc01484ed0246043408e833717e20a443808a410e0a1d045de877d05fe0b3c16b869703762f1c32f842909a5048e3ea88c511ee24dc6b98407125e245c34485f501e60b3416881f7055a2ef4091872d051a080254ecbbd05a1253e6b9802909da06540788aa117e2043c08687050efa2c9c52186b48beb35cc01484ed0bea06345c845f5948635b2203c5fd0ad22b844a786570caa07f40fd82d1148203cc2234123926e0cdc0c6892f1ae623dc46287d50052245c2fa86b50d6e34f45fc86550bee111c1c0855d02f6048c46c8b37080e0e6a2fac917125e23dc46284ed097e2afc46c8575153a1acc31785f50c612a762ba892f0faa17dc300817b0e122cac494812315392a860ca80f1024929763ff84cd899a2c4c01446278af62a82266ca5d0b221a2c35982ed1636293c5bf85fb0c0235cc2fb8ae105ee11046be8d4310d61e9443e81e3099a21dc424862717d615ec28b8481154a35a26bec59114ba35f40f586269afb29742c8868b149e2dfc35985fb0c0235cc58d8d751af3039c52646278d162c6c5278b7f0d6617ec3008d731aea03cc5708d791a4a35dc45b8beb099e1a843808627177a0cdc6bdc11d05a135e642e8d778b6a2a3a6bacb1f16022dc26b9c19d081535c617b884305f208460f1821094bb0dcc17b82f9061e209c40281e303ae29726b7c4ab15dd164610182f90fba0bdc3ef81e303ae16426b6c6b30d6a18045954b1385f22c4c40f4d6b95ea21f2589c2f705da2104589887e9ad314dc55885e70ba6003a6b1c195066d16762ce85229abf1d9c396820097d717ec6078767021a1cb45f582d08e77063439d4d4f861e2b826a2c2f9108935062f18ac098d712b46354777802e003c3bb4d1f895a1a94666881b09320bd464e85d5107933de55784a919ee1a9268dc4ad0d4a3334402849915de0bd468f4d0d8d4a33342e68cff893232da67bc5d51913126455d4c6b8d4a33342e8849915760bd45604beb859a0ab41004be583521fba5e0c1ef14992ec6402882703ae29740f78acd10192bd640e8af5107d2d960c68b648493208c07d82489627075c5894ba9903620f40eb8c6b149a07bc566878e968734943d04b4186760d042944b13891e29340f78acd00352bd60eb8ba9149a07bc3c98acd893612ac6994a5d900a2d645d88a4c94b303ec5d84a498956003a523c6d50932313c35249df85222f921b8c41906e126fe0e680970a2a26de2dc89f4925b07644274489867a0d042a343a3884e229209ac0d905c902a6244842b0269025e0f181d903d21dfa014c0a90052025c1748878812f02a435387f500520e8c220892d1242025c0e6891f12ba05243e182b50586039c42d8a5d031a06745218a0317d61aca4aec2f5103124b617b8028874702a44ae402981521a9c22087f511661f0c41d81e312ba26fc4908097136e216c49688790d2e0aac4f48259062e1acc35a8a39020e04240fb81b304de243c00383a30052067459549bf815226fc4eac2ed10f126fe054883b05f2355c0f181d7170229324b1c3e700852576187885a8e770674380473182b232fa389c25916261aca293c14903ae2e0208ac1e113bd02a605485270e2604540d08b3f0e6203c46a5895d0e751cc6398895d8342093419b48a78dca099412f810507da01fc11980d90eb3024c1978c508e77258c5a084f88e6306845218962822b02a40e687fd13aa1ff407387e1088e197408a471782be128401888a70472098a124c24910451c4e1b980a9061e073415a87e103422cfc16180e710a604ac01181a114921be2293c68b0a4e068459f871305ee258a108c2b504220b0a389c0a9039a0bdc17c830f06e6171e15a82c3104e20140eb8b591761149e34e80a90fce1fb44ae87df151e0be417687dd0fc60ad40eb8a47168628ac3fb85270b62170468d844a8b232d0c52642119086084441040a98d4e110405440498092322220ac1f10829163e515866912cd10562ed89670c86097c1198a58872b176c324431185ee24da13bc2ed110108460eb8acc84070bb43f140a9812e1b64054830f18de0c3c3f081a1167e0d6434581a106220c4c18786a1163633dc6868b7915aa2924357821106e6068427c83d9080630f456a8b790b520c44189830f0b8e162c2c78591072a02bc645812b0252039c07981170e261c5c3a78c1f0e621d641af837d088a19740de82030a7e151c2b0827710820fc4492439595aa2de40d0831106260c3c57a86ff0e021c54397876b022e10540948a1d07260e541c78c1f0e7611121acc30f10c9092607f884e81530d644ae81a105ee) (q (ReplayFast.packedGroup 6 0x261c5238337023a0b441668bbd0e76195c13786b2948f0a1c127824d17f2303c46c49878e6e19c401484ed148625cc223844b14062c9c2148357130d181e359860904de181c166810f148d0fbe62e83ef0be5163e15a858f1ad303fc6b1c1e90585163e17b84190e6e19c415a80290102163c07d877f197e126c5cfc4ab1581163e0b0849b095606a45608cbf0fde00443bf408188321cdc33880290d4e31442c784ab0101163e04a8093065d10662c788230b8e10625a1cb1f173d1d6618788048b8f16a454744198b1e208c39b8671024611040f182a304ca097c119823b083201ec6b18011027e050c0518077157501ee004807300f6028c0a08aba88330a8c0f1825f0466099439b86710d160dc440d8029088235a46b180110eb2106403b80a3149a039c06b85c706021acc2fb8bf9142a203a2e3c1630546078c34587991022091c39b86710b8e0c3c50186b3097e17dc0c38643031215fc19b812b103a02b45a147598d4e1d6403f4d698546078c3728a4c9ac704143c881dd1499163e39b8671024600a42c785a90b9e17845478cf989362d722c7c7370ce2048c39b867100522b341238097054609940af8a4c8793002403c81ef19f10dc639b86711ac6048c0b68371032a0be417a80f102560f2442280550b0a07ac1518ba7043e014412f43718e6e19c409183710b0a10566a18bb30b1e09241768b4d100d0dc639b8671024600a435384411ad235c42ed81f107e216141518a8d082a1b9420d83709ae30ad417b868b100607ac16180e701f603fc3bf851b16ea1a826b4c2b50e6e19c40918029104616140f582c30492045424d85d69a87350c4ecc2f713b1358e39b8671005205b42208d6303d635a40a482eb05ea21fc4208a4d007212a424c8d6d801e005c0824d6982da1cdc33880291ac612b440f4d638daa2ff2590cb210fe1357e17c890a97f3106c2c4864296432c840b687fb17f234f62c887fe9a6f1a946668c898b9a3222671c01100121fa2590c7370ce200a43f84a4796361d9c5908ce28e6f2bdc52384410d3a1a9c1fe84a5078234dc42185d50d4a1b6c175888104760a8c39b4d37948e2bdc220869d05ea0f0268bc2cf05a207f40fd8a40948f24240b6893115ee218c33e8a4700513436056828912e133a62fe89de99a312fc6964c7985ea205262ec59f05cd309e1558a3897a30ad44b74b4395c231e44ad4af7926e2bdc13b4b1785da24da57bcd71126d2b462888546929f043c4a747138cfa1c4a026c1d711760fc2023c04d008e0e6a502c69717a227a24a7cc27147124b608180fd0035229e33482c28beb043c5df8ce90599136e0eb88ba899f12c424f8d32899b040c07e87e8880f15b42b288d487b707a44964313809a012c2a541b7839e143c295416d86260dcc5a1816d0ce217d41898cd107b60dcc20384cf01e635cc014869d099a0a3414881b71a19133e4358697163106de07980eb01ce19c46a584cf05860aa416782d1148204340db87010e361d0417f869715a20b72267c0f30ce207340f181eb105220f434b89e90ade110c1588a40899b0dcc19b811d099a27a468644cd9a9621ac266884887b70c4c0b686710bea06541758b3f10e20dcc4a78848862705b415a83db080e039c16181cd03d6133c5a18312899f0cec1a088b70ade14b2189ccd1056a05b418983db080e039c16181eb03c617d407986711ae6352c16b80290d3a136c5f883370522317417f8bb10ade1d14382816b099e04340ba44db9a96047468684cd85a22ef432b8b170e75101e2fa8af70bea19c46b9802909da13321edc31319a205b43388d1700510f2e0ce808486270f2c66882b502da19c42fa80290c4a1a9c2208149032a03c45508b3f020e0c4c6a58337129e0a1c1488af9104e21644dd81e310ba24f41618d55114e16a42f48cbb15de214426d8488862717d40b686711542041c0788b25032a04ac59f8bf10796334415a802909da1894180830f06263144171812d0f46214c203885906620bd441389bb046624f41ed80a500b6028c428817f091311dc502440795f217d21e5ccd102da19c42fa80290796345c6b98d0d080e12b440e44078ce2352c2fe84070ad2122268bc30f1a1b12b4402445b8b4a072429143cb82da19c42fa8195167e0f2c1878d4b129d0f2e2fa80f10796116c42f43cb879611642fa816d0ce203c4592819502562cfc5f8802909da1894180831318a204b4429893f10be17f41988631015e0f6a22dca4315c10f2e2fa816d15420f2c312893f10be21645e385fd08b61ada1e5ccd1056a0c0417185f502da19c4078802905ea12a424c897314c608ec41c416d99a2218c33e80291a1a05b40a488630cfa00a466886a70882345c14382911086078c1e58d371499345e2fa8d1710c5084610888429a6f1a8c4534d17861e358a686c4ad10412efe33e8bbf147133fe23b838699d72d6c01f82c281c7038c68b4cd7801e006459a4ab18586336c5584cd18c4a048c338867d10c517d62fa867d0fc1321e17487e28abf157c3c94c6b9376206a2fac625024617d43ee8beb895a00a22fac5f5141b0bac3f1416d85d622020b5c16d02d627ac16844cf82e2133c16885b706ae196c29444cf9a96133c0b882d1059a195c15686b315c217ec6af45f58c4a048c17a87df029200a40f18a4d0bea00e6506803917d5) (ReplayFast.packedGroup 6 0x136450e8c1f0ef109de17683c900360c044248877021e1f3c17c84bf07ca0d8c13b85f706661b34092866501ce0fba1f2c7cf097e1b4c365861310d90f26180868713a2137c36986cd0bee0bb41b1c01b10fe006c13b81e305f2201c19881af0c5e16a42da887b17160b0c3348c2d0a6e086c0f242778d3a350a139c01b04ed054e14f8a788037006c479801b0602054c0ddc8e302ef06845984153805223ec1fa83f702a6237c34383bb07720ecc046808b010e137c36682f716de05dc17c881082ef0ad46568bc905c6168c54b8a490ee5054e33a8bf68283124c4c740c183c62d62030c0ff1a55006e17b82f9060200a400d8847104a2a5c5e4878901fe2f0200dc061003613b4220869d097501ee2f083c880c30c040308a971792006c27682f706660ad427a84bf00f61a1c1f780bf81ce03fc4b9879a80f70ad4171823304760b9409c8bc9195a1a7436686c90dba18d431d809712da284c1e980a280c30bdc41382b506020b9409c8bc9025a0bdc199830b061a01ec030882d0f3a004c0d880a3014a1c0460f80d504e61b8a03dc2b517920b8c17b823d00c335a43bf401b85ee0be415a830100520b8c00d8923108e209411d8cad09562d9a00dc30105f2006c40282b5195a0b8c17b88270476193200dc2b506020b8c17282f705f20ccc198802906160c3406f801b10161e644018819047608cc03088170802109c087807b0022032409f80a3014a1c143be82110d7213545c481bb004a04a203dc2f900360c0415a833105ca037c17b880310320b8c11d823300c2205c087842708022a5c3cc880b061a0c2c096833300521e441088009003a07bc03d86b901aa06ec0928129014a039c02a805b0146010c407814106c62aea030c68709be274436688210da617dc30f881f0912203c2ba862f0b6a206c51581f10a2e2e9200dc2b506020b9406f82e305ee1a746568bc9027201840a881530182043c0bb8a97047608cc05f82b506020b94030815100521a7417b80df0182043c341817714560b8c119823b152e109c5e48cad061a0c2c09682f906660cc410887b90d72002402287af07a61f2406a8125025203cc0dd80af012e1c1c00d856f182905de34e82f7056a0b9406f80c102a204e45e482e313ae210c0d486b9097e0f94009823d0145030615a82e502a6054409c8bc9195a0b8c0608a97047608cc28280bf8f8a222452281ad02ee07bc05f896312d914163dc800900a61e6c26f89d10a0a11a2060c9d710721a1c26f86cd04fa295c00987b880c30ad418082e502722f24656830d06160b8c17c83330d3a11040308651152e08cc4c387c51702222406080a2930f0ad418082e306660c2c18680610ca208cc11d8683021e109c22c82e5027232b409682f705f200a410886b901aa339c2308125067a03cc0dd80a5014612ac1e941bb8e0a1bb4380877d0dce2ef426a81bb0d1e197a328c10f17920ad4172812d05c60bdc34e89d70f3a20b442186b9097e035409280e701e60f940d8823d0ca21b9c05286ec87cb0bdc52b877f0d9a1b2c30386850da620f416189bf107d018615a82e502722f2465682e305ee0be434e8441130e2a5c11d823313ce1f145c08889014607bc03083e493cf12ac439498793ae20e434384df0d9a168c5cf464d9ade216a060c1ef15020f94060896c8c7b03fc59a460781fe07d4161458f915e1efc4c4443f995a2f2436382e3087e295c0e4866c89f7168c0e141bb8c9a06ec169448b98a2036408280970c790a16347848a84cf209440c881f103a254c40b413796361a2c47b4123972e14b2038c6d50d4a33342568c8880531cdc338802902da01c40ca82f501e22a8409b812310821b5435284991a69048e39b812b167e19c44f388ef10c20c3c086833713da256c091826909f504de03882f905ea23dc078819502562cfc0b68359066e27b452181238e6e19c43598b430d6901c639b8671005205b40388123103e201c17688230daa33da091c7370ce200a425680711a86078c2c780711a861cdc338812304ce0a8c01484ed11060c2434b86b50d6617dc09b812d137a055c12e822105ba0aac432413785461f5c1428b95154e213c03a81370145163e39b867100e2099c441869706121acc2fb86b50fae350c091802909da0a8c2c787b9050b220c34b86710d4e2194155825913d20c5c1958a3903ee0424142822115920b722c7c0711a861cdc338812303c61c1c15182670052163c6238cf88b1f09240b0807908332d6442743ef83c60b0a133c73700e20bb43388d43024600a413381dd0546311c436426785da01c46a187370ce2048c0148b4d03c632cc15181e50b9e21b2038c7370ce200a40b6807104ce0dc640f86d51a6d099e03887370ce22faa038c41919ca106439b867102460dc401484ed02da01c409c813b07de1f5449487d7108a0a7c2c780e702a2055c5218865061e280c58f86070146099c595819d1985181e3388b0109da231452187d5014a10840638b2b00ca181c46c85c51979163e1ed8a4c87df04e450382f702760fbc3bf82b51ac50fbe15a808183b20b0a038c2b50e6e19c4014858f0fae01c40408249197e058e2558cf881032f940b040718832163c42287d706e224a43ea88c511ee1cdc3388123056a00a41f78081001a0074038886505ca0b9c187827b14ae028c12081630b16))) (q (q (ReplayFast.packedGroup 6 0x12b41998301076e0f2643c830310b50ede2568bc910b6043c09280e71a160b0a02bc05707572204181886280af0c0411e84ad123e009c5e48863021e0edc0738a1c807f18c427b85f71351009e014823d0666006c18083c900ae009c33282b5022e212443b8879100e21c43d2803e860f1094576402780ae009c08bc2eb06062012013c05700520c0400d823d07920ccc013887710f2201c43887a510921a1c01fc0f106160c34249887f1602260c53c8550804f0c0411e802900360f2402b833318a204b401387bf11be243c42c803f102d009e180823d0052006c1e48057004e216c40280f11542260c5a58b0115aa045c38c84d8804f08f4014830100360f2402b8331006631440138333025a11046a986cf060e0eac59d8b3f0d0e0c2c186840114f21c0437887410f020bfc078898316021362200c819107603c409582e3046608ec59d84411aa61b3c62881e3058603640828141003a1b342fb861f0c6226ec0578919142a25c21d5c33116760ccc59f802905ea201440c830b061a29e4378878d07560b0c0e681eb103616e45b089de87572cfc37887810882039c06c8a95003a0412183cb3f00520c042a68401103e23bc01fc30b061a2bb40788983085204ac0a784d9014e2772013c68708820c046a986cf18a204b417183330ac2009c2b485750ade0c1c01f823b046619340f1830b061a06ec16180e701b204140a0801d0d9a04ac30f8971137602bc27c8918807f20c441f803f10790c1e12382f5103a203c40d803f8706282c28b84fb0aa9009e200881f01e2009c0a740338882220462882e31aa6037c3678915123e2084498868705ea210c11d823303c60eac16180d9020a050401f80330d9a17dc30f8b0b11ae27841c18581060d0eae2b086871262078c16180d9020a050401f80330d9a187c53a89270ae2235c4f08383060f12541d583e10b1d015e0148301003608f41e4833300ae0c14183830310b2214c3d0885b0a9a29e437887810ca10f964f38c1680af0c0402b86650d0e21dc6288bc91a060f9202bc1490602006c11e83c906660cc44e98877109221e443588710f4a0c2c18681af092621fc4a18057185a007453c86ff0e7e0bfc57f85f709a92bfe37f874d0c5e277c31885af081a26241af8b88952b04ac580897109b22fea53cc41109f1015e4248057058607340f181eb17aa20a443d843b131f16e457f866c80af250c3d2887110d6039c5a6812502562c040d8810900ae29045b8898f00462c145b5851b10f5015e20889f300ae3074318498f90e22dc42c5898e93a70c0400d823d079211ea4dfc30118a20ad465783e488f708f4180833318a22f2423d82b505c632b44df84d589aa1b3223dc2b51a160f960ac82c28793274c25683c9102e0bac43b423d87ca006c11e88231542043c432423d8666006c1808865047a0c0c0878665110604945e480e708f515464ee84d887cb006c48b8a79152a208c58d82f5108a0bac4418301056a0b8c119823b05ca03c447b87d506660cc4014886501be0c2c186812b16560f944908b01130613e426c80af13b90f9648b86870d9a17dc44182b507ca1b4c30f848911b215d4318839308921094336855108e12cae25f84df1306248258dc68700360c044e886c9124212fc4c14a9580362a5448b4ac983a214aa54ac687066608f60a4801b118a23dc3eb830110ca0c0c1858883056a0b8c5e482e507b604e416180e70492049409581b1047a0724051866d014a1094520802508912a06181886494f3006c49b4a49884e1b3c576881e94271b1c54a8ccd14261a92523cc0d09e9284e2cd858e835b2dec15f81ac93cf0ad41718cad137f168c4c7c4b50b1d261e367842706022cf443081a115da0c0c0878125103e21fc07382b517921454161496d884e11046a98aed100d258e35284a116ae258c43f85cd1369258e25086a518a20b8c6558139006213a452b86ca8e6b109c42d81a115da13d440284bf0e6a1b2a49fc3010d921b1c25f893f0d73043c35c493f90b61cd44c18804927b168c13e861e8c6f0c0c3328301127a21fc1718ccd0d4a167c31b493d821e2a8403847c995f220122c7c3d30b1d1cd6352859b180d1c1e36786a50942313a328ca2909ea2b5426c8049160204a407989708c9b24fc4dd893c8c7717540f2463796a62d5c2f7458f802e335a200c9d30d0e2cf4200891c8a9b274c343886110b61b3c0d085058d92135625f84f4835b2e5403c8095013a06b40a3422d811e1cd4382877d0dda1bdc0958b01097613641168bfb0002017a25dc7050efa2c040958b2509b213dc5fd8971004a112432a865918750f2615a89170da2333435282e30b3e0f22249c8830d9e1b2436384e30c26333455e447b87b60b0a20ac7c303422cfa200c6c90d8e3334271861314890f964a889d1122e244c66686a50b9a0f2624c8a628723059c5a4416f82de05cc35c43638a9a15241c8837c84ef237c2c7427390fe0c0c430401b803609cc01482ed110909ce176827704e6006c34e8301109221e433b81a109f230ac25f82f9035e0ea434383630dba1b221d4c403088211ec43b8427021e28944a6812906960e341bc8055075221ba1b1c8071a8612fc186886b0f4a0c0401484590d0e1b2436686370c6a18ec2fb86150c32184c20a887d12ca21ec03e850b157a152424082cb03f6) (ReplayFast.packedGroup 6 0x92409d8bc905ce0c9425e8240815b275c0d0821100660ad40a4801b0052039c07f80fb042a31c433b841503760cdc50e812b16020a1c056810d00aa111c212865d0cda0b3c0e4826905c60b9c378881302ae05443c080c7080613dc08784d880db0ad40a480b70cc619bc3438685043201b4255849b05aa0b0c200824885ab052407f80fb02b2085465f801880db052400d824703ae078c526806d15ea2e6c073810f15460b346118125024e2c7c4d081fd079509261ed82f7012d085663d8248816f0ad422082d506ea0844255849b0a02140c2c7839f058607ac0f481d90416085c10a8377079e0ec409d8bc905ce1afc2d285570cda109421d844518ca346417b80b6873f0ad407f80fb02b232fc59a4375856a075c0f18a4d159a18f405f804f149a039c15a8061159a075c1a282470292137c24d847108d2199c212847708921ecc1a58351175214ec2f385d307a50dbe1578006816f00cc33a8865125224bc1ad80b684fb0c94171827d0d990b6e220834b06ea112428d84250cd90b5615a84ab0936163c16a81e3149a056465142d585b6126c15a84ab0b1e110421f821118ca0c943dc8813144a0d2c4b980e7058607ac0f481d9042e08541e7813b02c20b9c05e85a30d8a0b5425f83b10f9e31bc68c42db89360ad4255858f09be1b142d085a30cda0b9c21d81590586078c1088c7e843331bc5d84211802200240098c7b0fad058e5ab8ad90b9a2102019c16315ee084441082db01e2218c0198bdd122900ce41082eb11020bd442181e3056a0b0c01c89c50fa61104343803310260a8403282190bd22ae42718b6b0d461b145eb854f0aa6087a10cc68703c60ad416180390d4a1b9438886c1020a10ec06b8d21133e325c4f08471073e14f429140338d0e116416d882105ea210c1758881056a13b42208a1300660a1c351848a84232bdc00d8149095a1c1c48f893110c606841b7891504320844613888086df2bdc0a4836f10860844691846b0d46078c5ac87d3084201e407f81e5018633b2235cbcb03c61a1c3e985d5084201e40f2826305420a6c2d180a309ce1b32210cb59175a20bc38b82c286df2bdc256891f0e0e24c40d0821980362c1a0b1c8d715ee1104210888105d20bac42188211a4612d40f18b5902c6249c1b78219058611ac0738a17122908660f18bad057e01e402182190d460992235c68716b21f4c03082c30e2e2cd20b1c4b50fa6179425081631572086c51181e5079d108657b88d70842208416d819505ea210c4e28a291261108657b801b029212b43838211123e359c498440182762f2407283ff864e046a1f2c43909c611aa1eac28d12e102de08787d7118a23dc3ea801b14720b3454e8c23055607f437a88830e76204c05b812887932e5c3b1810b0eae0dfc52f43b7891223621d5c42508e10c162388c97070d00364e887d7102610844a9892f175e17dc1938441053e0c1415483ab11b211dc2c480650c9225ec1d8800d16d50eae32d86770ada15241648aa0860b231447b867709be03c40ca801b05a2041c06c88d908ee16244cf843912f5036633b80d885b3109416c8cff08d5036606c812a801b14c4631800d0b390b6600d84250cba11c408382d084e70d44686423d96a62b5c2e68924837b1a0c4a7416f85520b0a0b1cd610a6d04b628985490b2e06f208bc6d30836137c54f40d980b6016468b40b7814a017a036c2b503ae0184566879a80d717642c1863e803f137c343849b003d015e26f86870d8a184c0b140278e221a1c26f86c5056a254c3098209004e21cc5b58523145607c413285850dca01fc05b821e804f0fb44ab401f8d8a184c255858e803700a41808027003624ec03584ed004e00a419988fb0fb20c04220886706060c2c186888518a20ad453f812d00ae209425c80f105ea053c1ea812b014e007c0364057856a015a035c92311e2126425482eb05ea2d9c4428cc7108d015e5e4815918ee0b0a01fc2e905d61912013c02700ae0ad401f811715f2201a01fc057056a199411e8027095a0f241d5893f007e1b3c1394057847a009c02b811706020ccc182842705b20edc5768943166205bc198880706020b8c1108c5108b2201423d830b021e036409482c300d607340f181eb15f6284440d43b7860a20840788bdd10c50c1618282d705d620643688cf6860b0c1440c8aa1021e216a182c6d10d4a333424c897301e2201c5458aba85b7208448f82f50da20ffa16cc30105b213b4524811712d90b661808b3d1426045c4b684990c6e1f2202bc23d004e109c22c833300ae19d467383b70802250c1f2868509260b6c16c830506062c6432f885f0a2229e4523449387ca1a1411e802700ae100433a8333076e2cc422c8ce702de124c424887d14f20c2c0878c230dfe049409486f301e6017a249c33300ae009c11e8301076e10044a18b3102de05241988bc9137e11ee18082e304420c2c08781250252039c03582c3039a07ac0ec809703d228443c743e5847a009c180805708020edc256845907ca00fe19980270cea250c312845919ce08f42138331007e0b6c17482d9060a0c0c58c865f104e193453c8b2f148d00fe01f884887cb314409c83e4807f009c11e84ad08b20ccc198830108f606bc1d4803e880312b418084010606261c39a4401895a1164180898712c50f9665683e4876f)) (q (ReplayFast.packedGroup 6 0x1b3c25a84a10d4a16a42e68ad70b1e005c4fa86850f2501b643086cf194d00be0148001095a006c20a81bb025604944f6810d021e00bc420891d05122c04382877d09b213d2017c6cf09421a94225823d02c60094139401f84360452000c01f0002009c44182eb1045009e17c800d85da201a000c01f0002219441180f1032a23dc00d800d12420cdc550812b0896349c27c810d004a0e4c1ea86f8801b007c000882305ea21140f1803310ca19dc07881950faa231447b801b001a35cc19b8aa102560a1c1468107021a042408780550e02245c34384df043200bc5de86e312e2009c16781b3143624a2017c67701e2016401288d90892122416c40278faa231447b8bbd059e345c0fb80d9125d003600f800110ca208c550801f0002254449988230066043c006891680030be417b88030036078c0008af110320cdc6bc80ac80030be417b880303c635e417c880500da06240198677056a0bdc16b801b0052009c08b8335033a063417c82f71006078c27680330cee1e64405801b0882041c084810f0242205c26f8085045e0004133862f017e17fc40d881d091208aa000c335033a063417c88110f32202c17b801b00521cec38286ff0dfa1c6c392877d0ed604bc26b8285000216b42dd8a9a8003000431980bf1672104c0ea806f06a600ba117c2f905ee200c0f1822f188a099e6188b750a12145c4a4881c845f0be408788170212041c0ce818d05ee200c0f184ed10221e64405801b0052110439d870514821c6c5de877d025e0b3c68b84d7050a06cc40e8b150912206c115c5170af62ac2013c803100a19dc40f82a3004e045e5a382d0804f207c36984ed100a0ad4087881704ce1a1c26f811713a209f44078327004e15b42d485db1976206a036c2f905ee200c0f182d71af200cc17c801b066e0a1c276867710221e6440582f7005204ac09289ed020e0434084810f102e137c036828d0e0a1df438f84d7025e0a144f7822b00b200944078375089108ae3cc88110e02015433b880b12e22ef465e82cf1a2e206c0fb881d01b315ec10f40858ad215d440e8489101d01b640887991016099c4ad826b04d2333c16783630cba1d542248025177901260b28048803f01b46a18033003600a40428865003e24840d0833700ae19dc44182ab059e09a43ea88f7062e1c0451c89170d0e0a1c49088c5048e078c4ad86250dba02dc60f81b10832100414c86c6816f250c33b82ab059e09a418b808f0e661bb43808a39160212ec4c4822b0b2e02da02bc01b1a4d007e0368d4303c613b4042888310ca0aac019867700360c5c51c82cf05a2245c08384df003e06240ce8335023a048452182db00ae08641178883055619dc168810716b20f4c343884f01b20adc1d4422f89be2364117848908ee24bc4cf854112e90ea63ea88c50b5202fc494851b16d6223a02bc93312a2015a16dc4df0d0e19dc36486cd12a217dc10c862f0b5208bc5ac80d900c2140469640d9909e0adc06c422f89da1f5447b88d914ba12243b5892f03fa1bfa06cc38b05b62d8c4948351073211241bc83aa803f01b46a181e300660214432801b066e0a1c06c84010cee220c15582cf04d228e448b87d5118a23dc123814916b2213c0d882b7003e24cc6b982278cee0c5c04787330dda1c0415582d102120b3c60f8201016e290c2fc85410cbe10a411742198ad215d41db892e81b300cc0368d43010a219433b88830556006c167833704d20a1c51c891709be1a1c18b81e30faa231447b86c90d9a25442fb82991ae6023c38086ed0e6602dc0d88418816f1d5c33b82d102120b3c51c8c1f0dce080409580d90ad200941be899d0a8d021601982ed109219dc43587a5048e006c22081e3010a21e40d08c2b066e349c27c84bf015a0ea407380f30d0e02dc08382c310e221ac154866b1a5a345c238847f070621f2042c1e305da212443882470292006c10c86650d0e1a1403082c310ee35ac1e580e7021e2684611818d033a0b3409381fd0109086617688490432078c210818916b2089c1e9c07901fe33b205fc6330cee32f46208b39017d089e61688491596078c16180e707a621fc1138c44887f223c29d442185da212410c81e300360cdc14383cb080301e46608b9487a705243698b5f10d90f2e1768c2d1092006c19b8acb10e221ac5ac82c31326039c0d881250256041c08789ed10ee007c43f828d1482009402c844910de0dd62128477133d007e369801e8433078c17682190cca1a1c161887705ab039c4b9421985da00cc56581e30cee06bc00d86c90d9a1b4c2fb887f04320cd431785b5044e21ec5158669055235ec5ba421983c6006c19b828704320a6603c8c991729089e5c58c028433078c00d833705da30b4438886b16b20b0c4c980e703620494095810f13da21dc4e886d316260a3410ac2271481055e0a48a5882a3006c0738b81034202b419b40bf945a0d6c20982cf177a1db205bc677059a0b4454e82690cae1ce4350862b053102b627c844b188a04ac012862b0df101b615a806d015a075c05b868703c62d6405f82c2816f02b415a806103ae078c5ac82c3166a22241a280e7009e068422380bf09ea109451d40ad8036275c0d080ad0cde1a1c59f8c6518e2043c0de81bb143a04a419e8947059a0b4419b80f313da09a461440ad856a110405682c303b2) (ReplayFast.packedGroup 6 0xad4411810117a20764124843702762f2445c82e7064e0c9408d82410d0e169433640b7810a02dc6a182f705f2200c0808bd1049204ec5e483ff117102de04284330d0e0bdc6a182f9056a200c3368bd103b2092409d8bc905ce0c940d240ad85560c0c51c40858002319a038c6a5093a2d5a037c4b511d21a9202bc5d314c901260f38b5a80372bdc000869d0036012407387b511020bac1e0404995ee218c02486d1123e068402b8a331229015e00d800112122bdc037888105d6015a037c4330d0e1ed408180fd175a20bc336852107f9015e34e83c08093006c57b80011212327c4b5403f8b12079c1b28a8c8037006c386884280670004017c2f7121500a61c7805e80372fcc34e8149078200060148001005e2214176893b007e00cc36d862505d2248c0d088fb0fb2006c433893905560c5c16783371a4e3542019c029000200bc44282ed12760bac476402f800200a416b802f104a00cc01480011246065400d833705ea03c443381570b9100ce0008029005e209417a884700360be449d819503c61ed401c8337050e045c24c8b66805f00a4000802f03ae00cc3da402f800200a4433802f12760ad400d88470092248c0d08d2f066e0a2425a805705861aa463b4057919223ec0738033024a04ac0d8821480930004014802f095a24ea019c0ff01f61e22017c02900020bdc423802f03ae052415a815107dd00be0eb82b5159a01843c44001805e01245578001006627140378af1155e006c014807105d6202c3cc8811103e206419b8d73100a0a3405b867705560c5c16882cf0e0203cc52081fb0366207402b8c6a80e3006c43c887f100e03c4056833680df2abc36884a919ee1a9417584990baa2af2036c96500ea028a024c02f000200cc00d84ad009206340ce81a110f2216c03788b311c61f0c1748677055620ec25a82d1059e078c08e81090942111c2258a4508520d2c2c58b5b123215bc629835b131207e44af4049805200042568149005e1a74019801b00922c1c03683371ae62cfc143828d00e2047c05f8b310cd20aa4332866b056e0ae40428097035a0a1c33b8a3905a20b3c06c810703ee03cc20083450f360ce42388d170d86157a08fcb3f029221e442d88b311c6089c0f181b116b2100444440718002128403840d9964a02da042c84905fe19dc168810d159d01c600d8033005e012400084ad00e202fc15c806d0cca141415b866b055219a45988337050e35cc25a80d9010a03cc0d6867714720b3c0fb811f0baa07941a28339079e289c68b87ca823f0b3c0fb82d1020e003c5318345067211c468b86bd0abd0216598894300360cdc1468b3f1ae600a45928085016e2bba06cc9930c762af205fc06d1662250c00d8337051a2cfc6b98029096a0fbc0738b25010a02b405b84a115dd02b600d8b0702ae2122042cb310b1635d427a4071800200cc01784ad009201b425a801b160e052443c885b1166238c3e182ab0cee078c5ac8a39059e0cdc6b9890f04d20a1c11381b111120a640f28b7f189101b600d8b070052209c41d879d105a20cc414867705560c5c51c82d1059e0cdc6b98c6103ee09a405b87010dda03cc08f8c1f0eae345c0d98381107e015c41e81eb1372282c1a588310aea0e6202bc56f162a110c34d82b080930004256802f0066006c036806f0cee2cfc0dd8337009221fc17482ab062e0b3c134805712b5012636786a5094217340b182e9136900be0008033003600bc0248195031a06740d0833515e220143688bfd103619dc3cc880b056a01c4352881f0b5215bc05680e7023a0b0c16881cd187d012600d833705ae00bc04280bf01b21ed4073801b160e0a1c14682950242055c429812512e62b540244157852a0a34014841503760494086810f0459048600082d7005e021405f80d90f6a039c15a84411032216c0f18d55154204ac083810f00aa243c3438117148a138c5b5843907ca09f4238847f07060e8410f81c50411045e2f48a2081b3006c58380290f3a20ec4018833104e03c42058337051a2a845ee810d045902fe0428001005e02fc3da89c501ce172448e40bf800200cc00d80d9017e0cda06cc83b0dd2200a05fc28705ea0934127881f10321b3c3528b5109f227d45448403103a29ec4074085800200bc019801b08821b445fe8d1f0d4a333468d8499010a15bc06c833705220a3414a80be81b31ed42ea8d6c817f200c56080f11542162c6298447021a10a45b7408582c60bd41b8402f800200cc00d802f031a06740d084ad010a149c3da408580de216c33b82b510760214073811d05860b440e681eb123215bc2dc8c3e810b20ec250806f0cee0ad425a8973088e291448784250cba1a1c167808517d207f448d40ad8ade02fa042c7c50f86238c45982b5096a111c52284250852162c1cf8be913120b0c48d85bf18e501be59e8cfb0d4900be00084ad056a052416b869d003600bc12389c503ae018417f87450f6a039c07d8b9b02ae149c247874b1ae60cdc50e828d021a1c12017c02f000212b40a482d70d3a00cc00d833700360a44146829510761e74416883305fe209c3a187450cee1c1408682d1143a0abc1568b98805f000400d806d066e00cc15a8001005e039c16181cd03d607a40ec820b042e01bc4208515124a093c09d8bc913ea0b9c192892b14ae0904342820c80df))))) (q (q (q (ReplayFast.packedGroup 6 0x79c16d463787ee0fe46414627826e23ea311c45d0c3f196430ec3f507f2151a30dcc5f120d185e2ea84ba8c2b13e427a80b31819184620284f88a2f0c6428b45f58d5e13d22f6c66906da2a0c29d45e982062f0214dc2a10536028a196c32d112916861d4838317fd0cb63fa85a103c617a4196800112022f444ea45e99aae0cb2042c69d0109055e1db820502ad06b61eb835d035a104a2e4c6530a551686196869d13ae22522cec587141d0866155821888f70e2423d45818a360d220a6c14d066d15e604886c4865b225449087f500022404259889510320cb444a89210af220ec0f187f5000224045268039168915e644a857912b915fe146830b066d15f61d082108af711d41ea4579912a1fd40008901096624822bbc51b010515c602983c10b4d09d612c89e90402042459440c5875602441d086c70d8a190406281850a9a09d4194455f821e27a22aec05b1495005600a823703ae34e22adc2470bd9156621983a90cd90a66257849d16a900260048298823b002408e422b801208aa036c00900d9155e0048a0482a700240a943fb80120fea2aac00919b9154e0048c7e853f002414f45518012230a1a1c00906850d260048348879b00241e643cf80120f3a1a3c009068d0f0e00483c28a9f002446540c38012030a2a6c00910250a76004829c8a8300243f740a38012028a29fc51d075514d6102821082d3132c0b484f488cf11d423345278fd21146293884f08a21e2400480010f5a0d1c1a483c3079a0f3c5a2809f05d60bd455e8c2d0efe3484343880d07de1e6c0738bdc88a314d400480010f5a0f3c1a28b45013e068427a898105d60bd425f879b185a1dfc1f780e708a21dd229ac84f0a4f00043d682f90f220bdc1768c2d012e25ba291c589083e30da236c8b508d9147e338873688b714fc22d451d8a7e24f216dc62705b50a1614282da82af055c16d422d8a7e08b2182c53f0609145e38982da8a0b27f416d45038bea0b6a27dcc8f05b5139e4dd82da89af26e416d44d59a520b6a25ecbe905b505ee0bd82da8977312c16d449394ea0b6a247c7b105b5122e4f082da8913294c16d447b92fe0b6a235c55d05b511a65e982da889f2e9c16d4449954a0b6a21fca7305b5108631c82da883329bc16d44158a6a0b6a205cb7305b510064ca82da87ff2aac16d43e995ca0b6a1f2ca0105b50f564d982da840f081c16d4205840a0b6a1c1c38305b50f4e30b82da8797187416d43c98c360b6a1e0c61105b50ede28f82da87571a1416d43a98d120b6a1d0c57f05b50e7e2bd82da8713160416d43878af20b6a1b4c57d05b5014629f8050864714fc30f42098a7e0822108c55905b505062ab82da8137156c16d40998aaa0b6a048c61505b5014e28e82da809f145c16d40458a7e0e22014c53f0c45008629f8386802715dc16d400980121f4a008c5cb0c7d00263cb80210122026c04c8323132e1eac3d180290f8202b40048c2d094a1f5c0098011191a004c45d83ef042100a63d580210122026c04c8323132e11cc21988f90d0e1f6c00884a700a6013c2348141097e1e8c501832f0d2e31443d34021802600240088ce306d200a41cf80210f820114009800900222224009801100121ef42198053009e114427a84bf08e219941f7879f04920bd42598790873f004c008800900421f04022843300522224029804f08a213d416184bf150907c60f8851919b100a60098ce300120044014888886ff0dfc3ad8200872b067c6ac437193ea00b4294404580421f040048011002622246718053009e11a425f84f5005306843d540218f4619dc0098ce300120044444809b013202443d787b7008a043c19189970f5606844a38981024a04a427a84f9004213040578029059a2a7419b82690e0100a63d1809b01320244180830306161e9c01487d7093a12cc1b84377833e13e2191c0130646338a1bac0070a550dc604c8011028a31421b7c5b50c590da63d6832380021eaa17fc10d031e049216dc2db064624bc44c82b505fe127425784b31396207417a883f047634e407e83ee85ff0bfc44c436386020b42191c89906460bdc41f432385b6226415a83ef05f20c8c40e42db913221f4175887d11320bb416d881c86bf1a3c3504035806a031a12ac6971319019e0338254831704340c5812486a719dc078812b024a112c5808a4309ea28d41c980af021a00941eb835f0e9a1d4c37f86e109b20c745c343398d0e1b1a14cc435089e0a62191c10105ff241400087f885b71fe44978899000212cc48242d9911e2d8a14cc667086e10fc1a342958aca142c33b89f50a5200b41b78d16850b1a145f4427d980214aa139c5731139099e2c38368845f19d4286850b079100f601e83e906ed08b641e89ad107d0836106882a84570c6450242278d2e2e3210cc6910cbd085625f8c34841b17546ae41f981e62ada0eac8090b9a356a0e2c17f05c905e60bc8cec83771a3467741ad8ea21dba0d2c41f0c8d06765e887dc831b17e456841578afe1a1447041518bce174c00b412181fa293208fc585072900a60d084f502e62cc459f87050e921df4376870f0dee13e417c800109b20bb4191810f024a04a401080f9085e00a44a6411d83ea07841a341179a86227c41580d985e221a205fc67506f615b42a540b787f232c43064085810a02dc4228d4305ea) (q (ReplayFast.packedGroup 6 0x51c4de87ac828f05f403c861702aa051a30bc2df07dd10061f7883685c31b3c5c8406792161b3c4838815056a1a8c25084b511521bbc20086170dda240c41b861b058607340338bc91a09019e2dc822106020b8419b818900ce058238bc5890c811c4e2f085cf11511c3617688748c93162432447078d0e137c364470580ca087a323c29f0c8d071614d8327038a1b32380c68b15c11bfe24c84a905150f0645886ef097100461e080108af30eac2bc4467875210cc23346fd86ba1d441d946f99776017a379c2390baa097a378c9ad07551bbe45482b513b61bb639888ba8dd70dec2068c0908c2118c02c842f09921b9c1d342958bee0262043c08705290d4e04383528dc3021c58846dd810e2bca002c08700091b6e043895e8247021c09146a9810e1aa236ac08718211b4e043873a8da3021c5b246c3810e256a337c08717d9196e0438b968c7b021c53e4639810e1bba31bc08712b1189e0438c188c47021c62c461f810e2fba216c08708590c8604383208c3b021c5ef45ff810e2d3a2a1c0871311144e0438b1489cb021c5b84495810e1baa1fcc0870ecd0fde043876887eb021c37843f3810e1c02047c087011d0eee04386fe8767021c3b143a7810e1bb21bac0870a250b560438a408593021c4b8428b95a608be00b8019001e149a05fc65b059202fa0a6c4270299072624a866c830f0a2c0c680fb01fe1ef40ee8441045e16a416a8375112e061c2da8717113d061e07d80ff0f7a212c0eb8869056e07744cd889b188e21545d1826504be057403a82310392028c5b584e511420cac0c3810713d10b5614582d511250dd60ee8375022a2d8c1e28cc8845f0a2c3f2818d01f603fc3de889d03ae21a415b80e7074e227c348822f112e146c42582ab151e22841ba8b6b112626841d9834b09250dd64478375022a086c51143b38cee109c087865f08c2150c1694375911e007c42a422f913e22741d981d710d21a440d888870f5215bc1dd889d076615bc44f81d710d206c41db8205045e19dc425422f810e1a4444387a91602310465d8cdf06b6222c1c4863b112608bc15983748767227c44d83b3151e22821d9c3b9112e075c4348691113a06c444387a902ae0ecc1ddc50b0ce627d462082b3005a001a1dcc58517650ece2b085651766225a1d3c28b031a03ec07f836f0f790a2e0c6800101fe03ec3f481d70fc60a2c1b7c1dd0e2d0a2e17687fe831b1f7c000882a82ef17fc1458630826f1364096c0870ef61de43ab876706fa0632046c38308ee0e9a043c88d010e05dc46d408b809e07ac1cf8536810f2df409b86c311f61a0c47788f307760ee41d9808d0116021c1fc83f3025a2db4369862d11d616a430e81eb13462332096c12d11ee0fe41f985b50ade18b209bc8f3026e0dbc30f813706de0fdc1fa88df0c461fb230fc12d11ee137c31b88fa8c3b07ac1fc83f507e623ac1cb8a3d0c590dbe1dd83b90766023404580870ce219d436888fa84ef07ac5334137826e23341b788f309461b6c47d84970c7a2d7c1d586870c3d04de09b836f09460d942c189fb092e18f209bc8f3026e19cc47385650a16187209bc12d06de18e4251813706d2106c479832d092e18f44bd843f0782030c46f86cb0cea189a09bc36f09460eec1dc83b3011a022c04388f3026e19bc338867511f609dc5af8091166e18f209bc8cd11ce0dbc09684a307760ee41d9808d0116021c09b82770752125c31e8b5f0c4d04de31c88f30ae604b41fb83f507e6117409b8397084a1b7447d463987ee0fd423988f311be1fb433a862388c6043c429436f825a23dc477836f0dc2237c36a83f907e618b42d485bd1066188c31c46dd86961b72370c8e7025a23dc47785b516ee1b5636988e70ade23ca369c6d30ad223ca369c6d3119a15d447946d383d60f921b7c12d06de19bc343862686df23bc479847308660eec1dc83b3011a022c04389770daa1b4c010836f16da0d94251849708ae18f408180fd0ee60adc463436f825a23dc1fc83f306dd1b4e47788f30daa11cc2198383119a1b6c47d86dd06961b4a36ec457020603f425184970ee618f415b82848db704b447b83f707f21a2c36cc6710d61119e1c184668dab15a42ba838311991b4e1fa83f3072d188e33f83f707ea188a324c41b0c91187e46f856d0cfe0fdc30f84168da3137c13b46c39a96214c187888c8d83000459046bd876e081431d412d825a236c446817780021fb2096c7ed094a05dc4464005800a04b21a9c19706a51aa63408d168aaf19f42ab404b809634220b5c67d02d5105e33f88a482a7024c0a942278cfa089a12ac67d04a901ae20b806a88df16142374689894a23d2276c4ed0db111fe276847e897313b425c44b789da12da23ec4ed08f91a1627686da8a0f13b436e442389da108a0d5c4ed035513ae27684ea89d313b4274432d8a0e0cb20d3c1a70659126e24d832c893312641964497892e0cb2239c473065911de23b832c883b1074196441b88360cb227ec4fd06591386270832c89bb137419644df89be0cb227fc4ff0659128e251832c895712ac19644a989520cb2341c6d30659129e253832c835306a419644ad895a0cb2280c50106591296252832c8cc71b5419646518da20cb223cc479065919361f58bd88c8b178c20a463d8032005c00787728c770ea41c1809a8c73) (ReplayFast.packedGroup 6 0x168c27c894309ea104460684bf150e20e20b1c6a5083e20c40b184b310063284252441f8b52058c07b88290966200c4138843105a1e7424e841f107a0ad42528ccd03362b042bf858b1956167c2cd83011a720cdc07e82c312860734105861513ea11ac41c41638d4a12740b140f785ae350c17588030966063441b40cb8002349c0b283a70e1e1c5469d8445088e00ac06580f6873315cc33b811315b60c7426186b3076609bc304875719c20b3c1c082ad0dce189c02c839888bb06ec35085c107ed116602c805b05a9110e28d8d46823b047416142958b5214cc29882950c5910b62948b9d0a16183a1fdc68d0d1e0eca0e0c62f038218b2116c2af174107060598636837f151c2a5826f03fd01060208bd082370e2435e40858a36085a020c101056a127c0428041023607840fa877f086e04ec45c84a7096211f45608465118d046e02080851062127c15a81cd107a06fc21984730fbe046c42381c10752110a0e0c8430ce220b43ce89ad13ea0d3c25988450d16293c35985b102d2130c304854315ce0dda08dc7df08660ad4343811b0cda116c0e082e7105604ec0f48450837f021441882b51072117c0df8847104e046c1bd81bd0fbd046e24f83ab088501060f580850202117c020408582020734421811b010a0fec60d883d069608b437883a9037e211a042c08508ea06fe0df88388237210c216847908ea20e422c847508f2127c15a811b108d10b62168101039a0fec22e8085908e12cc042884488bf10dc2a9445d908606fc41c8985045910b624f842d108e06fc41c847508660e0c1ea8977030613ac25344598226209a0dfc4b3094e2aa44224085905602143ef411b82360b941718139037e13a463a442d856a127c2168433088712c425e8ac0885b0ad408d82e505c604e40df8a570d9a0ca4253411b82020c9c08d8c7d012d107e2e88d408803034c087843082a7107c0a943c580a6169a1cac81f05d621fa1b7c5e30ba2005a19cc34b13590cb61fc8c328653123427442e1886e0d1a16fc41d06590b1e1bc8a2e833b067441187dd021e27a440382b510120c3c00081bd177e0b3440a854505ee200c1f785e901fa1224228419d90121f7408980010d1104d60ce87f081b7036c09a41ed83da1672108c2df09e9044e08982e1098e043c33b846306f2044c16382d303ee0ca422f8655176e17dc108831d063e33c41ca808f0f161ccc56f8659040206cc6a485610c161634295839f07422492194c113098e19dc194810f058e117c23182d30caa15145db42c78cba0b1c22f432982260b8618787e48227131c22c86771a4a33cc4a289c90d6e27ac08986550d2a1a4c167845d04de15143b084f085bf02c4278426185722ab212dc2d518420fca12bc66b057211b210bc587135d06ae33086690aaa0b0a0bfc1eb06ca013c29c4179914205e448681ab02fe05e448687b5108e0bdc49d84b318d906ae4008179121a0afc08080fd0206209422882eb110a326c581849d047e34e20bfc88505d6209417684b3127505e640080011141051e2e285b3028d05662b9815586a22ed207ac445089610a421580f50886051e0e786da82230be417b82ed102a20dc0268874807715b46404031912200ec41b802f112200ec0188837199a1a942e888a9094231e2070c4dd0af100c6018803b106e224417b890b05ea2e4440a40b982221182018c909120600ec41b80b910ea215c018890d1122186c1878b2105ee0cdc48582f503421a22018c9070ade00ec41b85b901c2224448382b5007620dc14882f5006218bc40a814705ca17dc656817f067213a2070c90710ae15bc01d88370b72224430d86330c5e0384018c54d05ea00c2070c5f70cee15bc01d88370b721eec36586c70e0e12fc1d588ff0a1627d41b885f90fe214a40e7810f07ae10b422f40b9912200ec174883680df0a8c3af403b8172242c0378815007621d417588908173224401d870c80cf0f141e885ea80c30ea41c18a708077224401d890d056a1eec455851f00c2242c033806f134a120453f8499102a241c180819b066e0a3437d406183c6293426d8d00807702e415a803b0d922a5c34388ff11220384030881481c3215c0f18a4d0fe2039c0ca8a32807703840aa8909112200ec6804155938a242a01dc03b1121038648480b9056a051c2a6889101c200c6018881481c3241c15a80b9028e22442a6814901c2242c03386a5093212440cd8a2905ce234412b825b00ca06ac68880c6828f1b24171853f0d95038617c889081870c3c42b40b9818602e4628889105f2030440a40c3891a019a05cc17f140e1ed2033c90b0d4a33342ea88a880c301845e487ac80771534018c03102b20382018c031018220dc17b890b0076058437680c28077242c04980950602062419782e10c360cda018c0c1106e0ba443a82b5006202e42a04031818220dc174887505ee242c15a82e704f6052401883c707a208fc62e85a311761a9416186ef039a00ec4818c43012602ec05e8217065e190c03389b7120d00c6060883705d221d417b890b056a0b9c13d80310481030e25084b51151030606081d7056a22ec1f740c190ea0bb448580c106de22ea060c9bd01821eb403c84a1096a05e40b088a90652030c2ea827b04c103860a380e1027621d41748400828f051c41b82e910ea0b7c68282c2828f))) (q (q (ReplayFast.packedGroup 6 0x177c020426d8bca01020eec1dd008107be0f7804083e707cc0204233854201020f1c2a3008107160f1804080e30e9c44d87fb0002241c25280710ff6218413682b50002241c0e28685075608cc25e8298846709b415a87fb0466207c2198437122614544b08bdc80e31fec0008071120d07163fd81c5074f24cc119881f05f2226a1cac7110081071613683a7126a226c000890700e20ed435d8395125a07142268442838b24c41d3826d113600044838233103e24d41da8301072a24b40d8854d014a01c435f86bb10c20ad445e87cd124a0bd40208087038a16a4388439584da08cc40f87b507290ed6136889b0466207c0008907056a0b8c14c823b07290e9e353889b0002241c0388685094901c6119881f00e20e5617a804084db226c119839484bb148438e42338ff6226c0008907020208cc49982f700820bb43da887e8467226c3fd80010966241a108c9990081052e1198040825f097402040cd8852130c34a83b50ce21ac43008b1d02d209b45808445184a084427a83a70e9e1c6c015814b019a1b9c599812e899f1a4c5c144cb8fba043c40b42d985b20102232c2b71971116e15a8d2108b60b9a14bc50b0bfa19f46028949016a0df4232875d0eae1cf4370862d0c5e104414b43bd81561f920a6c51f0082145c1de8801099e1fec35284a5095a132c3f887dd0b361f94148853106020532298c517077a200428f80410d4a132c3f28a8b190d053629886c509be0532298c687029b05343f9451f8a2e1a942ea84ca8a2f194440083bd877a1f92274c5cd0cc61a92267c663194a132e24c84a9196d13262d485bd03ce14ea262c1f5070e283a216cbc9064e29b21e1c35714c2337a065c0cb05a102ae21687ff16420f0c05544858b9a177414540ab885a1ffc59084850fc60bac0554485808210b43ff8b21056a121424e8014890b2c84266847d8f6a0102216cb2105ee0f3617682f900821f8c3ee81d70bd2133c3f443bd877a1ffc59082f9094e1f721e1c4b318d10ef62528b2083e307c402043458bb60102109c23704262a62135c63304d618b2111c673158d077e30282230b3100660ef8040802f0064007801706890e6e00087f68667259c02042cb8fe6000447f41e783ce0102144c2ed05d60282138c3c3079a12da136ccb504220fca129c37b0aba19fc617810f03f607f43754251885a18ba125c32505c506fe1088cb50ee1023620d83690119068e285835106ae18e20c8c43308f902c602d839b016204a205bc47312ed012e17a86730ae6094c1a8804b0512142c136833703420bdc3ff87f1015712cc3ee404b84a6142c2b98673062602ac2a3838d00960b2c27c404b8ce615cc129850b0156151c1c6831300961cbc27c819103460e9a025c6730ae6142c189825306760d3c02580ab0a8e0e3405b854906aa06fc32f825107f216cc2cc824b13e902de05b83f90d2613e427881910c7a233a128c48309e106fe0dc8bbd03fd02de24284f0816b130c5f340ab965a19cc2b9850b062602ac1de80b50322068c05b84c30d2a1c8a05acb2d016a137419b40b58ce615cc64583bd0a160c4c05a85f5016d02d626284f481572cb4339857304a60cec1a7850b0626137405583f90f0a0b2c3068271066d02ae129804b0ce615cc26e83550a160c4c2d9860313ea073c12880b50e5a1de41658337037e0fcc26c80aa837f05cc18684f7071a06fa165c19103460fca05ac60306760c4c3718c8b05960ccc0c8863d074e1e0439784d9016a13c2165c4f5066e05cc069c3f5119d02d61c681bf177a2a74069841e8157103c05580b4809719cc2b98b2d0a160c4c129833b069e0dec2a38a51146e09bc27485b313ea073c1aa804b09920b2c371842f1916107c15784ca859709bc64583f280970dec339841708c610bc371804b128e0b2c69783f289d30fe41fb87850c7a18342fa867a89bb093c12689f4899719cc1bd854704de0c4c0df804b0e6610bc047846102e22292138cc8b0da9094e285857304a614b2136c27104d9131e285831315ba151c1378adb0c1a02dc3c284c507f103d62e285b30ae60d445bc80f4818b1b3c062447d88e608aa236c29313e1076e0ed808488cb17f41be875d0eae11944f1862f016610241fa831f0c3d11962d785bf17862f9c1d9445f8b7e18b21b3c6970a2d063e02986a5199a17ba0c6c5690bfa19dc5708657178e0b4456186b6821b063c18f810c82c7065c5144041808220aa07bc3670206115a04bc62513361c5a020c16301ee20a40c6883700820c045e480968083063441b816301ee010441441639006058c6a2441f8b2a164a1aec191061a0cda185c94903fa0c2c667416582ca0c341684285834629e20b1c18d106e058c14288410cc603dc41488270d9e211c18780411006066c42186770f3a1f7c19b89c7021a05d6361816b83360cdc4f680b317ea04aa086c10d02d6132c0ba4285906e0a143ef8163093a129425786a303422b0451489f910610a161428836858f0d7401580250255025e04b8bd0850b209c421883d0ade18940b180f7105219dc416879d0966200c15a849d094a12bc342819b158215fc514858b1062107c19b84f9128613d43148615097e20e4219868708ea0a141638976883f03dc414879d105a209c2598803093a12bc560858b094a066c2bf81630c4a1a1415a830105c6) (ReplayFast.packedGroup 6 0x26c429481d1028d0b2e27486fe858314342d9852a857f12642548ad2857b148444542958596224a12ec29b03de04ba109c3d3042508ae1da88a884271994334820707420502106c84b10ae05b443041e18e6e2272080c101001904c615584d30ef21c6c1fc81310b2e1e0a0d2c40f073106761b2849705b103d607a815881c303840bc417f8932055e10686a4824f0b240934143894e003207cc4ad001903163ff8917184e220a025c5890349009e1a58ae30529007e15b89c0801b202401382f71046186c4108027003e206c00684dd1012012c41287dd03421d6419b404b804e007c40d880905ee208c02585a90b72270c40f404b8c1e2054404801f1036009c41080c505ee0034025880f0a161594405852b0a5207441a58b0d0b16055c0a1881708ea03e20abc1a10fb9050e27c84f507ae130437e40f98c1e2054219868708ae039c3ee81a114b503160628026813f14ac29481d1039e2f3a043c4350859009e0138823003e206c04385b5103e16a4307881510120bb440381c503c629341ca8450810f183c40a88211012009c411801f10360034405879913ea0bb40e68807149a1f7422881b1013e20942ca8805060215340528086813f009c5478822804f186c404860f102a009c41180f908a20b0415f809f027f17c4107825c81f311f440388090fba0684410860f0a3e003400f881b0a161594339880b0f3220141f782ab06060ae41688337059e1e440848bcd03f6007416a86df13da1c2c07c812a804f1f74404802708fa2024013860f102a114411b81b110420684073812b05820ad400f881b001a202c3cc88050b2a0b9c180817d13da0a6c04385a904bd02161fa8780803f021400f826d1046183c40a81571012079c22882b70a360bb440382370b2a0b9c0e58301189a05f40fb8805065e050c166401f82ae0214404860f102a04fc4038451003e0e5209fc13f104220244028157010a003433982ab06060b440f381438c1e205408184510996002415b851b0d0e19b209fc821101220140ab80850c1e20540068673104a04fc0ce881703ce1144219853b0a6e0adc0a1836508a608ac403414383ce084a09fc1571012183c40a851b08a101de15e82e305ca052c0a1813f0146150414d807704c9055e042860f102a20241f8880705da208c28f85d304da17e43c886690bdd0216042880903d60b0c15a8ab2810b20144108809018a003430788151016039c22887dd036207840d082f7010a04ac0928823101e15dc2b6805900b6207c18582d4818b202430d8616801b183c40a882102fe00341db82b702ae2014412819d0ab2205a006c8050c1605fc210800d0532183c40a880908a213341d083ef100e031433483671049003621088090c1e205441184cd00191086404817f08420ad42994421900a182c1d0860f102a1144161820b084215ec30bc2f7104515ee3078d1282ff183c40a8809103e15ec17488070c2e0ad422882c3039a05fc0f481eb100a0b8440d860b131d185e404857b05ee0adc040882310121f7430b80e70c36068409284cb1009186e30786888c2f0adc1db860f0ab220522bdc8091042207c30788150fba201433b84cd100e0bb418182ab015a208c1688817020e10cc2bd880f0d12068451444cd88fa1224228c0fd020611442664615886615ea0bfc60f102a20842b0856f0aea206c0bf880e8c1f202400087dc8c1720841d583a9104a067440b46098d3222fa2a8c1e30c9112e617e874707ed099e35185870c9a099c25c855114fd0b6600c82d88c0b040c2f786690ba517e615c80fd0ba517960b884d88217042c07481248b4f1ffc000890a8a431fac00088d0819f033c38142398a4208e42d3429d999a324c24c8ad282b70ad42f085e502b604e414e83a6885710ac07684468beb079c136853a8aab212c42b80010fc1091e123890283470d6c0d140f386b603cc50c442d8bd20054170439b8aaa2932123c39b112d037633380dd19b60d1a0c3c2f3030e2022020c42d0081084e1098040831f091c0c7404d809a01022f9c71300810f0612383c089b7136c020406f80de01022f8c6f3008117be66a80408183030402045eb934a01022f4c5e900810ee61dc8040802b005402045e7848e186a14dc29b0081124e24980408bcb2a44020400980120102244c489008112ee25d804089ab1354020415182a2010212ec25d0081047e08f8040822f091c08b43ef87de0102036c06d00810126024804080af015c020446f88de010201fc03f00811786651804083cb0794020407b80f6010201cc0390081139e27380408bbf355402045dd9a6201022edcd33008117564d58040889f113c02041d783ae01021f8c3f10081174e51580408b9f1b9402045a3957e01022cecba30081165654b80408b27091c458458d848e31822bccaa70081070e12381c28aa722b40204547914601022a0c835008114fe54980408a67091c557453194aa010214ec29d0081147e4de804080eb01d4020407380e6010211ac235008108c61188040854b0a94020423b8476010211cc2390081145e12385f08a2b1754020444d8ba60102214c2470be501e603c8040846f08dc0204241848e0902121c2470485098e131804080fb01f4020407780ee01021dac5e70081097e12f804084cb099402043a792aa0102151c5cf00810a862f080408533)) (q (ReplayFast.packedGroup 6 0x1b140bc42238d9205e2104c6c702f10806365817883eb13840bc41f3879205e20efc32502f1075e19381788393138c0bc41b7879605e20d6c61902f106463098178812302440bc415d8d9e05e20adc3ab02f105463438178827f11d44be40058ace131a001c0030009047e33e8190823b142c1b84111863a271a071cd25153903760ee813e807719fc01d402f855600ba06dc575147d032e19d86fc818714440ef40c18cd6047205dc0250df102ce3328256815b1a2c359402d805a1cda025c2a70095005615d80148027013c262401180260042055c58504ed023e0f1811e8117146424f40878a4a08f203dc2b5010d01de360800a80db002c448404d913e010616580708073000400585ef076a113411740338ca205e2017c303059d00b63388cfc80370aac18180ca803315bc0d884890a16315c1b880068017006c01c802f0036006443a87f1034207ac018800b02f21b3c03882e905d628a400688d10b0e010200cc0191216006c3f882f9006601340064019801605e401886cf00e20ad400d802f003201dc03681e7005a09b405d800d0412066c51488d104ce006c00581790602153419b82870b0e1c1203bc02f00360bd400684b511ca0ad430386ed078211943d6406d83ae177425084b50bb61eb2020c4a1096a015c454402f8036002c0bc80310ca200e200cc01b001605e4020806d005e013c1d582b50cda0e1c0f383f1003203740e484a6805f002c0bc801b008200c4036802f009e0eac15a866d070e1354322807701c6314417386bf0282070c2e8808a80db010400d887500da242c17484d480ef013c262838707560e0c13083ff0f5a22a421c801e80db044400d401980da07cc00c87ad02a2105425d88a880db0e1c20580570455010600d806d0082139c01c4041801605e4020802e80db2424468800b02f20eac00d839f00da01c4206857507d20a440f38493004e0b6a036c01b00da113a01cc1111215006e484803900e2006c036c00b02f20bdc036890a8073006c01787f10036240c2dc82910ade002c0bc87bb006219440d08ab510ae1034208840906ba15fc1dd808f0e9a1e2c1638250805b052c125401b8fe2002c0bc801b1206002c0bc802d121600e4036c6cf006100e64858039001605e4020c651006100e6038803900820a1442b83010b2a0ad40d0857f061a0fbc07380db02561eb427c801d081a0b22020c56f050a06843dd8337051a11f442b80e705fe04ac1dd89430e9a13e4206862b05920b1c011852e8073242c01c800b02f200c432881a110ea13e431583370606215a01cc56f001605e40188651034221d43dd89f310ae19dc0568303055615fc18b8337059e0eec1fa808f0e9a1d7439984f90c52102420682c706fa14a4111850f040100b6016870d0d3a00c428382b500720b8c2108cad0956154a01cc00b02f21534192832705f2003426d81d7035201d424d84ab0082154c12e87ac805b00c434e800b02f21a0c17c800d05da21d4016854d054a01d406084910be60e9a016c1d7056a2f2453f82e50f5a12dc09c807a801700b417b800a805b002c34e86a700621b5c31284ed02b61c32005c90b00da21d4016890300ee002a016c90b0156030c03b82cb005a179c39b80710ce222ac3dd856f0b720cdc3178ce90c02215c36986d10e5e00e40db820080730b3c6678ac9177900b639b890b00ee0b2c038815d00da21d433887bb03ea003411f80c3038a11f40558857046200e40ca890311520cdc2b78481016618a431586b3099e195c32982cf05a214ac2948109036600b431381ac847f242c03b84a883eb242c2568077921601dc0ae84030e6e19c435387bb0062030c34280ab0c4a12d40d0885703ea240c0868337050e02cc4e384a10d86121414584dd0ae20e8427741f5921601b443a80770d4e00c434284b5056a013430385770782149a03bc00d121601b443a86a700621a1417a81e3038a11f414c8aeb04ca097c2e783ed00fe052c2938093065e01da0aec90b02ba2c840fa85e7047e0b2a0facb2100da21d423e84db001a065427c815d00da21d44858287038a177c37f415d92161cdc0ae82b112062c842b7807103ea0b2a158c90b00da21d400580ab047f068427c415d82ba2c840fac1a101860cda0aec90b059601c4036887503ea240c005c1eb00621bfc25486a302ba14645ad853700163322118c1eb009a00e437f41f58c6616e40e2847d0dfe12b401c41e584760f120aec2b50dfe12642568d39047e1eb40fa8cea80db02ac39b82e905d6003401883090d2e242c33886a70f76071442b8b5909be240c03680710d0a2b8418b80ad04b22c3c18d8d7307ea023c3c0873309a6080424182b080db1a9c16b832b038a1a5c39b81e30532097c13281e51406149c25f851f0be208c44f4859d02ba29ac03644df8d4e12b425084b50d0a29a4145415b80e200c434181790596242c3458a8300e2056c00682cb1abd056e24d84ab02b608ba265c68302f10f5624b847906ca106c2c18d1513f6128c00b436988ea10cc1b4846707060f5425f810709ee04a42018a7684c7137c0bc40bb846e16541ca826301761532253c23705cd127e22685ee847b08f42eb893288a71284006442d894e108617c800c87a7127c00642d98632155a114c5a7113d089611282290db5072e10281ca828f1ea4443850b0aca) (ReplayFast.packedGroup 6 0x19ac00e869d094a12bc24e8257005a003c2c585150d4a0574038800100da0bac51487a510d6212443780f709f211d4208840910ee15fc523401d81260ad400e867710ca0bb4424401d856e0ae429381ef056a007406582ed0d420be443d85a90b6a01e413281e310fd032e0188001110606341758289066e01e41438309025d0076154800100da0adc15c8527141200c400e82b504f2032c44188c502d6063434d8699062e00bc19b813f1a4e09a427c8ac50d85032e32a8031000201b4176868b0d1a1a3c34f887b10d606bc2168c1309f213d41eb80cb07260e341fc8129129a1de42f2418d9502220a018c001006201b2049c2b511022c5c15a88810002024c03641758122082209fc2a905a2041c09f84730d2e334435a416b818a220c181889e80e702640ff8384806b01cc1f583e1006a0992088c14b05c502fe1eb80ca805b00b405f825700ed02fe0ba802d031a0bd405f86250596066c39b867105d60cdc3d28a0d109205ac08681110d8502fe03b80bf047e0bac5f0418d805a01dc17a849d002a114423e4175861e0c040ba807680ff01fc23e417586e6314415a817505ea01fc1f74175856a040409d8caf058505c624e828a82c3068419b82f502e903b617a825681030adc04040bf894a01da030c47500c20a7a049c2eb04ad01fe2ca845080b311d41b4833908ad00b603b802d10ca0c3c049833680630684018402d866201fc0b0892900ee0cd446c87370ce223143ea88650ffe0444016893300b202fc070847d1106031418b8259044e047c36185450ab903860738451025604940d88458817f21941d084cd01da220c175810080b30934147824f0a5e14ac61f83550a1e0b54168402d8e6e1ffc33888650222236446287d5052235cc2678059099a220c0628697005a157c18b811f0e120e641a78d1c80b3231439b8a311a9e245c32b818d0d5211cc1aa805901b501fe494807710ca0c3c0498337050e01fc038829102e2114408082eb11060e54033801480ff0a1c1c5858900fe0382049c7ff017e06840a1407f8e6e137419881710206114408082eb11060e5429882a100fe025404981c70b2905c643287370ce211f41f78883018a00b423a8cd082c31cdc49480770ac215942b980e191b20384080873706b219c443287ff01da276415a82c303b207a412482e10276039408382d1059a195c0dc89eb0d6612fc233891704de0dfc0de40ed899a0fbc44186690cca0d9a070c2eb05ea133444140bf832a1ffa05cc455190900ee165802b0076021c2d1889f00ee0bd40a140878b8e00aa01dc497005616a4165837880170004005402b8756132c0ff84cb059600ac246849704ba08ac332829500da25cc07380f10fca08a417b83ee806306540a1402b80620a8c01582cb0836132c0b081f50402075c08b403187d60a2a015c0310b960fac01582cb16ba0d1417b8ad280570eec04383ab00620d1426582cb0902097407081ff05f619cc3ea88c511b2219448b8973084e28941bd802b01da105c1a6837514be00ec0b880bf083e0cb2043c0310596189405c8087092e242a05cc3eb0062172c1a280b911520bec0a140b9892e01b2018c3ab006202e448188d5059616a41dd83c5077622dc3e384cb0b5207fc488867512e6109c512802b069a0f041d1837b097e118468782010602217405f82cf03f61b9c1fd86a08063132c1dd8031080e024419d4031859602e41e482a3077600c42d4897907890f261dd82cb017200c426583eb075607fc469867511a225cc07384270b520f143bb80e10a1627d442881cd0432293443740318172132c1e4835100610f262d48bb500610f1646c892902b2242a0ffc26302a208aa05cc143092e0fac05c82a30b460be456940b982860b2c05c82fb125102e616583eb0852166c2c5814305f6132c1dd85a9059618943ea88c511b20cec010850b0ce602dc48b8a3706f600ec4fa81b304de18340e887870e5e1b9c0ff842f017102de1318151016d0f06265833a87770b2c49b83bb19a60bdc44e43bb892e0e1e1c389088757166c31a83eb0b520b2c145849704ba00c411482f90fca03c46224371877a00041b843a785e621a21c3c7fd000222721bcc07706e32a3c44f433b8742056c115820909fa06143234017899603840ad8016865f0bec44f4017802e026214fc615053e119a034c5c500d20d3c1ee40bd817a108a16ec56f13bd034634b82dd01a21ad2195c893021e222c1c281bd059a0dec0fb8327812215f2192c2fb020104fe219847302a2098c09f854e828b08ec1e885e105c605f40a2430d8b5216f40f385368613167c13242d7846e005409e82e685630ad408b4231897a23720c1c61508ce060c24e8230853f060c11840c784960a7a032c065083a01d406342a781fe03ec3de429f88a62b4a146c3790706252c4494277897e098c1d1889282af114c0ab42679472224a0b0c29f187105262fb80910a1600ea082c149020901fe0a4807e828b05240a2400d82c200320d3c1a7001906a60d4800c84c312ac006425d8936003203ac0750019057e0af800c80f301e400640ff81fe003212bc4b3001903ee07d800c80fb01f4006425189620032125c4b5001904f609e800c827304e4006413b8276003211fc6a70d0908f635384ec84631a9c27540298d4e00a2117c6a70c4105e636681788457)))) (q (q (ReplayFast.packedGroup 6 0x142c4a48677038a221c3d4821500f2018c021834b171214a42d585b7158a04dc278406586a2269c5c480db0b5616dc02d8542806b224c0e2889d110e00d4445838902360a9c16182150cd201e431d8449041e081c0f98245025d00d62b78351081a2e2406d839700b60e0438487570dc209aa011c3571769006628a81a8800b00ac09480050032000400e806d0046053c01a8865126e07143ea81a1003a19dc03f82eb11060cdc266807b149a04fc2b280e7179a0bfc0b040358c4a00640028023000201b400e80668047001400c8001032201b200cc7ff000a00ac0948019079a008c2d481c500e2078c17682f90fc6099403a80ca80471ff403680710fce0f0c0ac82ed06be06ec3f182f90196019405281890dba13e200cc005005604a41e687950fce16d403681f501ce0f0c17686a106be06ec14287e305f2195c32583f90fc2032c0b28233006a07941f94005805604a444e889f0fca06e400c80711336071400285610aca056c04884fb00460bcc43482b50735008e0e28101029e11f410a821300f215e2002c1c5133601c4220889d110e02740cb82f3181628d40dd88690bd2048452687bd01ce212c2448395025619dc2d4800504fa008c05f40058c22103c1c78004813b0714080814f08fa147c10a866500f215e40978265013a06b411a827b054205e414581c90651006644f81290fca06e42da8019020211f443486910d4106e6015812900da07e40dc822f832e1ba20dcc89d00da071403881b90ac21594139884b02b60244445867709f60a9c14688a7013106e6036899b038a221c0dc81870b52088e1328079042b020462a82c283f304a412485b5113a15bc0fc41e5831215fa0ebc6a5093a23f20bac15b02e906fe07d81be83ab04fc29541a983e607920b5c89b1646075435240bf86be13e40dd80bf182505260ad8441097a028209fc5090a16056c3364065819606bc1528d65006900e60a4812880570194252802b042a2192015c03900560bd40a18064805700e40d48215003a01940b58067099600ac2a8407f827e0632033c14f038a0bac1f7888308a201fc11b801503ae019c14d825e82d700740a788d90446132c117891702a605aa111c195118a01c42bf80e108fa00c210ac03903520194101c2f7032107fe00e814e83531ffc01c82f700721ffc1e68064826b110409a82028323007417c814e82a7133409f837b0379053e08083ee827b07ec36d4065807201b4032800105ee0762043c08700d90196094803900da00040ec808705f200040ec81c500ca01c417681e30fc6032c0d4807502a6099429085a902b1019600081d90b6a0bb40ac87e30a42032c0d4823300c9021e00087fc8073021c2528038810f04f41978086827b050c01cc06d010e00e417d889f008200cc09487e501e222742b780870b7231041ad8357042a222c09e8973112504f6425847703fe098c0a880f1113a15bc0c587a9057e2b5458082090b1607cc32d81931292139201cc129010e1f9444e806d110e1ea401c80330996227c038856f01b30f0c2e18ad5176a09f40dd86a106b6073c34786da807303e409480870fca212c03682151116227c06c8893027a226c2c4841b010e0974130803915a6064431f413d8b86227431282f10d7221a425f82b5029e0c0451c86570d4103661318477044604f406c422383520b7a10ac89d0402227c50a80f101f108061a885730b862ed20a4c56f00e104f6131815103fe04f41114087810e048e44f803302fd021e10a812302521f9400c889b099608bc425808707160e1444e8893029219d4087824d055628e41008138849b0e2c0e288690bd204843de859506020caa00cc89d0b6a071444387a905e621a42f481210f7a212c00c85950cee0abc0848362842b050c0914201860207dc10082150af9048e03681230252093c265824d00e1093e03681230252093c44d808704df0d443f2826981e2112a127c06d024604a4126c7e5049303c40fa41238252048c2658071113a15bc2da806d03f3221c0dc41238252092444d8123010f222c043855081970ad4065412380da0d4444e85730fca221c3d481590b822894449815104c62e2456a81f9088a088c09180070cba193c18081b3059e1552124c06d113a221c09485b50ade06e20c3c2a7030e06bc4344247835e0a9c23e422f894608bc24b828a845f06440ff4209824a111c08389e483eb16d462241d9829a1ffa0dfc0ff0a4d032e08880cb014506e660986a103760d5c3478691097104f614181d7014500d603a800d027a04ec25b853f006a08dc13841af85760b5a0b4c38307520e2404d8099040e166c11741298252225a049c68b0986024a0a7c20105c6088c28e815a82230ad408840a785e6029a054caf906a5029e34580f1151e16b42dd818b1602111c5c983f703261c8409580a9014e053a09cc677021e0b4a094c12905ea091c09c8257125104e617b8129838a04e409482c3003a1fda09cc2f9027104fe180807e8197075c065411183be044209cc247027224a42578451056e037424e8c9c82731fdc00e83ee8253040412340ed82ba17aa065c13905c9024e0b481be80d3101403440398076156a00ec01d000201b407682b1003b000403682b70572149c15a8669003a0db401c85f507a60be4018c2eb1105007615b82b90a4e00c4000806d056a) (q (ReplayFast.packedGroup 6 0x4ac3de810900aa06c40a380250dc60274445862700b616cc34980c30c4502761a5858908ea34441d8409b800600b43f2405380be08bc029406580ca000a03fc5c3151d017e001805f00cb1a2c09485c30d41017e001802d113e00d4029884b00ca000c09481131126017c1d483a100fe07340e781d101360b0c33482b506ce21a204dc0030226224c1d48129021a1ea444380e7054e2c0469f811b076e222c1b38cbd0b66026a03fc05f000604a4089889300fe2a24445407f887e031a02fc003025204343d488870ce2142c2b2802300be02740e681cf03a20b0c15a8869063233d403f409d80be04a400185650046142c08988930f52221c33889f5058203cc2d4809d10d20ad416180c71a0e10ec09d8c5101ca116c62d8181038d027634b83190566096467a813c80bf04a400185650046142c08687a9110e19c407382a7160206c415b805f03a201fc434809b0d26180c359830105c616cc110802a8137125436d871f0266035203fc69705560c6415989e9044a034202fc0030ce204a416080f3092a1b6c38f80d5045a1a5c0994053877a000a01ac1e1000500ae301859880471714011401982b6014c0f98140800f03ec07f83ce800b16a435240038056001c00c8003111600140b187e4800b0064003800505f6227c038801902ba00d400c8003111622743d48007000a03d409440038032001c002802b0252000c197805f02b622742b785b907161ea43f2819700fe01b404d889312862504425810b17ba027c077865a813710cc23a8383016608c203fc7e500be01ee078819715f2302c0928893097e041c183848a80bf22741c588870f521f94285856f0b72065c4fa81cf0a52250c236805f013e02ec074812a80bf068c576404b856e0d0a001c019000e00143f28003065e01c4048815b02ba05d4025822b0602061405181df04fe212c434846b0556099a001c019000e0014197801900e20574001803583ae01b2001c01902520014003838b0fca00ac07887a9113a19cc2b28197110e2be4225884b06ae0d6c095818b0856111c580865d006a1b8c1fc81cf03f6000a01ac6f50ef2017c26c80af09e5006600382f50009001e0038065000e00d40b587e500320014015812900f6056c425856f0b7211b403f81cd039e07440aa80758b7215bc2368677110e1ea4445828d01360b5403a409b871232542fb853508320a9c16140818592096a03fc6770ade16e44438c3f143e14ac079888b0a12143c1c4828d013602640fb85f705a6325416a407b8ade16e43f288870f52142c29589a7039e0744236884b1292187403ac075183e1bd41f9805f170901d617f8126806b04a400c8007000a00ac017803904ae00bc03882910b7201b400087e70f2a1f841ae8ab5081a148417482dd0fc617dc15a803502b60e2427d81bf05860734105852b08d61424247403598ae262c0e68961160100be0ae8ccd0d4a114c2e6828a8033001c44e87fd00020192003c005005604a4003802f05ee1ffc2d381010342007401a833713b2137404082c302b607a41ed82e1003100d60c682c3139a04ec1ed402f805e01c400380050252227c01a81010b860bc443482b501020b0c0e68d0713ea10dc0ad8018806b01b444f87e5022e212c15a85c3110e1ea433b86a10402195444580d90b1211142b2834b02b60a3419385050a46081c0e180a30fa205f4173402f825200142dc802f05ee1ffc2d3801d02020b0c04081cd03d20b8462b8148805f001c094856f000a16e444f87e5005e040408b82b5058602040e681e905c20752017c8870f5204a42b780d900d9006609d866d05ca0b9c0ef85a50481001e44e8311000b0014003807102ba00d2003c007000a00640e287e10aaa0074161845101ba332a00cc007005600640cd8005005e15fc1758067095e05c40e280750fc6007416180dd08a101d61e885e9024200541e740678cee01b400081c5130606643ca87e3149a039c4b98b01088e19740b280d2805f001c00280870ffa00740e282c308a203741fe4019800e0064000801d029e01b200cc005000e00ac094801904ae158c18587950d0201b40e2801b805e006c3f14019800a095c00280070ffa19dc00c824b00cd00be0d781bf149900660e2815b078e145402981f3003208e43f181bf005e0b0c0fb82b902821fa41c4821d00f232a2033c4530515001e002800700872c8c01ac5eb00e1001e42580670252227401587e50086065c4a1803500da15bc44387a9000a01d443482ab00f6224c129813917ba042c0fd80ef000e2f3c4d8407b838a05442198a29111611d407b821501ce296a03ac1c502420ad40a288dc808700ac3f2803500da0014021806710962274449815b17ba039c0e282c30cd20aa409c81f7091e07cc46e4067800a00d4032c25700d9010e01587e5006a01b40028257032e10cc0e28a29111611d407b85a1042900d644e81290ade00ac44380050fca212c33b8035032e2f8c0788bdd15da062c4a18c0b1602222c0928893084a04dc25f828d020e05442384035913a15bc4258677110e1ea4123886905560c5c01a87cf021e28e42138139097e130452f8301062a182456280430a8a18c41bb86368087056c0bc81f3018d00d6425889d0ade19dc1238869062e221c3d480350a1625240328043054e0adc06e80c68087222c44e856f1096) (ReplayFast.packedGroup 6 0x113c0278071005600d403285e90242133424487bc806b0be40cb802d9452222a015c003020211940f385f90ba6008c34885ed068613243504023800604041f885f908ca264c045825100b50056001804f056a1562002c525000700d400188870009000e001805d05f200b2002c005007201b2002c129000600541de884b021a011401187a9038a01a42b2802b0c4a00f411f8004805704a42b2850b0046071400180151096044c449889b1336018414c89f5023a14a412f822100a20164445834f00761a4c015403b82521594285801500ba065c0018c3d022619c401c802307661254393803b03a606d40d9865f0a921aac167405980460714094801500ba065c2c48afd00b101a600180151096044c44983bd00ba060c4458163002a008c44d899b05320e84132825f00d20f8c05e406989de2372030c69d00c2162c46e4061802a01740cb8003187a008c1df84f8808b227c00a80030252017401c868b00da1ea41de884b032e044c27c8a8f11260f642d88045181601840d2888a808b04a42b280030ce2142c00a831300ba0114345819709f213d461e81a508ba1cac1d98751002a01740cb81290a1600e4011800317861b74163854b015e14b40d9812b01de074a030c01500c2000a02ec03900da095c037806900b901be00183bd007201b401181ff00ba04a42da85a9007201b4011899b02020714111405d800600b444f405b87a62af201dc401019e049201cc015088200ec02d805d000600e409480150ade189401d844100ee008c44387a9113e083411f811302ae2f8c445829700f50176001844100ee1f9201cc441007100ee001868b08820054094872900b90056001801500ee227400a803b00d901560f780ff058500ee001803b0046005403b83bd025201bc02683c30d16266c0e288870aaa1a842d4825f04ca088403e805510d209742a3405584aa01542438b8e80ab19c402a406f800604a46bb80030076005403b80f9113d01562af831713d209541138109026100ee00a8003077a01dc011803b009a227c0bf8501002a01b40788003025218940118077041a062c0bf856f0f52221c15f84ff12e62c04521844b18a6162c4498b9306a20fe40c9875504120df460283a8807b008c00181290a1617f44a481c08077008c001801500ee0ef40e2806d0d3a04a41b882f30b5216d44348071133609bc132825f15f2222c01e814b0476224c20d8589011a00a43214015802a011401d405385f20e9a022c0031aee04a201dc003005a129444f4025804a219200ac053000601c41de80150836162401d842d0046000c449884b0abe21a40228489038a01ba022c8930006212c2af8869021e11e40118045075e01544c8847c807710b421984790046078c0e280f702860bcc43481210f7a00ec1ca401580a6000c1de8023038a050c03285e902420be43de8497002901be2f481210f79019617c8037909600dc434406388a21ef202ec05b0072000c3458071025201dc011888700ba0e2c1a8847f04de289442584451712224c212845d05b21d1c17e405d800601dc1de869d047a1ea4443888b1096000c338812900462a3c02e83c30b5216c40cf809307f2025c2ff85f7015901760018023151e13e42d4840300dd016e036800300ee008c4cd80710006227c1de8299038a0994117807902be085201cc00300ee2272011c065004500964418319023e0312011c003005a008c44f802500e900de2af811f1125009600180350ce204a401286250072017401680230b7207643d488870716110401b805b197a07340e781d101ce0b0c2aa82b510d20c6c13a402380060ef4016889f006a0094312823f025216e402e856b031e00e4206862d0bf609ac319846d0f52221c011806d1096044c086858d0e1210cc1d483971a420d3c4348adb04a90176001802d1096000c016889f00ba018c03ac4a500d9018e0948035004a000c3388625007201740ec802d11161ea444385b901020e24146806311261ae4087850309a21abc52f831d0c5e0a4c56f4063871200d409480250c4a00e42dc847702360ea40598075039a0b0c0738bff188210ec1a3834b00c60eb203ac025000600d431280390ce204a42dc852f0a5617241a585090111017602e8003005a212a02ec003006a044c01680250c4a00e4094889f110e1ea44458893077a0a5c0c1806d00fe01ec0e681cf03a201d2011c0250006189401a8039081a04a42dc862d0bf611b401b80cd00460d4465e81cf03a20ecc36d839d0dee03ac02e4089871211dc1c1811b08f60eb421d8063068d020601a8025000604a431280390ce216e42fe850b13ea04744a4862f0c5a14a40e7829307ae104c30e80810eda0c7c071407f806a04a401285b90c4a00e40018b41019a11b401185c9160a144c5c980890c4501a6547800280bf04045264025800604a403f802480b704a4001844100ee269c4454025804a014e001802d00990096038805f05f6000c016884b000600b444f805300da017c04d80350226224c219802507520bbc43482b5046100960018197025230f408988930f52221c03686710a1615940128059111601a41778869056a0b0c0e68d0713620b04064862707660ab40fd843109ea197c35682ce80b310cc23a805901ee073410a40258006065c0948c3d0226224c3d4888700da039c07e8103024a))) (q (q (ReplayFast.packedGroup 6 0x95c44f40038002008c03b801503c2009403886790bfa00a411480ad0ad21a2c36c81730f520834013831d10d2070423e85a90006005c10d8394805303e411f80e48047000401283bd04ae053c011807100b2007438083191095009601280770c4a00a402683bd00da00dc17d80f10eca02ba01bc62500a200cc055804b004a01dc014804d04ba0a2c178808b10d2028c15a8017058500ce00a805c80530094014822900ee01b41de8625015608bc06340298d3a08f4012806d009602ac01482fb0d3a045c15a807280530004312805100b602bc0f1808f0c820f7c0148033012a087c1d28422804b00dc0258025023a0ef2012c03f0216019416580cd00fe0092032c03705ee0ef401b801d007e042c066814f00ca01fe031847c806f00fc165889f02160ef403f82fb00960404526803680ff00fc1de810b019a018c23e8036807f0ef403f803f00720bd40804039809600e201fc045047a00fa03fc07f113e02ac46e407f877a080c34e823d007e0bec03dc04b02020bc45268868807f0004312805100b6023c05781c503c600fc03f81090c82108c04a8028806700cc00040738586039c07d80ff0152001a035c0010bfa1b645708b27063a021202bc19316d1011e00086790bfa02d4206856b008e18c40bb85bf0b5e0a4c30f854315b6059c5fd40558d1616f4350405380d2077403d404f9672117a022c0eb01c603dc08380a8808300042b4867315c22c241c88b01025a2c9a019c281005100c602580d0804f2ba40004019858603bc07d80ff01510056008866900d201541a44013838a00d40448044801f00cc07a4007813a3112000c015070e0004003804f01d2012c06180bd0102024c009815b01360064121802700620d0c24c800e806310f406d40278096013c15b81ca80330ad424c803080270004003801505960834020806d02da0324027814d002621a41b3855f07520a52009c0c3018a012c06480e9002a013c15a8593014a0b0c009810501f1001e00380150451005e0df82a680230ae407d83ee800f005400080fd00da030c064804f009602341f3834b0aaa001c512829500220a2c17d80968023013c0ad84390cda0ad402940078cee030c064804f009602341f3801102b6005c28b81f3003213ec04c81f7000e009c1c2826302f20c040b782ce804f0324027804b011a004c1a182b90585005e06180c9009e012c04683e700ae09741454011809e02441d084cb004e106c0358011002d009e0ad804f0122132c0394001800200541c34001821a009c0ad80150aaa0054027808300e2012c064808d0696030c049808101d201b433b80a1017e000417487e3056a34841618425175502fe0278ad311161f9421e801500da004c14687bd040a02fa086c0c900960054036804f045203be046807b069616a453086a0808b0114037409b82b606dc04d402781fa0054036804f0192020c02580c3011a0834038811302da224c1d480ef111615d401340d381a6031a07ec01504522a3c2d480c38096030a077c04f02d1031604080930515026e10380c480630204049858e802b005401888c5013600c400a88c5094a00c43f388c1109a013c08988af0ab2007444340a1881a15d4086409b82b6013c064809b0096030c05e8093014210d421e80fc81c703ac071811501dd0436064804f0219047600e82f5023704041614031809600c405e80c9009e01ec049849d0141045607b834308aa147a00ac1151182213433b87e706820cfc19e8219129a21ac00a88ae822b1a74018405180a201c2013c40d004d04360618027011903f600f834280c7040c031407581420a2c044807480c703f40314003861a000a054c5810005001600280a882170f540014027804e000a084ca690005041e302800281ef17e400140f5853a000a079c19d0005007e00f800281df17d400140498092000a075c26d000503a6273800281cb084400140e38bde000a06ec1f10005004e009800281b70dbc00140d98886000a060c0c1000503560ed800281a7324c00140d1842e000a008c011000502ae0558002819f07b400140cd8772000a065cbdb000503261cf8002818b05ec00140c385b6000a027c04f000500260048002817f11a400140bd89ae000a047c08f000501ae035800281772d8c001405780ae000a057c46f000500fe01f8002814b2ac400140a3822a000a050c9cf0005027e64880028107020c001409d96ea000a04dc9ff0005025e226800281271744001408d8a72000a045c5d9000502261da80028103178c001407f86d6000a03ec36d000501ee29b800280eb14ec001406f8a7a000a034c51b0005018628c800280bb0ccc001405b868a000a028c5850005012e0f58002808b0d84001403b86ca000a01ac587000500c601883bd006a000c027839f13fe07ac01d85390572012a01ac3bd00a100c601a80308077000c02781eb008a0f942ac8384806300c444f82f5007500c6001889f10ca113c0f3803b12660f940ca88d90afe03841f8803080b3000c2fc84410202147c427808b014100d601a803b05f6014600181e702b6013c1cf89ff0926175402b828b086a10f400f8342808b000c0ad804f073e07ac16d853901320dac04881f30a2d00f617882f710d100ee080803a806b00d4192803b8006013c1cf89ff03d6085401cc01d058500d600181e707ca) (ReplayFast.packedGroup 5 0xc0e28045118a003c46c82eb07de220c07384510206002443280d901c22f7406681510afe244a007c005003a0fbc06a8450801b00340028257001e0ba4441804b00bd003e00282f7001b040400281c5008a0fbc02c801d0269001e17c8005800a003400b800f065d001600b80030246000400287e5002201b400680f1038a005c312800305e62be4003844b188a21a414a86610cce01841a585a908fa0444131806f06460c140bc80d71789004e0e2803b092e11e407980dd00c62ee403a401180022274022889f000a15a400680170fca000c0088021111602dc449884b00020dec44e86730f52043c61781bd0162118c0fe817305e60c82008c0130076125c06e8ad2801f000c007400d802e001402580f9113e00342de82f110d20ad402f82c300da039c622400d8002001400180f9113e012c3f280150022212c015806d030e008c1f7821501820af4010866500f209dc611829508e2037c08c81a70019005e000889d000a15a433987e5110e000c00c806d002e065c0788af9128628a45808125025a179460540178002227400c806d0fca00142b487a9110e000c025884b002e0af4010847f04a60a540a880b30586039c6628bfe802f000c00c806d009600d401180e7002e007c0348151011a27dc14a402380960b0c10a8669019d007e00c806d0096039c00b8069003e0234212896880331f940028019032e00a401640198032012c01180d3004a227a011c0050c4a095c2834019800a095c44f802b0cd2053a002c89b00060014011806d0032009c17d80cb113d009e591832e803301440b5804b113e03bc33480188047000c002802305f6227c59181d68047008c002402580be00f2002c00511361f94057834b004a09a40364025913602bc0e28051000a016c001807d00a61ef4021889f05e6048443440059136014401940038006009c17a884b00020014012889b0bfa009c0f08569006201b41de800301e2013c02587a9110e062c01b82bd1846015c0358653129219ba01bc0010bfa07842b4804f071600d404f8a43000217f40f085690cf215245708041058a3532002c3bd03c200c403680030f52221c002884a806300040018027004a226c17d889f03c2221c2b480291116011c2524029809603540d58030804f000c1de8027032a009403882f900160114462803900c6035446c8bf101c22192013c0251136000c1de802700da03c401b82290052039201bc7a9110e029c425402791360004022889f0e020c04425802710d211f42ca8062805308fc37f844b06960122001c3bd0096000c005801d0235000e01280710006008c02a822901a608fc07c402380f6)) (q (ReplayFast.packedGroup 3 0xbd4000800d000e01b4002800b0012076400182290aaa1e543f3802f0ff615a414882e90fc60ad41ae8001000a0a4402582c301ce06fc580898b0b52028c05d824b006a02e2006c001000e0014005800903b2000c114855501da1fec2b4830b001a0bac033400d8002001c004822900da0014339800b03b2000c2aa80ed0ff615a418581c50f2a006a004c007000a002c2c84007800a0024003814d1a790026006800505ea000402280070026003c46c8003004202dc48b800510ca054c004400f84060012004c88310ca06346134007800a003417a8009008a1ffc003800c8013001400682f5001a001417c801d0336) (ReplayFast.packedGroup 0 0x28001000e021a000c005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461438 : (runProg 6 (evenMask 217) (s2461438,get4 s2461438 0) p2461438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h110 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2461438 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3959 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z940 u20 20),(R u101 (R u71 Z2000 71) 101),Z2815⟩,⟨⟨(R Z296 u69 69),(R Z4062 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2276,(R u57 Z3014 57)⟩,⟨⟨(R u90 Z485 90),Z4133,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1553,(R u110 Z2473 110),Z3384⟩,⟨(R u71 Z748 71),Z1791,(R u84 Z2683 84),Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3977 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,Z2057,Z2856⟩,⟨⟨(R u71 Z332 71),(R Z4078 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1220 84),(R u110 Z2365 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,Z1577,(R u121 Z2532 121),Z3449⟩,⟨Z777,Z1852,(R u101 Z2738 101),(R Z3905 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),Z2117,Z2907⟩,⟨⟨(R u71 Z366 71),(R Z4097 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2383,Z3247⟩,⟨Z641,(R u37 (R u1 Z1678 1) 37),Z2607,Z3599⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),Z2770,Z3924⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4046 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1126 u94 94),(R (R Z2194 u44 44) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z430 65),Z4117,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1487,Z2418,Z3318⟩,⟨(R Z699 u94 94),Z1750,Z2647,Z3663⟩,⟨(R u90 Z899 90),(R u110 (R u101 Z1933 101) 110),Z2795,(R (R Z3943 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z969 u91 91),Z2025,Z2824⟩,⟨⟨(R u7 Z314 7),(R Z4066 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1184,(R u37 Z2294 37),(R u121 Z3039 121)⟩,⟨⟨Z496,(R Z4137 u124 124),Z496,Z496⟩,Z1557,Z2488,Z3390⟩,⟨Z758,Z1817,(R u84 Z2692 84),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,(R u57 Z2070 57),Z2869⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1235,(R u110 Z2369 110),Z3225⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4156,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1600 u91 91) u96 96),(R (R Z2562 u58 58) u178 178),Z3495⟩,⟨Z799,Z1866,Z2753,(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4034 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 Z1078 30),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2911⟩,⟨⟨Z387,Z4101,Z387,Z387⟩,Z1355,Z2389,(R Z3260 u125 125)⟩,⟨Z652,(R u101 (R u65 Z1704 65) 101),(R Z2616 u179 179),Z3610⟩,⟨(R u65 Z856 65),(R u101 Z1895 101),Z2777,Z3928⟩⟩,⟨⟨⟨Z267,(R Z4050 u96 96),Z267,Z267⟩,(R u7 Z1135 7),Z2218,(R u121 Z2943 121)⟩,⟨⟨Z441,Z4121,Z441,Z441⟩,(R u30 Z1502 30),Z2430,Z3323⟩,⟨(R u7 Z714 7),Z1754,Z2652,Z3670⟩,⟨(R u90 (R u84 Z904 84) 90),(R u101 Z1938 101),Z2799,(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1004 84) 92),Z2031,Z2833⟩,⟨⟨(R u71 Z319 71),(R Z4070 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1197,(R u110 (R u101 Z2311 101) 110),(R u57 Z3112 57)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1562,(R u57 Z2499 57),Z3417⟩,⟨Z768,Z1828,(R u37 Z2710 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1050,Z2086,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4088,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1253 57),(R u110 Z2373 110),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R Z621 u5 5),(R Z4162 u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1608 30),Z2573,Z3503⟩,⟨Z811,Z1870,Z2758,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4038 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1093 30),(R u110 Z2156 110),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),Z4105,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1364 u28 28) u155 155),Z2401,Z3293⟩,⟨Z679,Z1726,Z2632,Z3635⟩,⟨Z883,(R u101 Z1901 101),Z2784,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z284,Z4054,Z284,Z284⟩,(R u7 Z1149 7),Z2222,(R u57 Z3000 57)⟩,⟨⟨Z453,Z4125,Z453,Z453⟩,(R u30 Z1509 30),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3328⟩,⟨(R u7 Z723 7),Z1760,Z2659,Z3696⟩,⟨(R u90 Z908 90),Z1958,Z2803,(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1013 84) 92),Z2051,Z2841⟩,⟨⟨(R u71 Z327 71),(R Z4074 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1205 u20 20),(R u110 Z2358 110),(R u57 Z3123 57)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4147,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1566,(R u121 Z2519 121),Z3430⟩,⟨Z773,(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181),Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1056,(R u121 Z2102 121),Z2893⟩,⟨⟨(R u71 Z362 71),Z4092,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u110 Z2377 110),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z628,(R Z4166 u124 124),Z628,Z628⟩,Z1659,(R Z2591 u122 122),Z3546⟩,⟨(R u1 Z825 1),(R u37 Z1879 37),Z2766,Z3920⟩⟩,⟨⟨⟨Z156,(R Z4042 u91 91),Z156,Z156⟩,Z1109,Z2170,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z418 65),Z4112,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1448 30),Z2408,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u110 Z685 110),Z1730,Z2643,Z3647⟩,⟨(R u90 (R u84 Z892 84) 90),(R u37 Z1908 37),Z2791,Z3937⟩⟩,⟨⟨⟨Z290,Z4058,Z290,Z290⟩,(R u71 Z1167 71),Z2260,(R u57 Z3010 57)⟩,⟨⟨(R Z465 u26 26),Z4129,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u30 Z1516 30),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3359⟩,⟨(R u71 Z739 71),Z1765,Z2676,Z3752⟩,⟨Z928,(R u37 (R u7 Z1974 7) 37),Z2807,(R Z3955 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3961,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z942 u20 20),Z2011,Z2817⟩,⟨⟨(R u7 Z304 7),Z4063,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),(R u37 Z2287 37),(R u57 Z3015 57)⟩,⟨⟨(R u90 Z486 90),Z4134,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1554,(R u110 Z2475 110),Z3385⟩,⟨(R u71 Z749 71),Z1799,Z2685,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,Z2059,Z2858⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4080,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R u110 Z2366 110),(R u110 Z3198 110)⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,Z1579,Z2537,Z3469⟩,⟨Z778,Z1853,(R u101 Z2742 101),(R Z3906 u91 91)⟩⟩,⟨⟨⟨Z87,(R Z4014 u124 124),Z87,Z87⟩,(R Z1073 u69 69),Z2126,Z2908⟩,⟨⟨(R u71 Z368 71),(R Z4098 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2385,Z3257⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),Z2610,Z3601⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),Z2771,Z3925⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4047 u91 91) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1127 u94 94),(R (R Z2195 u44 44) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1495 u94 94) u125 125),Z2420,Z3319⟩,⟨Z705,Z1751,Z2648,Z3665⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1935 101),Z2796,(R Z3944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z998 84) 92),Z2026,Z2829⟩,⟨⟨(R u7 Z315 7),(R Z4067 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1186,(R (R Z2299 u46 46) u173 173),(R u57 Z3106 57)⟩,⟨⟨Z497,Z4138,Z497,Z497⟩,Z1558,(R u57 Z2490 57),Z3412⟩,⟨Z759,Z1818,Z2700,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u57 Z2074 57),Z2875⟩,⟨⟨(R u7 Z339 7),Z4085,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),(R u110 Z2370 110),Z3226⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4158,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1601 u91 91) u96 96),(R (R Z2563 u58 58) u178 178),Z3496⟩,⟨(R (R Z807 u76 76) u96 96),Z1867,Z2754,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4035 u91 91) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1081 30),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z389 1),Z4102,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1358,Z2392,(R Z3261 u125 125)⟩,⟨Z653,Z1712,(R Z2618 u179 179),Z3613⟩,⟨Z859,(R u101 Z1896 101),Z2780,Z3930⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4051,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),Z2219,(R u121 Z2944 121)⟩,⟨⟨Z444,Z4122,Z444,Z444⟩,(R u30 Z1503 30),Z2432,Z3324⟩,⟨(R u7 Z716 7),Z1755,Z2653,Z3689⟩,⟨(R u90 (R u84 Z905 84) 90),(R u110 (R u101 Z1939 101) 110),Z2800,(R Z3948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1005 84) 92),Z2033,Z2834⟩,⟨⟨(R u71 Z320 71),(R Z4071 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1198,(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1563,(R u57 Z2503 57),Z3424⟩,⟨Z769,Z1831,(R u37 Z2712 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R u121 Z2093 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z344 7),Z4089,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1254 57),(R u110 Z2374 110),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R Z623 u5 5),Z4163,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1609 30),Z2579,Z3505⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z2760,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4039 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1094 30),Z2158,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z402 1),Z4106,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1365 u28 28) u155 155),Z2404,Z3298⟩,⟨Z680,Z1727,Z2633,Z3642⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 (R Z1904 u69 69) 101),Z2786,(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z285,Z4055,Z285,Z285⟩,(R u71 Z1158 71),Z2250,(R u57 Z3001 57)⟩,⟨⟨Z455,(R Z4126 u124 124),Z455,Z455⟩,(R u30 Z1510 30),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3351⟩,⟨(R u7 Z725 7),Z1761,Z2661,Z3701⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),Z2804,(R Z3952 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1014 84) 92),Z2054,Z2843⟩,⟨⟨(R u71 Z328 71),(R Z4075 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1209 84),(R u110 Z2359 110),(R u57 Z3124 57)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4148,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1568,(R u121 Z2523 121),Z3443⟩,⟨Z774,(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101),Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,(R u121 Z2106 121),Z2894⟩,⟨⟨(R u71 Z363 71),Z4094,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1279 121),(R u110 Z2378 110),Z3244⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3550⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2767,Z3921⟩⟩,⟨⟨⟨Z159,(R Z4043 u91 91),Z159,Z159⟩,Z1112,Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z421 65),Z4114,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u30 Z1451 30),Z2409,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u110 Z687 110),Z1732,Z2644,Z3649⟩,⟨(R u84 Z894 84),(R u37 Z1915 37),Z2792,Z3938⟩⟩,⟨⟨⟨Z292,Z4059,Z292,Z292⟩,(R u71 Z1169 71),(R (R Z2272 u76 76) u124 124),(R u57 Z3011 57)⟩,⟨⟨(R u90 Z472 90),Z4130,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u30 Z1520 30),(R u110 Z2462 110),Z3372⟩,⟨(R u71 Z742 71),Z1773,(R u84 Z2677 84),Z3753⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2808,(R Z3956 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3963 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z947 84),Z2022,Z2819⟩,⟨⟨(R u7 Z305 7),Z4064,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨⟨(R Z488 u76 76),Z4135,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1555,Z2480,Z3386⟩,⟨(R u71 Z751 71),Z1813,(R u84 Z2686 84),Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,Z2064,Z2859⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,Z1224,(R u110 Z2367 110),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4154,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1594,Z2541,Z3489⟩,⟨Z780,Z1857,(R u101 Z2745 101),Z3907⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,(R Z1075 u69 69),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2909⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1352,Z2386,(R Z3258 u125 125)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),Z2613,Z3602⟩,⟨(R u65 Z853 65),(R u101 Z1891 101),Z2772,Z3926⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4048 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1128 u94 94),Z2206,(R u121 Z2938 121)⟩,⟨⟨Z436,Z4119,Z436,Z436⟩,(R (R Z1496 u94 94) u125 125),Z2421,Z3321⟩,⟨(R u7 Z710 7),Z1752,Z2649,Z3666⟩,⟨(R u84 Z902 84),(R u110 (R u101 Z1936 101) 110),Z2797,(R (R Z3945 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z999 84),Z2028,Z2830⟩,⟨⟨(R u7 Z316 7),(R Z4068 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1191,(R u110 (R u101 Z2304 101) 110),(R u57 Z3110 57)⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,Z1559,(R u57 Z2493 57),Z3413⟩,⟨Z764,Z1819,(R u37 Z2703 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1044 u5 5),(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1250 57),(R u110 Z2371 110),Z3227⟩,⟨⟨Z599,(R Z4159 u124 124),Z599,Z599⟩,(R (R Z1602 u91 91) u96 96),(R (R Z2565 u58 58) u178 178),Z3500⟩,⟨(R (R Z809 u76 76) u96 96),Z1868,Z2755,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4036 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1087 30),(R u110 Z2150 110),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1362 u28 28) u155 155),Z2394,(R Z3263 u125 125)⟩,⟨(R u30 Z664 30),Z1723,(R Z2620 u179 179),Z3632⟩,⟨Z864,(R u101 Z1898 101),Z2781,Z3931⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4052,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1146 7),Z2220,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z447,Z4123,Z447,Z447⟩,(R u30 Z1504 30),Z2435,Z3325⟩,⟨(R u7 Z720 7),Z1758,Z2655,Z3690⟩,⟨(R u84 Z906 84),(R u110 (R u101 Z1940 101) 110),Z2801,(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1010 84) 92),Z2034,Z2837⟩,⟨⟨(R u71 Z321 71),(R Z4072 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1202,(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z515,(R Z4144 u124 124),Z515,Z515⟩,Z1564,(R u57 Z2506 57),Z3425⟩,⟨Z770,Z1837,(R u37 Z2714 37),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1053,(R u121 Z2096 121),Z2887⟩,⟨⟨(R Z360 u136 136),Z4090,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u121 (R u90 Z1268 90) 121),(R u110 Z2375 110),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R Z625 u5 5),Z4164,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1620 30),(R Z2588 u122 122),Z3524⟩,⟨(R u1 Z819 1),(R u37 Z1875 37),Z2764,Z3918⟩⟩,⟨⟨⟨Z141,(R Z4040 u91 91),Z141,Z141⟩,(R Z1099 u150 150),(R u110 Z2161 110),(R u57 Z2924 57)⟩,⟨⟨(R Z410 u137 137),Z4108,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1366 u28 28) u155 155),Z2406,Z3304⟩,⟨(R u110 Z682 110),Z1728,Z2641,Z3644⟩,⟨(R (R Z886 u20 20) u26 26),Z1905,Z2788,Z3935⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,(R u71 Z1163 71),Z2251,(R u57 Z3002 57)⟩,⟨⟨Z458,(R Z4127 u124 124),Z458,Z458⟩,(R u30 Z1514 30),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3352⟩,⟨(R Z728 u143 143),Z1762,Z2664,Z3703⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1971 7) 37),Z2805,(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R u92 (R u84 Z1016 84) 92),Z2055,Z2850⟩,⟨⟨(R u71 Z330 71),(R (R Z4076 u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,(R u110 Z2361 110),Z3158⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,Z1571,(R u121 Z2525 121),Z3445⟩,⟨Z775,(R (R Z1844 u44 44) u164 164),(R u101 Z2732 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1060,(R u121 Z2109 121),Z2896⟩,⟨⟨(R u71 Z364 71),Z4095,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1280 121),(R u110 Z2381 110),Z3245⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3551⟩,⟨(R Z833 u145 145),(R u37 Z1885 37),Z2768,Z3922⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4044 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1123 u94 94),(R (R Z2191 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z422 65),Z4115,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1473 u157 157),Z2411,(R (R Z3316 u96 96) u124 124)⟩,⟨Z689,Z1734,Z2645,Z3651⟩,⟨(R u90 Z895 90),(R (R Z1931 u46 46) u166 166),Z2793,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,(R u71 Z1171 71),(R (R Z2274 u76 76) u124 124),(R u57 Z3012 57)⟩,⟨⟨(R u90 Z476 90),Z4131,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u30 (R Z1521 u26 26) 30),(R u110 Z2463 110),Z3373⟩,⟨(R u71 Z745 71),Z1787,Z2679,Z3754⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2811,(R (R Z3957 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z950 84),Z2023,Z2821⟩,⟨⟨(R u7 Z306 7),(R Z4065 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,Z1556,Z2486,Z3388⟩,⟨Z754,Z1814,(R u84 Z2689 84),Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4000 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1030,(R u57 Z2067 57),Z2863⟩,⟨⟨(R u7 Z335 7),Z4083,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1227 84),(R u110 Z2368 110),Z3211⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4155 u124 124),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1595,Z2560,Z3491⟩,⟨Z788,Z1865,(R Z2748 u125 125),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2910⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,Z1353,Z2388,(R Z3259 u125 125)⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2615 u179 179),Z3604⟩,⟨(R u65 Z854 65),(R u101 Z1892 101),Z2776,Z3927⟩⟩,⟨⟨⟨Z247,(R Z4049 u91 91),Z247,Z247⟩,Z1129,Z2217,(R u121 Z2942 121)⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R (R Z1498 u94 94) u125 125),Z2427,Z3322⟩,⟨(R u7 Z713 7),Z1753,Z2650,Z3668⟩,⟨(R u84 Z903 84),(R u101 Z1937 101),Z2798,(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1001 84) 92),Z2029,Z2832⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4069 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,(R u110 (R u101 Z2307 101) 110),(R u57 Z3111 57)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1560,(R u57 Z2497 57),Z3415⟩,⟨Z765,Z1825,(R u37 Z2706 37),Z3854⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4004,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1046 u5 5),(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1251 57),(R u110 Z2372 110),Z3231⟩,⟨⟨(R Z620 u5 5),Z4160,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1604 u91 91) u96 96),(R (R Z2567 u58 58) u178 178),Z3501⟩,⟨(R (R Z810 u76 76) u96 96),Z1869,Z2757,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4037 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1091 30),Z2152,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z396 1),Z4104,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1363 u28 28) u155 155),Z2398,Z3292⟩,⟨(R (R Z674 u46 46) u142 142),Z1724,Z2621,Z3633⟩,⟨Z871,(R u101 Z1899 101),Z2783,Z3932⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4053,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1148 7),Z2221,Z2999⟩,⟨⟨Z451,Z4124,Z451,Z451⟩,(R u30 Z1508 30),Z2444,Z3327⟩,⟨(R u7 Z722 7),Z1759,Z2658,Z3691⟩,⟨(R u90 Z907 90),(R u101 Z1941 101),Z2802,(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1011 84) 92),Z2049,Z2839⟩,⟨⟨(R u71 Z322 71),(R Z4073 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1203 u20 20),(R u110 Z2356 110),(R u57 Z3118 57)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1565,(R u121 Z2516 121),Z3427⟩,⟨Z771,(R (R Z1839 u44 44) u164 164),(R u37 Z2716 37),(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u121 Z2100 121),Z2890⟩,⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u110 Z2376 110),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z626,(R Z4165 u124 124),Z626,Z626⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3545⟩,⟨(R u1 Z823 1),(R u37 Z1876 37),Z2765,Z3919⟩⟩,⟨⟨⟨Z152,(R Z4041 u91 91),Z152,Z152⟩,Z1106,(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z415 65),(R Z4111 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2407,(R (R Z3312 u96 96) u124 124)⟩,⟨Z683,Z1729,Z2642,Z3645⟩,⟨(R u84 Z891 84),(R u37 Z1906 37),Z2790,Z3936⟩⟩,⟨⟨⟨Z289,Z4057,Z289,Z289⟩,(R u71 Z1165 71),Z2254,(R u57 Z3003 57)⟩,⟨⟨(R Z461 u26 26),Z4128,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u30 Z1515 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3353⟩,⟨(R u71 Z733 71),Z1763,Z2674,Z3750⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2806,(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1019 84),Z2056,Z2855⟩,⟨⟨(R u71 Z331 71),(R Z4077 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1215 84),(R u110 Z2362 110),(R u30 Z3167 30)⟩,⟨⟨Z548,(R Z4150 u124 124),Z548,Z548⟩,Z1572,(R u121 Z2529 121),Z3446⟩,⟨Z776,Z1846,(R u101 Z2736 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1067,Z2112,Z2906⟩,⟨⟨(R u71 Z365 71),Z4096,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1317 90) 92),Z2382,Z3246⟩,⟨Z637,(R u37 (R u1 Z1677 1) 37),Z2594,Z3598⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2769,Z3923⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4045 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1124 u94 94),(R (R Z2193 u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1485,Z2414,Z3317⟩,⟨(R u110 Z696 110),Z1735,Z2646,Z3661⟩,⟨Z897,(R u101 Z1932 101),Z2794,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4061,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),(R (R Z2275 u76 76) u124 124),(R u57 Z3013 57)⟩,⟨⟨(R u90 Z483 90),Z4132,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u30 (R Z1525 u26 26) 30),(R u110 Z2464 110),Z3382⟩,⟨(R u71 Z746 71),Z1788,(R u84 Z2680 84),Z3756⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),Z2813,(R Z3958 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461438 ok2461438)
