import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2281643 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 91880723694654925561987088) (lf 108203214782563847118798886) (lf 3490145)) (node (lf 14027071633) (lf 12953575599) (lf 69826438324327) (lf 1695768)) (node (lf 53330676293661) (lf 1925339) (lf 69826975096895) (lf 126456320278586)) (node (lf 8560118009301034107016) (lf 6241869851) (lf 3211559) (lf 8560118009301034107016))) (node (node (lf 11074183301) (lf 132503030800529) (lf 7584161865) (lf 3285391)) (node (lf 46732801155093) (lf 141300197744829) (lf 13577312605488510992432) (lf 131951865233436)) (node (lf 93469629776035) (lf 15906611405) (lf 17249067201) (lf 688195)) (node (lf 11068532859376786243596) (lf 68725718556749) (lf 3473717) (lf 11068532859376786243596))) (node (node (lf 110512261177481) (lf 12953526441) (lf 7449976939) (lf 3416479)) (node (lf 50031738724379) (lf 5167980613) (lf 974931) (lf 11275305000)) (node (lf 95119098552483) (lf 62128917192777) (lf 3350935) (lf 13422788680)) (node (lf 4228259887) (lf 1144037465621479630) (lf 3342663) (lf 4228259887))) (node (node (lf 13825851536) (lf 106115557073053) (lf 68727060930637) (lf 688135)) (node (lf 2214846491) (lf 12101532526851584983048) (lf 17248886969) (lf 13422362676)) (node (lf 1035923583082487970) (lf 1531274456545771540) (lf 3424537) (lf 16107044948)) (node (lf 26941189365801) (lf 843875) (lf 3375445) (lf 26941189365801)))) (node (node (node (lf 13020446852) (lf 132503030849709) (lf 130857454854342) (lf 3391845)) (node (lf 3422724115) (lf 17114325179) (lf 140203907735787) (lf 16107044888)) (node (lf 53330676293649) (lf 6241787981) (lf 14093884496544902398014) (lf 13087801408)) (node (lf 32438747488291) (lf 14967070875) (lf 3424553) (lf 32438747488291))) (node (node (lf 73735) (lf 3557187603) (lf 16175145191) (lf 3457393)) (node (lf 46732801122309) (lf 9445602264933595545776) (lf 13577312604388730732592) (lf 11274715176)) (node (lf 29140078338083) (lf 663631) (lf 17248952513) (lf 15435874371)) (node (lf 130303739125925) (lf 123709890977949) (lf 3522875) (lf 130303739125925))) (node (node (lf 24740957888517) (lf 1531963) (lf 16040960235) (lf 3539325)) (node (lf 120409073885339) (lf 5704818693) (lf 1007667) (lf 105564659515436)) (node (lf 94569275629700) (lf 101553901283135817486237712) (lf 3547567) (lf 15033172047)) (node (lf 4228243495) (lf 1585320401457348688) (lf 3457353) (lf 4228243495))) (node (node (lf 2214731785) (lf 35738356244527) (lf 8389500973) (lf 1015815)) (node (lf 6375596059) (lf 8560262138234951729288) (lf 8389615707) (lf 15033172020)) (node (lf 26940786647049) (lf 14967054535) (lf 3195163) (lf 131956428636256)) (node (lf 62125695688745) (lf 7315677221) (lf 3490133) (lf 62125695688745)))) (node (node (node (lf 4630618117) (lf 106114751766697) (lf 130857387475110) (lf 3539301)) (node (lf 46730922074131) (lf 1581121) (lf 9372026984762366017742) (lf 94568469331996)) (node (lf 123708011454621) (lf 5167947789) (lf 141304358887615) (lf 12885590080)) (node (lf 102816082665643) (lf 68725987057755) (lf 3244331) (lf 102816082665643))) (node (node (lf 22541666164741) (lf 169328347856916) (lf 15638257833) (lf 3391859)) (node (lf 1261025489527668744) (lf 9445602263833815416992) (lf 9445818464107210014928) (lf 13087604776)) (node (lf 24741763391493) (lf 1712335) (lf 3162371) (lf 17046683715)) (node (lf 8707709976289488486564) (lf 1826911) (lf 3408193) (lf 8707709976289488486564))) (node (node (lf 95117487743109) (lf 104466222637226) (lf 7584194667) (lf 3473791)) (node (lf 10478164982626875768844) (lf 1630279) (lf 13651140118577370775602) (lf 123156845821996)) (node (lf 10846892702916925472774) (lf 123709085524113) (lf 3244301) (lf 16107044943)) (node (lf 12819243183) (lf 141302345490641) (lf 3195211) (lf 12819243183))) (node (node (lf 5436088337) (lf 69823350956063) (lf 132507057627309) (lf 11543085080)) (node (lf 35736342749213) (lf 876621) (lf 8523833403) (lf 17046683700)) (node (lf 10920940888539839889416) (lf 14899937478) (lf 3391773) (lf 15436054630)) (node (lf 62125695672361) (lf 1603340847951921188) (lf 3277149) (lf 62125695672361)))) (node (node (node (lf 11074084997) (lf 132504104607917) (lf 7047274537) (lf 3506535)) (node (lf 29139004497941) (lf 175926223028256) (lf 9372022478413690945710) (lf 109961632350236)) (node (lf 2885984291) (lf 15906513101) (lf 1153061708313116862) (lf 12885917760)) (node (lf 59926672416811) (lf 68725987057749) (lf 3178801) (lf 59926672416811))) (node (node (lf 40134926082057) (lf 12819308711) (lf 132506789159081) (lf 3187075)) (node (lf 1261025489527668744) (lf 811075) (lf 9445818464106941382832) (lf 11274977320)) (node (lf 2751766533) (lf 1712209) (lf 3252619) (lf 13422461000)) (node (lf 8707709976289488437388) (lf 12913288357382577569822) (lf 3522881) (lf 8707709976289488437388))) (node (node (lf 112711552966797) (lf 104466155389082) (lf 68726792478765) (lf 425991)) (node (lf 88521223348365) (lf 1035941177416278210) (lf 2105529) (lf 12482723892)) (node (lf 11745435815) (lf 5704933395) (lf 3244303) (lf 17046683727)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 3178833) (lf 16040452263))) (node (node (lf 10805715081) (lf 11732696719070832476190) (lf 62129856929895) (lf 548888)) (node (lf 18143888220177) (lf 1794253) (lf 1711436586065690716) (lf 12482895930)) (node (lf 6789194545579406164104) (lf 15101272265) (lf 3244321) (lf 17046683772)) (node (lf 35737416572945) (lf 1892455) (lf 3342687) (lf 35737416572945))))) (node (node (node (node (lf 1335429) (lf 91882494582086001678942224) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 14027202705) (lf 17114341567) (lf 69826438291503) (lf 688152)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 69826438225983) (lf 131953878499386)) (node (lf 1400875) (lf 104576584825608357357961242) (lf 3227943) (lf 1400875))) (node (node (lf 13221666949) (lf 132504104607889) (lf 7584161833) (lf 3375473)) (node (lf 29139004465157) (lf 141300197744817) (lf 111225344864161882050265136) (lf 10469998620)) (node (lf 1351717) (lf 14832738445) (lf 141304358904033) (lf 1597524)) (node (lf 97318390292645) (lf 68725718556701) (lf 3506485) (lf 97318390292645))) (node (node (lf 92368641532036) (lf 1581241) (lf 7315742763) (lf 3441021)) (node (lf 10404224882845128286226) (lf 5704851525) (lf 974899) (lf 139649252048936)) (node (lf 95119098552453) (lf 62127843385361) (lf 3449251) (lf 139651399532616)) (node (lf 7449485359) (lf 1843297) (lf 3375433) (lf 7449485359))) (node (node (lf 1187857) (lf 103916332482716) (lf 68727060930605) (lf 15033171975)) (node (lf 4228128799) (lf 12101532530700077023240) (lf 140753059381432) (lf 647220)) (node (lf 1384489) (lf 1531270608053633044) (lf 3473689) (lf 1015892)) (node (lf 35737416622125) (lf 876643) (lf 3391829) (lf 35737416622125)))) (node (node (node (lf 1089541) (lf 106114751783081) (lf 130857454854310) (lf 3424613)) (node (lf 3422773267) (lf 140200551866543) (lf 140203907735783) (lf 1015832)) (node (lf 87046200935750735069642768) (lf 7315529805) (lf 14093884496544365527102) (lf 109964048269376)) (node (lf 10994520702001000833058) (lf 122060556427418) (lf 3457321) (lf 10994520702001000833058))) (node (node (lf 319495) (lf 3959840803) (lf 132506789404873) (lf 3482023)) (node (lf 1278101) (lf 9445602264933595545760) (lf 132507192107241) (lf 102265856147496)) (node (lf 3020202019) (lf 647239) (lf 17248821441) (lf 16107044931)) (node (lf 130303739125901) (lf 123709890863261) (lf 3277119) (lf 130303739125901))) (node (node (lf 42334217805837) (lf 11585104751532957909034) (lf 16040943787) (lf 3359103)) (node (lf 14631010459) (lf 97926090784102505085681668) (lf 811091) (lf 109962706092076)) (node (lf 1368103) (lf 132506252353741) (lf 3227913) (lf 15034081376)) (node (lf 7449468967) (lf 1585320401457348640) (lf 3490121) (lf 7449468967))) (node (node (lf 3288473609) (lf 35738356244511) (lf 7315497005) (lf 17046683655)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 8389615675) (lf 15435874356)) (node (lf 57727649128457) (lf 1827033) (lf 3244315) (lf 15033401440)) (node (lf 62126769446959) (lf 7046996005) (lf 3539285) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 97318390276241) (lf 1908841) (lf 3359079)) (node (lf 29139004465171) (lf 35738356162593) (lf 8855513644349823500462) (lf 10469408796)) (node (lf 123708011454609) (lf 7315628109) (lf 140754603065566) (lf 123158187999296)) (node (lf 102815948431523) (lf 68725718605909) (lf 3440941) (lf 102815948431523))) (node (node (lf 22541666230281) (lf 1387137825643986964) (lf 128108608430249) (lf 3539315)) (node (lf 153933775577108) (lf 565315) (lf 9445818464107210014896) (lf 109962437656616)) (node (lf 3020234789) (lf 1695943) (lf 3187075) (lf 17047249022)) (node (lf 8707655931444491223180) (lf 69825498701915) (lf 3440961) (lf 8707655931444491223180))) (node (node (lf 95118293082253) (lf 104466222637210) (lf 68727060930667) (lf 3539327)) (node (lf 88521223397525) (lf 12027628456416746422278) (lf 8523800679) (lf 131952938975276)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 3326221) (lf 16107823216)) (node (lf 16040468655) (lf 123710025113761) (lf 3244363) (lf 16040468655))) (node (node (lf 5436219409) (lf 69823216705583) (lf 131957302051020) (lf 426008)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 1711436586065690716) (lf 105565599039546)) (node (lf 10920940892388331929608) (lf 15101272265) (lf 3490077) (lf 139653412798566)) (node (lf 35737416605713) (lf 1603338648525766692) (lf 3244383) (lf 35737416605713)))) (node (node (node (lf 13221568645) (lf 132503030833297) (lf 62129454243913) (lf 3539303)) (node (lf 46731190542357) (lf 1441187619047604256) (lf 1974385) (lf 10469670940)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 140203706269886) (lf 139650862661696)) (node (lf 11068532859376786292772) (lf 53332555767837) (lf 3375413) (lf 11068532859376786292772))) (node (node (lf 79791760605864921497911300) (lf 1564857) (lf 15638012073) (lf 3219847)) (node (lf 1269787) (lf 1614019) (lf 9445818463007429755056) (lf 123156577386536)) (node (lf 29140078338053) (lf 53331750395977) (lf 3285391) (lf 123158724870216)) (node (lf 1433647) (lf 15101321435) (lf 3547567) (lf 1433647))) (node (node (lf 385041) (lf 106115557187757) (lf 8389533805) (lf 12482723847)) (node (lf 6936696433977169445004) (lf 1646665) (lf 1908953) (lf 12885426228)) (node (lf 15503532199) (lf 51132995625029) (lf 3260687) (lf 17047347326)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 3244369) (lf 16040583343))) (node (node (lf 11879456905) (lf 12953575611) (lf 69826572574827) (lf 1597464)) (node (lf 35736342732825) (lf 1925325) (lf 1711436586065690716) (lf 13893058618)) (node (lf 8560118009301034123428) (lf 1794139) (lf 3277089) (lf 8560118009301034123428)) (node (lf 62126769446953) (lf 61029808136231) (lf 3375457) (lf 62126769446953))))) (node (node (node (node (lf 1597573) (lf 97318524526761) (lf 131407277777095) (lf 3539297)) (node (lf 7674638256168252833928) (lf 140200686117039) (lf 110620845065368920025317422) (lf 15033171992)) (node (lf 53328528744465) (lf 1679437) (lf 14093884496544902529118) (lf 12483264570)) (node (lf 32438747504683) (lf 14967087323) (lf 3309863) (lf 32438747504683))) (node (node (lf 13221798021) (lf 3959857203) (lf 7047028777) (lf 3408241)) (node (lf 46731190509573) (lf 141300197744801) (lf 13577312605488510795824) (lf 139648446742556)) (node (lf 29139809902627) (lf 8707854109071898083468) (lf 141304358904001) (lf 15033172035)) (node (lf 130304007577771) (lf 68725718491165) (lf 3522869) (lf 130304007577771))) (node (node (lf 109960827576452) (lf 1515689) (lf 7449960547) (lf 3473789)) (node (lf 10404368998033204142098) (lf 4899512325) (lf 1007715) (lf 11543150636)) (node (lf 94569275629730) (lf 62128917192721) (lf 3482023) (lf 688207)) (node (lf 4228243499) (lf 53332689952801) (lf 3408201) (lf 4228243499))) (node (node (lf 2214731789) (lf 105565801250972) (lf 62129722466349) (lf 15435874311)) (node (lf 6375612447) (lf 12101532530700077006856) (lf 8523849851) (lf 1695796)) (node (lf 26940786663433) (lf 12544200348022960848916) (lf 3490073) (lf 17046683732)) (node (lf 62125695688749) (lf 811043) (lf 3424597) (lf 62125695688749)))) (node (node (node (lf 2483101701) (lf 132503030849705) (lf 127558852591782) (lf 3457381)) (node (lf 1220629) (lf 17114325167) (lf 132507192058031) (lf 17046683672)) (node (lf 106113677893777) (lf 6241755205) (lf 14093884494345342271550) (lf 12885549120)) (node (lf 10994736881380318601250) (lf 1810525) (lf 3522857) (lf 10994736881380318601250))) (node (node (lf 581639) (lf 3959840787) (lf 132506789404841) (lf 3539313)) (node (lf 1220740) (lf 9445602264933595480224) (lf 141303419363565) (lf 105564391079976)) (node (lf 3557072931) (lf 778319) (lf 141303419248833) (lf 1015875)) (node (lf 130304007577765) (lf 123160135155916) (lf 3350935) (lf 130304007577765))) (node (node (lf 9887797112474236461060) (lf 11585104751532957909018) (lf 130857723322538) (lf 3383707)) (node (lf 1286173) (lf 109964384813188) (lf 811059) (lf 13892943916)) (node (lf 56627600613411) (lf 132505178579089) (lf 3178765) (lf 15435874383)) (node (lf 7449600047) (lf 1585320401457250336) (lf 3539273) (lf 7449600047))) (node (node (lf 5435957257) (lf 69823350956091) (lf 68726792233005) (lf 10469212184)) (node (lf 1318945) (lf 8560262142083443753096) (lf 8523833451) (lf 16107044916)) (node (lf 10920940892388331929636) (lf 1777863) (lf 3277083) (lf 139653010145376)) (node (lf 35737416605737) (lf 7315431461) (lf 3359067) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 7584161895) (lf 3408231)) (node (lf 46731190509587) (lf 1441187619047604256) (lf 9372026984762365821102) (lf 102265050841116)) (node (lf 123156108116112) (lf 14027432133) (lf 140754603065534) (lf 126456722931776)) (node (lf 129205167038635) (lf 68725718605853) (lf 3457325) (lf 129205167038635))) (node (node (lf 40133852274697) (lf 1387137825643986964) (lf 16175145161) (lf 3252619)) (node (lf 153933305774088) (lf 581699) (lf 8892402629997261095088) (lf 11274936360)) (node (lf 29139809902597) (lf 1827023) (lf 3195139) (lf 13422420040)) (node (lf 8707709976289488486540) (lf 69825498701855) (lf 3473729) (lf 8707709976289488486540))) (node (node (lf 112711552868493) (lf 855787295844155546) (lf 8389501035) (lf 196615)) (node (lf 88521223397517) (lf 12027736546106338197510) (lf 2105577) (lf 11543740460)) (node (lf 11342766243) (lf 132506252353681) (lf 3162383) (lf 1015887)) (node (lf 11745452199) (lf 9445746397716005191888) (lf 3260747) (lf 11745452199))) (node (node (lf 9731940489) (lf 69823216705567) (lf 130307833036972) (lf 12482723864)) (node (lf 53328528793625) (lf 1695949) (lf 208915598884972) (lf 12482797626)) (node (lf 10920940892388331913224) (lf 1843417) (lf 3522845) (lf 16107143280)) (node (lf 62126769446957) (lf 1603340847549022244) (lf 3277151) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 106114751733905) (lf 62129454243881) (lf 3359083)) (node (lf 29138736029701) (lf 1441187619047604256) (lf 62129856946225) (lf 123155772080156)) (node (lf 11208532131) (lf 15906480325) (lf 17249067249) (lf 13422362691)) (node (lf 11068532859376786292748) (lf 68725987057741) (lf 3391797) (lf 11068532859376786292748))) (node (node (lf 92918464454789) (lf 1515687) (lf 1080992019110232232) (lf 3375485)) (node (lf 32437673631771) (lf 1630403) (lf 1007735) (lf 126455112319016)) (node (lf 3557138469) (lf 62128917192781) (lf 3293443) (lf 126457259802696)) (node (lf 3288719403) (lf 17114603743) (lf 3178821) (lf 3288719403))) (node (node (lf 9961593105864873607174) (lf 106115557187741) (lf 7584194637) (lf 13422362631)) (node (lf 8117414157133615939724) (lf 57729796874309) (lf 1908921) (lf 548916)) (node (lf 11745419427) (lf 46734814781461) (lf 3326223) (lf 15033172052)) (node (lf 8781505959783715651750) (lf 9445746397715736690848) (lf 3260753) (lf 8781505959783715651750))) (node (node (lf 14026940553) (lf 106115691405487) (lf 69826572574823) (lf 13422362648)) (node (lf 53328528777241) (lf 1794255) (lf 208915598770268) (lf 12482936890)) (node (lf 8560118005452542083208) (lf 6376104027) (lf 3359011) (lf 8560118005452542083208)) (node (lf 62125695639569) (lf 65427854647335) (lf 3408225) (lf 62125695639569))))) (node (node (node (node (lf 1597603) (lf 106114751783085) (lf 131407277777063) (lf 3375461)) (node (lf 1812111379) (lf 12819325103) (lf 132507192090855) (lf 15435874328)) (node (lf 53330676293657) (lf 5436448837) (lf 14093884496544902529086) (lf 139650460008506)) (node (lf 32438613270563) (lf 14832853147) (lf 3408169) (lf 32438613270563))) (node (node (lf 7231862348606289805445) (lf 3557187619) (lf 62129453998121) (lf 3441009)) (node (lf 46732801187861) (lf 7121298999747529801888) (lf 13577312605488242360368) (lf 94569274638376)) (node (lf 2751766563) (lf 1695823) (lf 17248952545) (lf 15033983072)) (node (lf 103915460059301) (lf 105180088500219139439820828) (lf 3359035) (lf 103915460059301))) (node (node (lf 24740957921293) (lf 12953526441) (lf 109412288176133265261609002) (lf 3506557)) (node (lf 10404369013426501148690) (lf 5704884293) (lf 1007699) (lf 102266124582956)) (node (lf 92370051022980) (lf 101553310987325458780586000) (lf 3514795) (lf 1695828)) (node (lf 7449468971) (lf 53332555735073) (lf 3424585) (lf 7449468971))) (node (node (lf 5435957261) (lf 1564735) (lf 8389501005) (lf 16107044871)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 8389615723) (lf 688180)) (node (lf 57727649128487) (lf 1531274456545656852) (lf 3522841) (lf 126458870415456)) (node (lf 35737416622121) (lf 7181492323) (lf 3473749) (lf 35737416622121)))) (node (node (node (lf 2483134469) (lf 132504104607919) (lf 1071984270166769830) (lf 3506533)) (node (lf 29138736029715) (lf 1144019871287689390) (lf 140203907735727) (lf 92369446043676)) (node (lf 123705863938193) (lf 7315497029) (lf 115457101795695841518534718) (lf 13893107776)) (node (lf 96218878664867) (lf 53332555817045) (lf 3195179) (lf 96218878664867))) (node (node (lf 1122313) (lf 169328347856932) (lf 15638257865) (lf 3359091)) (node (lf 18143619751945) (lf 9445602264933327044768) (lf 141303419363505) (lf 11274838056)) (node (lf 29140078370853) (lf 909391) (lf 1157564758318907584) (lf 1597564)) (node (lf 6936768500368374268044) (lf 121510666272924) (lf 3375425) (lf 6936768500368374268044))) (node (node (lf 9887797121270329483268) (lf 105015911211163) (lf 1941613) (lf 3408255)) (node (lf 10478164982626875818004) (lf 112163408068740) (lf 679987) (lf 11543412780)) (node (lf 56628003282983) (lf 132506252353737) (lf 3195149) (lf 15436734566)) (node (lf 11879702695) (lf 1585320401323032608) (lf 3162443) (lf 11879702695))) (node (node (lf 3288604689) (lf 69823350956079) (lf 132507057873069) (lf 11274616856)) (node (lf 18144022470681) (lf 745549) (lf 8523833435) (lf 1015860)) (node (lf 89464347790445215167578120) (lf 1827015) (lf 3326235) (lf 131956831289446)) (node (lf 26941055115281) (lf 1603340847951921220) (lf 3244381) (lf 26941055115281)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 7047274569) (lf 3457383)) (node (lf 46732801122323) (lf 175926223028272) (lf 9372026984762097385646) (lf 105563585773596)) (node (lf 2617548835) (lf 14832771277) (lf 140754602934462) (lf 131954281152576)) (node (lf 1417261) (lf 53332555767885) (lf 3522861) (lf 1417261))) (node (node (lf 40134926016521) (lf 169328347742228) (lf 16175145129) (lf 3449251)) (node (lf 153933775577096) (lf 680003) (lf 9445818464107209818288) (lf 13892911144)) (node (lf 3557105701) (lf 1958095) (lf 3227907) (lf 13893173320)) (node (lf 8707709974640019669132) (lf 12913153249393756454942) (lf 3506497) (lf 8707709974640019669132))) (node (node (lf 95118293049477) (lf 103366643761306) (lf 7315742765) (lf 11274616839)) (node (lf 121506840682651) (lf 15503794375) (lf 2105561) (lf 139649520484396)) (node (lf 127004935774371) (lf 6107603027) (lf 3211535) (lf 1695868)) (node (lf 16040452267) (lf 8302034753247350751392) (lf 3342667) (lf 16040452267))) (node (node (lf 10805715085) (lf 11732417495893935505438) (lf 1957999) (lf 12885426200)) (node (lf 53330676293663) (lf 1679555) (lf 208915598884956) (lf 109963645616186)) (node (lf 128104984289447) (lf 1777865) (lf 3178785) (lf 139654083887216)) (node (lf 62125695672337) (lf 1603340847951675428) (lf 3318163) (lf 62125695672337)))) (node (node (node (lf 13221601413) (lf 132504104607913) (lf 57731273269289) (lf 3211631)) (node (lf 46730922074117) (lf 175926222913568) (lf 13577312605488510992464) (lf 126454307012636)) (node (lf 11476983971) (lf 13758931085) (lf 17249067233) (lf 1695811)) (node (lf 11068532857727317475340) (lf 68725987057693) (lf 3424565) (lf 11068532857727317475340))) (node (node (lf 110510650499205) (lf 12752191654) (lf 1925227) (lf 3391869)) (node (lf 32437539397651) (lf 1613893) (lf 974947) (lf 131952670539816)) (node (lf 3557072901) (lf 62127843418129) (lf 3326211) (lf 131954818023496)) (node (lf 3288719399) (lf 17114587355) (lf 3211591) (lf 3288719399))) (node (node (lf 1433745) (lf 103916399599773) (lf 7584194605) (lf 1695751)) (node (lf 8117414157133615890572) (lf 12101532530700077023300) (lf 1777849) (lf 1597492)) (node (lf 15503515811) (lf 1531274456545771588) (lf 3408153) (lf 15435874388)) (node (lf 1450033) (lf 9445746396616225063072) (lf 3342673) (lf 1450033))) (node (node (lf 11879587985) (lf 140200686117051) (lf 69826572574767) (lf 647192)) (node (lf 35736342732817) (lf 1925327) (lf 2089087) (lf 123157785346106)) (node (lf 8560118009301034123400) (lf 6241869907) (lf 3457315) (lf 8560118009301034123400)) (node (lf 62126769446929) (lf 108203214782563847118798918) (lf 3440993) (lf 62126769446929))))))
set_option maxRecDepth 524288 in
private def p2281643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc24285d10c76187a495c3b106e124a62af80b2917322e4118432386420c8c0da492789ee24963d78236916b22d427b492384be24860ca8250923f04dc337491d891e145248dc20504260182104c21b041201822bbc05d0aaa18e42bb48e9814e23a248cc4e509ed21a6434805c8ab718842ad490b86420eb2481c90312150b3e15d82ce855b096c13f82ac922f122423784b6922b08cc2c5816c9227132c1ae83f292230cdc199840e921f242411f490d82b208fa2cfc4e50b3d242e25c84bb064211241814861886621823e7c4770f9d24261408060920f231c2a1822e920b0ef41b8490385760af417349018c8613da47fc0a70cd923f63d982aa91f708743ff48f9851a01821d7c2fb075d23de19b8331097123d625f83f091e7097412948f189ee131c1af48ef843a0182476c301075923ae26184c111a923a62cf82309097122c289459f8b3e212c27b48e78512145a472c141032606ba0abc14102ae064c09048e384422386020817e91bf089411a442b891610ac20548dd8c8613ca46dc4e50a1114c631c8531000123660ad840b0a2208fa2a5c6350a95235e24584088a8f0b0c2a348d58462234e3e1836091a314bc27148cf89d623361cf84f68baf175c17947c5826e108c0ba459d81420e6405c87c50b3918263208608919717a427b48c984f608fa463c4c9099a13ec462c60d07e1230e40583ee918311e43c548bf87320d8245ec43506f2138a44bc4c706c1178e16188968b3b16742f188bb846622e62678360900705242c5c8030b1522de27d88b58bd20d82459c4f50faa12a2458c2a7115f085c1038060840308043c1c78300b922b630683ee902b03f41e7480989e6183640a860c8acb20242b2456788b613d22b0c6370ac115262a485668aaf155c02e47c78f8e02e2455c3e107fd22a63c982348a8b15142c548a7829608fa452c05d0bb218e42aa48a382b608fa450c58902e91e6604d88808b131e642c4489f86820f3a2e9c5d305e522763ec888491371f142f1489987ee1fec2c3489787c20fba44ac2c308420fda449c02f02e92246050888f820e02ca441c14b11052236053888b87362212444c3f309960d8a443c3750ed9221616183669107099c11f488181fa21fe01c80b890fb02841b145f1887212ea0aac155047d04c609881748bab17c429dc2f30a76175243dc059037121e6301856490ef1e642b045438b3e16842a185450c86183443ac4fb098a0fc2439c2250f7121c613087b5056118fe3d182968c13182431f886f87e2131427a47e78992130c3f3486d820e1f7c27a4149814208da0a2c14500060522435c05d04f221a62ad86210b55219e03f806090cb0eec1b8486381da0a62106c20d00c1218616b87cc90bf0b5c204485d82b6102a42dc223041e018242cc2d706e1173e03f81d300c114ce29985cf05e5215e1f083f090ab07fc429c3450951214627284f4909f089411a884d8f5e13d2425c6370c852126224849503b6075c1284445888211141f7450d814208c426783628a17143425e850a908f13c4125484589861324284484380a620f2420c4c509920fcc40cc793045d151e1cc8547046a132426784f706ca17a632185e58c6e17922a3c59f0b46150c2a386430bd2206241fc4c909ed20f60308835832220d241dc35707260d9241cc47d093d20de2e882f2906b0a1c12845738a8e15ca419c28b00c120c61de8516905f0b5c375482d8326095a415c27d00c10a6e133829a90531f4c31e4827850a01823f1c399079d184e3f18612904b1f0c1b148238fde0a7a2b8c6410ae1208614f87ef046d207e10a8180903b139423484f4903713ac27b481986ca205e26384f69003068440084f4902b18ac32248138b4a08ca408c2830a29203e15d82bd05d120363c983f29017183431585e69013180c323480783a20182402c20b02b205fa401c5450b4115d62a48574900319142cac62b0b291ffe10580608ffb18943fdc6410c110c5617582e9062a0b3a3fcc39f01a11fde1d184fa8feb0b5c20645698c7615a23f9c59f0c6e164a3ecc3cf0fb2178a3f8c7f10422085438b47f18d92087c36947ef8f0a16c22c7c63b0b1d1c8e39180088fdb1d1c03047eb869e0f7a305c6370c151fa63ae851f0ec91f9e32582968fcb14143e985fa8fc7193431147e180ba0bcc2ab863b0ba11f7e3d1829e8c03180c30047dd87961f6e31f87d98c8217f23ebc5b1053d1f563d086248f971f4c311464b8a0e1f2c32547d38c9a192a3e8c0fb053d1f3e1d885048f9b056c20647cb8c9a16ba2d2c5490b491f2605a87c78b3a1f16320855e8f871eb42d147c1874613da3dfc123030118be31784d08f7b014c0dc455d8b82150602e85410ab91eee1cf83ca8f7304bc11747b7827a08ba3dac10d00c11ece08980608f63089427d82310f5f1e2432147ad8a8e17a23d5c22504611e9e08387a68f531e8c14c47a785321e9627b87a38b621e86320863e8f3f181c3cec64d0c251e6e03e84ba8f3318dc2d947978002017429a863b0aad14e600085378a7214da3cac3f10f2716843c8c62b0c191e3e112822e8b7315242dc478d8c82178a3c5c00105e614dc31a85d2875f0c041d747898a86167a3c3c4eb09e91e16320859c8f07155431c85988f03097c12781b48eff043c030442d885a056c0bf477d85860d7a3bdc1f5052d) (ReplayFast.packedGroup 6 0xcf41cb83c8933b0d841868362932b15244ca45818b02054a4cdc2b705660d8a4ccc0f304d60a624cbc1e704d20a5a399c0f30165156e2ad8732932b00cc05a498981c603942844981865e0cb4282497189e20ed44c4496f824e0f94489856a928b13c4139847f0a0d1fae4c783f7058e16ea1e2c6b7078916b6050896e878b001400385ac82d71d8c3458705078a1bbc3ba80a113021c643d585a310f225143ba80a112e20b6c1bb816b0fd61daa0b5c13701421eac3c285b10b421e442d186010f5a21e43aa8669020e24f44b9896f053202e40f3877904ce09ac0b585410a2e22242ef83b1058e0d241e64943814204dc4a149718a3a149c3bc89710ed5260605082430a5224b42d185a10f5a1e4409b89430e8225de21a890f86ee138a44ec3750ed50f661a0889c878b1c1434587630dde02841e2890f0e3207ec3d589730b421e1408385450b620a5c13683d8928b26043a043d98ef21dac09b84270e820de41ec490f844a1a2c0508243121e1de414182af03be04dc21188a71229243e121892d0b421e442d187ad0b361f4c050890f03be07a40fe82af04ce253c3b88137132a250c3a08379085e138a487c92d0b42151411280a1128a1dac1218757026e108c21389150e82052c1bc83df06a2243a4a2c3c3044a02842d185a110f21eb42a28791127a1f1409b8423132a00e444489150e820afc0a789450ee10f1634587630dde028438283c50ef2148428f87190ed607ec0838972878b1a2c3b186ef01421c141e2871903f61eac1368976878b1c14377868b0ec614ac1e281e903fa26563b5822501421d543968669026e108c11985a30b4221e43d68791131a22244c782c70bae25fc2a043c58e0a1bbc34587630a561dac11280a10eaa1cb43348137132a08cc22e85a30f5a26341e24995826e108c11989150b4616843d687910b922634444898f07e2128416385d307c20f9423f89938b06054a4c8c47d09a61412056c0ad01bd263e22883e307e10f1611985a310f224f42d085c90b361f4c21189151316175c1e280b2931b0d5c1c78360878b03d42a081c908fe129c1e2850a931711ec22884a0931309d428449878f9612824c2c7ef045d20de002883693070fcc308860f0b4a1eb411984cf10f9260601c80b492ff03d4059497d848622bc158497b885e0f8438046038e1e180a4bcc703086a1bda4b7c7ab04da25ba4bbc7ef052d25d601480b492e7208c3d5497184da1eac083896f8fde0a624b6c5a312d721e40594969825e20824b3c26f04e214f24b2c2330b4621e4447496387c210641f8495d869214cc2ec479981360e6c4ae879892c31fec2e2495f8f220fca4aec55f0f1a2212479c6e511e5256e09983f092b3041c07d869c92af1ff42504955859a0dc24a9c09b07360d824a8c5b30ac2223a4a7c4f1128d253611e840c9297102420681d90929252616183f2928f134c23e85068b8f171c313494586ee10bc16b82e9005e10340a58170928710941618888928310bc205493f87660ed43f0493d8066041405c44278072109c0ba404783de011c0d0490386b20d82479c007000a17da301c007000a180a43bc2d7085e1022427c0a1046120f62be8562906f001c39147338bea0eda397c1850f2d1576195855d05a91c9e43b80b88e1304cc0ba46df8d6a1abc3cb46b184be014c0d7467b83d6114c3f0464d84be1ef2320c28904b106ae0d581a9004d18ee06488f28c73089c11485388c6f0a241284635807a0212319c3e50ad518c622d86be8c571d1c0c98195000a1c8a314c53908ce174a0a3c1b5035e11bc0038005028d188612f883c895b13ac427430383b612b216cc33305b10b5619582d485a70cac16942d5856a0b52169c2b505a5001e0038302800b001418140098e4e002230ec72f0011185e33d80088c071c2400445f78dbe00222f6c733001116b63588008857b0af400442f785ee002229fc5ad0a7d15be2d6856e8aa716b42a940018bee00022eec6210bb9160e31a85828b7718ec41b45358c7614d22a7c63b0a9d017631c805c8b1b16ec2c645978b76165a2e3c6370b8d156632085588b97180c2e545558c5615522e4c62b0c5115fe31586168afb18ac2e444478c9a111a1c1c64d0705046e326811a89a318cc26845598c621342223c61d088d0e0e2f68382823715f408d45558afe046a02ec55500b914f62ac805c800314f4000453f8a7e0002256c511089212b424a484991ee240a179c32f05e5210e12f8842901f0cdc4244315901e0c52479c27b11e5238e21c88e2900b090440241538056054a0a8c02b02a10d26194834887730cb41dc43b7865a0eda165c2b3059500ee014803a85ab00b416a42d3805a0b4a1a3c329068d22f6144851a90cf149c45e45cf866e173a249c33510cd0f0619b8492859b0cd41e042bb85760b32248c3370921125619b8494892f0cdc24b4499866e126216cc2bd05b124ee1418525055d24e623e893787c2100249ac89709ed0f661de83d8926709ec153455b8ab60172474c3a311d124c61148227026a14e2434c507094207a4434492f826e08ca434c505094203ac0fe827790d209da496c0a10f5514d629a80008b53206c05d8649049a16ec2d44807849a166c2d3c64d0b4d18be03f88068c3f13341f845d1863202122b5c64d0c5d14de0c98250890b000429b856a85e7)) (q (ReplayFast.packedGroup 6 0x2a1627384f4950711fc23d87e08fbb1f7427b4a818fa6236a3edc7db09ed1eee07e87ba881f10c420745118a22076c1474a7f93de11544284a7d8732028453dc4f712d6191a507ca0f05c929e622d8421116529de1188931046d29d61c989ee9007200c4c14a738fb613f23f1c45b0682178c3f186010c1d22ae20a84d308fa22aa49cc415127129c614f84a902060d1a537c967053129b63c2823694d71b6451ec0a10ce90a6e1bc83e103f6104c14d860b14550a6e2d986430c4e1284254847708fa0ce4383851f09fa0e341ef851501da0a6a363c6fd091b0e6427e41cf871a0de41a7856f07aa0ec40e7869507461bf20e7c6fb0efe123425c820d041218bc0e786ab0d8e102c380841914d6139451e4a6b87c2289a246c477091a123c380870709ca134c2828a698c9e1e844284a67889e116c381834f086a15bc532c4b10b9e12ea268c4d10ad616942f0863d046a0d941f684fa94c722bc1544a6186820f32526ca4d1381297e4a384c507fd297602e854d8a9a013252dc36d0819296616f83ff0f3a170a52bc2c50c712956277850494a71c0420982d11155294626583f4949f12ec25881d30931220604c888092c704dc4b14a4d8fde08c2525c45f094129262a480b6948f00e405b46138c260ffa3ffca4512121ffc1544a45821a08741584a4383e2109a520c7ef109d25ee209889507e225ec37b4a3f827a08da51ec5150e0d220e0508882934b03ec4d28360946f15ac2cd498383f6109a450c8a1053d13e627c87d50949096612c825104ba032a47ec0f70531222604e8821053e0034393449d827e08ca110c5370c390836110820c87b3104c3aa872d0cd2026c1ec89830eea1274360843b08621d043b882d907c20b0c1ba8a3714721de451d83b1048a1bbc47e8719147a1e343fd836306ce22241f7837f025a04fc4e34a3d89a618543278401029608fc133827b0a1e13c438248fd813603ec47e4a3b86ea0dc251cc375120928de23e89050ef123f649488c18f0a1e34286449d89aa026c209849d0ee210bc3a082c30dde220e09b88c1099a132c4128232893b058c4c1877507b2104c1fc843d0136127412186ef0e3204dc07d896d0291153e06780d101ce013c2a78556893b026c3778137093a1c6407d81fb029216843c485450b6605b44418294893b0de4377813707c21d5c11b859b0b421e743e9879107e2117c36a88fd0e0a089424e826705060a0448487790f660d4423e84d309e2143c1d883dc893b1d5c11f814b122a077c24e82af08021ecc26981d910221de247ec27b04b620d447e4a3587e628ce3c981489307104c2148437086a1dc4360874107c20b0c04d86ef118304dc4c143d98ed60e6c07e809b11821b0421b843b0eea0f643a048c188261dac3cc8741086a1dd4217877101fa026c46089a512a523061f087550e5a19a4260835706b225ac30c860f11820fcc1f78139024e1174228878a91830f8416482c711820b4c2df8535024e1faa460c40307fe053446049a5934a17aa4fec45713f928c624783bd0f660f723efc7df09f928be217870107c2116c2098a2b145b1e4432284fc94570fc409b86d8945321443ea84a093d3116c09b81490b421e143c485c90b62190c4f44a27943e11a4512c7910c8a13d250ec4f50faa127a501c45b026e25be27a87af045d244e1cc84f70c86182c2f2863d058610944428a1d14020d7c2338455099e13041ac89130bae25bc09c853e93ef026c1d18a0313ed288e4968a218f5e206a50fc46912b52876161842514370fbc265835e8adf149c1a7837907bd0316125824d088603142b785d69433026c07d887e94030d5c1c98a0109ed285e23181f111651f963f283c8942b1b44130869c94271a4c13086c494230e6450184f2941f15f42f347d183f61f42506c9f70fb62832077c0bd01de033a506c34101fa1f8a503c399140d282e16b8409081a25540ec830109292826370842f0dd51e9e1cc87a6940f13ac08381fb0fbe13da502c4770961280e32185e506cd280632185e506bd27863a489e093ff0b5c39d47bd842e1ef24f7c9df13dd27f61f1895a93f70ef438340e184d6038414c422d845a0d642ac49f98396070c0b649f789d61f02070c0e1049927d60e182f293e7054c0b849f18ba60f9429c49ef93da1f840798271053127b60f3826f052d27ae0af840a93d307ec25089df09ea13f414f829709ce13a41d080f3039a1f824f3c7fb0f1a0b2409c8888836307e43f0418f831e06c24f2c45509e9278e1ab835e93c3198c39287e093bf07e44eec103053d276e23d85068bab17541d349d98742118427949d786520cb41e442b7856e0acc1af49b987ca26e24cdc97513361f8223cc47907fd04c6018813093ab040c29e49d3806602da4e8c2d30805273e018813902e927360ba811702e505a60b480b69397041c14f49c980b20c923f5c98f0fd611742dd49c788ba11441f685d70a7e0d644e2c09106c52296452834693871d5c00380050c3927060838298937f07ec14b48378e8e20da4dec137029107be0f78174937718e42e949b9824e0fc24d8c227045204d44d849b7814226d62d289b3826e08da4d8c53912cd26be2dc8296935b0e3c1e549ab805202da4d4c329065e129a4d3c309060e0d9a4d2c5490165268e0f484a70952072c1f6816c93430ca419683cc933f) (q (ReplayFast.packedGroup 6 0x120c283497b89ca116c4bd4ac188760de45294abf88b628a255ec31d059d2aee22d8a6b154d2ae612e87b5054d12b625688de956f1c642948774956b283438d851d0e2d2ace293852b0e2d2ac63b785290e292abe13d82a8955b0a0c11f82af02b21ed2555c28512392aa621d8521121d2a9e22d8aa2954b0ed42844aa387c210541f848ff91fe08d2446c45b09ca2232550c4d312712a7621d890e941b14842948776926b1c4c294876891c71c442948760911b13cc3e6c4d30f9921fe19b83350a25200e22484988f9b11f43cbc63d0f3a1a461f0841508010a4e0208180837b0424149824b023206f43cb465b820e21fa2a3c39909ed0f4616b885f06e210344a5833703b20f4417d806105d60b9c01f82ce895b168c3c487ad0c8624d2181c6bb04cb109432d42498862056c488840b047e076c030817d024609220bec17b00f605f2124c43102b61f3411f840b03b62444030836d09c62364133824902ee09ec132821302ae05ec0bf8019057909961328303092a149c25788e302fe00bc256866d0d3a1a6c34b86a50d4613943d344ad895a1ba437886c50dce19cc37086ef08d20b0c04d84e5142112b654f84ad0a8e03f43e345478d0619f42a3868a895b1a14401871286070c0422582a38196095a124c24902b608fc218840b03b6244403088d906061444295852905420a8c24a817f0896010403a81b5095a2a7444682250d21223637386ef0ce61b8450686ec8d232a7c11a85a30f121eb432188cf0ec622343a044ad8cda1a6c34986a10d221a8c05084ac953f029c04c8682953b1a14368876b0dd21da404c84ad88be12b2466c4e511992a6e292828305512a6609b8229011e08ca4f2c4e713c92a5e1b189c789960fba1f6c3ed138e0d5c1b149f187c627c24bcc8c5103916f61ca89788a63169411b42cb8a6216f41654a9583820f3c1e5807301d614f20dfc1c3037e1002049c09304612a4e11784cd07e52a460968538951f04dc1fb4a7d891629f2546c21510f512a6035806d09512a2614185cf8556173c1544a7d877a148c2894a6783be05fa22cc4e708b213d2531c43108760b621dcc5f50771124e10e820b048e148441382ab0926145a4bdc41512f5205e3d0878d0732205c45f467b83fe118433d4a53848e14ac2714a2f857e00bc1744a2b820e0e161cc83ca80370de4293834f05ce0bac00d804300f201ec2b783dd070a21224fdc455024e1e2a4c3c9870a0d27a61c987e08b8f12a42e382e492f7251c23e898692f313a427b494389ee13d418983910ba5210621281370586210448948d383f2042414f417782ee1b62203c2831022101c11f48578132200e07d87c78f8e08da383c237045e1c0e04e86388df3155c29e85350def18e404782308deb116c09b87c50b0e1e143fd861f8c3e08ba379c45b026e215a0bbc1770df919d6086890914c50d7621887cc82ef19d40bb870506ba1aae05086ab0c92190c2d285e511711aae050883f09ee213c26388d286bb0e641ae465b8586220a1aec3750dfd0a6e14181cf86d6145a0bbc35d0e0a196c37a86f902ee091412186ab0de619d414d81370292168c2d087ad0f22250c37b86c70e06073c38347e3847620c2383c1490f12190c2d187ad01421c1438387e303be20820e7c705071a0e6437f8a67039d1f8e27e84f7089e131c25d88bf069e1bfa383c70501da041c37f856f069e0e341ee84f709ca27ea363c42313d10a6e0bb867504861bcc12286ab05361c042098705026e0f840a485a30b421eb43c883f11286116c4bc429b885210bc38186f7026e200a0bbc35d0e0a138c2098177085210c421787030d561bdc22d82c3116d05de529870102ee0d7427187050e06116c38386ab087a04dc14d897b0dfe182c32186c68e0f1c141ae845b0e02138c209843b0dee0b642f1860b0c861b1c42886ff120a1c1a0bbc35d09c6104c38286f314561c1c1418811106208fc37f840707321c045298703145e10ec0bb86f7055e03b43f14a2f8e061c143558a2f087928ae1ae84e30e0a28ac21484310e061aac22d813712f629ae3058a3d8c862142515c35d09c6104c382870107c2294c381845b147a181c51585e30d5610ec37b4a5386ba138c20984370d5610d437b82c3110619d251ec7d30f3a1c04269870509ca11f42828a5312550d7638284d709aa1bf436c835d0de61484294852b0e061bfc22d8399151218f432186450f3a17942e487030e0e28f41b38885057e1bdc50587011156105441c82d106720b9a1aec7050dfa0d7438185270dfe147436c870709ca19d40838a7c86bb1c1436c86fd08b60d7437b842114d6190c36388510dfe147c3834a6b8586179430583ef099621f433a48b7826e0fdc4208a2486bb1c1422d849b05221b6437e84d509ae136416d88b707861b1c46886490b4a0d743558a6b13650d76321860b0c921694382845b0db21bf426a84d911b21c0420a83e107de2a34267835d04612a3632185e50e0a0e6451e8360916f1c1436c86fd0dfe147c383865b0dea1be445b867494e3108c09b816c916f116c42886450b92190c2f286490b4a16e431e84e501420524427813f025a04f426684cf045218e443e88b7133a14fc2c885db07d60e4c53885d703d611ec0c58446904b209411b4a8b84de09c43f04a8989fa1c12542c45315092a1e0f5867b0fc2) (ReplayFast.packedGroup 6 0x1c5c3bb81d308ee2d544908267052e1f9c4c241d393d610bc5a8414f9086064c416825f029e2c1410481b4829f097c0c9884303a606bc08e814f11cb090c464414f829e064c12f884303a61bbc47286c10eea113c38c81fb160e1dc431b8b0f0ef12c1e0a7819304be210c0e981af0dde047447286c10ec618dc407840b085e2c1a587c423164a258a0e9c25f1086053c22781ad1696077c3ba86ef0846064c09b8b4f0b0e1fec4b18b48829f097c0c98843036a1dd4587877103a6053c317c2670a6d06de3ce87d311562644168892a829f064c12f8843036a077c4578719029e16bc14b414f84be210c0c981b7036a20b40a086c10c6e1de4269847d0e5a19a43ce87d30d22251c285814f09da0ec41288621089a18bc0318083000e0c1449f876b06ea0eac1eb41d383a6125e31b8496961f097c4218193036e047458787f5885e1fd2587c25f1086064c0db81410d822c3c3774b5583a612525a9c67704ca1c2a5a8c68904ca1cfa5a7c16d029604825a6c99312cd2d2e5a286c096931dc40af8120968f1c6c304c423137e18242d847a58eee13943d28296968b246c4724b438d7e04dc3764b4196821c6c59d86f090eb1fec3d08874968313944a3864f0ff62a9a59fc6c10d7e1b0c55d86bc967b1afc361897b0d792cee4df85b10ff61bca59cc6ed03f61aa259bc6bb03f61da20a3c1b508e2051a59acb350832108c3b74b358d7e105435e4b338f2608da598c423084a1cfa44cc7170cee1c2c38c86ad084a116c44c8426965f147c36b4b2d8e36147c3894b2b8d0a147c34648ed85f623b241fc7850f4220fc11840a3814618e2416c25f019220b2035c06b0171082e050849d041608ca594c0a106c1279e04f89e6964f0244481427d84fe094212ac27d04a92c9623e8956964704ec31c4b2188d204cc4004b1f80ae06e258ec509039a141258dc4690586286a58cc78d11752c5e0c881ae962703241294a8193822a042d740e7962e04dc08387210e8a198426484eb09ce13a411786fd0b461e242b985b30c86272c4ef81df03ce07ec0f687610d9e039c3f08467073a13f2073c26701ce2c6434d825f1246094412980c9106e2c4c238887a9627064c589872296330e7c54f80ce962706443f68195162620da58bc13704ce1c843a387450cc21c0c2d889cb13be077c0f381fb03da1d843678b170f12190c4f284f509ee113c233839f07221a6c3f0826b0dfa097c129862104a2032432681930c562c4c3914b17826e099c3a382370f1e2a7c37e869b04be094c31082510192064c315872308e221ec589c34d00312b8e27289e510a213dc23383910fc1238e21489eb09161d940af840d0246126c39087450cc2238c29387630eba139458986b90d061b9c08387030abe0b5c52387388e071e143d08237045e1c0c5714b1580a606d2589c5270eba10a44f5849b0ec6238c2458765048a05540a082670d9e207432486830b722702588c135024a14e22bbc57702151c26212870894db1bbc53684370d8210d4587c741161b1a2c585c2650ec529b627186ef0ec629b4122823d0d821a2c13287410fea09943a080a1026e1dc4584c8930b4208da449c41907c204dc2a2879112c60fcc22782bf09760bb40ef889294db1d8c37784e3048a1b0409b8b07069e1dac34580a104861c644478a6d0abd2c1e3a082650d152c16238846f13852c0e0ca846f090e11321c5c0c90715068e02f81a2955b090455649a58136269237ac4230de928c619b8a3090bb10c442e4869930221a2543c1ff150d0f461b983d0952b268454a4a318a5a28c24d1c423134528b620b8a2c8ceb098433a4a83865e2a0a49fc32d127d23be12088ee8fff09043ff46f3883a1bca165c2b30595088612f82208dbf195c36f404584820112546c4711519006e21a801a940313a450045e3882e178a555c525155509261228248960310a446b47bd84c21ef22aec02d0ab924d6559893495ff0a5c14f8269021214f223cc35706b214fc23c411f823e058223cc5c10bae0b4c23c49a587462692149c2930ed92bf62c5822e95f715ac3034af9956a2bde21b84e295eb10dc29384e294470b1409f83f292db25b449643d58732288a149c779034f0e6435541a387820b641a883dd07aa043c1d7405187c2105c1f8401980a2009400c81a7034606a41298085064a035c065421d843a0a4a402c0a107db0b0c1b1420b825a0fb2022c80502b2082c022801902f52bce22f8aef0ffa20e2022c05f008a2012578c159050e08fa507ca0f06bd282e217837714152bbe09e845f15452bb601e818095d70aa4155820b0f691f6607e839b0fb22ba604d888a95cf20a44a74ae5882e0f844a44ae393ca250a570c36d06b92b7e272850495bb10dc56dc29b09c52b661ba84e28f3f1e7c1ff4ad785121452142c2b105520a143da48a988be04f44548aa2836706cc1314a1b89f6190c2f2860b14352b5609e823495a710142894ad191ae122c567c3690a252b3625e84f495970a2415446138c26127a516c399145a178a478c78d0f4223c2539c34101fa0e7c53983ce851b0564146823e944b116c5128aa6959305ec00c817e958f084c01e814303012b161bc851f09c52b0e23188508a23056c2058511047d23be13d823f02b223bc55c47d588b60e6425087d509e51f3e16b885f0f9e0dc2241c4d304de)))) (q (q (ReplayFast.packedGroup 6 0x1b9439a865d0e721c7453a46e585ae006a35bc9190ea21cac33389ef07261d822c5c1e709a612fc261876b0ee2227432f877503f604dc34082330b1616843a085450f220b5c21784230f8a28bc1f9468181421d8a2c5c4c30466162c4c1465f8a4e29b2311ca6d0ee9176613287608a33130c57e817483cf04dc08381e7079b130c4c2829e861312f42618a0283cf079c08384c3045e168c3c486010b66270428083cb06120f320f3c1f903f6079c08384c3045e168c3c488790c0216cc4d589a1138209c4280805d079a17645238348896315242dc823f04ce02dc14e802f14cd11d6122840f95c2138a19bc5e30ffa127a17ac2f50ead0cd62c18966866704b437c433183fe2772193c10905ff07fc14f42f5864e0bd417f4327864e0cc438742f586660cd41b8874709ca0cdc17a83770e6e0f6e22d8898866f24443a743318eb6148423a432789621adc199833707b61b9417a86230df613ac22d84f50c9216e42078335066e0c9c3a5851f0a320cc41338862864f1b9417a86230df613ac22d84f50c7a169c11286490b72038432285c90b4a2894096813f082a1c7c32f832710aa1a044e581eb0df1103e31186fb0eb609b420746238c4624c4133875b12221d3c26982f508fa12c435b845b10a218f43ce8245114e1a42498c623081d244625886b702b610c4488440f8eb60bd422d84e505ea12c435b8333066e214431e87d3128e0f6e3a7815b081d0cc6198833507b60e3434086ab0e8d23de23084fc917b0c243f047d788c613d2051c0a3046d1d4e5888639012e08c2366c14b11c9188e19a8337117912c625886e489c30b0c22d835f096b17a427944b18d020ccc19a874706e20ddc132873687fb250c0478b1085fb139431186250fa61e84282837d09ed0bd634082fd0d6e0bd437242fd848a0bf217ac3fd0e1e1d4c25885270e96041c17a8331066e0bf427084b503be14743ad875709ca1c7c32f8327026e1c0c3eb44b185ea1d4c198833709621d4c21a8737086e1adc3a382650dc90ff612182fc85ff0bfc3a543fb92c20b8217fc333066a28ea17ec753066e0cc417a82fd0e1e14a425884370d6e12dc10c86cd026610a43a783e1086a1cdc0ef84130d0200e43a382c307e6181c308860f0fa616342e5816f05c2052c1fe83fb05fe23943ad823f0df6099c278850685fb0bd43a98331066e23dc21b84b50962077c10a85270a3a1b343ab874b0eb611a427282fc91ef1d5c35b86e511ee1d4c19b833105ea12c421a87370e8e099434048f78ea6149c3a58747034e1a02476c931029121fe0978236905b1104407c3b70a0914960a18b1e85ff0cd419b82fe892f03b40594475866a0cdc41642ff8a4a20b217ec86d0d010bd617f82f508ea203c3a9833305fa0cdc582887f092e1d3a43fc44f10fe1b9244cc3991012178a43fc44d0eb6147443f486f84da0a62407c7530d6e203c10a843711ee0ccc19a84d706e120b61418518903307cc3f0480f85fe0bd423a47a590320fc2317c1ed025e066a24bc42908111246122817a882304dc40c8962860b117c577841512ad0bee12e8a4510562baa056caf100c101d647680750159057e44a84210c16189c1a0849e82430a5c3d1881c8007048412f81931086057c0a7862f000507765928aa283a71d843768689034e1da20a7c20908e206d2001c25f1086064c5a2863702be0c1417d814f0922000c12f81d303ba113c0da81df08221c5438d897b0e2d104622d87510cce1cac3b086ed0f4a11541c985d3052e16c43c2822f046e02a431c41d384be048c5a181af03be10440e9880e83bb2cfc0ee86090ede1ddc376844d94d6258a001c27b0005077638a8b410e2d000e0c9825f108622bc0d7811d02be0c8c00181dd0f6a02b2208c1df04122cf20afc25f105a064c42180070a6e057c0da844d04120744090849682bf097c4218b450822057c4f586ac82bf210c0c9841102be203e12f8123035e22bc09b86da82bf203c208825f0a6e099c0a7819313d604840af8714901f1044416800708de097c29b827b0e2d1046416800708de104412f884303262d1435f814f089e1bb4090876f12c618dc3058a3d0eed1046416800708de097c4218b450a6e053c20881210326203c0918637167d203e1338193035e077c31b8b3c8823053c227825f032614dc13381fb024218dc30481d3835a2cec4bd86f0835b04dc375415f8c6e2d020abc5a10f121e44321886e8243057c3fa825f03261044104815f024206b4091863702ae053c0e9880e8c97139432589be901f18c440744118326097c4f58157029e20b442181470822064c12f81b5089e057c09081230c6e055c40788990e22261c3b0489982ae097c0c9863702be048409181b5089e2c1c407889916a1203e35c86bf0d861acc53588948823097c416819302be055c4218147036a18dc16b880f08212c1e0c9825f036a057c090812302ae1bb444c86a893d7097c13d853691eb02841cc84f30c92190c2d285e511752266227825f11ca1fd444c898716a61c4244cc6db0dce1b8444a86110b1a260c33941d384be064c421814f036a22bc10481930c6e048c0da81d308b6077c0a088f516aa27ac2178899130f18bc30448998e221c2c161889891eb18dc211845b124211341338477168e12842728625130e1fec47a41d3832618dc0ef87610dda) (q (ReplayFast.packedGroup 6 0x264c150843100ea138c4f785270a3a1db43ca877893df264c150843109c623644d1c07509861de43b289eb0eed264e12282a08e6f1cdc39d48d78982130c3b184ad0e810a8615089ef0a420a6c15089ef0a42264c20384e28543264c4f789ff054210a424588d7159e138a150c99313fe1d3c51784e306ea0ddc4d182a0945f27fc3a789ef085e0a844d18a39077a2b4a4d0c9a106ee29b24ffc9ef0a3a147c3a7816b82d6268c35d49ef80ea27ba4c9c243132526863608b0b0e81255e4ab87429327137426c807513de26843f1848b0e9e05ac4c949ef8ef21d944ab81a70e860f443b649eb909e1ebc4d5440f8862103a4d5c4bd0acd1d3e3a786ac934705ac3a487250cc61d743b586c70ed1264e35d875d0ed60c242c58769085710ac24589928e9f1d3c38b49a18816264e11c8514930f136403a87790d861d944ab80a10e861d1c3bb81a710ce1db23a7c7190e9e1c424c2c75f0ec21d8c22d8a73144a1a6c09e898384c21b3a4bdc71912f61c424bec3770e821ce44bdc0a1073223aa4b0c7170e321c441ed871490e32a2440846758cea21c2405c5e3101620124abc6c304ca1d9239bc4c109861d7439b895685430a8435f4957900a1d724aac5e30ecd246e08384bd068225540d387450e42198448d875e92ab23e43b149318d721d14390866101ce04dc14c87030b6124be4888b2c9237116c5128a79159a04fc09681ff03d6192432385b90b4a180414c86f901d62982488c52b0a421db2484c1f5139523ee4c9855091f3130c42785a310f22242477c3bd1062238e28981a31065230e121871287fb04f409b86a682d705ac36083cd834e1ae20b5c4bd0986041c0b581d3034e07ec3a286610e4221b44e583cd08a616c43c287a107fa08c20b5c7750ec607ec0b542fb93ca1f8217ac2f505f502b617a80ac80070bd4001414f85ea053a0a3c2f5028d0a1617a828491630bd455c48af85ea23ba3ffc2f50ffd226617a8aac8ceb0bd433a449385ea124a3dac2f50f6921c617a897c841b0bd4106486385ea22c2002c2f50009216e17a891a800f0bd4003484385ea2422419c2f511f120ae17a8832904f0bd4413420985ea0822411c2f510b51ff617a88428f670bd43d947f585ea21c2310c2f50c411f1617a882a80c30bd4030477f85ea1dfa3cac1a70ec91d6e26084bd073213823abc13708b60fc23a7c0a10e8d0c8e02c81af0646008406f474b85ea23ea2ecc79107dd01d603a84d30bb20dd43af876701421dc426084bd0e95176603a837500ea2b843a7416b9046213a03ac16b09a601d435e875f048a176457a876f0ee2116c26188510f5e213a2ecc4d300ea1d7c3b381a70ee112d61cc845b057b12d445f407585ea01d415e85d9048a0d74218815b0492294c57a84e30a221d843ba80ad06de043c04186ab071a0f5a2ecc2bd02d613fc26084c30d720f4435984ad8e6e201215ec2f500ea13fc3a7824506ba2174218815b09c608fc0ed806102fa048c15e87610eea1da429780a1073223942568176857b048c122815b0862217426184af02fe2b2401782bd11c602842ec474f82d6130425e86b90d761b04050874b873222d211ec24309c501d617a816b09fe126c03a823d054209141ae885d0862056c1248a5308ea08fc28881db06de02b43bf817d0246020c1eb838d0e961bec3b1474b8986028425984c11651020e03e808302fd0a8624d84c1097e1ae435986c1084218c440282c3118501d617a849b09fe1d2c122885d0862056c1248a0b09c6234411f88fb008a0a84152890902fe2b2403a84948e97126c0b584c1097a1ae435d86c101420e6445f863109691c7e2f5854911211bee261859f8b3e08ba0f3c14b0b4215140b8416b89a61bec0b5875f01421d1c3b8416b82d61bec184876282d7028437d816309fe05ac0f3871f0e8f12fc26181370846116c3ca82328e3f0f443b541e781421bec24d84bf09862cc409b8265046616843c883f108b61d020b5c0a1098624bc1e180a103ce13fc26085a310f21eb445f895316520e342c5837702d61a8a0f3c1e702c6134c27f84c109861c5438880a1026e0994119870b0b460f443d68713117e1c6237dc1e709a61bec38a871f0e211cde3e1884e8e3f1c5c38c80a102c61304261813704ca08cc38585a30dca1eb445f87128df7079c26986fb15621d7c3b7824304ca25dc39e470f886a138a37dc16309fe130426186fb0eea1d840508b4304ca08cc39f85a307a21eb445f87688df7090c294842909c60ddc1ba8a5b0d6f052c26181370b161ce401c842515fa05c22ecc7c90465162e09b84c10986028413282330e821cec2d187ad117d12ce3e18232892f176439f43c7897e12ca07ac98d127a03d41e389a3133505ae16b89550c76125c0b5451988460fc2259c45f0846256a243c2f5115d079e35b81e7090e09943ae44878df61adc01c858b098604dc1848265084a08bc0ab87450cc21c843b085190f12113c22a84670a4e10a40ef85b313de12cc25d837b090e0d2c41b46fb8d6e134c132875e8d6f162c26984c30d6e1d3439486650ebe213c3c485b30c8624641d0839314fd0f46372823d885e0dd43fa83d1047a138a1e8c42f07a11ade2c581e709fe130c09b8309045e1e242d9864310a2279423386b70cc61c943a4873b13fe27bc1bb837b12a91ade48c81630d6e) (ReplayFast.packedGroup 6 0xe1e09c838680db01b41e7477d8f5224622ecc5e7098a17621c3c2c907e505ee02b80df01b6009c1c3817a8eb710dc40f406f8f1e166c3c485a70b6601ba090c4e503da2074234880102421924138826f0b720a7c03285768eaf132426287a481e30a642d785b10fa61e14422822e812716e42d280928147018c310409381e2028c114809281e327b407882990e060a7a3a3c3e10832287a39bc3b3135910261d1840883ab1e143c688b8823f075408f406f89e20894437899701c215dc136806f052d1c0e0fc896681e303c407f853c81472c44051822e8df718341fb4589826e0b0c41242f385e627b42c489f88d6f2c7417985048a8f194c32785a50ff62a4a280c12f084a289c23484cd02ad11960f689688813029c27288e9099e22d2044c4e5073213dc32485a50c7a1f4c11782370112089c05485350a72155c4b383b511b50eb608384bd07321e9c28087dc86370734435404b88ca012c0d042a1918a13d20bdc31b075901d60bd840900ea0a8435b8283106201d415086b70d0a0a6c03a82a104861a0c34384bd09c61a2c1cc86fb0cfa1d6c1e886890bce10dc3c885468df710ec21a891f144a1a22203c33905c90a8615080750486101c34184c1097a138c345837506ee0da4342867d09160e642708688854301d4150837506ee1a14341867d0d160e643ad83d10d12179c214879108ea151e337891f0e3d0a8612184e3082610c421480750d120a84345440982f601d429086b702f601d4294868900ea1484294852b08121a143418a0b0eb619f2150c0750d1a0a84337440980ea1a2a150c2a108b629aa1b4c51306d210221c5c3bf0715130e28e851f0ed10c2625e8546837b01a40b9417b82f606f412284c300ea1a0c37d843b14c619f451c868506121a2a37dc0750d06138c345837506ee1a14184867c8987147427f80750d162cac34484d500ea091425e84c30d060e6427b86490b4a08bc09187b70eb619c433e828d00c212be02082130301103e2078431048a2362184c4bd0732232c1e841bd82f606f42578075098619bc343891f061208bc2d086fb1472219c16c46fb86ea147c48282d909ba264a257c3bd0a3e212c18441bd80ea12f426186850d16247c11787890d060e6448040f781ee06f2184c0750cde1a2c184868887a313043be417b87a205ec1228075097e1adc1ba8af50d061a2c43086890cfa116c381417b80ea1adc21889ef00ea091435b84310d0621740ad868d0d0a138c46884af0d1605ec1cc86fa8e3f12fc21289488e070b0c21088ad1355162e293842909c50f462c58075097e130c33786b707a219f448f8425045e1a0c2d082c312bd1bee09186fa8b1701d4342858b0d191ade34684d30d0d162e34586830732247c37d44d981e61be2199c333045d135e3c983f4896b0324256c005000e00221edc339096d0dce1a483c8854312fc3ab42938f7a18820b5c37310b1055e0ab822e81eb29243244075854201d414982d9147205ac03a8521053612b40b580f5048e01d429084e30e960f6a256c2930e6d0f6e07a843702d601d426084c3095a02841ed852107b2226435144ad852605ac07a824700ea148415084bd0e720a0c4c282a8852705ac07a8247155201d207ac07505420a4c16c8a39052603d43ae858b0d7503d614980f500ea130426184ad02d61ae412182830d6e08fa149c37702d601d429082a1052620c41de882706e2144c1a88a3103450a4e07a816b00ea1484149875d0d7602843a382430e1e1da2149c0f502d601d426084c3052612b605083db87322352149c5210d72090c271843506121d8207ac16b00ea148415084c109861d5436087710ec6268409b8419050602843ba82331062168c2d0876b10f21eb42a287910b9202cc475887d133a263c07a407582d601d426084c30eca261c14984ad0e850a4e560829282d70a8425a82d902d60f6c26c84d7147225ec38944d786ea135c15084bf097a130c39b81a712fa041c3a287210cc21d7c20b81cf04ce0a2414c81770b5e16c42d387850ff61e84381824d0462288c56689e509ee04b41c0808f0c5113661ed816b00ea1d940d3888687b712d446b416b854212d416c87e3147213643f184b502d60a8403a84bd0e3e1c4438a87130e160f6c1228af912c11c7e1508737034e1ce4122891b0ec210dc28e84e289b31f8c15084b505b2130438c87630e8228e4402871f0ed512d60b5843b06ee1f8c25a851d0fd112d61bb87e3054223bc45f83770fc605ac26084bd09b21c443898717014212d215ec3990579136621d81d309b21fa612284e289b3130c4f584d908760a8403a84bd0fd21d7c146845b144a21b409181df030201043f648bf86ee1f8c0b5843b0e321d8c1228ac511f21daa3f1c16b00ea1de43b289a3034e1db43a7c24515e905ae15089870fc60b6451c87e302d6261c28e89a10e9e1ab42c587108e9f12f43a787368fc70ddc0b58435130e14744d082a10982138c3f1883306a627fc35687110e2a230c44980a10bce22fa4ffc43513420a8425e84c30e9e1d7435d8767109e24c644985a0906720cc28a848f00c11d3e0d38107126105ae3a7816b06ea1d3c4c382a102d623be28f88ef1471261e150807509861de43b986c30eca261c4ab89a3034e213c1bb84350eda16844c9c34f11250a861508431132627be26b84749327))) (q (ReplayFast.packedGroup 6 0x1742a78673060e09140b486a88a9f0a4427f805d0ce613943d3829109fe01743398399060e048c133826d0db208fc0a581690d522bc40aa815b0dd622340e98437041a018457685f682d3041c1cc89190c9216e42a4816913950c1e27f829100ba0c1a232c4e5097212ec23b844f08ca141a018c09f00610c1e377839909ca19cc2b2826704da09c41378177060e091411f8af10296056c375888d0dda1f6c2a74307860e1bbc1cc84e50fb50c1e35486ef0ce60c1c3768b3906e5153e24d81070dc61b7432c854f00c10c1e354849b04de09c43778399020e1b8c36e8659123219242dc88d3060d159637784e50f4e19ca2b1cb150c41153e031830688cb20a427943078a82177c1cc84e50e6e0f3c18387e106921154161882709e50c1e233830711b90dce1cc84e508b6108c27987d50c8e140c3008a2a86db0d043ec435d85720acc1fa4307860e0c2c41241ed8136157c2b085710f1a16cc0688367053e0a644f689df00220c440f6854e80bb017433b87130e22069c38c406d81420e6446585fd020a01b42ce41c38a8224fc2ef837281cf072420040898b4a052202ec05d0d061d743b181070112099c136817703861d841ae812301ce1ae41b6813d0d9d0db6122875b005e0db434d8099119a1594058436d9246097c5468b13106d0d76341875d0ec60224136817704de09c43a287210cc2039c35c824515e20d743c485b30c86272c48c839d07220db4220c45910310db63a2866106261e0a1aec6830e8a1c84330870712ce0c4e031806081cf039c3b141c380ba1a0c3ae87630112099c27287450e42198424d81c306261ae4122823f06ba052c22d87970ebd0c4e0fd8135139621b42d884530f0a1e844a186f71621070e137827109ca1d143908661038607fc4b387070f12190c57141c3939621b42d884530f0a1e843838942811313943a287210cc2270454085af0b620ecc3e987850f42141c428891908820c4c2e987070ba604b409f86290c72023c526405d86da0174044876b0ed2070c133826d02ee119409181370d76158c09e86d08ac70914050875b005e158c34e8959074602c441f855e8ac7097c4918a8d162612b2232c0a10292168c43c8465020601ac41044658f12190c48c839310a20c4c2cd87d304de09c427286630e9215044f085f91059070e27287690cc61c943a480a10ac6166435d81c3125a05240bb81230b5a1b4410a88d10ece187414c8297020603cc3c184830c9e1e84428844f08c9187627285af0b621f4c41f85070742120409f885c8b5b070c09e8148838713942cd87890fa616cc321850705320a5c42889190386040c079831308820e4c4f045998cc61c943a482031379158e34e89590a5f0e8c3be44658c42086c326420389ca166c3c487d30b66190c283829913da277c428891901e6155c189844102130e4c2dd408986da01740d381070eea16b40bb88d704ce02243608437048a2bc40aa88910abe15843c285b302920a7c09181df00c22bb430e4089834e028404486a3073622fa044c1a70142041c23286d5026e041c2d681770146069c08387550cd2259c08486690e5a0222084c0a112c900c601880b881130284267863900620b2405c889b10f90176342868b0d120174133827104de042421b8245011209b40bb408982aa195433c867f15e20184106861700c600f43df808882130e6448c86490b72195433c867f0cde234c3a9405d8732246432386010c86179432485b90c7a1f4c27286550cf219fc46d8507076a14bc0b182970f5204240e180890aae01742cc884b040514be1cc89190c7a1f4c46d83b50c8e180432485b90caa19e433f866f13da04243a9436d86da099c138826f0ac614bc24d876b120209141ae823f0ece116c0a5879788fa1e5c42849018cc61c943a4849b0d762cdc47cc691024a04d447c88510c9216e42d289df0df123e6050846108a621742d889df0df21f843c4839311df190c48c485d8f0a20fc118839313751a4627280a1029220843c481030c8624644ec8a8513d1158e1b6826704e209bc29780a10936069c39686690eaa1a44360824506ba08fc2b187708d23041c0fd89cb104222242d885b3024a1e142b0893d0df1158e0a5847d11221a442bf85628a5f126c297867f0cf21954342868b0732246432485b910ba19bc19387538ea6022242ec24511d608fc343814b11191d4e09a875286db217446b885d0ed60db435d84e509360d743b3845b14d2251a1b6c6630e4a1d24363435d848a0d741b687c291d710c423a485d8d0a1a2c2728399123218f432487d30b72141c4a389bf08ee1a1c42e866e91b3213c591814891af041c050895105311e0e3c1820291ab0b1c1b348d18862056c248453f8bae0e1c29f48cb8f0a2c6245fc1d50abe223a3d2c2290f491cce39983b691732c4431c822e916b1a1c430867c910f13bc1d98508861b0c3418983f690df11f43ce87d314bd21663db87af1039212e09d8845825214d2413c643104b182c2f28a5106bd207e23b81df09711f0e21888d0893b02a4164849d0f860d9a3d2c0970f490426084829d00e60f3a24ec0a90939200623e83048fd3081458b47e38c7204a411747bd874227d2306c45b084613cc3068a8e8f53025c481475389ca0e6427b86490b7227b42d2853d0ea602223d2c35911a90c5618a802505d1) (q (ReplayFast.packedGroup 6 0x30c34980390dba10a41fc84e502d2126c1ba858b084a0b0c37d8a010d8a053c4a682d105c2170c2e685c50fa616e43fd88f10a0e0a5c22287bc821f19cc0b4800d028e006c16886eb09ca05a4293841907c2289c36286e30cb21b741a78379086a07b4349814f021e188436c818b0b5e16c43ce87fb0f4208b42018851123227940a68467072614fa0c5c299031603b41d4856e83170d3c1bc84350a4e0a5c14c81df01da21242b7410f869e10d4293821b021e062c232414f8a4e099c136817704be2c4c0a741ed81f61f0431e86490f3a16e41ff881f053d051e16c8673001a07b437086eb0dee1b1429786930dc6196436e81690a4e0dd443281f902ee097c001814f050e1dfc03082090ffa17dc1aa814683f30b0c500841903f200e42d785c30c7a277c4cc89ed05ca24644f288bc83f31f4c49588da828f021400b8147049e036a0f6c2d902d2149c133826d02ee1bac32c86e30dc21bdc362837510ca053c0618692829f248c12f88f306960eac02c83df0efe06440a741bd81f615920c5c38d0add01a60ef89ae801b01a43608775037a07e4006818a82a703cc4ea40b1937e1fbc0a4400d83f206f403487750d8200343aa872d0cd20fe409b842304e209bc05081fb029207b4058859b0b4218444b385570a8a160c3f58a71139e13bc1ab81530c7218ca0fcc0690ddd06f6345806980d21afc33387510e561a2437681bd04062d0c0a441bd8dda1cac3a886670d7e09bc138864b07420e4c0de41ed8b7215a20dec6ed0e561d4433386bf168605243c485b30c86277c17d40c381f60e8c0f68a1880d301a406186a9037a1ad4357865709ca18c4428863d0c921f4c2dc85a50a0e0a64427814908fe03cc0818227027e1be20dec27104de18c442886490b7216944278149044e08a409f83310dbd030e27281fb0186108c3df418b937e16c43c289bc82e70acc15c83ee8187030c034800d02d20f0c1fc80af88b607ec27284f50c9216e414f89df0c86182c2f2858d04e209bc21189b9116602bc0b9802b169902be01480af134e1f2a034c67f00d219ba072c4e50c7a19243e985b90a0e236c14b829908fe03940ff857680d301a4061c1fb052e16c43d0808b88b62142034c65504e209bc0fd800d02d20f0c33986790efa022c1d084610fbe15dc03486f48117108c33c83f9037a02a404b808b0726062c3c287a1150a22e42e9408b82d20f0c045877d04e209b40fd84e509ee18f432487a10b7216340c582fd053e0d5c28180690706273424280c2837b19e427283f9037a0e4c0c587850f5204d411b418b82d20f0c045826f03f616c42c3818b05fa0a7c23d80690b7627342c041bd89ee19242d2891f046d062e2d88587037a0a7a045c77d09ca1e5c2d887a109ee2a141c98a8a801b003436086690e5a1d543ba87710dde022c34541259626270a045c47d03f6022c14b87e71481022e050847d083a07ec0588967024a16842e484a1094e0c2c045412591da213a058c10313be00cc393408b82d20f0c0fd841d08fa02841378271026e08dc3c28426801b05a41e184e50116195c35786b50d7e1af423e86a90cde028400689470ca6193c2dc85a50f4220fc14b8299125a27641c981eb01e60492006c4e504de09c400681ff12ce15042fc80b10cf6214431e87d3076e2642092c67b03fe155c2c781f5150e16ec31e864907ce111c2d2818b044e213a058c0a107260494493400d84e209bc050847d09ca003417783a108c220fc27c864f067e156c4c8400d84e209bc34880a103f2040c14f85b10b661ea42b0800d016107e6138826f0d2211f427289670a82177c0928a8b08a62a145148645083617241a384a4824b02841c984f70c92190c2d285e5109e20ec00a8638811718b433387510e561dbc37686890142022c101884f0292089c09a861d053227b44ef84d8811713940b483c304de09c432583a10726022c0fc89671516150424083e70bf2049405084e50e99022e3258393074209c413784e5011617cc0818967151615041f385f90fa2049609a8125162218e437c8359146d1f4605084e502d20f0c3a6c2370b361f4c40745f38c960e4c13880a109ca05a41e1829f104216bc2d881350fa61e14282884f0c7217cc1db408b8c960e8424085030115192e05084e509ee20fc32485b10ad316944ef884f13620522045c27104de09b4050877d09ca192c0818a8b0aae0e4c1ab856909ee18f432483830b4a030c045884e8c970a7c41085b1026a2172316c4e50c5a19943a687290dd61a1c05087d10406192c4df814908f616c409a87a113b221723e8c1fb04de09c447c47cb806600e445244278b0e18942138175094e00cc45247bf93021f2c4d4462d83f6167217ec1fb14521184229877d02d20f0c14f879700e201a4253862d0c4a0bf42c685d302ea04d458880970f531e84542885c8a5f03ec2974599883a16623d1c7d10f461f023cbc1fb13da26fc14f82710aed0cd619a81508efb139404986490f811d6e22d82c309ea190c2f2860b152d1d4e4e383648def207423486f68df7207423481330df51bde321860b0bc50ad615a82b907fd16b61c984f68b3b11f420a8abe8b3304cc22f81dc8ae30f8420c895a8883078c22045658746026c53d454f8206155a183c377086a0bb20b4c4ff05220174374829109fe017437784ff0522) (ReplayFast.packedGroup 6 0x17fc32d80310e3e0fbc39b809113f5016602c80ff0dce00342698068818711a44bc4059805a03fc0d88093097a12fc26084d300b21b9c32c86dd0dc61b8435486eb058604e40938039084a0dd4214858b129a0b4417085c50f1a1fec3d0836306be0fbc0618091072611543c541b1805a03fc04984d30dce1b8435486eb00720dd4214858b129a0b44161842507f61c7a07fc6e700461bb2049c00d0dcd00de212826f04e2024c1ca83a50c9227940d885bd0fc200dc07f88a082f70d2c5024117844a05da057c137013e139403a80930c92194c42885bd0a0e119c4f282f2815b04dc04fc4e50846280c22d84cd118a2142016c67300ea0034341402589a60092015c02d0056100a040c46707dd008e27f8291001a12f4260807509a61bbc37580230d5210c412280810a2223aa041c45b09c20e8408b4081848a056c124843109362bc4056808314b610343e182d706de1dfc37083d7071a1382011c00d00ea1bbc0fd802302ee09b414b85b10f4226aa011c00d00ea093c25e86ef0f461a4c057809f0d8a097c00184d30dd6116c1438a090dc20ddc16b85f70c4200fc175831505d20d44040802302f50a1e211824f03f6134c25f8039050d02be006824f03f601d437186ef09a60dcc057428785860fbc2e386110c1e182c1a185b90b96189c14e82e1094203cc23f855c849f003403a8672845b0b1c22e875280330be400c420983e21662101c1370c11070e4eb81c283f3130423c41ed80ea13420eec41503b9062e20d833682fb0ae44f84169882a2bca090c4cb06c9025e04b8109845208c2072c10303fe0a7204fc1f50c7e2b0a01dc09f007602da061c3a108ce13ca034c0a30dd500360068068814710dc2938474801b05a4006806f848a0dd457a4069801a01a43ba86ed09ca1a24050806f0ede1bb4272872b0ea2199c00680a30186166c3c487d30b66190c241829910a224644f2810f08ce0422061c00d0dda028c29786a10142139439587510cce24b4427814902ee089c1148123027a04fc30e85390da60a5c14c87fd04be077c0a981b90906113c53440a3848a139439587510cce099c136826f04e208fc0bb815901861e2432187c1103a214448c89e50d421b4c23383930145030e39587510cce213c0a48227027e0c4c37c406f886209140ad823f0816099c0ed806108ee141c0be8653024614c2034c00d09fe0394034806f0dde1dc405084310dde0a44122824902b608fc205826703b6018424a828f02fa11242258123046e1e242d9877b052e1b540ef825f0ac501be03480e5001a139422d806f10a218f432482450fa616e42d289810292048c0908507052e0a6423f81df01e62344061412184ce09bc138823f02b6030a037c45b00d2003403786ea822f0b0c2108a9707de024404f89f080df10c4272824502b608fc205806b84ce11dc534850680d301ac07286ef001a09140b481210eaa1cb4334841500de062c3298069022d062e23e89470a1613241d8884f0b3621bc1688370822f1d543968669082a194c32881170b4a15fc3a08149127210ec091814b092104861e1889c80df099c1378271047e052c49c861b0b72169403740e58d160484272845b10a218f43e98981001a05a41e182450d0e09240ad8655019a08fc13380e4824301ac345411785860284329864f0b4a1e343fd8805152e133c105410f81e6153a061c6650e521bac037c149109e04fc09686390df2054c17f406b801a058c012c41508fa116c27288511576167450e863d03fe07ac194879d0fa624e4283802b022e0cd2006c169001a009402cc3c3113a197a012c169001a030c037810f004a006c16b81690a4e00941a7843501421ad435786570d7a0164297868f031616c43c2861d0291016627284ff04ce09b4137827102ee016432487c110a22074347844f0d4e248c527405981421ad435786570b7216942a4884f0292089c114813f0c721b7c0a9806b053d009635986ab07260e8405086b50d5e195c272849b02d20f0c16188c10abe193c01283f900b214343c4864313ca14ec35b85f50e6501662f585e50b4a190c427814910a227941138229027e18a2012c6b30586230432785b10d560e34204868f0d6a195c272849b02d21af416c86f709061a9c1ba8865004a0a6414b80f302061e0a012c26704da05dc12f8923078a11c41a58059064a0aec012820910f5043e337806f818613940b4800d0a4e043c21a8379069e01bc00d81ed024204dc0a485a111260b5c39441ed930226dc329412185ae05a41a78379086a149c09b81ed029224c4332406f8cfe19e40b486e502d20d3c1bc84350a4e0f0c32a891f0d0e1df4090806f112619b433881770b6a191431089ed0316214448c89e500c609c423389e8821f030c08782650e6a1c7432e81ed826e05243c482030b66190c13782710c96277c4f283a113d1053e01c80a10f920522087c67d001a030c08783f909ca05a424d83c30caa19e433f891f0efa01bc0908425058619b40bb8671116e151c0a3846708aa0e4c17985070147028c545410f81861a1c20f810e828f13942cf84f7099a190c30583f2821f1394343891f07c20b0c1f986110b4a08bc267867f0cf2195448f84250586162445b8a010152025c233845513e2174c1f9863915f5030e3548169001a043c372800d0ce6043c32c86e30dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x94c09281ab01a601520dec0a1016506ee28e81cf14d905f622581d707810596211813302d904e60d8876a82070e6c06740378dde002e00680370cd61d643788731034e1db4005826904d624b43c482dd00761dda005c00d006e1bc40d3876d0e621d64335803b0eee040c00586c70d85002e35583a1014201d439887590cd6099c1228155114608fc3b9814b082a0f842f6800b0f5218542af840105820c6a01dc37501420034293874f0d86255c4d9834f003610d416b85a111261dca01bc2f304ce00ec0d387490e4a198c01b826904d624b42d087890f22190c14e8135834e00340e9826d0986122c2448517106603fc3b383bf0d7612b40b2806f0e8e093a087c5b1026a1e840bd87a8806f0bcc01d8177034e1aac1c683a30d3a043c01b838b095900de179803b034e05f435583a30d3a0e8433187250e92040c0bb80a1001a00dc36886210006097c004800b0f52157c160886b03820ae407680550d8e1aea02ac05510b6149418c8634806f0bcc0d386630e4a1d240818267001a07d423182b901e621ac0e681c502720c1401b410f85e600ec0d3817d0d560e8c34e83a10726198c3928749020605dc133800d087e248c2e985d70b76093c46c855303ea118c2d082b90b2a043c0e2800e82fb0bcc01d81a704ce00340e9826d0986122c244851710661d9c1df84ad01fe1aec0b2806f049e04bc0a485a10f221d1a037c34d043601ba0b2c435024f049c39d4139825e18bc3f9814881ff10dc12280eb839e138a01dc2f30dd20e64083865902ca074c07584eb140e13dc32486470b72152430089cb064e2a5444f854b0076223a075c17705e605940e986e90732041c3718267001a03fc1d880eb0a3606f414f85b10f4205f40a983b881ff0e640838a2b037618142fe809b0b721e8434989cb121213f40ef8b390d8a04e422780fe82cb099c28e85170a2a20cc1df848911e60d34133851d0a2a122c37584770a2e0ec417986e9145617f43d086050a9216e42fd879d0732041c4e587dd061213f40ef84c5089e0adc25d86a9082602dc0b2840085e7099c0d842ef8a3e23aa170c4211016131c3ad42dd8c860a760a985b30c860a72162c643150d0b0607180b2857710ec56241bd84ce06f437681f516721b1409c8245114620d449083c085731aac1d080a10571040e35583a10142040c0ff82b991120a7c3d485b0856f083421b84ba853b2a140bd87e1150e277209dc20d02750a3e1c480ca84df0e84137400f833a066c007804c850f17742b6427180b6073425284a105ba0d1a137c46d09f909b62618514849f1b445978830837b06f426389a48377205c2fe83848363147c418417d8f42054c3c684f709fa23c415b84e7061e14ea0bdc3a111ed054e27485ac81ff000c07f4147930213943aa413b80820212018c03102fa0fcc4fd83ee81ff14942fb40ad844a28dc3d5409180d201ae054813b046d01a63f1853880630e4c4f1402d899a0fd2012c299052e03cc08181e3088214f432485a511b100360358091006200b40348075001a1d8c122802510ce1d82048c0910dde01d4006876281230244035c02d052203fc006807500d50246016803100d201d400686b901221d7c16b801b004a1d82048c03106ee01d400687210cc21d14018802d015a11343b0844f069e10d42938893097616d42d081df13be024414b4093919a0264492406b8dce1ba437783ad001900962728075001a1c843a286610ace192404986b9004a01aa049c5b9012626fa034c069006104e6349825f0d8901a63738023001a1bb426986eb00d21b9207fc6e700ea03fa093c75d04ca1ba207fc4ff00ba1b9a078c1370f1d02be04c87c6814704f4061409f80ea0172049c5b90b4a277c048c9670e0e2c440478a7680df11c425d40378d761d9c12288a2806300c403a800d0ec600dc35c806f00d71d7c21884e500ea003427f829100ba0914051815b0ec208fc205845b00d501be03a800d0d7200943b0807509fe0a44037805c806f01d427f829100ba003409b809f0ec2149c39c8425005a00e439087450cc2024c3af842901e2024401b80ae8123016409b809f0ec2139428086cf0e421d1403a84ff052201741e1802d012210fc58185d502ee0e041368225100e1e3a048c07509fe0a4402e83c30e8a1c8409b842500b2024404f876109ca140436780ff116e151c22784550baa0dec1be883702f6141207fc69b071a1c843a2866107860afc162812701fe0dec41b40ff8baa0e9c1f180ff0bdd049e1a58471139103c621281370b3e051c48c822704520b1432480010b7216342c289ed13e5024e03a800d0cc21d14390873901260e34226845507c2016427f829100ba04dc04f87610a4e109401c84e50786215c04883750baa0df4078870701fe16843c88a2281e31d14330807509fe0a4402e80f101da054c1ef81bb06aa1fb2078c8a10e0603c207fc0750e0e18e451b4093884a04dc272859f028e24641138229058a18f432485350a721f4c2dc848313be043c5374091899e055c2cf845506fe175202cc4250582119c45b4031805a016401886e70dde1b843748023001a0b0c1cc81070dda1304269835f086e1bac2f5815b048a12c2018c059005a024c25f84c10dce196436e86e30dde1b8435486e900720b0c2128399020e0f4450785eb0bce179419d85490f22) (ReplayFast.packedGroup 6 0x10e1d184f30c8e026c3d683668037010c26f84dd0035010e38b814f086e138c02183750e161c4433b87130e321b6c05082c30732027c4428ad10bce1c542be8791082e0f842f183f3089e11a40c087f1005e05d20a7c6ad0e22053c33b4181824604f43f8818080871c5c21a8042829f053c13286da829f1c5c3858435029e1b6a0bcc4eb1635053e09b814e82eb101c25d414f80861c2c388814f0ced010e1bb801b82ca138c33b801b0e161c4436d8265048a1ab200dc71700861b6c33b816509c61c4405082450d5a006c16b81370e2e0d3c0b28b090e29017603a83e108321e7c4b140438db6010c33b816509c61c4404f81750e2a0914356841911060afc02e41758e2e0b5c580404382ca138c38b86db008610ac04f40438e261b6c33b81650e2e1c54021835300821ab438c8711026e224c1cc80a10b42179c45d404382ca138c0ba8245008505d636d81650e2e00fc419809e82d7203411a409f813e1c6a02ec71702ca19dc03a82650e160c1c1a9805d10661c6a0b2c6db15661c5c28e809f1569055645684f2828b07f40f487e08277118c27e40e984ea09340748508827308943db4119832a121c0da410f84be1ed40c8825481ff11a440e86490c861694305802d045d03d6006876500161a32079c2730496071c28340e183e2059202ec4ff00ba1b6a065c425143d02ce144827b0ef2003438c401d828a008400e826101b502c609b8174810f11bc002402580161d8c059808d0dce2a7c04e808f00161ae412280b10dce1a6c0128177044a13ac00586b9048a1c843308745016203843ae8107010e099c134826b02aa032c28e87610e46050c079806102861c84330874500c6084c2ab88d10a6a1d7c0968a2481e7041c122820502b205e401780f50acd032e00580e10eba1c84330874501fe1d8422d856710da19240ff85a5066500961448af10006097c58980610e46015c0a182130c9a0094358831d0c5502ce005876300161ae407d80e10eba041c065851d0ec202cc2af87850f42086c11840cb80161ae4070875d020e02c407d87210cc21d140658177010e099c13580ff01e61d82065c24505122bc428b88a301fe14541df83c112460654065864081f7002c37340f38f5603944b98789073a0e441624087844a13ac14c85af0b62169c3c287a1049609343d5878f103613d408c8443010e0e0404e862881cb206c3d787aa8163002c367800b0d72002c05880b588d21d8a058c00b0ec602d4005876101c21d7405886e681c30bbc12282bb05b228e205ac00b0e4219843a2851d0dce03843ae80b502ee0a2407f40e1848a10dc28e8ad8818b174c2748942816b089427584f510da18f432481f303c6169c2dc85a501c21eac3c78557013a023c42240b188d224240fa85b110da1e1426487b6815b11a409e8050810704f4512403d827e2a4201dc02f016900de27984c50a31009601e8143004d002e00680250e621d64335803b0eee1de437880ad006e1b0c0418743001621843b9400b804a003401d87770ef21cc43358759006e116c37880a100162a8c1f08415025a04fc1f782c70f5216c414c829701ca03cc0f582dd0f121be2041c45b010502b60508025001a1ddc39887590cd6002c4df810f016100ee012800d00761db40068779034e1bc201dc025001a00ec37840558672127a012c02500161bbc02a80ad0b661584448876a815b27043b54055804a1bbc02a83bd015a05ac3a082ef16161b02056c3bd0786227409c8a390a3e238a037c0611056247202ac49b004a002c02a86ef0a3a188c050876b09be136c1bb81070e822b4458582c30ee21b0446083e1082e16c42af82950172077c0178181024628d202ac49b0a460dd431140258016009403781d308b6075c02a87250e92198c10180370d7609141468061081e116c3b38955154e2bbc39d81230da210ec257406f804a0ef40d88a390a3e0dd428981db00c2068c202823b09c50096110851d004a145c09d849b0016075c02a806f05121c943a4876700ea028414c817707c206ec07d80f309d624b411280ad08ce166c1ab83590b4e0312012c13b004906ee05081bb0d76258c3c989b283771474122843701fe138c144837702ee073c39d413b8a3a10a4245840b06d204d628a823909c500961df851d0936075c02a8767106601bc01286aa80df16c43c287fb125a07ec09a402587461a741d0839300c6198c3a487250a3a126c0058299052e009407680f303be1b44029813b037610d41a9806f122e12b20ddc3e100ea198c3a481bb0e76058c1618783118218540df413b882e106439d86bb06a604ea110c52314fa20c451c82d90476219a041c2c3084228041f784c50996159c2f48082806f002c308860b0b72190c01b421b8992159a0fdc28902ed075e0d38054839f178c3c9892c837b0d4c2f841bb86061cea0d5c6d10e76049609e889481a70e5c46a404d91f60132056c4eb0159015600586e9020e0e643d3829909d616c42db81770f42180414484fd14560ec428b851d08b6074a01bc299052e03cc0bd8153150d002e01b800d00161de201bc267001604e40838037014206ec3ba80d30e0a01540de86a30abe0e6c0ea40d3814225b202ac1070016099c0de855f0ac21e143c685b3109e0a7c48484cf03be07ec36a887d0d82097c11089210c420afc01e852504a2)) (q (ReplayFast.packedGroup 6 0x1d6427287e4804f19fc3aa80750e8a002c38680270d6a2b040108734804f002c386832f0656099402e873508b61d4412188668047147c2958759001a1c32010c32f06560ca41f084170586296200ec3e1082e0cac19783fe803300243bc401785822a92004c45b084604dc0a740018eba085c08786ff00461db4028825b04fe14dc004810f0dfe008c3b6805104b609f4011876d0a421dac00b869d0dd2006408786ff00a21d741d180230eda02343b480010d760ab434280ab022a01e403b801d0246052422d84230a85007600c8051021e1bfc0ca825b011a009c0dc831d08e500662438050802f043c37f805100320a4c08786ff00a2008c3b6825b04fe14dc0048057003200840c88195003a069400b863b1215008612d81ae803b096c3da8487162d006608786ff00461db4028825b04fe14dc0048019035218da00cc0510042121c02b825b0002076c06f801d00320362011c10f0dfe02343b4875d00a2008c389825b01ba0464093869d04f6121c0ed82a6824f1ba43ae876b00021aec1d180a7024e246208cc6e90eba1dac27280010d76113c08c869d014e1fdc093c9b50c91046608786ff0eba02343b480230e26014406e827b04b6121c0f440dd8eba02343b480231185005e028805704b6037c06e8017019201842e884ac821f1ba404687690ed613ac00086bb044a280a06dc24d0426095414e8134811b023434e849b0eba01440cb868500161c4c50a830503fd036602880db023212d206ac14d0b7e2742046c6e90eba1dac1d186850d561daa029c8c7060d000e2908283055d0006374876b00021a743ae80030dfe13ac11288e88007049c389805104b60904108827b05520b5c4728305125e052c3e6808b0ed5000602881270e26084413080010dfe000c12389328007014400182610f6a043c06a81430011000602881270e2609843ff86e90ed600042d3863d01b21e1a000c1270e26014c00082a5035500063b586850e4a198c04687870c7a19243ce87d30b4a023c3d5878f013a04b40008585025a048c03a8051024e1c4c1088163060a24bc4a281511542042206cc76b08b60c12046c051024e1c4c130821103060144093871304c2084422785250f6a00240a0818e80a71dac02881270e260984108808d0f561e243218787089e149402981b501b20be40dc41b580a2049c38982610422060e12082a680a7113c112876b09d6014413082670496060c02981b483571dac133805104c206ac029c053108506ae11284eb01be036c1c685a8824f0c0c34240518dd21b440288769027a1dac3ae81ab0f260bca028c68505fa0ddc3b5846909360c1409e86850e76049c35d82bb0eba28cc02842fd89360c1417e8437086a049c35d42fd89c60bf44614309874613f2183c54304690c1649a84c3001a1db2181c00d0eda0bfe0b1802485fb002c3ae42fb849a144a17cc1410011085e17c8712807700ec10b409f83e2027a17cc00b0d0906ae3428aef027a065c22d81ab001609a417987890c862144461800b0e26244448742f382921a12150c7d306ee06dc13482a085df058c12387170d12003401287768547064c00182a2835f121c0d742dd84862ad455740d788b61d8200cc25f062e0c8402b80d7090e0c8c0dc87810322006403042d9876a26241e541fb8c2e002c391415587321084161845b03f6131c2658154837b0fe40de417d87f205f2084c8d102110b5e4518108859f21dc084411f87f2047a162c94102110aee47581088573218408442a18f9e042214ecad10211092612481088533217c084429592960422146c2d70211056e0ad810884e70fe421e426f88620422136c433021109a6217810882c30fe40b0425588160422127c40d02110936245810884730fe424c422187f20b6210bc42d0211084e214810883f70b0c1cc84e10bb20d7a0e7c7b70f262bba07fc13d01fd06c623481fa835b13ac3eb41098d0e085c3b386eb0ee2073c0d686bd03621c5456082470e7a088434f875f02120e8c38082130bd617942d28643109e052426484fb04f62bc43d9845b027a1fc41574221835a1af434381b10e2a091c0e782f50e021d7c084c771035a1af434381b10e2a091c10b876715821cf4375892d0b4616843d6879105862014265810906ea2bd43b742138dd6028444241ad82c61dc410b8767042608841218867035908863af873d0dd6099434341cf842e1d9c295851f039d00de323860f006d086e3d68896842f1a1c3b886eb034e1d7a0d6c76f08b606b2109c6870e2a002c3af420f8732206a0d6c6eb0d7a2cd40d6814e8287050c3f442058a7a1f8401e898e84070ac415582170f8907fe121867483fb1e2432188ce83af09740fe810d0f6a1f140eb41fd85560ac411187c483f7231c2a187b883d320d445841bd86a6017c21c84b9100606f20edc7b5021e064406a81b4815f00e4057413183e204c207cc0f913a5075e10782a883a70e6c40a41cf8ee6003438a41c78c1604220ddc5210a2d037612f810f01b906c600680250ee5042622d842107dd023e04781088347116413781530ba5007e00f831f059d05d603a822509e215aa0b6c12f03e208d43f981a082770e7c09d40bd89e2093442380bd017e1cba065c0cb08d220220b2c4691305055e23581a106220fda0a7c1570eae1334150409f825e05b200dc1650035) (q (ReplayFast.packedGroup 6 0x1d4112812d0ad606c43b240a3804e086a041c05109c501ce20a83e108b613ac041847d01460664061859d03be287432c81c904ea04ac039822302a1020e27580830de10a96123852109260a1205ec6a3017a1a4a0d8c3e105860b1c0fc40bd88b608940d88789017909b604c8a3e84d70ecc52a4263871e0d7a125c35906ae0ab2073c1cd01cd07de0fb8852848310443594239827a0fda117c98d0559088e2c181b88103132c1ac8081006108062508201093d086e01182b0803f007c176416582b609b40b2420180e608020d2c28304b102de0a5893702b5022e36a808b0ce21b3c0d386c4803b02dc00e855e81171b5404580270ce2086c111805109c60694365843b04d21a9c22d86c50d9e0ff45198962834b086c111808b004e014427181a50d4e116c1378a630ce21b14367880b0bc6131c30380b1036e1b5a111c2430115086e04580270da6014411e808b004e01440f986a7086a069436541f3848e2bda0d2c6710d9e0994362408b834a1b3a008c08b0c7a192432185970c16004202bc057008a0aba0f1c2410169077e3e6808a834704f40b5419995ce06b20b8c2af0552008c13141658482210c3a588e082b3210c06f81128253089445440918f4202440d141218f1e017c0948539054e07cc0f181b880e30f2c03883c8803b053c22a87850ff61e841178a9314ae007205fc469017d0446120815b119103660138202814b02941648121070d03061cc80a111ea13242598896806f0e64050813708b600dc10d88f4817f04f40a740bd8c861e1a05ac843121a0182009c015002608da048c097012102c6055809380a20dc203ec43b011a138a008c7d30b4e139422f813303e2108c50b8a2716420f1c4fe89b902ae0fdc51484cd0996019c4a2801101d22a0c15280bd00fa0e54281838280fb02fc06082ac80bf09ac47e404582220182001c2430a52011410984e300a21b9c29480030eca011410984e30ec6017c34d81d70dfa089442c819880bf033446686490a921a0c1bb87391102092435c4045808a017c35c86e70a5201f434d81d70dfa089405786cf016a104203ec04500be1ae4373813704ce14a454f807d0ec608dc2d0879112c61d1c22786cf04320abc0498739086a03645324093808a099c02f86b90dce2a7c09b82370b42151420c86830072229c0b8407d8dce011402f86b9026e1a0c001876501261d8a02fc2670d061b9c00187650a52126c148821f086e0abc11f876302b21ed4030869b022201e40c08092808b14a402f86b9086e138c1bb852900be1ae43738739008a1a6c0eb86fd044a1d8c3ff82610d9e1edc3c980ac808b1b9c294805f0d7210dc10f868300061d943b1804500fa12e425d8449047101f6294843709c6126c022829100a20184049807d0301017e34186e700ea000c3b285290ec604dc20c84e503fe1ce4110803900be1a6c54f8093046e166c2d080510fa615143c8837102e202c44b183b10296077c227850f047e11dc42180df096d017e00187650ec61394373852903ae1bf4112805f02ca10420ffc52912ed066636780af84c207fa02fc225007219d436788730822166c2d085a70a8a092c0cc87088007090c001852915b5000e1218683155610dc35c84350e72000c3678061044604cc49d80ed0f6a1b9c057869a800710d439c84370d720bcc294821905f6098417c805f022a000a17dc21915350be63fa869b0dce04dc00180ed015e1a0a179c0ab050606ea171c4eb0f610b5e05585168407096c10182a902221f12062c239096d007600e80c4840b007410241a3803a068a0a2c01d028902f600e80bc859b00744ae4031803a00c2156c01d0f1509de00e827683f300740fc420b803a082a100c01d04010a9e00e8afe81ef007407b42a5803a297214cc01d12250a4e00e87e084fb00743f54271803a266a12ac01d0a65093600e853a842f00742dd41fb803a15020f4c01d0aad076e00e85d28373007429e416181fa232c494411d823a05820dac111108506c634d884f0cd906be3018007800e00140fd41ab890e0ac20d4c0ab05f50696338800b0d91007600e86e2832b093414c418f90860aa20a3c01d1081050e0e08270828310843ad4135825e06c201bc45b006d03ce27880f281d313c4074412789d6280a092c45f0249000e1218002822b0f0c08a411987860b32000c3dd0001044e1ef80008223044c000410f8776000206fc355000103761e9800081b30d3c00040ab877a000202bc52d0001009e29580008047044400040218a3e000200ec67f0042090c03a867f003a008c3aa401d8cfe015c35a801d09c61d143aa8265004e1cd4046c3790001007602b86b5003a19fc134873504ca1d1202bc755048a007413780750cfe008c2718745004e01461ba8000804f002c38680a109c60074196832f00ea0e64028873502aa22143a885e1053a1f4c56f875880471d14011800100160e6438689d70a4217ec3ac87d3028d007633f801d00431c340058744803b009c33f875506560ca403a80210d6a015c39a841f00720b8c2e1879d0039015e3aa802700421ad400080570e8a090c0284057865e0cac21a875108b60172010c00100ea091c02b80210e6a1d14028c32d065e0ca403a839906ee138c2908050804300843a24057865e0cac1948413086e1d4422d83e10c25008603a802080a3) (ReplayFast.packedGroup 6 0x1c4738087093601cc00d82ff0d0600140568077003e0e643d286790caa00fc0bb84eb044a083c072863d0c92191c05485a70b721694300805f0f1e04840d48079021e0ce41e780f7007a0a9a003c49b00e6006c17f801f00ee1a0c1cc83b1000e08340bb820f0c8e18041e4833900f6043a003c05d091201ec24d8073003614741df800700de0d3415b407b893601cc00d82ff0d0600fc03b801f000a02b403cc44f1459017628e8ad6807f147406d4005800a0d4c28e8832800b001421a851d018a0182002c3770009007e345800b0ec5001628e80b10a3a10d400f807900fe0bb425c84bb077e2af418e84890009007e28e8435032a021c24d8073003601ec25c84bb08ee113c01f82d1003e0174075401f803e0212075c041004900fe17582e7007e2af203dc43500f60dbc17540778156147403b808d016310d4271823b0a2d02b633e800b0e7101de08c8221016101ce12180730a3a01dc28e817080e71474109815109c500ee00d803b00e602b41098077815a090c411893b1536204424784ab00c21ed403b82830486145c147823f023e047432081b2815b0a0c12180ea80e7090c36181ff0e86000c132868c8077006c121821f00060e640b8868d0cd61cc405081d50abe00ec1f08073037a1d0c44285eb0bce16943c88149015a069402b86a480e7090c4218073022905c61218adc815f02bc35f409586b202541b040d9832e05c2045c0d90115077e101808a83b30a8c04541ab8356022a0e8cac701150726431808a838f121c04541bb9242022a0dbc2070115064e0c9808a8363084404541a9842a022a0d1c2610115039e12f808a806700cc0f740cd8246087405a40af815e1c5c07382ff0d1102be34486ed0eea068c07d80af0362028417780cd11162a7439f40cd815e033407d80a105220bbc39586670bd6169412483e1147e05243f881a48347068c0bb80fb015e06c4177807d0e7e0284161877507460d9c2f385e50f22190c0d4808b015a04420d1c0fb015e06c4177807d0e7e0284395866705861dd4089c4eb07460d9c2f585e50b4a190c0d188de815f03ec05082ef0d4206dc013807d05de0bd40bb873f01f60aec057808b07c20b0c20b8112836f1dd4457817707aa03ea0d8c6ed0d12002c38b8ab7081228320d1c1a307d21fda0d4c2ef0522084412d80d9119a2ad45658776834b04f404585e50c86068c0bb825b01b2233416e41a38bca190c2f0812d027e01d427582250fee15ac22a8467049506460c8808a833313b44ed417d83f6177a0bcc1f11495045608a82ae82bb0a9c0f581b8822708940d1410f886e003425d851d0d1903ee001876081cf1ddc006801a8187118c4b7408194421e3a039c2af121a1ed2031c683002b0e64272801509ee19242d2803100c619b4130825d011604e40bb4015852219cc33b8063002a19b2031c075073213941238a9f09ee18f432185e5110a19f41bb806305421a2200ac6830cee0a9445787ff02ee14a43448155002a22d2012c0250cdd01c658e807103d1015e057808a80870e64279403181ce021c378800d0db601cc01380310d52010c37680c303e5010e01886a9021e021c378800d0db601cc01386e70ce60b0c37784e508b6010c34982f50db2005415d4031810e1bc400686db018619cc2128163021e021c378800d0db601cc01386e70dde138c01880810dda015c10940818586139422d84e109e6132c0e38642806300e421282c30dba19641c683a107461a4c011811306720b942e2878d0ff6279c04089c5006101ce04386f1001a01cc36d40878ce6057404380fb00e60bcc07d415d80a205741bb86e081f703ec36d415d8dce01cc00586da82a31474109829c821f19cc08786e68257086404541198a3a06a2087c00b04861b6a073c6e106ee021a06fc25b011503761cf80dc810f021c36d86e7001619ca06ec1010fbd031624784b903a21452043c6e1010e090c03140878dda1b8437780870826282421d86a908b6135437380c50de2139410481b7011618f405784f307461a4a062c3e10dda116c1218283102221c416b81bb02fa0e641d883bf0ce6069427e86d90c8e13ac3008a270f76284a043c2430dde1bb427186e70a42009c378839908b61394279863d036e20bc1b8829506020462031c5290e1d015e373800b0db6090c37782db00c6088401380b106e2138c378810f04e6139441180c5055e08fc02b80dd023e07640ae8259096e17dc0b88471010d031601382c30502210c02280df02260e340a88a1b015e113c1d780c48187137c031805080e7090c031c6ef0dce0554376852900e61aa40f9829b00c501ce06186930dde1b9c0aa86ed0a5201cc354821f1132018a039c6ef0dce05543768399084a039c411807281cf1bbc37884e50dba1b9c32c806305321aa2031c6ef0de2139437381550dda14a41cc82c305221964123821f0ce60aec05a83e1082e134c0318151015e1a4c07e809b15d227dc2f085eb02561e742a480e7058209da0a8cb1b011504ae27285e10bca1f4c32185ff0a0e13cc1e78477089e0f6a061c6e70f3219ca039c6e70a4203340eb82850db205e4509401588b613ac148816307c2105403985670c7a19143ce87d30b92005423e84d30a0e25140158275040100562758a25082a116c1f085670c86182c1f7801502e618f43ce866b0de2)))) (q (q (ReplayFast.packedGroup 6 0x182004c00900b619ba004c0e300620274345809d0012016203bc0090061001e03b8007015d01f6013824700f903e6043823e80d7244403540d980c6090c07c406181b20182083c27b04860722081c1b1030503ee133894f02c900661b5801881b7034c06d406b80d60062022c1ab036a011207cc1ab0072071c0c740f780720182022c2a9055606dc02240d981b2064412840f5844a044438240ef8f1203ba078c6490c861694077c60b0c3d03ae09e89068033034400c40e788ee11f404380da8193023c0c981d90192095a071c0250cee006c071845b0e31038e38c80e7057e038c36d86ad04ca1c2c00d8037011a028409b842301d6258c28c8269051a1334174824f046600bc0f340eb81c61ab436d81371465039e07186ad0036108c36d813701422ccc54740e588ee0b3a071c6770db6038c385801b01ca028438c84e502810396071870b003603940aa871881cb0914028806b125e138c531837081c71c6407186db034e19da071c6db00ea006c38c845b048a01f449784e5054218f4428409380d6024a01cc10d0071037612e80388193032401c40198a2e006206dc51500310086010801881b30a2c00c40d384fe0062068c2830031032e290801880e30b6403840c7899607e2062c225024d030e11281ce817b108c0bc40b586ae098a058c497015d02ae07d8025804a1c42054c0030e7d028e0018666813b002c012409180061caa045c08b0031023e0738038804b0094341408b851206ea012c00d0032000c17f80310ec200940048762810f0a2400c4085813221fa041c13307ca061c11589b90236059c0cd407f962600e203dc08d047901e6211868880ef000c5984069811e08dc04e806880d702ac00c406587c6115c1f8405b8d5a002c35c400f801e01660018688801f1a2c23181f50cf2195403b85b10c4a0a5c14f80e300b619242d2859700d6025c034855100b2037419381b9038a0734007833d0949016602d86490b4a01ac33c8655012e01a42ed85790c8617942cb81f500ee16c414b829f01c618942318065021606e41d18a9f038a01641b2819d0622050a032c05b0c9219e432a859703ea01dc2d8829f08c6019409e81a080b707d432a867900ee16c414b829f01c6118c0068a8509fa06b40bd8153061209341cc857b0b56042c02d827880ef1e140484073800602ba037c2c3046a05ac2d184cb0f5a0fb2033c1c10941018e0d18038807f091c01f405d820a12a405c40198ef2006434687950de100663468779003203d438d4059899e131c42682308033006400180af0d860914378802700fa1d943a182bb08b602841704057844a13ac061401980061ddc00c86f080a70e8c0538052809707c4097804a8047008c01c403b81e205da01cc6a30062000c350803900121a3a01cc03b048e00e201dc03900061a8405e86950076009c03e8699007e00c434d86a3005a19b201fc1b1011500ee35180310d36069c33640398d2e003435282ff0cd900761f88519000f10843594005910e0ecc58e82768007000c002849b048603d400d40038936001c00d8529003a015c01d84e5000603ec02c805103e6138c337821307c200c409b882315ca182c321803908d2032c3fb838d0cda075c011815901b100e602b80030936001c00d852901f6016402884e3042607cc3378031026e2b9430885a5007200fc47f40598006126c003801b01f619e432a801d0076139402b8063053219ba001c01d0076000c02b849b000e006c01880fb01420e6444285e511dd000e24d80070036000c24d8007003614a402c8082805b11a416180a1027a00b440284cf0996135c56a402d827a11a42f585e70b4a1e440168ad480b3084c21b841300ae007424d800700360b0c018826501421abc32b8059025600fc045868f022605da02cc0a107c20b0c09e846902d6133c405403b80ae126c003801b000a1a3407d80590936001c00d85290106126c003801b003a14a401d803080b310dc36182650061015e24d8007003607fc0028743003a016433e849b000e006c294805d0d32075c0bb8031044a216402b405d80ba0e7c07e84e509ee192432186470aea179430080fb0136034c593838503a61cdc08180d1076a019c1a48287018d01761cf80fd0cba233c31e86490c86191c2d387d30aea179430080fb12a6026c06981d3099e130407780d100ce0d24079817c80b30074002874309ca1c7432e867d0936001c00d852900a203ec0f984e30d66104c10983e10062028409b882300b21a641d18135046e150c0ef80390b46168422a846702ee05ac0f688790ae61eb4164835906ae03e407782ad04e205340c4855480b3126c003801b0a5201440f984e3042600c400e81d7007e05dc2348225048100fe24d8007003604ac0d180a28073126c003801b0a5204ac0ef81170061007624d80070036000c345801d0936001c00d85290d8210dc10f81ff0e821bbc05082bb016a00e4308860f0b4a1eb411884cf100900e624d85e315ca113c3cd8180803b1a2c24d8007003600740ff8740803f04dc0b0401d8062126c003801b04ca000a003c0f5000b001403b849b00e6006c056801f007e001c02e86830dce198439086b9020e00e420f806f00b20072037c05d0dce001c09b86b880bb126c039801b003e001c005866f0cf219540028077015a051c04340078a3a) (q (ReplayFast.packedGroup 6 0xb0c1a0800f05ca00bc0ad817e801f02842e6800f0b89004e009800b800200c403a800900e6003407182470362105423e87630d16028400580fd06da0f643a0896b03c6186402080b702fd002e00080310d160284004872d0cd211f420a80e3048e018c00e82c30682062c22e84510036007c03a8009044a00644b889450015006e01a81050035007600080630062091c00e801f82ee02cc57880f7020500763a080a100121cb4334841507c201d42788225003a193c32880190ab215fc163835b082a1274465812d018d0076004800100c603ec081803903c5006e05c883d05c9006605086530c9e003e2d2878d0ff6082c54b400b84d60a4a003c3e1001211f455181dd0c0e182c3ce87d30c4e22ac15a802b037e09ac41c82d3067a0d140054001800e00040078423017e00c2000c031001e2c340008740801f002400784e5006204f40038a250002006421080be803300c400680e300361aca007c0070012003407180010062004409e845f001e009c3b186c10e820aec345880b0142133c037400f806200043a0800700120d040b48001002204f422f872d0ec60b0c092815f0c1e182c23f847b0b961eb4300862705be02d40fb800e802310843a0400f85aa15742df83b5133e085a000c001000e117c004800f09ca159c31e86490c86191432387d30b2e163430585c90c020064134801d026607c42118a17008e0f1c4dc89fd017a066c1ae815707ee0ce423b847f057e0b140a5816f005200bc00882ed031a01442c7839f127e01c200ec0070012003c272800d01c6007403e8022803b007c00740198012139400385670c86182c5778030801f002400680e30032009c046801d000e003c000845f0ae218442d28031010a1a2a007c009001a038c007807d0d810006004800d01c6001c00084e5004201f403b8023806204f42b386b90c920224337402180020084003842303e20024104845f01ca28a2010c001003f001c00484e5006204f4512804f001a038c00dc057022205da000c009001a038c00c802300620234004800d01c601f4013801d00ea001c360842303e2002400680e3004e117c23e89630c0e182c121879d0fa6189c55084a302960ce4472823f000205dc13383b109e2143a00cc7630032001c004868b006204f403a845f0142003c104888305660b1c00d82330992133428c86070c22183c30587d30a921eb43138017127a25d44c68a830179003e00c82db001e004a00dc13d08be168c2d087ad0a8a1e442e4898d013e26e405e827d0396160200cc007082a108c009c2b90d81003e018813d00ea0024003845f02d211f41f08aa310020d1419e860703ca1e743e988ab00560ad413582d3001716fc2e0821703f613b41da8990800f00240188007001e11a4272807300b202143c486430fee02aa003c0070062003c0398469027a028c0488009103a19242d2859700b22a64034885901fe02fc09c8591044e004c21282cb05e20c440d0819f03c20632003c009001a006c0188073001e002c0138163000e0162005c1a700b10026018801f0066026400c8021073e03f4004800b007a04dc11b85a30ae6033c05d80d1004a008400c813703fa08da01ec09901fa0e7c039845b09fa19242ba80cf017600f2012c02502ed00f6171817701a6009606f8252803f007c00c800b001200c402c8025005a1a0a00fc6830012007c00c80210cde01640658155153a19f200fc2470cdd006601986ef0ec60084345839b014e002400c801f0d81006634583d90196091c00c84e28067002c004802581960362007c0030ee9002e0108031007a002c029842303e2117c09e80f101de04ec2c986690e5a1a2c02581a104da01242d185a10f5a1e443b189b913fa0092005c0090196003c0bb82430015003e010800f006200f402980c5084607c422f813d0d1604e4077859b0b42164c2a28791010606840cd815701c204c401981850099014e00180590eea069c3b0403d806200f43608021009f0f34337403d801e002406582ba804b0e6c04d8095045d003e0048031001e10640128aef0c22163406180e10d9a05da012c003017e1dd2007c031027a003c039845f082a053c360400f806201d40048021001e032c039841515de181c305879d0c8604ec3458099025205dc47280e7016d003e01880cb048e01cc22f8aef0c16190c00581770f0e04a4340868a8017034c06e85cf01b50026004803101c6027400780248013038c005868b00b2038c0048021006200f420a80250caa19e422d8399091a19242dc85a5064e025c122815b01f205dc02f8080807b038c01080090062116c0128399091a192432186450b4a15d42f2860b0b9205cc42a805b0202029c029822d0ff204fc0278551012e195401e405b804a00c402d817708b6123432285c910aa190c30581730c9216942dc814f012e195402fc05f007a057202dc08f019200940aa80ad0876022c030824500b606bc0e882f680c3021c03f400b80160092010c06b004100b609b842308b6014a003c003027a05242d087910e8e001c046801d84d208f2003c469027a02c400384cd0039001e234813d0f6e16843c8835d0a8a001c058802d0d72290c39c402d827a1edc2d0879108d203ac186806504721514050802d07260b243598255006615340b6402180120084028824509c6298c049405b811e) (ReplayFast.packedGroup 4 0x80423e82ba80330044009c07701550046004800d01c600040088012802b108c00483f10c16189c30380750fa615ac1138229055a11ec4344013804e0362008c009001a038c000801101be009c12180448023002400680e302ee004c00a83a3006201d4053802d00760b8c04880a300b2009c2cd85a30b42115423382650f3a1eb43c880a9011a090c271841304d202941f0817506ae0d64008401582ee004c34586ef04ca002400680e30e82009c1ec807a8027004c1d18031014e0b8c22d80728027002400680e30d161b04123802707b222742714011855a085c06a40078012002c272800700e61abc32b86b90cde116c0188043014201d431e86490c8a030450882bd0fa615242e4813f025a0fac163835706b2005c02e82ad0dbe06640e0898a800f002c004800d01c600040d880730062116c0038421002204440848177024603c43c340118682108422d800909ca11f450e400780221ce415c80110e7201d422d84150876091c0668006802301d422d800909ca005402180a10c7a192432186450182284415e87d30a92182c2e483eb05660b1c1ab835912ea005c02e8a83040a019c283400f8732139403688cb0abe17f432780170385002e3608009001a038c00081b100e6091c018800b04de19a439687630d1603d400987410022))) (q (ReplayFast.packedGroup 3 0x34334813700ea13bc1c7898d119617ac2af864f132a005c002401980021a2a007c94512e224f44c6898f05250006004800d002200042728399000e038c0188075026e006c1ea80370142099403680c102ee232c04880a30032115406f85fd0c9e003c58e83b3059a0f3c07681068037001c0188137000600441cc800909ca016403c815508b6183433e804310ea0afc32186250c161bcc1348377059e0a3423b805505cd0066008800909ca119c1638a10800f001c008c0110ec60044000803100ea002400680e3004e02ac001866101ae006435c807d007e1ce437e8421044a1e1c31e86450b4e1f4c2e480f301d2) (q (ReplayFast.packedGroup 2 0x19a439680190142220c1638005044a08cc2cd85a30b421f4c43c87ad0f22003a002c0110032000400584230062220c16482c70142002400680e30e5a19a409b817711ca052c002801707c613b4228898f002a18442678812802f076c31c8233122a168c0a2887912fd00160088001001600c400c80a10012) (ReplayFast.packedGroup 1 0x300021d8a001c0070026000600080030eea0044000800b08460024018813700ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2281643 : (runProg 6 (evenMask 217) (s2281643,get4 s2281643 0) p2281643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2281643 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1203,Z2616,Z3762⟩,⟨(R u71 Z369 71),(R u91 Z1584 91),Z2817,(R Z3950 u76 76)⟩,⟨Z774,(R u101 Z1901 101),Z3230,Z4060⟩,⟨Z1022,(R u37 Z2285 37),Z3500,Z1022⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R u50 Z2659 50),Z3823⟩,⟨Z456,Z1636,(R Z2881 u64 64),Z3976⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1939 101),(R u124 Z3297 124),(R Z4085 u106 106)⟩,⟨(R Z1102 u30 30),Z2346,Z3568,(R Z1102 u30 30)⟩⟩,⟨⟨Z186,(R u91 Z1425 91),(R u37 Z2703 37),Z3875⟩,⟨Z609,(R u50 Z1724 50),(R u57 Z2921 57),(R Z3997 u126 126)⟩,⟨Z891,Z2028,Z3328,(R Z4112 u126 126)⟩,⟨(R u7 Z1137 7),(R Z2432 u79 79),Z3651,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1540,Z2767,(R Z3921 u106 106)⟩,⟨(R u7 Z707 7),(R Z1842 u44 44),(R u124 Z3096 124),(R Z4022 u90 90)⟩,⟨(R Z966 u67 67),(R (R Z2140 u44 44) u58 58),Z3434,(R Z4136 u106 106)⟩,⟨Z1183,(R u57 (R u50 Z2490 50) 57),Z3707,Z1183⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1212,(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u1 Z395 1),(R u91 Z1592 91),Z2834,(R Z3956 u76 76)⟩,⟨Z778,(R u37 Z1907 37),(R Z3234 u64 64),Z4066⟩,⟨Z1034,(R u101 Z2317 101),Z3510,Z1034⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1245 57),(R u124 Z2678 124),Z3829⟩,⟨Z460,Z1654,(R Z2885 u64 64),(R Z3981 u90 90)⟩,⟨Z869,(R u37 (R u7 Z1962 7) 37),(R u124 Z3308 124),Z4093⟩,⟨Z1109,Z2359,Z3596,Z1109⟩⟩,⟨⟨Z264,Z1447,(R u101 Z2729 101),Z3879⟩,⟨Z635,(R u50 Z1732 50),(R u57 Z2925 57),Z4002⟩,⟨(R (R Z916 u90 90) u114 114),Z2034,Z3339,Z4118⟩,⟨(R u7 Z1146 7),(R (R Z2456 u44 44) u64 64),Z3656,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1555,(R u50 Z2771 50),(R Z3935 u126 126)⟩,⟨(R u7 Z720 7),Z1868,(R u57 Z3111 57),(R Z4027 u90 90)⟩,⟨Z982,(R u107 Z2201 107),Z3443,Z4149⟩,⟨Z1189,(R u50 Z2548 50),Z3713,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1219,(R (R Z2646 u113 113) u123 123),Z3783⟩,⟨Z444,Z1606,Z2853,Z3961⟩,⟨Z800,(R u37 Z1912 37),Z3246,(R Z4070 u106 106)⟩,⟨Z1051,Z2332,Z3521,Z1051⟩⟩,⟨⟨Z155,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 Z2682 124),Z3835⟩,⟨(R (R Z567 u11 11) u28 28),Z1658,Z2906,Z3986⟩,⟨Z876,(R u101 (R u71 Z1988 71) 101),Z3317,Z4101⟩,⟨Z1124,Z2382,Z3615,Z1124⟩⟩,⟨⟨Z285,(R (R Z1495 u89 89) u125 125),(R u50 Z2754 50),Z3884⟩,⟨(R Z678 u30 30),Z1765,(R (R u57 Z2929 57) u58 58),Z4010⟩,⟨(R Z938 u27 27),Z2055,Z3375,Z4124⟩,⟨(R u71 Z1163 71),Z2469,Z3663,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1563,Z2795,(R Z3941 u76 76)⟩,⟨Z761,(R u37 Z1876 37),(R u57 Z3118 57),(R Z4033 u90 90)⟩,⟨(R Z994 u28 28),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3452,(R Z4160 u126 126)⟩,⟨Z1195,(R (R u50 Z2563 50) u58 58),Z3746,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1223,(R u50 Z2651 50),Z3791⟩,⟨Z452,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2858,Z3968⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R Z3262 u123 123),(R Z4077 u126 126)⟩,⟨Z1080,Z2341,Z3545,Z1080⟩⟩,⟨⟨Z161,(R u91 Z1372 91),Z2692,Z3866⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2910,(R Z3990 u106 106)⟩,⟨(R u50 Z880 50),Z2011,Z3322,(R Z4105 u106 106)⟩,⟨Z1128,(R Z2408 u43 43),Z3619,Z1128⟩⟩,⟨⟨Z293,(R (R Z1499 u89 89) u125 125),Z2762,(R Z3903 u90 90)⟩,⟨Z689,(R Z1814 u67 67),(R u124 (R u122 Z3091 122) 124),(R Z4018 u90 90)⟩,⟨(R u91 Z948 91),(R u57 Z2074 57),Z3385,Z4130⟩,⟨(R u71 Z1174 71),Z2484,Z3689,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1579 u27 27),Z2807,(R Z3946 u76 76)⟩,⟨Z769,(R u101 Z1891 101),(R (R Z3182 u30 30) u64 64),Z4054⟩,⟨Z1017,(R u124 Z2266 124),Z3471,(R Z4167 u126 126)⟩,⟨Z1199,Z2594,Z3757,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1205,Z2618,Z3763⟩,⟨(R u71 Z370 71),(R u91 Z1586 91),Z2824,(R (R Z3951 u76 76) u106 106)⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),Z3231,Z4061⟩,⟨Z1023,Z2299,Z3501,Z1023⟩⟩,⟨⟨(R u65 Z70 65),Z1228,(R u50 Z2660 50),Z3826⟩,⟨Z457,Z1641,Z2882,(R Z3978 u126 126)⟩,⟨Z864,(R u101 Z1940 101),Z3298,(R Z4086 u106 106)⟩,⟨Z1103,Z2348,Z3569,Z1103⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u124 (R u91 Z1427 91) 124),(R u37 Z2710 37),Z3876⟩,⟨(R Z620 u5 5),(R u50 Z1726 50),(R u57 Z2922 57),Z3998⟩,⟨Z902,Z2030,Z3333,Z4113⟩,⟨(R u7 Z1139 7),Z2435,Z3652,(R u7 Z1139 7)⟩⟩,⟨⟨Z334,(R (R Z1551 u90 90) u126 126),Z2768,Z3925⟩,⟨(R u7 Z713 7),(R Z1843 u44 44),(R u124 (R Z3103 u123 123) 124),(R Z4023 u90 90)⟩,⟨Z970,(R (R Z2141 u44 44) u58 58),Z3436,(R (R Z4138 u106 106) u126 126)⟩,⟨Z1184,(R u57 (R u50 Z2493 50) 57),Z3708,Z1184⟩⟩⟩,⟨⟨⟨Z35,Z1213,(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R u1 Z404 1),Z1594,Z2837,(R (R Z3958 u76 76) u126 126)⟩,⟨Z780,(R u37 Z1908 37),(R Z3235 u64 64),Z4067⟩,⟨(R Z1044 u5 5),(R (R Z2325 u105 105) u125 125),Z3512,(R Z1044 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1253 57),Z2679,Z3830⟩,⟨(R (R (R (R Z489 u73 73) u76 76) u90 90) u106 106),Z1655,Z2886,Z3983⟩,⟨(R u50 Z871 50),(R u37 (R u7 Z1971 7) 37),(R u124 Z3309 124),Z4095⟩,⟨Z1112,Z2370,Z3610,Z1112⟩⟩,⟨⟨Z267,(R Z1469 u30 30),(R u101 Z2742 101),Z3880⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1734,(R u57 Z2926 57),Z4005⟩,⟨Z917,Z2051,Z3353,Z4119⟩,⟨(R u7 Z1148 7),(R (R Z2458 u44 44) u64 64),Z3658,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1556,(R u50 Z2772 50),Z3937⟩,⟨(R u7 Z725 7),Z1869,(R u57 Z3112 57),(R Z4029 u90 90)⟩,⟨Z989,(R u107 (R u75 Z2203 75) 107),Z3445,(R Z4151 u126 126)⟩,⟨Z1191,(R u50 Z2557 50),Z3715,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1220,Z2647,Z3784⟩,⟨Z446,Z1614,Z2855,(R Z3962 u90 90)⟩,⟨Z804,(R u37 Z1913 37),(R (R Z3258 u123 123) u125 125),Z4072⟩,⟨Z1054,Z2335,Z3530,Z1054⟩⟩,⟨⟨Z158,(R (R Z1312 u28 28) u58 58),Z2683,Z3841⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2907,Z3987⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1997 71) 101),Z3318,Z4102⟩,⟨Z1125,Z2385,Z3616,Z1125⟩⟩,⟨⟨Z287,(R (R Z1496 u89 89) u125 125),Z2755,Z3886⟩,⟨Z679,(R Z1787 u43 43),(R u57 Z3010 57),Z4013⟩,⟨(R Z943 u27 27),Z2056,Z3380,Z4125⟩,⟨(R u71 Z1165 71),Z2470,Z3665,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1568,(R (R Z2800 u114 114) u126 126),(R (R Z3942 u76 76) u90 90)⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u64 64),Z4050⟩,⟨(R Z995 u28 28),(R u107 Z2254 107),Z3456,Z4161⟩,⟨Z1196,(R (R u50 Z2565 50) u58 58),Z3753,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1224,Z2653,Z3792⟩,⟨Z453,(R (R Z1630 u30 30) u64 64),Z2859,(R Z3971 u106 106)⟩,⟨Z833,(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125),Z4078⟩,⟨(R Z1098 u30 30),Z2342,Z3563,(R Z1098 u30 30)⟩⟩,⟨⟨Z164,(R u91 (R u75 Z1373 75) 91),(R u124 Z2693 124),Z3868⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z2911,Z3992⟩,⟨Z881,Z2022,Z3324,Z4107⟩,⟨Z1129,(R u107 Z2409 107),Z3620,Z1129⟩⟩,⟨⟨(R u7 Z305 7),Z1528,(R u50 Z2764 50),Z3907⟩,⟨Z699,Z1818,(R u124 (R u122 Z3092 122) 124),(R Z4019 u90 90)⟩,⟨(R u91 Z952 91),Z2122,Z3386,Z4131⟩,⟨(R u71 Z1175 71),Z2485,Z3691,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1580 91),Z2808,(R Z3947 u76 76)⟩,⟨Z770,(R u101 Z1892 101),(R (R Z3183 u30 30) u58 58),Z4055⟩,⟨Z1018,Z2276,Z3472,Z1018⟩,⟨Z1200,Z2613,Z3758,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1209,Z2626,Z3764⟩,⟨Z386,Z1588,Z2829,(R Z3953 u76 76)⟩,⟨Z776,Z1905,(R Z3232 u64 64),(R Z4063 u126 126)⟩,⟨Z1025,(R u101 Z2304 101),Z3505,Z1025⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u50 Z2663 50),Z3827⟩,⟨Z458,Z1642,(R Z2883 u64 64),Z3979⟩,⟨Z866,Z1957,Z3299,Z4089⟩,⟨Z1106,Z2349,Z3570,Z1106⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u124 (R u91 Z1429 91) 124),(R u37 Z2712 37),Z3877⟩,⟨(R Z621 u5 5),(R u50 Z1728 50),(R u57 Z2923 57),(R Z3999 u90 90)⟩,⟨(R (R Z912 u90 90) u114 114),Z2031,Z3335,(R Z4114 u106 106)⟩,⟨(R u7 Z1143 7),Z2444,Z3653,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1552 u90 90) u126 126),Z2769,Z3929⟩,⟨(R u7 Z714 7),(R Z1844 u44 44),(R u57 Z3106 57),(R Z4024 u90 90)⟩,⟨Z976,(R Z2142 u58 58),Z3437,(R Z4139 u106 106)⟩,⟨Z1186,(R u57 (R u50 Z2497 50) 57),Z3710,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1215,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z440,(R u91 Z1597 91),Z2839,(R Z3959 u76 76)⟩,⟨Z798,(R u37 Z1910 37),(R Z3236 u64 64),Z4068⟩,⟨(R Z1049 u5 5),Z2329,Z3515,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1254 57),Z2680,Z3832⟩,⟨(R (R (R (R Z490 u73 73) u76 76) u90 90) u106 106),Z1656,Z2887,Z3984⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1973 7) 37),Z3310,(R Z4099 u126 126)⟩,⟨Z1115,(R (R Z2376 u106 106) u126 126),Z3613,Z1115⟩⟩,⟨⟨(R Z269 u5 5),(R Z1470 u30 30),(R (R Z2748 u113 113) u125 125),Z3881⟩,⟨Z652,(R (R Z1762 u106 106) u114 114),(R u57 Z2927 57),Z4007⟩,⟨Z921,Z2053,Z3372,Z4122⟩,⟨(R u7 Z1149 7),(R (R Z2460 u44 44) u64 64),Z3660,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1557,Z2773,(R Z3939 u76 76)⟩,⟨Z758,Z1870,(R u57 Z3116 57),(R Z4030 u90 90)⟩,⟨(R Z992 u28 28),(R u107 (R u75 Z2205 75) 107),Z3446,Z4152⟩,⟨Z1193,(R u50 Z2560 50),Z3733,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,(R u50 Z2648 50),Z3786⟩,⟨Z447,(R (R Z1627 u28 28) u30 30),Z2856,Z3964⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125),Z4074⟩,⟨Z1058,Z2339,Z3531,Z1058⟩⟩,⟨⟨Z159,(R (R Z1313 u30 30) u58 58),(R u124 Z2690 124),Z3854⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2908,Z3988⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),Z3319,Z4103⟩,⟨Z1126,Z2392,Z3617,Z1126⟩⟩,⟨⟨Z289,(R Z1497 u125 125),(R u50 Z2758 50),(R Z3895 u76 76)⟩,⟨Z680,(R Z1791 u43 43),(R u124 (R u122 Z3089 122) 124),(R Z4015 u126 126)⟩,⟨(R u91 Z945 91),Z2057,Z3382,(R Z4128 u126 126)⟩,⟨(R u71 Z1167 71),Z2482,Z3666,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1569,(R (R Z2804 u114 114) u126 126),(R Z3944 u76 76)⟩,⟨Z765,(R u101 Z1889 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4051⟩,⟨(R Z996 u28 28),(R u124 (R u107 Z2255 107) 124),Z3458,(R Z4163 u126 126)⟩,⟨Z1197,(R (R u50 Z2566 50) u58 58),Z3754,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1225,Z2654,Z3801⟩,⟨Z454,(R (R Z1631 u28 28) u64 64),Z2863,Z3973⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R u124 Z3295 124),Z4079⟩,⟨(R Z1100 u30 30),Z2343,Z3564,(R Z1100 u30 30)⟩⟩,⟨⟨Z179,(R u91 (R u75 Z1375 75) 91),(R Z2696 u114 114),Z3873⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z3994⟩,⟨(R u50 Z882 50),Z2025,Z3325,Z4109⟩,⟨(R u7 Z1132 7),(R u107 Z2414 107),Z3632,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1529,(R u50 Z2765 50),Z3915⟩,⟨Z702,Z1830,(R u124 (R u122 Z3093 122) 124),(R Z4020 u90 90)⟩,⟨(R u91 Z954 91),Z2126,Z3390,(R Z4133 u106 106)⟩,⟨Z1177,Z2486,Z3692,Z1177⟩⟩,⟨⟨(R u71 Z367 71),Z1581,Z2811,(R Z3948 u76 76)⟩,⟨Z771,(R u101 Z1895 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4056 u106 106)⟩,⟨Z1020,(R u37 Z2278 37),Z3477,Z1020⟩,⟨Z1201,Z2614,Z3759,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1210,Z2627,Z3775⟩,⟨(R u1 Z392 1),(R u91 Z1590 91),Z2833,(R Z3955 u76 76)⟩,⟨Z777,(R u37 Z1906 37),(R Z3233 u64 64),Z4064⟩,⟨Z1028,(R u101 Z2311 101),Z3509,Z1028⟩⟩,⟨⟨Z87,(R u57 Z1244 57),Z2666,Z3828⟩,⟨Z459,Z1653,(R Z2884 u64 64),Z3980⟩,⟨(R u50 Z868 50),Z1958,(R u124 Z3307 124),Z4090⟩,⟨Z1107,Z2351,Z3589,Z1107⟩⟩,⟨⟨Z261,(R u124 Z1438 124),Z2722,Z3878⟩,⟨(R Z625 u5 5),(R u50 Z1729 50),(R u57 Z2924 57),Z4001⟩,⟨(R (R Z914 u90 90) u114 114),Z2033,Z3337,(R Z4115 u106 106)⟩,⟨(R u7 Z1145 7),Z2450,Z3654,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1553,(R u50 Z2770 50),Z3931⟩,⟨(R u7 Z719 7),Z1865,(R u57 Z3110 57),(R (R Z4025 u90 90) u106 106)⟩,⟨Z977,(R (R Z2143 u44 44) u58 58),Z3439,Z4148⟩,⟨Z1187,(R u57 Z2499 57),Z3712,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1217,(R Z2645 u123 123),Z3782⟩,⟨Z443,(R Z1603 u79 79),Z2841,Z3960⟩,⟨Z799,(R u37 Z1911 37),Z3237,Z4069⟩,⟨Z1050,Z2330,Z3519,Z1050⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 Z2681 124),Z3833⟩,⟨Z557,Z1657,Z2894,Z3985⟩,⟨Z875,(R u37 (R u7 Z1974 7) 37),(R Z3314 u126 126),(R Z4100 u126 126)⟩,⟨Z1123,(R (R Z2380 u106 106) u126 126),Z3614,Z1123⟩⟩,⟨⟨(R Z270 u5 5),Z1487,Z2753,Z3882⟩,⟨(R Z675 u30 30),(R (R Z1763 u106 106) u114 114),(R u57 Z2928 57),(R Z4008 u106 106)⟩,⟨Z924,Z2054,Z3373,Z4123⟩,⟨(R u71 Z1161 71),(R (R Z2461 u44 44) u64 64),Z3661,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1562,Z2783,(R Z3940 u76 76)⟩,⟨Z759,(R u37 Z1875 37),(R u57 Z3117 57),(R (R Z4032 u90 90) u126 126)⟩,⟨Z993,(R u107 (R u75 Z2214 75) 107),Z3449,Z4158⟩,⟨Z1194,(R (R u50 Z2562 50) u58 58),Z3745,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,(R u50 Z2650 50),Z3789⟩,⟨Z450,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2857,Z3965⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),Z4075⟩,⟨Z1076,Z2340,Z3534,Z1076⟩⟩,⟨⟨Z160,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u124 Z2691 124),Z3861⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2909,Z3989⟩,⟨(R u50 Z879 50),(R u101 (R u71 Z2000 71) 101),Z3321,Z4104⟩,⟨Z1127,(R Z2404 u43 43),Z3618,Z1127⟩⟩,⟨⟨Z290,(R (R Z1498 u89 89) u125 125),(R u50 Z2760 50),Z3899⟩,⟨Z682,(R u107 Z1799 107),(R u124 (R u122 Z3090 122) 124),Z4016⟩,⟨Z947,(R u57 Z2070 57),Z3384,(R Z4129 u126 126)⟩,⟨(R u71 Z1171 71),Z2483,Z3670,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1574 u27 27),Z2806,(R Z3945 u76 76)⟩,⟨Z768,(R u101 Z1890 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4053⟩,⟨Z1003,(R u124 (R u107 Z2257 107) 124),Z3469,Z4164⟩,⟨Z1198,(R (R u50 Z2567 50) u58 58),Z3756,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1226,Z2657,Z3820⟩,⟨Z455,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2880 u64 64),Z3975⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R u124 Z3296 124),Z4082⟩,⟨(R Z1101 u30 30),Z2345,Z3566,(R Z1101 u30 30)⟩⟩,⟨⟨Z180,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2700,Z3874⟩,⟨Z605,Z1712,(R u57 Z2920 57),Z3995⟩,⟨(R u50 Z884 50),Z2027,Z3327,Z4110⟩,⟨(R u7 Z1135 7),(R u107 Z2420 107),Z3644,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1534,(R u50 Z2766 50),Z3918⟩,⟨Z704,(R Z1839 u44 44),(R u124 (R u122 Z3094 122) 124),(R Z4021 u90 90)⟩,⟨(R u91 Z958 91),(R (R Z2138 u44 44) u58 58),Z3433,(R Z4135 u106 106)⟩,⟨Z1182,Z2487,Z3696,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1583,Z2815,(R Z3949 u76 76)⟩,⟨Z772,(R u101 Z1896 101),Z3211,Z4058⟩,⟨Z1021,(R u37 Z2281 37),Z3483,Z1021⟩,⟨Z1202,Z2615,Z3760,Z1202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2281643 ok2281643)
