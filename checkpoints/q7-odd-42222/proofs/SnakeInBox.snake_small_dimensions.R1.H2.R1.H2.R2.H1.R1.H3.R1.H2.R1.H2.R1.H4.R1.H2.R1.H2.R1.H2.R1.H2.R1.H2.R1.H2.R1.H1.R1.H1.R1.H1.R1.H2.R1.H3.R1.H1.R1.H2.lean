import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 53328528777241) (lf 139101174472885) (lf 53332622835744)) (node (node (lf 9887797112474236461060) (lf 117659287601196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239321546787) (lf 11953832472922519257092) (lf 139654017433774)) (node (node (lf 46732801155093) (lf 17047224384) (lf 46732801155093) (lf 46732801155093)) (lf 130304007577741) (lf 7315496973) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 15436906598) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 123709622493385) (lf 3342685))) (node (node (node (lf 873787397950718084) (lf 17046896664) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454623) (lf 34638576148511) (lf 61029808136231)) (node (node (lf 647199) (lf 117659824472116) (lf 647199) (lf 647199)) (lf 127005875298467) (lf 98531217821735768159698950) (lf 811059)) (node (node (lf 99516071190661) (lf 16643981379) (lf 99516071190661) (lf 99516071190661)) (lf 7449600047) (lf 1712335) (lf 3195157)) (node (lf 120407060603027) (lf 531458844581478422) (lf 8255168603) (lf 3252619))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 3422855203) (lf 140200551866527) (lf 128108474212521)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 97318121824393) (lf 128107668906183) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622121) (lf 5839167571) (lf 3227941)) (node (lf 121506840682637) (lf 106115288703145) (lf 68725987057693) (lf 12482723847))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552483) (lf 7121298999747529801888) (lf 8389501005)) (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 102266259734699) (lf 876635) (lf 8389492828)) (node (node (lf 13745439023113) (lf 15302557780) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 531476438915366934) (lf 3227973)) (node (lf 6375596055) (lf 855787295844155546) (lf 139103053652125) (lf 14362402902)))) (node (node (node (node (lf 548883) (lf 10201096216) (lf 548883) (lf 548883)) (lf 35736342700049) (lf 103915996946589) (lf 123709823844512)) (node (node (lf 112710479126669) (lf 136350985551916) (lf 112710479126669) (lf 112710479126669)) (lf 56628540153895) (lf 125907571875973) (lf 7382859824)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488486540) (lf 14027432077) (lf 3211529)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140413874196) (lf 136903762026649) (lf 3277151))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 106115691405487) (lf 531485236082032678)) (node (node (lf 1302673) (lf 136351522422836) (lf 1302673) (lf 1302673)) (lf 1384489) (lf 8486466157489704943750) (lf 2040037)) (node (node (lf 117108525670533) (lf 2080835) (lf 117108525670533) (lf 117108525670533)) (lf 16040468655) (lf 53331750395977) (lf 3227927)) (node (lf 981871590655615122) (lf 104465954168982) (lf 14765744282) (lf 10200743943))) (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 11476983971) (lf 1581121) (lf 1117020815994978472)) (node (node (lf 14026940557) (lf 138550679928886) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 1867855) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 5839151123) (lf 3309863)) (node (lf 8117288054694580748428) (lf 136902151184553) (lf 105180088500219139439820828) (lf 548871))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565667) (lf 869299194036617376) (lf 13429788191944845393964)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 216197523944275980) (lf 1794253) (lf 17114710206)) (node (node (lf 17593863946248) (lf 17047388244) (lf 17593863946248) (lf 17593863946248)) (lf 106114751733905) (lf 14497276054) (lf 3260743)) (node (lf 12819112095) (lf 103366643761306) (lf 9298167940976408625308) (lf 1867911)))) (node (node (node (node (lf 1204357) (lf 13892780056) (lf 1204357) (lf 1204357)) (lf 87045020344130017658339344) (lf 9298010295745849426076) (lf 7181492323)) (node (node (lf 112711552835717) (lf 102266661453876) (lf 112711552835717) (lf 112711552835717)) (lf 88859811084653856798556166) (lf 125908377182341) (lf 1007735)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 15906611405) (lf 3244301)) (node (node (lf 50031738724379) (lf 17047715964) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 9150593986187843240136) (lf 3342691))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 106115691372703) (lf 130857454854310)) (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (lf 216195324652584968) (lf 44535120453641) (lf 2072789)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 53331750363153) (lf 3277083)) (node (lf 414348759850500116) (lf 106115288719541) (lf 53332555816989) (lf 11274616839))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 29139809902627) (lf 35738289045536) (lf 7315742763)) (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 8255135803)) (node (node (lf 118208171532435) (lf 16643981391) (lf 118208171532435) (lf 118208171532435)) (lf 3288702993) (lf 51132995510293) (lf 3326251)) (node (lf 8117414157133615890572) (lf 9150449853405433594008) (lf 121510733455517) (lf 13422362631))) (node (node (node (lf 110511187370117) (lf 102266124582956) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063557) (lf 581699) (lf 138554371768524)) (node (node (lf 46730922074131) (lf 13893107776) (lf 46730922074131) (lf 46730922074131)) (lf 103915728511147) (lf 1679437) (lf 17114710206)) (node (node (lf 88520954929289) (lf 136353804124246) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 123709622509781) (lf 3244363)) (node (lf 855771900802187414) (lf 106115557187741) (lf 12913148743045081579550) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 15302066200) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 35738356244511) (lf 15638241477)) (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (lf 100617059377319) (lf 1630279) (lf 1007715)) (node (node (lf 117108525670547) (lf 1867843) (lf 117108525670547) (lf 117108525670547)) (lf 3154468903) (lf 663631) (lf 3244303)) (node (lf 87421711769747) (lf 279253416822489110) (lf 1794139) (lf 3244399))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773776) (lf 105015911309487) (lf 128108608659625)) (node (node (lf 2214731785) (lf 12214460470) (lf 2214731785) (lf 2214731785)) (lf 26391030824968) (lf 40136872591368) (lf 1745077)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 123709085556881) (lf 3244321)) (node (lf 121506840682651) (lf 106115288719513) (lf 53332555767885) (lf 12080021511))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 106115691421873) (lf 1941613)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 745551) (lf 68727664902236)) (node (node (lf 7895918115861830975622) (lf 2080847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477585) (lf 50583239688212) (lf 3277119)) (node (lf 4228128799) (lf 549473243359494186) (lf 139103322218701) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 109962706092076) (lf 110512261177481) (lf 110512261177481)) (lf 125905692565637) (lf 1630403) (lf 13503516619794991923246)) (node (node (lf 29139004497941) (lf 15302393920) (lf 29139004497941) (lf 29139004497941)) (lf 95119232770189) (lf 6241755205) (lf 3227907)) (node (node (lf 88520954912905) (lf 126458870415456) (lf 88520954912905) (lf 88520954912905)) (lf 3691405347) (lf 136904298930391) (lf 3211601)) (node (lf 35736342749209) (lf 139100906021037) (lf 53332689952801) (lf 2080903))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (lf 35736342732817) (lf 106115557073053) (lf 53332488618016)) (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613411) (lf 11953868503918561476612) (lf 7449976881)) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (lf 6936768500368374268044) (lf 14027432133) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 16644866168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 136904298930389) (lf 3162463))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 11732417495893935505438) (lf 531485236082262086)) (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 127005875364007) (lf 127008023060679) (lf 679987)) (node (node (lf 117108257235077) (lf 16644595832) (lf 117108257235077) (lf 117108257235077)) (lf 11879702699) (lf 1695943) (lf 3227925)) (node (lf 120409073885339) (lf 105015642742935) (lf 6376087579) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 136349911810076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6644080675) (lf 140200551833775) (lf 136904835670185)) (node (node (lf 5436219409) (lf 15302311990) (lf 5436219409) (lf 5436219409)) (lf 101716168335497) (lf 128107132035269) (lf 7986798647)) (node (node (lf 87421443301523) (lf 14362992726) (lf 87421443301523) (lf 87421443301523)) (lf 3288719401) (lf 6107603027) (lf 3309861)) (node (lf 121506572181645) (lf 106115288703129) (lf 68725718556749) (lf 12483354682))) (node (node (node (lf 79790579942186610048679940) (lf 15302197288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517145063587) (lf 869299194305118384) (lf 8389500973)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 102266259726498) (lf 12175328519692063703106) (lf 16980484285)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 531472590289027094) (lf 3342661)) (node (lf 6375858207) (lf 104466222637226) (lf 9298167940976811344076) (lf 15033171975)))) (node (node (node (node (lf 548899) (lf 13087473688) (lf 548899) (lf 548899)) (lf 53328528744465) (lf 139100905971869) (lf 123709823778976)) (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (lf 56628540137507) (lf 125908377247941) (lf 60480387940400)) (node (node (lf 83417800140907063963435012) (lf 1695939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709974640019669132) (lf 14832738501) (lf 3227913)) (node (node (lf 7969822190145161560200) (lf 17047535718) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140413874196) (lf 123709622395033) (lf 3318163))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (lf 123705863938193) (lf 106115691405471) (lf 131407277777095)) (node (node (lf 1433745) (lf 138550545711156) (lf 1433745) (lf 1433745)) (lf 26940786663461) (lf 1646665) (lf 2040021)) (node (node (lf 117110136348821) (lf 2080963) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 5436448841) (lf 3277079)) (node (lf 981886983952621714) (lf 101167352037526) (lf 1810525) (lf 10201653272))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 93469629776035) (lf 35738356162593) (lf 7449976939)) (node (node (lf 10805715081) (lf 17047142454) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 8389615723)) (node (node (lf 118208171548823) (lf 1867983) (lf 118208171548823) (lf 118208171548823)) (lf 3288703017) (lf 1744981) (lf 3326247)) (node (lf 8117414157133615939732) (lf 136902151184537) (lf 123709890978005) (lf 1597447))) (node (node (node (lf 92918464454789) (lf 17047027752) (lf 92918464454789) (lf 92918464454789)) (lf 99517413531813) (lf 869298094524989600) (lf 139104127590573)) (node (node (lf 84672462880915) (lf 13087801408) (lf 84672462880915) (lf 84672462880915)) (lf 486415151055323172) (lf 1794255) (lf 2089150)) (node (node (lf 17593863929864) (lf 123159664394326) (lf 17593863929864) (lf 17593863929864)) (lf 797232803100295312) (lf 118761685827734) (lf 3342663)) (node (lf 10671579287) (lf 104466155389082) (lf 53332690034775) (lf 15435874311)))) (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (lf 87046200935750735069642768) (lf 1564735) (lf 6913024035)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (lf 88859811120685952352403462) (lf 8412670172896167502018) (lf 974947)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 14832738445) (lf 3326221)) (node (lf 50031738707987) (lf 1499191) (lf 9150593986187843240088) (lf 3178861))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 140200686117047) (lf 127558852591782)) (node (node (lf 1695903) (lf 12214362166) (lf 1695903) (lf 1695903)) (lf 26391030841380) (lf 44535120437257) (lf 2072757)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 5436416017) (lf 3326235)) (node (lf 414348759850500108) (lf 101717107974313) (lf 68725718605909) (lf 11275395112))) (node (node (node (lf 1368199) (lf 11274838056) (lf 1368199) (lf 1368199)) (lf 29140078338083) (lf 35738289045536) (lf 7449960547)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 8560262142083443753096) (lf 13946297033705294348346)) (node (node (lf 118209782145171) (lf 16644694136) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 50583239802948) (lf 3178801)) (node (lf 1302559) (lf 9150418326558640242840) (lf 139103053766813) (lf 13422878792))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (lf 125906229469349) (lf 680003) (lf 1957999)) (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 97318390292621) (lf 5436448837) (lf 3162371)) (node (node (lf 119307817394327) (lf 138552827412566) (lf 119307817394327) (lf 119307817394327)) (lf 3557187619) (lf 119311441764553) (lf 3260747)) (node (lf 1318945) (lf 103916399665325) (lf 1843297) (lf 16912449543)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 35738356211759) (lf 1062977070777794724)) (node (node (lf 647185) (lf 12080242740) (lf 647185) (lf 647185)) (lf 127005338443943) (lf 56630687899719) (lf 1007699)) (node (node (lf 86321931657349) (lf 1867971) (lf 86321931657349) (lf 86321931657349)) (lf 4228243499) (lf 647239) (lf 3260687)) (node (lf 102815008792731) (lf 531458844581576742) (lf 6376104027) (lf 3285391))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 1335331) (lf 105015911309471) (lf 136904835915945)) (node (node (lf 3288473609) (lf 13893025846) (lf 3288473609) (lf 3288473609)) (lf 97318121824421) (lf 43985364631560) (lf 8121147495)) (node (node (lf 47832447049751) (lf 17047289928) (lf 47832447049751) (lf 47832447049751)) (lf 26941189365801) (lf 123709085524113) (lf 3277089)) (node (lf 121506572230805) (lf 136902151184567) (lf 68725987057749) (lf 12080701492))) (node (node (node (lf 40134925950981) (lf 13892911144) (lf 40134925950981) (lf 40134925950981)) (lf 29140078338053) (lf 106115691389105) (lf 8389501035)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 876623) (lf 8389607532)) (node (node (lf 7896026205551422750854) (lf 2080975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 91880723694654925561987088) (lf 990910679573102740) (lf 3350935)) (node (lf 6375612447) (lf 549473243359494170) (lf 123709890863261) (lf 14227767303))) (node (node (node (lf 110512261243017) (lf 11543371820) (lf 110512261243017) (lf 110512261243017)) (lf 8412490009117514285188) (lf 1613893) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 7315497029) (lf 3252619)) (node (node (lf 101715094446217) (lf 136354475212896) (lf 101715094446217) (lf 101715094446217)) (lf 3691405331) (lf 123709622509721) (lf 3244369)) (node (lf 53328528793625) (lf 139100906021021) (lf 53332555735073) (lf 85772107743256))))) (node (node (node (node (node (lf 286727) (lf 102264782405656) (lf 286727) (lf 286727)) (lf 53328528777233) (lf 139101174472877) (lf 123709823844560)) (node (node (lf 95117487743109) (lf 15302230060) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 125907840344261) (lf 7315529777)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488486564) (lf 14832771277) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 16913301628) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557179428) (lf 123709622493337) (lf 3211615))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 11732412989545260630046) (lf 531485236082262054)) (node (node (lf 9961593105864873607174) (lf 15302295604) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 549504032302579762)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 11879702695) (lf 1958095) (lf 3277077)) (node (lf 102815008776339) (lf 855785096552431766) (lf 4501428942933745877018) (lf 3219847))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 11208532131) (lf 140200551833759) (lf 1117020816129425608)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (lf 97318121808009) (lf 128107668906181) (lf 7986667575)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 4362477615) (lf 5704933395) (lf 3211559)) (node (lf 121508719730837) (lf 101716973658265) (lf 68725718556701) (lf 12885426183))) (node (node (node (lf 79791760533807327459983364) (lf 126455112319016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905424130211) (lf 869299194305118368) (lf 7315497005)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 1695949) (lf 139104060407996)) (node (node (lf 17593863946260) (lf 136353669906516) (lf 17593863946260) (lf 17593863946260)) (lf 97318390276241) (lf 531476438915268630) (lf 3211591)) (node (lf 10805829787) (lf 104466222637210) (lf 9298167940976811344028) (lf 15033491552)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293657) (lf 139100905906333) (lf 123709555343520)) (node (node (lf 95118293049477) (lf 17047060524) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 117111747289221) (lf 7382630448)) (node (node (lf 83418980732527781374738436) (lf 14227767363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488437388) (lf 15906480325) (lf 3293449)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 3557064724) (lf 136904298930329) (lf 3342687))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (lf 123708011454621) (lf 140200686117051) (lf 131407277777063)) (node (node (lf 1302663) (lf 17047126068) (lf 1302663) (lf 1302663)) (lf 22542605918217) (lf 44535120453701) (lf 2039989)) (node (node (lf 7822230218758660702340) (lf 13422420040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226795) (lf 6510223437) (lf 3326231)) (node (lf 1286173) (lf 855785096552431766) (lf 53332555817045) (lf 10469212167))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 1351717) (lf 4362584112) (lf 7315742819)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 8389615707)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 51132995625029) (lf 3162411)) (node (lf 8117414157133615939724) (lf 136901614182553) (lf 139103322218715) (lf 1105987))) (node (node (node (lf 110510650499205) (lf 98967589650476) (lf 110510650499205) (lf 110510650499205)) (lf 95119098552453) (lf 1597507) (lf 130307497500845)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 486415151055323148) (lf 1794243) (lf 17114710206)) (node (node (lf 101715094462613) (lf 15302574166) (lf 101715094462613) (lf 101715094462613)) (lf 864788446912512144) (lf 118761685827734) (lf 3162443)) (node (lf 12819095707) (lf 106115557187765) (lf 53332690001951) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 87046201075363972919820304) (lf 35738356244535) (lf 13060772241828601151522)) (node (node (lf 139271) (lf 12080144436) (lf 139271) (lf 139271)) (lf 100616656707747) (lf 7822338331541218279556) (lf 974931)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 8707854109071898083468) (lf 3162383)) (node (lf 10404368998033204142098) (lf 30239992635415) (lf 9150593986187843141784) (lf 3195245))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 140200686117039) (lf 130857387475110)) (node (node (lf 927837191354318982) (lf 13087719478) (lf 927837191354318982) (lf 927837191354318982)) (lf 22542538801160) (lf 43985364631620) (lf 1876181)) (node (node (lf 30238650343447) (lf 15302459464) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 6510223377) (lf 3178785)) (node (lf 88521223397525) (lf 101717107974297) (lf 51133398294557) (lf 11543085063))) (node (node (node (lf 1630343) (lf 13087604776) (lf 1630343) (lf 1630343)) (lf 29140078370853) (lf 4362469408) (lf 8255299691)) (node (node (lf 14027202705) (lf 12482895930) (lf 14027202705) (lf 14027202705)) (lf 32438613270563) (lf 647245) (lf 2072701)) (node (node (lf 118209782210711) (lf 16912449615) (lf 118209782210711) (lf 118209782210711)) (lf 4362477609) (lf 50583239802900) (lf 3162431)) (node (lf 2214846491) (lf 9150449853405299277976) (lf 123709890928845) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 11543273516) (lf 92919001391241) (lf 92919001391241)) (lf 125905424130181) (lf 811075) (lf 7449960551)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 130304007577771) (lf 6241787981) (lf 3187075)) (node (node (lf 101715094462601) (lf 17047404630) (lf 101715094462601) (lf 101715094462601)) (lf 3557187603) (lf 119311441764505) (lf 3293515)) (node (lf 35736342749213) (lf 103916399665309) (lf 53332690051153) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 106113677910169) (lf 35738356211743) (lf 1892455)) (node (node (lf 253959) (lf 13893009460) (lf 253959) (lf 253959)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 1007667)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 778319) (lf 3326223)) (node (lf 120407194837147) (lf 531458844581576726) (lf 6241869907) (lf 3309935))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (lf 2617548835) (lf 140200551866551) (lf 128108608430249)) (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (lf 92919941079177) (lf 43985364615176) (lf 8121147479)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416622125) (lf 941365585509941392) (lf 3326241)) (node (lf 121506572230797) (lf 101717107875993) (lf 53332555767837) (lf 12214255623))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 10773096719422698307588) (lf 106115557171361) (lf 7315742765)) (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 102815948431523) (lf 745539) (lf 8389607516)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 1761367) (lf 3178821)) (node (lf 2080595991) (lf 549471593488007194) (lf 139103322218653) (lf 14228185172))) (node (node (node (lf 7379454313395251101828) (lf 13892943916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1368103) (lf 46734412161093) (lf 139654017630414)) (node (node (lf 29138736029701) (lf 136352327729216) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 7315628109) (lf 3260675)) (node (node (lf 119309428007061) (lf 138553498501216) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 119311441666201) (lf 3342673)) (node (lf 53330676293663) (lf 106115557138605) (lf 53332622934096) (lf 92369177608216))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 53330676293661) (lf 139101174472861) (lf 1013430876934635680)) (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 125908377215173) (lf 7382859856)) (node (node (lf 46732801187861) (lf 1695811) (lf 46732801187861) (lf 46732801187861)) (lf 8707655931444491223180) (lf 15906513101) (lf 3178761)) (node (node (lf 7969822186296669536392) (lf 2080996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557179412) (lf 119311307448473) (lf 3244383))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 106115691405495) (lf 531481387455791142)) (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 2072825)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 12819243183) (lf 1712209) (lf 3211543)) (node (lf 120409073868947) (lf 104465954168998) (lf 14832853147) (lf 3342715))) (node (node (node (lf 73735) (lf 17046929436) (lf 73735) (lf 73735)) (lf 11476967587) (lf 9371810785588751483038) (lf 1117020816129196200)) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (lf 6789194545579406164104) (lf 128107668971721) (lf 2039929)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605737) (lf 6107619411) (lf 3227943)) (node (lf 6936696433977169445004) (lf 106115288604825) (lf 68725718491165) (lf 12886007872))) (node (node (node (lf 79791760605864921497911300) (lf 136350717116456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499043) (lf 869299194305052832) (lf 68726792233005)) (node (node (lf 10403094675) (lf 17047175226) (lf 10403094675) (lf 10403094675)) (lf 59926403964965) (lf 1679555) (lf 2089198)) (node (node (lf 13745371906056) (lf 138552693194836) (lf 13745371906056) (lf 13745371906056)) (lf 106114751766673) (lf 14497276102) (lf 3227975)) (node (lf 10805829783) (lf 855787295844155546) (lf 9298154428528259072156) (lf 1867783)))) (node (node (node (node (lf 1106053) (lf 10201194520) (lf 1106053) (lf 1106053)) (lf 53330676293649) (lf 9298023808194401697948) (lf 1013430876934635680)) (node (node (lf 112710479093893) (lf 100067638165556) (lf 112710479093893) (lf 112710479093893)) (lf 88858040197222780681601030) (lf 125907840311429) (lf 7248412720)) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1433647) (lf 13758931085) (lf 3326217)) (node (node (lf 32437539397651) (lf 17047683192) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 136903761928345) (lf 3309923))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (lf 106113677861009) (lf 106115691372719) (lf 130857454854342)) (node (node (lf 1433735) (lf 102266795671606) (lf 1433735) (lf 1433735)) (lf 26940786647049) (lf 40136939708425) (lf 2072805)) (node (node (lf 7822230220957683957892) (lf 13893173320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 6510223433) (lf 3244315)) (node (lf 51129505521691) (lf 104465886920854) (lf 68725987057755) (lf 10470088732))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 24741763391523) (lf 4362584096) (lf 8255283307)) (node (node (lf 14026940553) (lf 12482797626) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 8389615675)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 4362477613) (lf 51132995624981) (lf 3309867)) (node (lf 8117414155484147122316) (lf 9150449853405433594024) (lf 123709890977949) (lf 1597575))) (node (node (node (lf 92919001325701) (lf 100067101294636) (lf 92919001325701) (lf 92919001325701)) (lf 125905692598437) (lf 565315) (lf 139104127393965)) (node (node (lf 29138736029715) (lf 12885549120) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292645) (lf 119860593524930) (lf 17114710206)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 3691421747) (lf 14430027926) (lf 3195211)) (node (lf 12819095703) (lf 106115557187757) (lf 12913153249393756454942) (lf 16643981319)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 35738356244527) (lf 130307766132933)) (node (node (lf 253969) (lf 13087703092) (lf 253969) (lf 253969)) (lf 127004935774371) (lf 8412670172895966150788) (lf 974899)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 1695823) (lf 3211535)) (node (lf 10404369013426501148690) (lf 34638307581975) (lf 9150593986187708924056) (lf 3211631))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 140200686117023) (lf 128108608659657)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (lf 26391030841352) (lf 360328107062231048) (lf 1876149)) (node (node (lf 47832447000599) (lf 136352864600136) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 3211553)) (node (lf 88521223397517) (lf 106115288719529) (lf 68725718605853) (lf 11543830572))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 24741763391493) (lf 106115691421881) (lf 7181459499)) (node (node (lf 7674638256168252833928) (lf 13893058618) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736874783114616866) (lf 745549) (lf 68727732019293)) (node (node (lf 6715326495144419672198) (lf 16913129596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288670225) (lf 46734747664404) (lf 3211583)) (node (lf 2214846487) (lf 1531963) (lf 123709890928797) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (lf 99517413499013) (lf 1614019) (lf 7449927727)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 103915460059301) (lf 7315529805) (lf 3195139)) (node (node (lf 119307280507017) (lf 15302656096) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 123709622509769) (lf 3342667)) (node (lf 53328528793629) (lf 103916399599773) (lf 53332690051105) (lf 2080775)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 123705863954585) (lf 34638576148527) (lf 61029808365607)) (node (node (lf 385031) (lf 116560312827956) (lf 385031) (lf 385031)) (lf 100617059360931) (lf 98531217785703672605851654) (lf 811091)) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 909391) (lf 3178773)) (node (lf 102814874558611) (lf 531454995955236886) (lf 6241869851) (lf 3342703))) (node (node (node (lf 13221666949) (lf 15302098972) (lf 13221666949) (lf 13221666949)) (lf 2885984291) (lf 140200551866543) (lf 136904835899561)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 101716705222823) (lf 110514274869385) (lf 8121147447)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288719405) (lf 1008921229322190992) (lf 3178789)) (node (lf 121506840682645) (lf 136901614297241) (lf 68725987057741) (lf 12214919222))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 10773132750418740527108) (lf 106115288670369) (lf 68726792478765)) (node (node (lf 3422724115) (lf 15302344762) (lf 3422724115) (lf 3422724115)) (lf 95669055742114) (lf 876611) (lf 68727664902236)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 531476438915366982) (lf 3195205)) (node (lf 4228112407) (lf 105015911211163) (lf 121510330736797) (lf 14362001415))) (node (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (lf 25841275035683) (lf 46734143692805) (lf 131407076245678)) (node (node (lf 46730922074117) (lf 138551351017536) (lf 46730922074117) (lf 46730922074117)) (lf 97318390243469) (lf 6241755149) (lf 3285391)) (node (node (lf 119309428072601) (lf 17047486560) (lf 119309428072601) (lf 119309428072601)) (lf 3959840787) (lf 136903762043033) (lf 3277149)) (node (lf 35736342732825) (lf 106115557138589) (lf 53332622934048) (lf 94568200896536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10544c9c34f0899 0x16c42f585fe932b 0x1584351839c8b63 0x4ec2f6841d132f) (w 0xa3433b86249333 0x1b1409b85629337 0x100c1168466933b 0x8ac10d80b4933f)) (q (w 0xfdc1ef83089343 0x1c543d187529347 0x269636786da8ea7 0x138c37c87a10ee1) (w 0xdbc1c349a7801a 0x26ae1b883849353 0x3437dc6fb0df1 0x1bdc3d28716935b))) (q (q (w 0xb8a4d7c00d014a 0x91e1868309048e 0x155a4d8c371070d 0x8d405a49b388f6) (w 0x50c07549b58442 0x26e612a8384936f 0x2d24ddc5c10bfd 0x1c724dec441010e)) (q (w 0x1dac38ec0a50e0a 0x2706043830c937f 0x1b0c31286a1073d 0x1c543d187069387) (w 0x2d24e2c0a500ce 0x10cc37549c78462 0x176c2e784ee9393 0x273614486249397)))) (q (q (q (w 0x17fa4e7c6390c61 0xc324e8c5bd040e 0x5141d449d380fe 0x275e20986ea93ab) (w 0x276638b87a50edd 0x19d44edc0a509c6 0x9cc16649dd8cee 0x6224efc641078a)) (q (w 0x25da4f0c58b0466 0x824f1c8f90466 0x2d24f2c8d10f86 0x824f3c7dd127e) (w 0xd8c163490f921e 0x4540c349e9878e 0x190416549eb8b0e 0x16f42ac49ed84de))) (q (q (w 0x27c6251863293df 0x1b824f9c44107c9 0x15042ab49f58b8a 0x133c281849693ef) (w 0x10b4375449789a2 0x27e61b080b48a07 0x27ee1b08299059d 0x2d24fec2950755)) (q (w 0x280619389ff83d2 0xeb2501c2950749 0x2d2502c299085e 0xdbc1cd4a078856) (w 0x11dc23c84ce9413 0x1ba2506c0211417 0xdbc1c44a0f8866 0x284e22089009423))))) (q (q (q (q (w 0x1b7250ac69b0db9 0x28662e28a178d9e 0x1da250dc4a30ad5 0x1bac4bf47698f36) (w 0x287e14e82cc943b 0xb32510c4450751 0xcb405a4a2384ca 0x289616e8304865b)) (q (w 0xea2513c2990169 0x16ec3014a29884e 0xb3c12282d09457 0x10d421b80b4945b) (w 0xf9a518c465145f 0xe92519c0b505b6 0xf8a51ac2990872 0x28e616d8a37887e))) (q (q (w 0x2d251dc43d0751 0x7a41964a3d86ba 0x794196c3e507d2 0xb6c21483e2947f) (w 0x290e1b084629483 0x1dda503c429140d 0x291627187058e0a 0x60a523c43b0751)) (q (w 0x1bb44ad4a49844e 0xb741f446ed8a4a 0x293613082c69497 0x2402527c19b0169) (w 0x10f44804a518dd6 0x10fc22080b494a7 0x295e216895a94ab 0x7c252cc3710715)))) (q (q (q (w 0x7a450e4a5b8336 0x10e41f14a1d843e 0x297e1f983e494bb 0x29861bb841507b5) (w 0xf82531c76f09c5 0x67c0754a6585ba 0x29a6251856e94cf 0x2972527c2db149d)) (q (w 0x10ec1f24a5d85b6 0x297405a8a6b8336 0x29be34e86dc94db 0x2922538c2dd07c5) (w 0xd8c5264a738b16 0x89411388f694eb 0x12e405e84b494ef 0x29ee2a0856094f3))) (q (q (w 0x29f605d80b908a5 0x29fe254863d0949 0x1bda540c5350d1d 0x53450d4a838f4a) (w 0x1bd43b684e2950b 0x1db43d1875c8deb 0x138c084876d8902 0x1b3436585550aa6)) (q (w 0x2d2543c6d90d36 0x159a544c0d10652 0x5342b44a8b8946 0x2a3e0f9844e951b) (w 0x15a2548c1490169 0x9a40104a938296 0x1e8c38f4a9584f2 0x2a5e006810d0de6)))))) (q (q (q (q (q (w 0x1d6254cc0d10169 0x109454dc71b0f36 0x90412f4a9d814a 0xf1c2344a9f86de) (w 0x6a2550c22f06d2 0x13ba551c0e70b4e 0x4041c64aa58a22 0x2aa614482b4954f)) (q (w 0x2aae024804b073d 0x2692556c6390591 0xa241cd4aaf8cc6 0x18dc3194ab18d86) (w 0x5341d54ab38946 0x2ade29784ba956b 0x26e210fc21f138d 0x1840b349c786e2))) (q (q (w 0xcac12482e29573 0xa1420f839a9577 0x2afe049830c957b 0x1bfe27186ff0ee5) (w 0xa541d347738efe 0x2b060b882c68eff 0x742561c1010aad 0xef41d44ac581da)) (q (w 0x262a564c14d158f 0x1840b54acb8d76 0x2b3e23d8558959b 0xe9a568c2011599) (w 0x5341d44ad38826 0x2b5e1aa845495ab 0x15aa56cc5f702c9 0x1dc42714adb829a)))) (q (q (q (w 0x2b7e35f88ca95bb 0x180a570c1530755 0x3ec5684ae38a5e 0x2b962a0855495a3) (w 0xe9a573c20708a9 0xc8c1704ae9853a 0x2bb6049830a95d7 0x292577c34708a9)) (q (w 0xd3c22a47178e2e 0x2bce100860295e3 0xd6e1ad87530149 0x1d4e1b3835f0169) (w 0x281a57ac49b0c4d 0x1b141ce4af78452 0x4c42b74af9826e 0x2bf6351855495f7))) (q (q (w 0x14bc25e4aff8712 0x4d409989ae9603 0x2c161b783849607 0x1552583c69b0aa9) (w 0x184c4d34b098b76 0x19d44d34b0b8c22 0x2c2c31386230516 0x1ec2674b0d88fe)) (q (w 0x46c0888020961f 0x15c12682c69623 0x5aa589c16b0712 0xffc1c84b158202) (w 0x2c6635a8986962f 0x17442774b1b92d2 0x1adc4c34b1d8bbe 0x2c72590c8ad163f))))) (q (q (q (q (w 0x239a58ec92b12b6 0x10542274b23942e 0xea419889fe964b 0x14c425d49ff8756) (w 0x175c2c0855a964f 0x2cae35889689653 0xe1a596c6af130d 0xdbc1cf4b2f81f2)) (q (w 0x2cce35489869663 0xea259acb070db9 0x1ae44b44b378776 0x2cee3bb84e29673) (w 0x1b7259ec3c10721 0x2d063678b3f8b82 0x41c57ecafd070d 0x27664ec80a49687))) (q (q (w 0x28125a2c6ad1159 0x1e843854a05876e 0x14bc2798a868e17 0xb3a5a3c5bb0d1e) (w 0x4dc0b34b4980f6 0x1d863d087609697 0x2d363d186f30019 0x2d3e043822303a1)) (q (w 0x2d462a385eb0abd 0x92a5a9c079059d 0xb741814b5585ba 0x1baa5acc26116af) (w 0x29bc1c34b5b887a 0x2d7e3e180b496bb 0x2d8602880550add 0xe1a5b1c6a3070d)))) (q (q (q (w 0x4045ae4b658d2e 0x2da614e83ac96cf 0x17962f484e90bc9 0xe122f4ca6f1371) (w 0x19ec3184b6b94de 0x14bc3474b6d8536 0x139c27685e296df 0x2dce2a0856296e3)) (q (w 0x154a5bac6630dc1 0x2dd25bbc6dd0d36 0x1d406b4b798b56 0x2df651786ea96f7) (w 0x3b41c34b7f8a76 0x2e0e0a681889703 0x2d25c2c53b0c19 0xb1a5c3c443088a))) (q (q (w 0x15ec5464b898746 0x2e3635e88f51717 0x208a4fcc36913f1 0x26e25c7c8551396) (w 0x2dfc3064b9186de 0x10c421780b496ff 0x2e5609883ac9727 0x2d25cbc57d1515)) (q (w 0xf40974b9983de 0x89411985e49737 0xe9c0a48a26973b 0x9bc30d4a278752) (w 0x19642d586e0973f 0x2e8e0a385689743 0x23d416e857d0042 0x12242a9854107d2))))))) (q (q (q (q (q (q (w 0x23ac137861b08f6 0x142c2f185a70f8e 0xfdc2d5826f0c36 0x1b625d2c54b0bca) (w 0x4042ac4ba78d36 0x186c5d2847b100e 0x21cc36a88f904de 0x285c4668ba116f2)) (q (w 0x272c4164ba18b56 0x2e844d48107174b 0x2e8645888f111d6 0x2e865d0864111f1) (w 0x1c0c240875b0ec5 0x2ddc5d4c00d09f6 0x2eae07b810904a2 0x1f1425585ab16d6))) (q (q (w 0x2d25d6c9a911d2 0x71c0438a3913e6 0x169c279860303e6 0x1a6c2f185531202) (w 0x2eb454386d909e2 0x23dc50b88cd07ee 0x12ac2d5854b0daa 0x1f1c47888ef11d2)) (q (w 0x20b40768b7910e6 0x23ac4e589a9020e 0x26a4083882d11e2 0x28e62a0855293e7) (w 0x22c45d089f310a1 0x2e86098839e93e7 0x119a5d6c10115c9 0x2ebe51780b506be)))) (q (q (q (w 0x2dfa5d8c3c708d5 0x29cc3d54b7f8aee 0x29ce028804f0f5e 0x234646889cb1055) (w 0xfbc5d9c42d08cd 0x2ede2098466976b 0x35c28980870bcd 0x1fe450388e69773)) (q (w 0x1ebc503882a9777 0x2efe04381c6977b 0x2f0635e86bf117d 0x2f0e27284eb0bc5) (w 0xc225e2c5a707c9 0x144c0e38bc7949e 0x2f0c2f28bc50bc6 0x2f2e1b78ab09793))) (q (q (w 0x2f145e485110bc5 0x46c53280209793 0x17945e481110376 0x10b44464a6596e2) (w 0x2f3e32c86d8979b 0x1554126869b061a 0x16ac07681c315fe 0x6e410c8a328387)) (q (w 0x17942018bc31792 0x196430d88de9467 0x93434d847b0db2 0x40450885550ab2) (w 0x70c5198805115e 0x179420185ab142e 0xc325e8c6d50a96 0xf4c2304bd38cb2))))) (q (q (q (q (w 0x17925eac22900f2 0x71c36a854b0386 0x35c28285e30b4e 0xd9c03b808717af) (w 0x152c2f28403173a 0x285c5dd4bd98daa 0x2f0c5edc5ab145e 0x1fe25eec6d50a96)) (q (w 0x285c3e18bdf885a 0x2f765ec85ab17ba 0x2f8629a83570d19 0x23825f1c5050a7d) (w 0x285c4574be59566 0x2eae5d586e097cf 0x29238dc79b0e35 0xd0c1ab84231536))) (q (q (w 0x2fa65ce84669537 0x152c5ee85e50806 0x71a5f5c9f30daa 0xf9c16e82f31622) (w 0x2eac1c24b118336 0x7c25d5c36f15ca 0x15f40a581830376 0x233c3e08bab11b6)) (q (w 0x2d45888be7109e 0x2f0c5b885e50956 0x16ac50b86d50a96 0x132c0768ace97db) (w 0x2eac3f0857d0306 0x1f3402a87bf0f66 0x16ac5f68051008a 0x152c5e18be30956)))) (q (q (q (w 0x2f9446d4acf8daa 0x2eac46f827d0512 0x213c46787c1056e 0x2d45888a1717ce) (w 0x16ac5678057009e 0x2f0c5b885e50956 0x2b3e19c86d50a96 0x2b3a5f1cb110169)) (q (w 0x2f645f5836306be 0x2e742f2840317ba 0x2b3e36a854b13e6 0x221a5ecc1bb07c9) (w 0x2f7613e82891566 0x152c2f283f117d1 0x285c4388bcd0daa 0x60a5f2c5ab16f2))) (q (q (w 0x2f741cf813117b2 0x2eac44088850afa 0x12ac03b83691092 0xfc443a87b5173a) (w 0x2f3436a854b0bca 0x1afc1b78a1710e2 0xf1c2324bd98b56 0x15c0c14be787e2)) (q (w 0x6ec1cf82b70262 0xf9c442857d17ba 0xdac5d583231102 0xce45ec8be71092) (w 0x21c41f88bcd17ca 0x21bc35f836f142e 0x2e7456787b510ea 0x2de44f984ab0b56)))))) (q (q (q (q (q (w 0x2b3e36a854b0bca 0x178c28889a3048d 0x21c0e181c70b4e 0x100c055822906ce) (w 0x91e36a854b0bca 0x1f0c5d5ca2f11cd 0x2f7c5034bcd942e 0x2f0c2d58247179a)) (q (w 0x2f5a5ecc6d50a96 0x8a41b3808717aa 0x179420186c70702 0x1fa25eac6d50a96) (w 0x2f5e027805313da 0x2f445e4864111bd 0x11840e183d317ae 0x179420186c70702))) (q (q (w 0x16ac50b86d50a96 0x1d725e4cbd917aa 0x2ea45a34bd18dea 0x15143df836f1556) (w 0x15542ac803104a2 0x1eac3d9810115fe 0x2d1e3eb87cd0fca 0x2ea61b183d308c9)) (q (w 0x100c36383811792 0x2f6436a854b0bca 0x9345e98a869793 0x4045158aff0a5a) (w 0x201446e88cf11aa 0x152c2f284031466 0x2f642d58a170daa 0x2d1c1578afe97a7)))) (q (q (q (w 0x2f5c3d98101162a 0x12ac2d58bd30f56 0x7040f98bd917aa 0x152c2f28bc9037e) (w 0x2d1c05a4bd38daa 0x2f4c19c836306be 0x2f645ea8bc90432 0x2f0c2f284ab0b56)) (q (w 0x200a5a3c6d50a96 0x2d1c35f8bc996ce 0x1db42714b478b56 0x1b6432d86610edb) (w 0x156434d85430062 0x1ffc0808a110aaa 0x2d1c43a887b10de 0x27cc25585ab159e))) (q (q (w 0x2e745c24acf96f2 0x4c40c24b478b16 0x2f4e290860c970b 0x2e745e98a2f1775) (w 0x1b542a58b470b16 0x179a5ddc5ab142e 0x29ca272c4e509d6 0x5742018bbb0386)) (q (w 0x2ef2275c5ab1686 0x285c5a184eb09ca 0x1b542a58b470b56 0x10b44ad8a0689d7) (w 0x1f3c3ec84ee94e7 0x2eee2d58b22968f 0x1b542a584e517b5 0x2f56275899e977b))))) (q (q (q (q (w 0x2f5e3e787d91395 0x211c5edc107070d 0x1b542a58be897bb 0x2d0c50b882a97cb) (w 0x2fa608389b097cf 0x2f545f283ef17cd 0x2782275c5ab09d6 0x23424f0c051009e)) (q (w 0x281c5eac5ab142e 0x2e7422d89e117a6 0x2fae2c586d50a96 0x2d45f6c92b1621) (w 0x2fc63e789ca97df 0x2e745f886eb17dd 0x2fac20186d50a96 0x13ac1af8367035a))) (q (q (w 0xa24559894e97d7 0x15b4098839f04fa 0x19cc3464bef8a46 0x2fac5ea4bf38a4e) (w 0x2e742c58bd3035a 0x2ef25e9c6d50a96 0x2f7222dc45b13c2 0x116c37588cb06de)) (q (w 0x116e275836717a6 0x2b7c3df88bb16fd 0x272a275c6bf1782 0x20924f0c87d10ee) (w 0x16ac22d89e11686 0x14ec03c8bb888b7 0x2784503899e93c3 0x13225bfc5cf045a)))) (q (q (q (w 0x250c2bb894b0c82 0x15542ac854108f6 0x148429188110202 0x2c8e5178b228993) (w 0x267a5dec6410c35 0x27842648b7f1646 0x173c2d5854b0daa 0x2fbc4a544c9845a)) (q (w 0x204442d8bad1286 0xf4c23549e186de 0x1b1c1c084c916ff 0x13265eb8403045a) (w 0x71c00e80150259 0x66c1f382f31396 0x100c11680b5140e 0x250a5e9c36706be))) (q (q (w 0x2784080857715ca 0x2c8c23249e19022 0x8b42a5838117a6 0xd8c4f083670806) (w 0xf4c4f08bf10b56 0x1b1c1c084c906c6 0x22ec4e544c98b56 0x20fa264c4c9116a)) (q (w 0x11ec36c8659177a 0x15542ac824d0d36 0x2d0c3fd810115fe 0x196c3308a4493c3) (w 0x150c00686d90e06 0x964128869b0a8a 0x208c0808aff0aaa 0x1fec3d6882f106a)))))))) (q (q (q (q (q (q (q (w 0x13244f0cb4313c2 0x8b441444c98b56 0x1a5c35f84eb17b6 0x21f44e589e089d7) (w 0x116c27584c910ee 0x2de42d589f3159e 0x21c4d181c688b7 0x844db80b48993)) (q (w 0x6f404682db05ba 0x2dc41868305010e 0x13ae2f283f71786 0x24040e3843f1379) (w 0x14442f185a7178a 0x17941fb87c71786 0x93458249bd8daa 0x1f1c0e189bd09d6))) (q (q (w 0x16ac50b88cd07ee 0x13ae36a854b0bca 0xd9405a8a131621 0x26f61fb87c706ba) (w 0x278638a87a30e69 0x2dc4f9c0a50422 0xc9c1cd836d050a 0x214447787c50826)) (q (w 0x284c37789009427 0xce43468673137a 0x17f40f981db09d6 0x2dc40ae852f15c6) (w 0x152c2f281ad1786 0x285c466836f0daa 0x13ae47b85ab0d7e 0x8405a815101d5)))) (q (q (q (w 0x6f404682db05ba 0x70c1868305010e 0x17941fb8bc316e2 0x27620a8c6d50a96) (w 0x7ec10584e31336 0x18e4571865b11f6 0x1afc47788e90f8a 0x82c1428b02937b)) (q (w 0x2ae41288b15056e 0xce44de885100c2 0x23d432c861b02a2 0x11ec23e847f0db2) (w 0x1a6c34f85410a86 0x2c242ac88f9049a 0x13ac40381011422 0x23b447b8a17119a))) (q (q (w 0x23a447787c71162 0x54622d85ab0f8a 0x152c5e18247140d 0xb7418444eb8daa) (w 0x2ee403485110042 0x178c0e38505033e 0x13ac5328bc5010e 0x100c0e18b9d16e2)) (q (w 0x26f636a854b0bca 0x17942018bdf08cd 0x26f42a586d5173a 0x9b401049bd82a2) (w 0x67c5ac8511157e 0x2f140e383d30bc6 0x28cc114808708c2 0x2dc4363838109d6))))) (q (q (q (q (w 0x152c2f284030386 0x15b43f049d98daa 0x40458485411427 0x14402a87e50f56) (w 0x1b1c4de859713b2 0x26f622d81510a96 0x2f0c5b884eb17c5 0xd9c1af85e50806)) (q (w 0x13ae36a854b173a 0x2ac420986f10ff1 0x1a3433986350fda 0x1efc3d9836f0a5e) (w 0x14c02a87e50fa6 0x13ae1b1833909d6 0x100c05a821908c9 0x284a4ecc36706be))) (q (q (w 0x1eac0808a4595ca 0xf4c4ec805100aa 0xd8c275859717b2 0x16ac3638381137a) (w 0x1b542a58bc30bca 0x2eaa275c45b02a2 0x1b542a58bc3048e 0x285c27587c302a2)) (q (w 0x12b42af42478b56 0x278405249bd8bfa 0x2786339868693b3 0x100c5ce824708cd) (w 0x1b542a585e502a2 0x7045e6846694cb 0x1b6432c830d010e 0x2bfc2aa824d0d36)))) (q (q (q (w 0x2f0c53288050202 0x152c2f281510806 0x13ac2d58a170daa 0x285c37788e682a3) (w 0x14bc3468673048e 0x285c27588d311ba 0x54419c85ab08b6 0x8a40df8a3282a3)) (q (w 0x7065bc888c837f 0x21c4439842d17c9 0x91e5bc85ab142e 0x1a34275c6730de1) (w 0xce4216852f1467 0xfc443c81c1048e 0x220c2d58a1710e2 0x152c2f28b7910e6))) (q (q (w 0x129c2b341c18daa 0x2ada123c7b70c72 0x2ae4098856b0932 0x186c123884900c2) (w 0x11ec36c88810cb2 0x1564126869b0a82 0x1ffc0808a111612 0x21e444281c10b2e)) (q (w 0x2f0c0a8886f1106 0x1b1c2a586d516e2 0x54622d8b790b56 0x23ac4788b431749) (w 0x272a0e0c1510b56 0x132450342479256 0x256c12344c987de 0x1b542a58b9d1766)))))) (q (q (q (q (q (w 0x281c5f6424787de 0x1b542a58b9d016a 0x256c1b3835f07de 0x269a123c503048e) (w 0x96412885450a86 0x211a2cbcaff0aaa 0x2d0c1238a658a06 0x272c3d742478b56)) (q (w 0x2d0c12387cf0fb2 0x235c46842478b56 0x7040a882470f9f 0x91e2d58a171686) (w 0x1f6649789051395 0xf92468c10716b9 0x196418684c9037a 0x1554126869b0db2))) (q (q (w 0x272c40581011422 0x100c0e1822d0b56 0x2fc45e941c397e2 0x70e2a583810386) (w 0x12bc31c8b0d129d 0x1afc55c816710b6 0x252c23e89070a2e 0x252c32c861b15f6)) (q (w 0x150c23d86d91286 0x93434d85410a8a 0x40457f85550ab2 0x2aac0e185231022) (w 0x1f641b786bf0b56 0x16ac50b87ce8387 0x108a0e1c1c3035a 0x2c540b3839b03ae)))) (q (q (q (w 0x2c3400684af0516 0x210437c87571336 0x1dbc31c87a10f4a 0x165c2718b8f0ee2) (w 0x13941b786bf0cb6 0x20bc3d686d50a96 0x151434f8031106a 0x186c23e85550a86)) (q (w 0x156423d883f0cb2 0x16ac0808aff049a 0x4042aa869b0db2 0x285c5a187fb1066) (w 0x116c0a881c10386 0x91c5e485ab048e 0x10b437741c18b56 0x21dc4e581508387))) (q (q (w 0x5465bc81c110fa 0x2094123c1071351 0x2de40e0886f02a2 0xc3401a8bb882a3) (w 0xbbc06680428383 0x8428585050382 0x6ec0de819f0bc6 0x2f1416e8aa50372)) (q (w 0x10f41f183e514da 0x7061fb8bc316e2 0x240222dc2dd0041 0x152c0a887c70382) (w 0xfdc53641c18daa 0x165e2d58a168993 0x119a0e0c1c1119a 0x152c2018427037e))))) (q (q (q (q (w 0x40457f41bf8daa 0xc342d38aa48edf 0x2dac076824d038e 0x2e4c114808716ba) (w 0x152c5e18b710b56 0x20123b8c4030daa 0xe1a3e7cb67142e 0xee43e747d98202)) (q (w 0x6fc3b884630f9f 0x70420181510b56 0x1dc621383ae837f 0xeb243ec05300a2) (w 0x21f43e787f90866 0x16ac0df805100a6 0x29b20dfc1c102a2 0x1b542a58bc30806))) (q (q (w 0x1f3c232487d86ce 0x2e4c43e82190806 0x152c5e185ab016a 0x1f3e1b3835f0daa) (w 0x14c50b87710f85 0x6fc2d587cf00a2 0x62a0dfc1510382 0x2e1c48041c180f6)) (q (w 0x23ac47889ca8ee3 0x10cc47347c3837e 0xee423547cf884e 0x16ac50b87ce90fb) (w 0x2d7a497c99f0f9f 0x256c5c9494f91ae 0xe924e5c4330ff2 0x11921d2c05100a6)))) (q (q (q (w 0x8b449783671396 0x1bac4734aa58806 0xee42a5838117a6 0x24bc1b389cb154a) (w 0xd9c4e586ed17e2 0x6fc3e18597125e 0x294c0a841bf82a2 0x165c5f488cc8b2f)) (q (w 0x165e52881bf105a 0x1bb60288053075d 0x119a3e1cb671041 0xc2416d86ed136a) (w 0x2f142f385110a26 0x152c27285e507de 0x16ac5f387cf0daa 0x1444289830889cb))) (q (q (w 0xee41f784648a27 0x17943758bba8bcb 0x13945ce83671396 0x1f0a272c54b0daa) (w 0x139627285ab0a06 0x2f9a2f2c1550751 0x16ac0df859709ca 0x272444641bf82a2)) (q (w 0x2de40a881bf10e6 0x6fe52a890082a3 0x7440d1809309dd 0x1c143a844e58396) (w 0xc6432882d709c6 0xf641c286db047e 0xf7c18143198d9e 0x6fa2cbc3f7039a))))))) (q (q (q (q (q (q (w 0x6fa2f3c597010e 0x93450847058446 0x21c5a7859701da 0x5440df875187ee) (w 0x29dc0dfc7c711e2 0xc641cd47c38b76 0x16cc2e187c3119a 0x1afc47788e905ca)) (q (w 0x6fa18cc41306de 0x6fe3e388f10e0a 0xc640df8a171199 0x1bec39741bf9162) (w 0x7740848195001a 0x26c41c2823f01c6 0xdbc1ce83d907b6 0xbcc1f443198d9e))) (q (q (w 0xfdc0f481ed039a 0x23e433684ee8df7 0x9343e1c30b0e0b 0x3b40d183df1422) (w 0x21c0688b4f039a 0x23ac1fb86fb016a 0x1f3e19387c711e2 0xc62497c5bb142d)) (q (w 0x233435f8a170b66 0x23a43e281510f9e 0x6fc20981ad1162 0x66c08889b6837f) (w 0xb6c16e80b50042 0xfdc1868305011a 0x139607684e48f9f 0xfdc18680870f9d)))) (q (q (q (w 0x841268b568f9f 0x3b4088811b1422 0x26de1fb8087169e 0xfdc0e68a4f0605) (w 0x294617e83e2949f 0x2a961fb87cf149e 0x1f1c4758151136d 0x9342728388936f)) (q (w 0x23ac0a889b7154a 0xfdc1b787c711e2 0x44408d845a89cb 0xfdc0438b4f0612) (w 0xfdc5e381cc88b7 0x26dc17c83e2936f 0x116e1fb87cf08b6 0x44408d8a710041))) (q (q (w 0xb6c1f147cf87ee 0x13941118217016a 0x13963e388f107ee 0x1854381875b0f21) (w 0x90c585865b001a 0x1e4635286db070a 0x170c08480f70a9e 0x1afc50b83870b66)) (q (w 0x139446686cf06de 0x139647788e90f8a 0x195c4dbc19507b9 0x170c18c84e30842) (w 0x1d6c3bb86cf0b66 0x1be43d0872f0e06 0xdbc1c28243001a 0xc664d880f70212))))) (q (q (q (q (w 0x54432bc7cf03a1 0x1be63e388eb07ee 0x1dde1fb82f307c5 0x2a1c54a86590615) (w 0x28ac571852d11f2 0x2d419183e7033e 0x29dc06882170b76 0x23bc47486f903e6)) (q (w 0x1f1c272877707ee 0x1a92272c8eb11e2 0xe1c50b854f0632 0xc66367836f0d7e) (w 0x233447788e90f8a 0x6b445881bf09ca 0x284412685e6837f 0x4043e388f102a2))) (q (q (w 0x2c4c42844e5900e 0x2c54508827d055a 0x4041b786bf0736 0x104c40384e503e6) (w 0x4b401e87c289cb 0x7340d183df033e 0x2d404380d103a2 0xe0427283270df6)) (q (w 0x23c447581510a96 0xf92272c3f70f8e 0x23401085e7833e 0xfdc182830d05ba) (w 0xcc28380d68df3 0x68c0cf812d09de 0xfdc52781d1039a 0x1f0e1fb8a508df7)))) (q (q (q (w 0x23dc2dd8ba71611 0xc0c37d82db1342 0x93437c86590f86 0x5442a583811422) (w 0x4043e388f111d6 0x2d23e7c3f7100e 0x23ac3824a4f86ca 0x1452528c1a311e2)) (q (w 0xb6c05a84ef01aa 0xf401f8a510616 0x66c0d1819f025a 0x23ac1c081d1039a) (w 0x29461fb87c711e2 0xbd41f381a30e09 0x1c161fb88f111d6 0x11ec4768bbd11f1))) (q (q (w 0x16ec30185590a5e 0xb6c4d0836d11ee 0x284412687050616 0x1f1c3bb83f70202) (w 0x294406881f311e2 0x152c27287cf0eee 0x2332272c80702a2 0x6fc1e884e50632)) (q (w 0x1f143638381035a 0x6fe45888ef11d2 0x22c40df82471059 0x116c3e18656837f) (w 0x139652981be88b7 0x23c4475815108b6 0x234222dc3f70f8e 0x1f3e41687058b8a)))))) (q (q (q (q (q (w 0x88c536445b88b6 0x1f3c3e388f107ee 0xf6a22dc45b037e 0x3b40e488d1831a) (w 0x23340438371070e 0xdc43c84a518826 0x42407b854f0d9e 0x170c2d98371070e)) (q (w 0x285c47788e90f8a 0x23dc0df8791971a 0x116e22d88cd125e 0x1cfa529ca191059) (w 0x3412e86f30f46 0x24bc53b8a528de7 0xf40cf812c94a7 0x165c543c1d1039a))) (q (q (w 0xfdc05a8aa5810e 0x2332567c4390876 0xe045678afb9362 0x1f1c47881510a96) (w 0x116c4038101037e 0x4042e28b5c959f 0x1be43e186fa961b 0x13bc0d183e08df7)) (q (w 0x1bec543809305f2 0x20b45678afb07ee 0x5442a58381161a 0x4043e388f111d6) (w 0x1dc217cc45b100e 0x233449788f70456 0x6fc3e388f109ca 0x201c586882d05f2)))) (q (q (q (w 0x32c53643e188b6 0x13bc010850d0086 0xf940d1819f036a 0x1be43e1830305ba) (w 0x23c4475876f049a 0xf841fb82f90f8e 0x116c4038b0d105a 0x8ac53643e1837e)) (q (w 0xfdc1f085bb11ee 0xbe40df87c711e2 0x116c4038b0d105a 0x116c403810115f6) (w 0x23c45288b8685f3 0x1f6440343e18f8e 0x5441f0890088b7 0x139446686cf037e))) (q (q (w 0x1ddc32b43e18f9e 0x5441fb88eb07c2 0xf8a272c7c705f2 0x132406a851505ea) (w 0xe04272812d007e 0x13bc0cf81d10a96 0xbe43bb81cd0346 0x23c40a883f70f8e)) (q (w 0xbd647581bf07c2 0x24bc47b879108b5 0xbd44668371037e 0xf86160818085eb) (w 0x233217ac2f50f9d 0x1f1c4788a530992 0xbe417a80d1037e 0x13960688a0088b7))))) (q (q (q (q (w 0x40457d80d10991 0x1f1c478845b100e 0x1f3c17a82f9037e 0xbd62dd8afe837f) (w 0x1d4445a8a951185 0x2d3c08880870b2e 0x2d7217cc403140e 0x26c446e445b8b76)) (q (w 0x11ac0be86088b2f 0x2d3c076845b0b2e 0x72a22dc2f90806 0x2eaa2cbc0ed11a2) (w 0x26c217cc2f908b6 0xbe41b886cf0b2e 0x6fc20181510826 0x116e2dd86d885f3))) (q (q (w 0x239a2cbc17b01ad 0x195e4ac89290632 0x6fc20182f908cd 0x1be603a8a7485f3) (w 0x6fc201887d05f1 0x100c52b846685f3 0x1bec18c88d68df7 0x241c3ea8517035a)) (q (w 0x1184219895a8df7 0xbe437d88bb0772 0x281a17cc1bf0806 0xb1a37dc403154a) (w 0xb8c181475180d6 0xe0437d84668ee3 0x6fc20181510a96 0x2aac32b46fb85f2)))) (q (q (q (w 0x195e0d6836f0d7e 0x4b4009826d0ee1 0x21c0e681d101ce 0xe0432b8a2f086a) (w 0x3232bc4030a96 0xa6c19b46f78dee 0x54432b84668eef 0x1bec17c81bf0806)) (q (w 0x100c363838116fe 0x26c232bc2f9037e 0x200c45787918202 0x195e17c86fb0cae) (w 0x67c0e580e50add 0xc3416e808d0042 0x116c4a18659060a 0x242c584869b0a82))) (q (q (w 0x251a37dc24d0a46 0x235c50886fb0c16 0x22ec40881010632 0x148428b87d5120e) (w 0x100c0d681510cae 0x119a28bc2f9037e 0x145c0df8403084e 0x4c01e87708caf)) (q (w 0x7340e880e7025a 0x100c2178b93010e 0xdcc12c89ac8df7 0x1bec233477186ea) (w 0x5442a583810cae 0x145c17c81bf0806 0x1494507895a85f3 0xbe60df851705f2))))))))) (q (q (q (q (q (q (q (q (w 0x145e0068a830e4d 0x2c3a32bc71b0149 0x4dc2b046fb8946 0x128c317471b8a82) (w 0x1c1417c88468f87 0x1fea3e7c1bf176a 0x26c423481010772 0xc6441488470866)) (q (w 0x1eb441788351056 0x10cc23443198e0a 0xbe43e783188fab 0x2fcc30541bf837e) (w 0x2a8a17cca2f0dde 0xcbc16f41bb8376 0x129e23c84a68633 0x12a2252c4790949))) (q (q (w 0x149434044a988f2 0x19f6292867c8d03 0xa92249c4770925 0x149433f42a580a6) (w 0xa9e02982a68cff 0x56a0abc05102ad 0x1440ac415b80a2 0x14fe290853e82b3)) (q (w 0x1f2290c5210a79 0x11dc24a407d809e 0x14f62928a88892b 0x4fa3e7c43d0de1) (w 0x1240a0413f8092 0x14de28c85368283 0x127a24ec04d0939 0x134250449f809a)))) (q (q (q (w 0x18e02380628943 0x19a032c04700c9 0x11bc2414067808e 0x17be28e85ee8907) (w 0x19e22f8c51d0be1 0x11bc24046798a3e 0x185623a86148903 0x4f2148c04b0521)) (q (w 0x12c147413d8092 0xa4e0258292851f 0x27ea408c07b13bd 0x11e453f487d876e) (w 0x242e31c8b9e91a3 0x1baa4a1c6c31335 0xf1c37c4947888a 0x266e02389c48df3))) (q (q (w 0x28fa24bca0b092d 0x11d458540b38166 0x26663628998938b 0x289a4efc0491605) (w 0xd5454d49fb877a 0x1c0e381800c9403 0x3237ec6fd0019 0x1c64052400d8e02)) (q (w 0x29638a80a48e03 0x1852271c77509c5 0x1e9c36946158f1e 0x1c563d187828da7) (w 0x1d5238cc7a30e99 0x1e8c052474d8f46 0x1c863d28720814b 0x1e523aac7a50ebd))))) (q (q (q (q (w 0x1e9437b475f8f4a 0x1dd63d28a628def 0x1c8a3b3c7a10ecd 0x1e8439447238f42) (w 0x1d063d087408e53 0x1bf23a3c7a10e8d 0x1e2c38646fd8f36 0x363c5800c8e1b)) (q (w 0x1c3a271c78b09c5 0x1d6c389470f8eb6 0x1cb63ad872c8e27 0x1cf2399c75b0e65) (w 0x1d6c3a5473d8eb6 0x1c0e3ad87028e97 0x8223bc4770041 0x11b401044e789ce))) (q (q (w 0x11e623c802088db 0x82276c4ed0041 0x2424010475b8f96 0x1e2e48280208f07) (w 0x823c7c8770041 0x24ac010479590aa 0x1e8648d80208f37 0x823d1c8310041)) (q (w 0x244c01047a5923e 0x1f2e44b80208f4f 0x82418c8eb0041 0x248c0104855916a) (w 0x202e405802090ef 0x8244bc9270041 0x742774021922e 0x5600a84ee803b)))) (q (q (q (w 0x127200fc01f09dd 0x11c424f449d88e2 0x128623884a0893f 0x127a24ec51b0939) (w 0x146c250449f8a36 0x129e29184a68943 0x12a2252c5230949 0x1f3423644a98a46)) (q (w 0x11e602a847888db 0x1e0a277c0450eb5 0x148c468475b8fae 0x1e0e3e9878a8a47) (w 0x1e523c5c7b70f1d 0x1fe43cd478f8f66 0x1e6e3f487a08f2b 0x1e923d0c7af0f45))) (q (q (w 0x1f843d347a38fda 0x1e9e3ee890e8f4b 0x20c23d7c7bb0f95 0x1efc42a47cb8f8e) (w 0x20c63f888768fbb 0x225a405c7ab1015 0x1f9401048558fea 0x1c6e362871a8043)) (q (w 0x2f12059c0ad0165 0x743e547e587ee 0x23c400a88f105ba 0x225e00e87a690ef) (w 0xe7245ac1a709d9 0x15d40ad48d186de 0x2b72475c18b0302 0x1b6c2db85c70d96)))))) (q (q (q (q (q (w 0x66c1f349058dc2 0xd9c484ca07016a 0x35a487c3ef06be 0x10f41f1491380d6) (w 0xdcc1ba89ac922f 0xbf417d80429237 0x247e0d385a885fb 0x124402086710619)) (q (w 0xd8c1e384609247 0x1d4c0a483a8924f 0x109c1f783b908c2 0x1d41b282c69257) (w 0xe9c0a48439016a 0x282e13082950756 0x11b6236875b135d 0x6123adc3f71381))) (q (q (w 0xe7c09881830586 0x196c4ed42c384fa 0x3a40ad4a0f868a 0x2a41b54a2783d6) (w 0x146c4df84a086d7 0xa0412782b4937f 0x29461a5868e947f 0x20c2529c28113bd)) (q (w 0x2be252bc01f003a 0xa145294a6393ae 0x225e00f889694a7 0x1e82536c061156d) (w 0x279253ac01f003a 0x113253fc01f003a 0x19643474a83868e 0x343a782d6950f)))) (q (q (q (w 0x2a5624c856c9513 0x113254dc12703a1 0x543e54aa386aa 0x1eba552c01f003a) (w 0x2b3e00f801d002a 0x2232581c5450aa9 0x18415c4b0b8dd6 0x174105816a961b)) (q (w 0x1fe03f81d0961f 0x295a588c6590dc9 0xd9c5184a57802a 0x260a518c3d308d6) (w 0x2c8e3538b138d5e 0x261253fc01514fd 0x1d9c24f4b578d52 0x2d5c4c64b5f8e02))) (q (q (w 0x19cc3444b579646 0x5400e87dc96d7 0x19fa3eec8bb003e 0x2b3a316c62d0666) (w 0x11c0b348bb913a 0x9544424acf8092 0x29d600a8a7496e3 0x1d4a478c8f11549)) (q (w 0x2a9623584650862 0x25a25bcc1ab0391 0x13aa5bfc4130dd6 0x2e3e3448b8d8826) (w 0x155244bc015112d 0x4b25cec5430b5a 0x27244c74b9f81ce 0x2a925d3c8c7174b))))) (q (q (q (q (w 0x19644f04aa5880a 0x7c00e878e93c3 0x9dc1c84bab802a 0x216e42d8baa9767) (w 0x2eae23984750d49 0x15525dac9d90429 0x11325dcc5430b36 0x113a5ddc341082e)) (q (w 0x2f0e0fc8bbd8832 0x155a5e2c3390565 0x16925e3c47308de 0x150c0c885b51772) (w 0x155427c85568b4b 0x9fc12182b28b6b 0x16401882b884ff 0xadc18f868c9773))) (q (q (w 0x2f261a180610a5e 0x2f3628c851d0c01 0x12025e9c35508a5 0x7e45e94bd58ec2) (w 0x147c3464bd38832 0x11c0b44bd98a32 0xddc4594bdd8092 0x9c15b4bdf9756)) (q (w 0x77c0b24be38566 0x2f9e48d8adc97cb 0x2fae1a5835510e5 0x11525f6c6bf111d) (w 0x2fc61aa8bef841a 0x1e445f9c6af1149 0x1acc5f94bf58d66 0x104c375895897ef)))) (q (q (q (w 0x2fee35e8a7a97f3 0x237a5fec5770c11 0x20625facbf50d5e 0x2fd65fa8bff8d5e) (w 0x113a44bc93f112d 0x1abc4b0493f841a 0x300e4e488bc9803 0x21525facbf51801)) (q (w 0x255c00f8015003a 0x301621983a892af 0x17c2603c4210739 0xae238ac75d0e2a) (w 0xa4c15b4c09849a 0xae411e82b69817 0x2612607c9ad181b 0x2340214c118d6e))) (q (q (w 0x304660888aa9827 0x305640f88e50f22 0xbac17485010101 0x305e10487008a03) (w 0x2fd65fa8c1512cd 0x305621983b108c9 0x294e1cd8a530739 0x306612782810565)) (q (w 0x306e35f89c91099 0x276a60ec6af10c5 0x307e4a489190fce 0x276a4d9c0ed1365) (w 0x97a610cacf178e 0x12c11e87010e82 0x3fc0b182b70572 0x196c2d98bd91842))))))) (q (q (q (q (q (q (w 0x1b6c36e86630cc2 0x2f4c22a82091776 0x1a1a5e9c3550d9e 0x1ef228fc5190a3e) (w 0x2ff445b4c239556 0x2ff635f8bc11182 0x3096239846f0aa5 0x309e28c851d0bf9)) (q (w 0x170c614c6610db1 0x2c5c17f84609857 0x45c093802085ff 0x107c4ed4c2d907a) (w 0x17402c8a530842 0x7760ee83da985f 0x1514617814103be 0x155c4fb86a30d2a))) (q (q (w 0x1bd4396875d0902 0x1cb602c8bc71676 0x30be1ff83fd1049 0x1a923b9c7730b91) (w 0x18425c4c318486 0x7ec09a81689867 0xec45c982fe986b 0x82422a42ff810e)) (q (w 0x276a61cc353186f 0x276a61dc7e3122a 0x74261ec7f71252 0x211c44682ff85fe) (w 0x30fe56f87f912b6 0x31063c88bd31125 0x1c5c621c2510ded 0x3bc07e8c42988b)))) (q (q (q (w 0x30e44d883850e2e 0x311e1b88bbb1786 0xf741ed831b05ad 0x26b43a78add0b3e) (w 0x3f412884fd001a 0xe1450b86db01de 0xdc436789c71362 0x312e19089da9893)) (q (w 0x2b721cbc397056d 0x170c36d8c4d8cb6 0x96434e891b0b66 0x313e1c687d916ba) (w 0x2f4c628c6b711f1 0x15144db4bd38702 0x20bc4ed49b78d46 0x2b343964c538f5a))) (q (q (w 0x2fd2396c16b02ca 0x2ebc4c34bd397a6 0x744043894b0fd2 0x20fa0e9c1d30d6e) (w 0x74e0e9894b8d6e 0x22ca5d7c69f0c4d 0x307a62acbdf0d7e 0x1adc4424c578d6e)) (q (w 0x74e07681d318b3 0x21d441782ff18a9 0x2b3217fc9070f9a 0x301a483cab903ae) (w 0x2af262ac377026a 0x241c2404abd86ee 0x1cb439b875d042a 0x2f1c56787750dea))))) (q (q (q (q (w 0x316e35b8948920f 0x16410a81d702cd 0x1cdc567872d120e 0x1a32483cbc70eea) (w 0x7541ed4c5d8cf2 0x85435181d903ab 0x1cb448387370aae 0x8565e38acf0eea)) (q (w 0x97c4db8bb90aad 0xd5c60682b905ae 0x1cc404c809700ba 0x1bfc10a874f0e86) (w 0x16ec2d98c5b09c6 0x11241c086cf0b8a 0x2f1c33086630cb6 0x2ff204bc6cf0dba))) (q (q (w 0x30fc2508c151866 0x85661786bd0d76 0x315c352834304fd 0x2b744d681d306fa) (w 0x74e0768c2f05fe 0x12c002825f0569 0x1d0c10a81d3008e 0xe043ba84e30eca)) (q (w 0x160768c2f05fe 0x25402e8357181d 0x153c62d8add000a 0x196c2dd85b30aa2) (w 0xbfc07f80f10cc2 0x3b433180fb185e 0x1650b86cf012e 0x25618f83170565)))) (q (q (q (w 0x25e1bf85450d49 0x2fd45e980051349 0x49c08b87a6800b 0x85635b896083a7) (w 0x1adc40c4005800a 0x10640ea844e84ff 0xce41b382f883ab 0x75c0f085fe85f3)) (q (w 0x16002827e85ff 0x24f444f8c4711e5 0xdf662087db121a 0x28c421982f9133d) (w 0x198c4368403115a 0x22743dd86db0d8e 0x16ec4518a19104e 0xdf43c886cf0dba))) (q (q (w 0x1b6a17ccbf5000a 0x1f6c3678c490cb6 0xbe444f893d121a 0x313217cc00517ea) (w 0x9442d985c3135a 0x285c36d80f70212 0x20041b889b1070a 0x204c40487a9101e)) (q (w 0x2fd4367800505f2 0xbe635b88de800b 0xbe21bec5450aad 0xd9c4e042f9800a) (w 0x233c3e08c4e86ff 0xbe4448810111aa 0x2fd400288d9100a 0xbe64a28c3a800b)))))) (q (q (q (q (q (w 0x1c02396c5bb0db9 0x277220fc421083e 0x1a3c34485350a5a 0x194e32986a48e9f) (w 0x227629a820b1455 0x241e413840310d9 0x1b724cfc6630db5 0x1ccc59d49b78b66)) (q (w 0xf641ed8651032a 0x27761ed80e31383 0x18bc152c3330549 0x4045844a318c66) (w 0xde41bd86f69773 0x151c2a489a697a7 0x2ff61da83aa97eb 0xe9c1d482a31521))) (q (q (w 0x1822548c3b91726 0x9f45694c0f8b96 0x305612c8c4495a7 0xb7a619c47b0995) (w 0x127261dc32b0492 0x4fa61fc6f70eca 0xe6c37e81df0e56 0x7f42274c41873e)) (q (w 0x1b3c4644c45883a 0x9cc59e4c49915e 0x315e46b8a7e989f 0x59262dc50b0c35) (w 0xcd433f4c5f8402 0x29fa630c6eb0dce 0x235e46b85d30bc2 0x29fe114836908d5)))) (q (q (q (w 0x1b9c37584430cfd 0x31961908a9c98c7 0x188a633c52f0d19 0x15c25d4c698d3e) (w 0x31b62a0855e98d7 0x1a32637c2550571 0x14bc3004c718bf2 0x31d63a9846298e7)) (q (w 0x2a7263bc2a1075d 0x1a6436c4c798bda 0x31f624d84ba98f7 0x2ee263fc0db0279) (w 0x1dc41c34bb98a82 0x1b2c36d4771871a 0xd1450789db1903 0x320632d8c809907))) (q (q (w 0x237a642c22d0c11 0x2e4c63a4c878d52 0xe1a63ac2290432 0x1c0437b891b01de) (w 0x3f448d4c898e2e 0x276a645c38d070a 0x1152646c5ed0bd6 0x276a647c353041e)) (q (w 0x311420d8c91841e 0xaca649c44d08aa 0x16bc56e4c9586aa 0x325e36e86db09fa) (w 0x16bc64cc6cd0db9 0x32762df8c829937 0x1b8264fc57f0d91 0x104c2264ca18b5e))))) (q (q (q (q (w 0x32965e9839e9947 0x1bda1cbc39702d1 0x59c078c0f101fe 0x32a624d8b72994f) (w 0x2a52655cbd30e2d 0xa044d74cad8262 0x16fc3ba4caf850a 0x76457c4cb18b5e)) (q (w 0x17ba659c13702d2 0x19845074cb58f0a 0x2c2265bc359141f 0x2d9a50ac5bb142a) (w 0x1b345074cb98b76 0x1b6a507c6dd0dc2 0x327265dc6cb0cbe 0x283e20e8a0f0b5e))) (q (q (w 0x189264ec23d0709 0x32f655882890d42 0x180265fcbaf0abd 0x120a660c0bd0172) (w 0x8945d84cc38052 0x2ec05e868e9763 0x331e1b78a62998b 0x332655982a50f85)) (q (w 0x602665c2190169 0x8a466541438286 0x333607983869997 0x333e14e83bd074d) (w 0x622668c7470e01 0x1152669c3bd0292 0x335e1018cd586b2 0x2d0a50fc3bd143d)))) (q (q (q (w 0x10d43744b438b7a 0x17ac4de4cd98cf6 0x32662db8c988bd7 0x336e2e080f916b9) (w 0x33760a685750ad9 0xeb266fc14513d5 0x2e4c05a8ce18292 0x338e1e3836906c2)) (q (w 0x2b92583cb070db1 0x14943734ce5820e 0x33a607385a899cf 0x15bc2b3857b02ad) (w 0x7400f84790f4a 0x2a660f28a9882af 0x18ca41bc83714e9 0x29d613a826508f2))) (q (q (w 0x204a527c327149d 0xb32675c10701f2 0x2b92676c2c9019a 0xcc0c44cef8b8a) (w 0xa841d54cf1830a 0x47c2c3855a99e7 0x5660f5815899eb 0xf6411f8311135d)) (q (w 0xe4267bc20f0896 0x27244644cf98812 0x33f6213846299f7 0x33fe23083371995) (w 0x3406479834f10fd 0x340e47a834f1101 0x34163cd8117107d 0x14fa683c5c50db9)))))))) (q (q (q (q (q (q (q (w 0x9d4168453f8a0e 0x562685c0731a13 0x94c4d640e981d2 0x343614e83aa82b3) (w 0x1ce03984890999 0xb425d7cbaf0ac5 0x343e1b2806b04da 0x344614c8443074d)) (q (w 0x344e02880530755 0x1ba268ac5c10dc1 0x49c6824d178cfe 0x7bc1d34d05907e) (w 0x67c0e74d198756 0x83c3014d1b87ee 0xd846654d1d8a62 0xe9a68fc46308ca))) (q (q (w 0x1292690c2990872 0x18e431944a580aa 0x347c53f8b929a47 0x27c631e89f09727) (w 0x13062b784c10ad1 0x348a3a8c26d0ea1 0x14fc30d4d25853a 0x14fe320848900e6)) (q (w 0x1a2a634cc690ac5 0x6a2693c0c1017e 0xf9406b85150372 0xd417b82ef05f6) (w 0x4604280110082 0x256c00f801d0f29 0x172c2ea801e85ef 0x172e29784b485f7)))) (q (q (q (w 0x32aa62fc13718bd 0xa9a655c05d00b2 0x5417b4d298492 0x83c38042f792b6) (w 0x34ae2268455082e 0x72c046819f0f29 0x238a696c3f703a2 0x15425348e3990e)) (q (w 0x12a602a84a8894f 0x295a291c0550a45 0x4ac0e9495392a6 0x241e617890683a7) (w 0x26fa059c0a90165 0x100c1bf49bf809a 0x295e3208d0a86ff 0x1d42039c64100e5))) (q (q (w 0xdc4597475186ca 0x26de36689b6985f 0x29d2643c6371991 0x344c4ff4a758c72) (w 0x24261f8890893ff 0x314a505c3bd1415 0x256461e4835906a 0x2fd62398bf4987b)) (q (w 0x14fa5c9c3b71725 0x1b04634453f84ea 0x11b6277846c98a7 0x32f2277c6d10b49) (w 0x12c65745a58d86 0x265e362899698d3 0x31d2646c51d1919 0x147463c4c758806))))) (q (q (q (q (w 0x32ae0238caa98f3 0x2df2491c03b1245 0x151c2f54b7d99ce 0x1d3e5ec874e8bd7) (w 0x282a641c3591905 0x12344914a0b8032 0x32be055867e9247 0xf1c65ec0750301)) (q (w 0x339e0d185a89993 0xf92685c1a3039d 0x9845aa4d2f87ee 0x27664ec821296ab) (w 0xea2698c57b0c11 0x9444d64d338772 0x16bc4ed4d3584b2 0x34e62df86e09a6f))) (q (q (w 0x34ee32b872b0281 0x13c30680cf145d 0xc9c0668b989a7b 0xc9e027846b08ca) (w 0xc0a5ccc1a307c9 0x1740b44d3f85b6 0x2341864d418416 0xb5616a89ac9a87)) (q (w 0x1b6a6a2c1a30399 0xdc41ee838505ce 0x352621483e69a8f 0xa4a6a5c42d07c5) (w 0x68c5254d4d8e8a 0x40c48d4a4b87ee 0x2c9e02f8b269a9f 0x29c26a8c6910db5)))) (q (q (q (w 0x177c00f4d5387ee 0x355e336801e9aab 0x7a6acc66f003d 0x24c00f4d5b9496) (w 0x292c1fb8b591abb 0x35765258d5c9abf 0x7326b0c36f15f1 0x355652583f71aaa)) (q (w 0x212a6b1c35510c1 0x355c1854d6586aa 0x175c3034d5784d2 0x35a655188f89acf) (w 0x35a44258b051099 0x2bdc2098987087a 0x13946af8303049a 0xb746ae8d570d72))) (q (q (w 0x2bde1fb80191496 0x357e1fb8d4b130d 0x357c2098d6910c5 0x35a62ef85149abf) (w 0x292c16e8d571abd 0x2d626afcd5d07ee 0x35540f68d5f149e 0x35741fb801915ee)) (q (w 0x2d641b28a3c949f 0x293c5384a3d8032 0xa5c5aa4a4f87ee 0x2d562ef81d095ef) (w 0x355637b87790a6d 0x261a28bc51718fd 0x3dc37b4d5f9aae 0x178400f4d6b984a)))))) (q (q (q (q (q (w 0x35b61fb86e51496 0x35b45258d571309 0x35b61fb8d5d05ba 0xe6a6b7c41314e1) (w 0x732349c6a10d26 0x35644c24d718a22 0xb746ae8d571ada 0x7a6acc3f71496)) (q (w 0x10a45384d6d8a26 0x35ce1fb80191996 0x119c2358597140d 0x3b46b681d08b2f) (w 0x64525890f1ae6 0x35b616e8d5d07ee 0x352c4568a111195 0x243c1818267049a))) (q (q (w 0xb746ae83f70032 0x144c0e84d6d9ada 0x35b4495801f025a 0x243c18182671ae6) (w 0x4c52583f70036 0x293c6ae82dd0032 0x355c48b89869adb 0xfdc16e8a4b1aba)) (q (w 0xc0c19c844c9ae7 0x35de0a888f29aeb 0x35746ab8b051185 0x35cc1fb8a4b05ba) (w 0x23e46b78d749ae7 0x35746ab8d73049a 0x35b41fb8a4b05ba 0x104c1338d749adf)))) (q (q (q (w 0x22941fb82dd07c6 0x292c16e8d5d1aae 0xe626b7cd6f07ee 0x23e21ccc3a10d2e) (w 0xfdc1268303121e 0x26041448c948743 0x35746ab88f91186 0x32561fb8a4b05ba)) (q (w 0xf8c6b9c4131545 0x35746ab8c950742 0xfdc00c8a4b05ba 0x32565ac88628743) (w 0xb746ab83a110c5 0x35d61fb8d5d1496 0x28f4185819b1ae1 0x32542728d7504c2))) (q (q (w 0x35746ab83a11aa6 0xfdc00c8a4b05ba 0x5ec09643a19ab6 0x242466580d703a2) (w 0x4c00d8cff066e 0xc242838513149e 0xc0c13382451ab6 0xfdc6ae8019121e)) (q (w 0x165c096433785ba 0xcdc503822903a2 0x144c28382670cfa 0x243c6a583090606) (w 0xb746ae801b0742 0x293c1fb80190026 0x292c6af412d9ab6 0x357416e812d122e))))) (q (q (q (q (w 0x40440c412d87ee 0x35bc47c433792c2 0x292c16e8d5d1aae 0x1a1a1d0cd6d07ee) (w 0x348405a45978a5e 0x281c68f467d9a32 0x256a484c3f114fe 0xe7a292c5250dce)) (q (w 0x1c5a4adc37b0266 0x281e3ba833d069a 0xe7a51ec1ff08a9 0x9ac59e4a4b81b6) (w 0x2cf61368d4294ff 0xe6264ac14d0add 0x83c38e4cff8512 0x352e19c8ca29a87))) (q (q (w 0x2c5a6a9c1450755 0x34d456e4b17823a 0x356e1bb839a9aaf 0xe32668ccd10525) (w 0x8942304d4f9a9e 0x357e18d8a889abb 0x171e33085c70dc1 0x73a6b6c251134d)) (q (w 0x1b344ed4d6f811a 0x35d633086e09ae3 0x26ba6bcc6611a71 0x16bc65b4d7b847a) (w 0x35fe24d855e9afb 0x75436e859f1905 0x6fa6c0c3db089a 0x3f43814d8386c6)))) (q (q (q (w 0x1c0c3b54d8581de 0x36261078cd49b0f 0x6ca6c5c0bd0d19 0x15cc2b341b393a6) (w 0x126425c49d38946 0x363e2e78ce69b1b 0x156a6c8c0ef0e05 0x9b416580370066)) (q (w 0x364e53a8aac806f 0x186a6cac47b0ab5 0x365e3368279091e 0xc0c289803d03a1) (w 0x169c0d54d998126 0x26820d5c1c703a2 0x149405a49a18a4a 0x132629284c8816b))) (q (q (w 0x26d2196c5250659 0x149410f49b58a4a 0x27fe29289fe843f 0x28ba4fdc52513f5) (w 0x149452a4a2f8a4a 0x2e1e2928b8694ab 0x24aa272c52509c9 0x149400f492b8a4a)) (q (w 0x243e292890e803f 0x1d4a505c5251415 0x149400e47538a4a 0x562928014803b) (w 0x2a42552c5251549 0x14946654a918a4a 0x31d62928c749997 0x55a5c9c5251725))))))) (q (q (q (q (q (q (w 0x149468f41578a4a 0x338e2928ce29a3f 0x293a54cc5251531 0x14946ac4a4f8a4a) (w 0xbee29282fa9ab3 0x34f24fcc52513f1 0x14941934d3d8a4a 0x4b6292812c864f)) (q (w 0x19f21d0c5250741 0x1494484467d8a4a 0x24263ec89668a4b 0x366e301859b0be1) (w 0x26026cec9d7089d 0x25b26cfc96d0d82 0x230a6d0c8c30d8a 0x259a6d1c9810d86))) (q (q (w 0x32bc5c34da58d5e 0x32be02a86eb0dce 0x1f626d3c34f17dd 0x1b044ba4da98d2e) (w 0x36b623d84bc9b57 0x5a26d7c3151911 0x177441c4db183be 0x36a44794db392be)) (q (w 0x36de35489769b6b 0x36e635486a71309 0x1aac3548da912c1 0x36f64e488c29b77) (w 0x23e26dfc96d0d8a 0x1aa44b04dc18d52 0x37163ec89609b87 0xe9a6e3c6ab12c1)))) (q (q (q (w 0x1542b54ca39946 0x367a6e5c0511b93 0x1f644b44d9f8d52 0x260a6e6c6971632) (w 0x37466dd8dcf8d6a 0x374e69a8c8115b9 0x23e435a8bf112ed 0x1ad44314dd58d6a)) (q (w 0x25926eacdd51baf 0x21726eccdbb1b52 0x1a5c5f88ddb8fb2 0x37766ea8db51baa) (w 0x37746efc7d912bd 0x25926eac6971baa 0x37866dd8ddd8d6a 0x378e6dd89831b52))) (q (q (w 0x37346b9cd730dd5 0x12c18e8cd09bcb 0x365425c4cd1856e 0x3b407c882d0bae) (w 0x4c447680611572 0x159c2b484990946 0x23d435d88fb0ae2 0x1abc47c4d958d7a)) (q (w 0x37946ca8db49bcf 0x25b26cacde31baa 0x36546eb4dd58d6a 0x365634b8d951bb6) (w 0x375e6dd8dd112c9 0x1a543578b091319 0x36ec4c181011b76 0x375e6dd897b1bae))))) (q (q (q (q (w 0x2c3c56681fb137d 0x37964e488c49bb7 0x29b26f4c6b11309 0x25b25e4cbc91bb6) (w 0x274e6eb86bd13a6 0x9f437b82510569 0x3f407786330eca 0x29b45e484990942)) (q (w 0x274c324893500c2 0x1aec6dd87e71232 0x26046eb86b50d7a 0x25dc35a8dd70d76) (w 0x1afc60149d38d6a 0x2c6c6eb89d31b2a 0x7c01049d39b52 0x231a5e4c01d002a))) (q (q (w 0x262437586c30866 0x36ec357898c9807 0x37ae35789909bb7 0x37ac35f86af19f5) (w 0x36544c38cfb9bb6 0x1b144e488c69bb7 0x37be6dd89829bdb 0x1afc6de4df199f6)) (q (w 0x365467d8ddb1be2 0x14ec15180b499f7 0x36a44b44dbd9566 0x26c44714ddb8d6a) (w 0x378408086eb085a 0x22f26f0cd951bb6 0x37c637584330d6a 0x1bac6ed4df38d7e)))) (q (q (q (w 0x1efc4da80049beb 0x37d4219842d086a 0x376c0ae8df30a96 0x378435f8d9513a6) (w 0x26d40a88df0936b 0x36546ed8cfb0892 0x261c4dacde10d7e 0x230a67dc6eb13a7)) (q (w 0x33ec2198def0d7e 0x26d66ca89d3136a 0x5400e84790acd 0xbee2ea857105f6) (w 0x219c4358c1b1b29 0x12d22eacdbb136a 0x32e46f549b58942 0x25fc4c386b512d2))) (q (q (w 0x306e1fd83e493a7 0x33ee2528d231305 0x36562ef85d10039 0xeba6edc2990169) (w 0x18f43194de1887a 0x37c61068d9c9bdf 0x37ce4e986b512ee 0x1f3a6fac6b51185)) (q (w 0x1ad447c4df78ce6 0x25c26f9cdf31bf3 0xedc1d34ded9bda 0x37d42ea829d0866) (w 0x374435f8df313a6 0x25c436089889bf7 0x1aec35e896e9bfb 0x36ec601496f9bfa)))))) (q (q (q (q (q (w 0x300e4e98df31bf6 0x274c6f986bf1bc9 0x300e6fd8c030d76 0x300c6f2cda91179) (w 0x165a6f9cdd70d7e 0x25822cbc6590ce6 0x31ac1654dfb9566 0x21fc22a826f0672)) (q (w 0x348c24c8da70a5e 0x37ec49889610c72 0x36d41068da912ba 0x1af460185d5053a) (w 0x258a635cdf31bae 0x1aec6018c6b1b52 0x300c34b8ddf1bae 0x22f24e9c9d31392))) (q (q (w 0x1a5c4e98c6b8fb2 0x274e6eb86bf1806 0x33c23c82610595 0x26841b28d67006e) (w 0x175c33d862b016a 0x300e565898e806f 0x25726b3c6af12d9 0x36d635e86970fb2)) (q (w 0x63443f840d0395 0x20e41ed89930456 0xe1c07680f91b66 0x1a5c4f388d911e6) (w 0x36a44e985f30d22 0x111421e84430d62 0x36a659686eb0826 0x148e31a85230c61)))) (q (q (q (w 0x37326d9c6bd12d9 0x198c4424dd78dce 0x3e441f8d51006e 0x274c2ea8697070e) (w 0x54c0aa8dd7130a 0x15c42b485671b96 0x175414e89d31b66 0x1ad46f18dcd1b52)) (q (w 0x1a5c3ec8930806f 0x375e342845493a7 0x11ec25c84b502c6 0x354412686590c36) (w 0x1a5c4e98387070a 0x348c24c85d50c72 0x24246e285d5053a 0xa7434b8db513e2))) (q (q (w 0x1f6447945d58baa 0x36a46f180370baa 0x1afc6fa40378d2e 0x37642eac0371ba2) (w 0x175435f8de49213 0x300a01bc909006e 0x1b0c46385d598c6 0x24266dd80371312)) (q (w 0x1afc4628dbb0ba9 0xde01b89090d76 0x37d22eac6af1185 0x1afc01b8dcd1392) (w 0x1a5c4e48c6b1bc6 0xdc6e68de30d7e 0x24265a784c8806f 0x1f2a260c4c1094d))))) (q (q (q (q (w 0x2ccc4c749d38222 0x139401e82c69807 0x318e0378cf1030e 0x2062635c3bd1a19) (w 0xd546334d51806e 0x1a4439689609b53 0x36ee4bb8db5930a 0x33da6e6c0770169)) (q (w 0x52405a4cf783fa 0x2e1c1d383a90546 0x1a40c54dd19a26 0x1aa43558dba9bb3) (w 0xc8469b46a78d4e 0xb407b8c429a6f 0x310e34b8387070a 0x18326ddc6a91aa1))) (q (q (w 0xe1c076818b019e 0x16346e882310d2e 0x300c3538dbb077e 0x15e45464d9f9b3e) (w 0x15e63538d9f1b76 0x1a9e13a80830085 0x27ea511c2951445 0x24226cfcd13170e)) (q (w 0x1a5c1c2490987ee 0x32046158adc9ba3 0x2e415b4ddf8d22 0x26b44db8dde9bc7) (w 0x964128838701ee 0x24844a886971ba2 0x2594357898d0fde 0x15e44c188670d6a)))) (q (q (q (w 0x1b742dd8ddc9bcb 0xd4c6954df38d22 0x1a5c5dd81d50e2e 0x32bc2b64dfb8d22) (w 0x20c2657c14d0af6 0x29363a88365149a 0x25ba6fec3bd1b3d 0xef41d54cfb99f6)) (q (w 0x3806635896e9bff 0x18f450f8a751305 0x37f467d829d00ea 0x25bc14e8e01028a) (w 0x31aa67dc037103a 0x1a5c1c54e01829a 0x53403d818701da 0x380e01b881d077a))) (q (q (w 0x381616886411305 0x6240688e03049a 0xef467d814d00f6 0x15b2701c037103a) (w 0x5347008e03094e 0xdc40e8cfb1bfa 0x46c08888309c07 0x382611181811c0f)) (q (w 0x210c08385bd0aa9 0x207434a80751c12 0x25944bd8d9f006e 0xef40a685750af6) (w 0xa5401b881d19f6 0x33ec0a683ab1c06 0x15e440e8de5077a 0x36822bccc03006e)))))))))) (q (q (q (w 0x1a4439646958d52 0x367e3548da299f7 0x339a0abc01502ad 0x7c3cd47e58fca) (w 0x300a673c015003a 0x1aa44314da19ae6 0x327a6d0cdc11b42 0x88c05a4c9f879a)) (q (w 0x106c1a2844c9b47 0x52c03a80b49b83 0x264a0a5c1850316 0x744054de593ae) (w 0x1aa464f8d509c07 0x368431d85790d2a 0x377a31dc5791b3e 0x20c234ac6dd0b66))) (q (w 0x304a64fc27504ca 0x104c2274c138236 0x368631d8b129b3f 0x18ec6d08df31319) (w 0x300a6d0c63b1306 0xdf38dce 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544757697216952384430357291049),(6,14942159955973048942596),(8,296760788041313190439944448717391366594693),(10,14631403653),(14,14631403667),(15,14631403683),(16,1008895386771816544),(27,7986389017),(49,9740061028098951421956),(50,9740205143287027277828),(51,9740205152083120300036),(57,8449545644995675234437),(62,900812294115631236),(63,8117414157133615890445),(74,61026049794084),(75,4501537032622934810643),(82,14351918195407746891782),(89,103366643687583),(90,95668115996806),(116,117658147291287),(120,118780098020886115820675078),(150,1035930730243580061),(158,10256632915856673923090),(159,10256777031044749778962),(160,10256777044239291965458),(161,55616491376532992417751176),(165,4381532844222661455497714086346886),(168,8154023897059201384501),(171,8302016730050466136150),(172,982944340424173133789904551940),(173,963870386419851410),(213,465521675725584822268471689356),(217,4787114185115684898169019137499162),(221,121506639339669),(223,3570132465858263811203232050970677),(224,65289410679062857581273236),(225,140203706032315),(233,815240603533221972),(234,549474892626935839),(238,4501284809600976281623),(266,14228562004),(271,1013405584475758726),(291,46732935602205),(319,12147949592),(327,10846928735012546469922),(328,10847144907794660253730),(329,10847144912193109418018),(338,1076460377775333538),(339,1035923583082487970),(353,4381418948600595886251992049705010),(362,982944340645534065972954054660),(378,4612122914324044087316),(379,17047437516),(380,554629177676250378731163729936),(381,1013431426824724693),(382,71636086715060426458071173),(383,53332488216599),(396,131403183644834),(403,7121289990347640987785),(406,6936818033366131671174),(411,1026937273473998869),(429,1582186420220897410657437207363590),(437,797232803100295327),(446,46733807747091),(447,8707732492637753811089),(459,19042611016973841802141704),(460,34088551759894),(464,102815948365981),(466,104465954168967),(496,455615435660289574526656888980),(527,119686534117683002794442758),(557,563017030879158357),(566,3286111874179291240596150509764612),(571,887298196832829572),(572,109412279795844),(576,1459208065542299652),(577,1459212463857246212),(585,1026937276964864197),(586,954875284611965060),(587,574473094970082794893887996036),(590,179226167279687),(591,179227241021511),(592,179227241136199),(594,14362935495),(595,15436677319),(596,15436792007),(608,1049465171444555926),(612,6899906537417474179206),(625,14942340130748496445506),(626,105015240040582),(627,923326993851793540),(629,17114316911),(630,986377388634980484),(631,409874299294556180),(640,663550369827195340507324743684),(641,17114341563),(649,8154384221869138354346),(651,10967226299533143642259579686401130500),(655,884815),(656,114912656949392),(657,1071983719269867686),(658,7121285486748617646214),(667,12396644407632368042000),(670,1076457628526428294),(671,69219268219614930226249861),(700,100613367980085),(715,131407545114697),(722,495452588020785193),(728,436899197472735261),(730,46734747738132),(739,8389238813),(741,53331213467716),(746,16980033590),(754,968378385838825631),(755,855787295844049043),(756,563000534513328169),(757,35666890761363059643064389),(759,1576312652513886238),(760,1576312102422495262),(778,1819512530419867682),(790,16040927399),(797,1121501868385558581),(809,4501537039771236974642),(811,14794640053176776130566),(828,1648378493627318318),(830,56524071293054690715107462),(831,16040902830),(832,17047609518),(841,54429986775078),(842,119688268377371296869761090),(851,567035781593571926162277466245),(873,15053101678127867445306),(886,12752183431),(889,163421384845592134983488684036),(890,14352044320389790793794),(891,14499438098204019703812),(892,58337054131054968615149713),(893,574474001664461016664517189785),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,15089733908562725355524),(898,68725181423645),(901,3252489),(902,3318025),(903,3350793),(905,3350797),(906,1463722111738232862),(907,14462598659850004201478),(908,3186987),(909,423386199433338905),(910,15089787958356128956422),(912,3219733),(913,3252501),(916,3252503),(918,68727664812117),(921,3350811),(926,3350817),(928,3252517),(931,3252519),(933,3350823),(934,3187007),(935,267426181904570926632681062406),(936,6789181034780523896965),(937,869292046472691846),(938,3219781),(941,71333523232275341860118673),(943,3219821),(944,3252549),(947,3252551),(948,3285319),(950,262470492037476336092465086468),(951,414377898519330841),(952,14647012061240600199174),(953,2150173130585465956269840052797468),(954,14499618272979467206722),(955,71939609518613187676946601),(959,855785096552456355),(961,900808995714924616),(965,774708206148550700),(967,756693807639068712),(968,46733204037657),(970,139648849559684),(973,125355198398596),(976,729668911339962396),(977,1035916984536039526),(978,963859390498111574),(979,954852191243370580),(983,810737003167514676),(993,1071984270166909129),(997,864780198695960640),(999,140203705983159),(1002,9408708773487305949344),(1004,46732801359897),(1006,119860459126838),(1010,986392784549552285),(1029,729666712316706840),(1032,8449514108801221181593),(1048,1116981777828708472),(1050,386269332112014665571836854288),(1051,119860458913820),(1066,1134996176338190460),(1069,119860459012136),(1083,65893984305373307922112576),(1086,8560158545546373832840),(1099,119860996178004),(1102,563003285439717393),(1114,8080516166485946712196),(1117,119860459110452),(1128,531458844581601302),(1131,1139532214243139642),(1137,12483231802),(1141,4320608862524291282464005604655240),(1144,119860459208768),(1154,14610384315710249123869),(1155,869298635421351964),(1156,544750141319921844904694808710),(1157,8707903660212067082409),(1159,58337570675921678262050950),(1161,62870636635070970534658181),(1163,1148521271623344298),(1165,14647012061241271173124),(1167,120960977428627),(1169,76170185836009530773053573),(1171,58337681405925716353351833),(1173,58337570702943275355152518),(1175,68725986992187),(1183,53330676531225),(1185,56631425949743),(1187,17114259615),(1189,12147982364),(1191,837765198806908986),(1193,136354073247864),(1195,138553096503420),(1197,531454995149824019),(1207,136354878636151),(1225,4362584109),(1226,35738087776301),(1227,423386197889835030),(1228,436896996973273119),(1229,193140408490553001469529890820),(1230,391858252256043033),(1231,8389607469),(1232,1013405584475791494),(1233,584365431650461100515561529484),(1234,8389492795),(1235,2150158270771006118228631549427716),(1236,3691421716),(1237,3959857188),(1238,14647012050793696116740),(1239,1582191371073917402547305542893572),(1240,3959857172),(1241,108311895253074),(1242,12027736550504988745796),(1243,8389353557),(1244,29140413947945),(1245,563003286043754525),(1246,292183169190877664491053064261),(1247,3763523139640452431888),(1248,1360493835177742709519972781484735790412169234),(1249,495452587550883862),(1250,255045572327589054522597621764),(1251,32439150157865),(1252,17114341559),(1253,106115691372688),(1254,4353927053985890885673),(1255,1071983720276500646),(1256,436900846606229533),(1257,58034416793731346417614912),(1258,855785096552325267),(1259,2089023),(1260,1947304454500553425822304321011718),(1261,2150158270771006118235229424582662),(1262,1360493835177742709519972781484735790412169239),(1263,1582191373794443236556237485244420),(1264,16040960080),(1265,1026909235994951744),(1266,837758600931737658),(1267,954858789118541908),(1268,58337054131054968682258568),(1269,64382716314343088936083592),(1270,69218419556783805007446152),(1271,436895897662758932),(1272,1040449724912836774),(1273,1582186419313723367543556622385158),(1274,68726725189661),(1275,47834460618772),(1276,869292046204256390),(1277,7010586999660439797894),(1278,828762948092846230),(1279,828762947555868816),(1280,23576378033474275484352518),(1281,7010591510957722460310),(1282,869295345141883030),(1283,17614096554156082120668578286408024070),(1284,531458844581601318),(1285,6899906537418279641241),(1286,574469467638996418572978274436),(1287,20771155021009460529056559064525438982),(1288,30240126828564),(1289,972886381230612566),(1290,68725986992148),(1291,8389361723),(1292,68725181472797),(1293,1040450275608436886),(1294,88521357598816),(1295,70126220757662197494259848),(1296,1148519072331456662),(1297,70126146975197199200444552),(1298,71333560175304735051776163),(1299,117659959255191),(1300,869297544769233046),(1301,563003285440167968),(1302,8560118009301034098824),(1303,1148524020670529670),(1304,8560329690579020873890),(1305,140200483881008),(1306,6899911046515867852950),(1307,1148521271623278762),(1308,50583374045252),(1309,1148520721666203798),(1310,35737349365785),(1311,247722721268752392),(1312,869298094726308013),(1313,7121298999747529793705),(1314,65289299845457331731734548),(1315,842274297670262934),(1316,68010047053911997807755400),(1317,4353679326865300561939),(1318,5030493195932348730587519055364216),(1319,959369536578281629),(1320,59378996977705),(1321,19607695129203419520865495694713159684),(1322,1148522920890466438),(1323,8449514110450958409861),(1324,32439150084116),(1325,7010605009111549714582),(1326,846779546565206189),(1327,855786745685713050),(1328,549474892626976794),(1329,1148465737426681881),(1330,106115422715932),(1331,842259452048605331),(1332,127008023060630),(1333,846779546565075101),(1334,436889300727308313),(1335,8389361715),(1336,855787295844180131),(1337,869299743993495686),(1338,8523427179288354660498),(1339,725165861937872960),(1340,40136872591377),(1341,531476438915391510),(1342,35738288791561),(1343,7121289988699246108820),(1344,59380137852945),(1345,35738289020969),(1346,8523368657784315240601),(1347,15905456176),(1348,2150098839976533167854894152990724),(1349,127008090284233),(1350,118761685704857),(1351,10805059646),(1352,8523265057397478129798),(1353,118761685508249),(1354,118761685434439),(1355,1703885825068828578298268649308164),(1356,797232802361991302),(1357,66497856869815823421767813),(1358,193137688850243785514731831302),(1359,10773146265066383122436),(1360,869299193029795985),(1361,4362584105),(1362,76471679362600695548346502),(1363,46732801245209),(1364,463901000940683272),(1365,64874877435911),(1366,69823915520289693616095396),(1367,8389091373),(1368,463904850171019305),(1369,1040457422434017446),(1370,968375087236694169),(1371,53331213467656),(1372,328785314464317460),(1373,12483649703),(1374,531457195314110505),(1375,71334187369106840803901597),(1376,455615133428830169469295992983),(1377,382851052867067929),(1378,8117414157133615824917),(1379,855784545856987286),(1380,968378385771602073),(1381,139653412757623),(1382,328785314934104084),(1383,1677885447),(1384,3579051196402905620505),(1385,101167351193639),(1386,968378385838825625),(1387,4362412064),(1388,3579096243393221804052),(1389,972895730301067417),(1390,14610298737421724516418),(1391,139650191532151),(1392,968375087236694163),(1393,53332488560672),(1394,50583374045204),(1395,53330676416541),(1396,1040435979876753577),(1397,102266461061291),(1398,71334187369105191335133341),(1399,35737148137504),(1400,4362444832),(1401,436899746758762521),(1402,4353895526038982172710),(1403,1040434329870999715),(1404,391847256133091353),(1405,864793387331919892),(1406,50583239565332),(1407,414377898519330836),(1408,53331213451272),(1409,50583239294995),(1410,3691421732),(1411,563009333223923732),(1412,563003285440184340),(1413,12752093228),(1414,328789163828871193),(1415,436871705521192977),(1416,139102986403949),(1417,16980574328),(1418,382835107532316680),(1419,7121271974300132548761),(1420,2080981),(1421,2080852),(1422,139652809531549),(1423,2080949),(1424,2080820),(1425,2072696),(1426,35738087776288),(1427,436889300727308305),(1428,8301994210404001357972),(1429,17047724116),(1430,2081021),(1431,29140413816857),(1432,531454996156563478),(1433,2081017),(1434,68725651447828),(1435,1121502422839517334),(1436,17047134292),(1437,15053020595190753755202),(1438,71333560125763489614766213),(1439,68727664812061),(1440,68725986779165),(1441,53332018634781),(1442,17047691316),(1443,14631403655),(1444,70125113957525223174881433),(1445,391843405828882440),(1446,14351864145614343290884),(1447,66497856833785376866992273),(1448,531478088451285062),(1449,70125113957525223174881425),(1450,64382863906313925882445964),(1451,1015928),(1452,56826413396899792099238028),(1453,17114292407),(1454,68725651185684),(1455,252563344724350988826827685894),(1456,1761415),(1457,5570469908),(1458,7986389012),(1459,563000536660877337),(1460,8523251547150365302934),(1461,16039903280),(1462,1148545463831879849),(1463,59380138057776),(1464,1026915276597567525),(1465,531472590490353686),(1466,8389361709),(1467,68725651447876),(1468,4462669910881450200907157702066316),(1469,62870636635070971071570060),(1470,140200685731974),(1471,14227767359),(1472,9999654962),(1473,65289927187904618030112904),(1474,7969822190145161560087),(1475,1148522920622030982),(1476,472948712347018595385354674312),(1477,123709488029849),(1478,17113669695),(1479,140194980814896),(1480,30240126902313),(1481,7121289989798489202822),(1482,855785096552431639),(1483,127008023060633),(1484,986392784616775837),(1485,7822230225905956069522),(1486,53332421550100),(1487,7822230220408129495172),(1488,680108418610380838),(1489,118761685459091),(1490,136352395354232),(1491,136352394838070),(1492,41209982844859937989801820802660958360),(1493,67078128689202),(1494,414379000178581529),(1495,4353895519990527082518),(1496,7121289985950198505625),(1497,6936804533563640938629),(1498,1947304459941199242945950717706246),(1499,869298093987987519),(1500,4612122915425703338009),(1501,35738087710761),(1502,35738087587871),(1503,56825896815999337094086801),(1504,117659958976631),(1505,35738087579673),(1506,97309530832932),(1507,5704802324),(1508,123159933714528),(1509,463904850171043881),(1510,6510207008),(1511,130300517498972),(1512,11990861078954968186946),(1513,14499438109751106387972),(1514,1787970838340345860),(1515,123709890470023),(1516,647216),(1517,46732801359901),(1518,2147688455),(1519,819722210310119483),(1520,60479649423377),(1521,26391030841349),(1522,283744370790965268),(1523,2150158270771006118239079124484100),(1524,46733204037661),(1525,105564659392553),(1526,819754096349077556),(1527,53330676416537),(1528,53330676359193),(1529,16980017204),(1530,262469585527588075253608267780),(1531,2072628),(1532,647231),(1533,544987237797502998),(1534,824258248752439446),(1535,16979787800),(1536,16980279380),(1537,2080888),(1538,1148524020201087126),(1539,4353697344013394501654),(1540,90712930852872),(1541,727939572700668332718904590344),(1542,26391030816776),(1543,1013430327178862752),(1544,16912449588),(1545,59243748473242993885773957),(1546,12961311729172319095035640455412973574),(1547,980472087565787576298069237766),(1548,247724370804678691),(1549,1139515171880018074),(1550,16979918888),(1551,68912682833143240375648272),(1552,17614096571487847502423012084151386128),(1553,100063477383175),(1554,6174711875),(1555,6510313551),(1556,68727664771149),(1557,68727664713805),(1558,8264956585624875040796),(1559,32439150026777),(1560,4501537023824492797987),(1561,7969930299079226622021),(1562,436879402505281544),(1563,35737349333009),(1564,35736879570961),(1565,11544125607),(1566,76770700660638330011238416),(1567,212947450041573385342862540804),(1568,160627567726412864958653021312499385942020),(1569,118781352485069115055480838),(1570,53330676473887),(1571,193138595802885435365712404486),(1572,1135009372893569078),(1573,18445188599786478742658567536663199750),(1574,119688268318808558325563458),(1575,8449478083853298245780),(1576,12886384704),(1577,495452589698629654),(1578,531457195313979417),(1579,119860459159610),(1580,12148113452),(1581,8707908163813372436644),(1582,13503494099596355174446),(1583,3579060193705750372372),(1584,2089190),(1585,4381473423100591276289134458617989),(1586,274846265099387898051130687494),(1587,60479649685552),(1588,1582191373794258791636246970105860),(1589,1040432130579177622),(1590,531476438915391558),(1591,238717171549937672),(1592,495449291700437025),(1593,53332622778400),(1594,58337460022478833164984454),(1595,1040435979809480854),(1596,1967628966458137380985054450286598),(1597,68726725304412),(1598,463918595744276488),(1599,10256632915856673923093),(1600,1024107),(1601,2535524053240387856300673834663942),(1602,1013430876934512797),(1603,69823915659915026832359586),(1604,12961311729172318836749695477174288388),(1605,14647012061240264695814),(1606,2150175607069896720337866078683142),(1607,53330676359185),(1608,144295842289536806560234485344763241545734),(1609,17614238560734473457059873699916021766),(1610,118210789040281),(1611,119688268377364150849486914),(1612,8389353501),(1613,8389402715),(1614,29140413898787),(1615,9150616477794412150904),(1616,68726725288027),(1617,828762947890716720),(1618,973056536625205464232729034756),(1619,973046562987099060803037364230),(1620,4353895519991534002198),(1621,1582191373794627758048966672064521),(1622,118761684787223),(1623,9408875429215654568089),(1624,118781573940590636859768898),(1625,3209981194294838632456),(1626,1765463836863447070),(1627,2535571098588731946571302363709446),(1628,563003285439946777),(1629,8389484589),(1630,55616823422429918951276689),(1631,4353895523839958892582),(1632,53332622319625),(1633,1459212463857246217),(1634,7247896585),(1635,1148465737426706457),(1636,58336906516562834594365585),(1637,869290396399935622),(1638,29140413816851),(1639,1040435979809530009),(1640,16949239130203529429411417389873102856),(1641,65288746528717261757423752),(1642,4362338321),(1643,4362313745),(1644,140203236270255),(1645,563003283292266521),(1646,968391031162069145),(1647,64382716314359581811826824),(1648,7010591510957521100953),(1649,58337423101966889293914246),(1650,414379000178581533),(1651,15302607052),(1652,120960977117331),(1653,954846687443263509),(1654,8560118005452542083217),(1655,562997787881611284),(1656,7969822190145161576581),(1657,1040432681274597526),(1658,8117526769666905841817),(1659,11145031676969329415326203763697160579795533217796),(1660,6789217065776431997076),(1661,68727463485525),(1662,7121289991998519304368),(1663,463904850170945558),(1664,954868685662224433),(1665,963875884916981809),(1666,1026920231715643420),(1667,68727664713757),(1668,70126146975193350909526149),(1669,66499000599488434212601996),(1670,1040432681274646678),(1671,8560118007651766509701),(1672,1148519072331587753),(1673,12349530247),(1674,68726725287965),(1675,140203169136814),(1676,101167352037535),(1677,66497819940297229112336524),(1678,436899746289295377),(1679,58337681405931763667280006),(1680,842274297670394025),(1681,1040457421292904614),(1682,1040457421293019305),(1683,60480387555345),(1684,1035923583283822759),(1685,980477830443131674390876635142),(1686,628940037776913479627451900052),(1687,855786745148711066),(1688,1013430876867133593),(1689,869299193969320086),(1690,119988322805682997972582406),(1691,1393947677893315411185873823138376547330818054),(1692,68726725288013),(1693,1744480360882367976155257424183302),(1694,77077323008149414388957321),(1695,56826413396900891879309452),(1696,436871705521209361),(1697,1012664271464551554390421651462),(1698,66499000599488434414002316),(1699,4612235490021077262362),(1700,7121289991997915218074),(1701,12819243073),(1702,14462706750640181534754),(1703,119988322805688495463702534),(1704,125354527088693),(1705,828762947891437715),(1706,15952379012785535331404239574199746564),(1707,17614096554156082120614530692296097798),(1708,842268249014116476),(1709,531458844850053158),(1710,58337681405931764137042073),(1711,2150098845114467901217068145491972),(1712,391847256133115929),(1713,1008898681950707761),(1714,810740296265924657),(1715,16980295766),(1716,71334482607099957166186636),(1717,973048679308345234545711300612),(1718,144294678971646624732074235431289633161220),(1719,66497856833785376934101125),(1720,20771682432987424855769596446348804102),(1721,17113292841),(1722,8389361741),(1723,66800973817955370804969525),(1724,8389402701),(1725,12961311711839042777250506621497425924),(1726,20771398456974586570857357837525565446),(1727,4353895523839958990921),(1728,20771662081252574172268693514380263430),(1729,32071134673644622428321234520367431733),(1730,123615100264523036400721926),(1731,12064467880474358890500),(1732,6510092305),(1733,60476360892425),(1734,109406306467848),(1735,123709756498077),(1736,1012654901366972714194714017796),(1737,69823915520289693616095378),(1738,121510330343571),(1739,1044961021390069893),(1740,507612242114560930430376452229),(1741,105784588312519601408966686),(1742,17113292832),(1743,12818325536),(1744,864757107139551285),(1745,6420192104062886551686),(1746,125908309475412),(1747,53330676391961),(1748,495449290224181289),(1749,139652338999399),(1750,108307264643080),(1751,106179065888221067641339624942728562917380),(1752,283744370790965256),(1753,125358687854711),(1754,1135032464650985569),(1755,16711942240),(1756,2039932),(1757,136899399180341),(1758,4685803662991538966735140351623302),(1759,1148543263667921015),(1760,4362526767),(1761,16711843924),(1762,1026937266830196761),(1763,16711974996),(1764,118761685434503),(1765,14497276039),(1766,7416374830838089588870),(1767,16644743288),(1768,7986389028),(1769,20771013044145257318761072460461916166),(1770,14363041878),(1771,59928820064288),(1772,65288783381669163501232261),(1773,6752269531134546804870),(1774,136354810757204),(1775,119688268363844555069046850),(1776,1148520721598955670),(1777,216195324652560401),(1778,17113292845),(1779,16980115520),(1780,15302566012),(1781,17047527548),(1782,9408956487960156373111),(1783,1040442028130115750),(1784,140194242633753),(1785,1949816),(1786,14295679030),(1787,140200283398255),(1788,14295760960),(1789,8032804784005983379220659045736454),(1790,1148518521636069520),(1791,824251651682672790),(1792,1040449723704877209),(1793,8043699239531991564312),(1794,614079014797178797045266317432),(1795,9150314730021503279224),(1796,5030493192607359946244923663122552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303c4218bdb12c9 0x34c428289530b9e 0x37cc33d821f0c1a 0x36844bd87f10d2e) (w 0x1b0c4c486c512e2 0xdc40e8579118e 0x2632306c63b1806 0x25943578da199f6)) (q (w 0x18342bd897b0aea 0x15e446386c512e2 0x260c31d8037103a 0x53451445798c76) (w 0x2ccc3548dbe8c1b 0x61420183268c77 0x267c07688850316 0x2f6c41f822516ca))) (q (q (w 0x1aa4348869712c2 0xf2c31d857f0d56 0x18ee2bc8db91b76 0x28a6117821d0169) (w 0x2d9631d8dcf12c9 0x178a4cfc691133d 0x1bac6014db98a16 0x2c4e31d8b129b77)) (q (w 0x231c362856912e1 0xdc40e85790772 0x21c0d54dbf8c76 0x267c42188891be7) (w 0x5b431d869717b6 0x2c4c4c68dbf028e 0xee446386c512e2 0x10dc5b28037103a)))) (q (q (q (w 0x36ec517842d08ae 0x18ec3f88579131e 0x115e67d897a82db 0x2594589898d0af6) (w 0x1b144b8816d0aea 0x20742bc83b9118e 0x28820b6c63b006e 0x37b44c7499f8292)) (q (w 0x115a510c63b0af2 0x2c4c4c681891a7a 0x263c2bc8dbb02da 0x115e31d8037103a) (w 0x2d9631d8b131b41 0xfc3158bcf0c35 0x4bc208856704f2 0x16ac0c586e7038a))) (q (q (w 0x2d944bd86091a7a 0x1ad44b28457028e 0x20741c0869108d6 0x10b4510816d006e) (w 0x26342bc898f1b76 0x2962097c63b1626 0x219c0c5825501da 0x1d4c4fc80cd1112)) (q (w 0x5b401b881d025e 0x238c3f88a2f086e 0x15e44c78dbb085a 0x1cb44bd412f8c76) (w 0x4bc2ba857b12ca 0x263401b881d0d22 0x260c510863b1626 0x3364514412f8c76))))) (q (q (q (q (w 0x1fc42bc898f025e 0x4be01b863b103a 0x4bc4c486c3174d 0x25d2097c5790c76) (w 0xdc41086bd151a 0x2da20b6c12f15be 0x33ec4c84457877a 0x15ec4b4897f165a)) (q (w 0x1af44ba816d0aea 0x5b609780371042 0x1c5a2bcc6b512d1 0x7545dd8d891886) (w 0x1452315c6910d2e 0x2afc02180d50376 0x68c00a866d091e 0x20c3ff83f707ca))) (q (q (w 0x202c126825500ae 0xa8415982b7016a 0x17940a9827d0546 0x10f451d86ed074e) (w 0x2b9c3fd862b100a 0x2024407816d06aa 0x200c35e88150f52 0x204c09780370d7e)) (q (w 0xdc041c8170d6a 0xdc35a88128377 0x1af42b488148bcb 0x202a31dc037025e) (w 0xa8426880b500da 0x18dc5598dbd0546 0x5540a980510946 0x30402f84ba80db)))) (q (q (q (w 0x1d9439b84a10426 0x310c675815583b2 0x20341c38ad71546 0x1aec34b863b00da) (w 0x1af440a87a91012 0xdc09786bf1006 0x17942a581bb0be6 0x1b1c1c083d5100e)) (q (w 0x206401b812f0552 0x1ad44ae406d806e 0x12d20ddc12f0d7a 0x2a3445e45e58a4e) (w 0x4bc35f81bb0d6a 0x33ec4b941bb80da 0x4bc35e896b0d5e 0x262611181828c77))) (q (q (w 0x2a8c5ec8c0d19a1 0x83c076818300ae 0x2b5c1c381f303fa 0x1afc35d869706aa) (w 0x3532510c14d025e 0x310c60682b7063a 0x3b40c180571546 0xd5456b838703e6)) (q (w 0x4bc35f86bb0d2e 0x53451089150fc6 0x28860dd863b00da 0x23043578cfb1191) (w 0x6ec09786bf1442 0x1abc39688fe9443 0x1a440dd8a2111ee 0x68c2f080148377)))))) (q (q (q (q (q (w 0x36cc0974a219212 0x2a344614adf8376 0x6ec036812f0d7e 0x1af46b341bb95be) (w 0x17643ee4adf825e 0x53410f8d310b9a 0x1b9c33d856900a2 0x5b409786bf15be)) (q (w 0x3752589c1bb00da 0x1a525b2c12f0d7a 0x9441c380f7135a 0x1f7c34acdd104b2) (w 0x2d944ae89111282 0x4bc35e86910d2e 0x2da609786bd12e6 0x128425c4ba7951a))) (q (q (w 0x1b7402b876b0aa2 0x3b407b818b0e06 0x2f6c4148387044e 0x2a2c45b86b5117a) (w 0x23246e8825904a2 0x2e9c3de88b3079e 0x1b1c1c086910d2e 0x2da415486bd0d76)) (q (w 0x1afc0368b130376 0x2e9c46141bb825e 0x4bc35f8b130376 0x34dc6d4406d80da) (w 0x196c3308aa30dba 0x2b5c36d81fd041e 0x25742c389330377 0x205403686910c76)))) (q (q (q (w 0x24444a087df006e 0x23d456f897312d6 0x1af44b6812f0d7a 0x310c0aa463b825e) (w 0x2b5c1c381071546 0x16142c5895d1266 0x1f7c488863b0be6 0xdc34b88f5102a)) (q (w 0x1b409786bd0d76 0x1bb4510879a82ab 0x10f453883e50bce 0x34d42068dfb11be) (w 0x41c07b8c43107e 0x1f9c48c897712c2 0x3b41c28b711292 0x1a5c6a88575070e))) (q (q (w 0x1abc0b6815500da 0x4bc35f86af1186 0xe041ea80828c77 0xaa409786c7006e) (w 0x32040fe8c4a8107 0x2b5c5518d891b52 0x28862d785bf1267 0x24343ed81bb1261)) (q (w 0x1a444af8967127a 0x18ac6328da88377 0x2f6449287f31272 0x7f41078aa319f6) (w 0x4bc35f835515ae 0x5542ba857d0376 0x2a2e036863b0106 0x24543f1869512f9))))) (q (q (q (q (w 0x15f40dd8a8b128a 0x1a4434b80830aea 0x20e31d815500da 0x25dc6a885751b69) (w 0x554036863b0106 0x23fa0ddcde70107 0x15d447981bb19f6 0xdc041880711ee)) (q (w 0x201a041c15500da 0x554041857b1ae6 0x1b60b6803700da 0x20e00a801f1c05) (w 0x5560b689c900d9 0x6ee09786bf0baa 0x206435a872d1025 0x6ec40f88170d22))) (q (q (w 0x15d4546463b806e 0x2d94396895c8d2b 0x6ec4b9896b0d22 0x34ca545c12f0d7a) (w 0x5b42198a8b029a 0x22f231dc63b00da 0x23044648cfb1bea 0x6ec09786bf0c76)) (q (w 0x22f460782fa8c77 0x15ec119860902a2 0xdc5e088031192 0x18ec224812f0d7e) (w 0x1b60aa81bb00da 0xe120aac03717fd 0x3dc226844f19ee 0x1a4434b83870212)))) (q (q (q (w 0x1b4667885e8377 0x26aa17dc12f0d7a 0x1ec31e8a1f049a 0x1b422b8c1c8c77) (w 0x2a2e0aa8adf029a 0x216434a81bb10b9 0x213c03687b110a6 0x1b4209816d087a)) (q (w 0x554036885110c2 0x5346358a8b15be 0x5b44e4815515be 0x4bc35f85d482ab) (w 0xbec40a415582aa 0xbee01b812f0d7a 0x18ec2528d2312d9 0x5b417d843d11b6))) (q (q (w 0x217c14e8037102a 0xbee09786bd00da 0x1ff434a8cfb10b9 0x18a31dc06d006e) (w 0x218234ac4b914f2 0x55403688690c76 0x33ec409463b85f6 0xdc40f88170d6a)) (q (w 0x2a2e01b881902aa 0xbec545814d1bfd 0x22f231dc63b053a 0x4bc35f86b519f6) (w 0x18ec0aa88c11192 0x18ec461812f0d7e 0x217a0aac12f0d7e 0x1af401b87fd1716))))))) (q (q (q (q (q (q (w 0x18ee0aa806d025e 0x2a2e2198aa11bf9 0x29e46ef870b00c5 0x1b742a885b30972) (w 0x1ad440983870212 0x348c24c86af103e 0x203c03686910d2e 0xbec4f8880d1012)) (q (w 0x206401b863b053a 0x55417d8b8b006e 0x12642f2860680c7 0x1b742b385ab0aa2) (w 0x232435a88bd070e 0x18e45b6821f0d5e 0x15ec3df86910d2e 0x21345cb88b702aa))) (q (q (w 0x2f0401b880300da 0x4bc35f806302da 0x18c09786bf1186 0x132405582a680c7) (w 0xacc12a8887025a 0x10f46f086ed04fa 0x2b9c420862b11c2 0x253448e87eb1596)) (q (w 0x231401b881b029a 0xd54363896f0d7e 0x18c09786bb10ca 0x258c35a898080db) (w 0x18c09786bb00da 0x4bc35d806311f6 0x48c4fe87a280db 0x129c03d89eb030e)))) (q (q (q (w 0xef40a6857519ba 0x5b62538ada82ab 0x1fac0dd84130751 0x28ec470894d123a) (w 0x23ec565814d077a 0x2314036815512c6 0x25bc01b881b0d7e 0x4bc35d80630d8e)) (q (w 0x1afc4628acb1392 0x1b609780630d76 0x23140368caf12f1 0x18c4b78acb1036) (w 0x4bc36386bb0d7e 0x54c2b44037806e 0x1b60ee89dc80c7 0x223413382770f29))) (q (q (w 0x4be12682b9068e 0x54e0bf822313fd 0x246a0aac48f0085 0x51453341bb80b6) (w 0x44408d87a683bb 0x44408d87a4843f 0x44408d885485f7 0x18ae68984c88c0f)) (q (w 0x7a40c0803500f9 0x1ab44c741e98152 0x1b3423e89328c77 0x264439685bb16ee) (w 0x21ac49d89870d5e 0x1a463fb892912b2 0x2caa10fc11f043d 0x2343d346978d22))))) (q (q (q (q (w 0x34b40bf862a8ddb 0x5fe08f8a4f169e 0x7f4107831d1539 0x954577844d0566) (w 0x5fc44683470c57 0x1fdc4ac8969163a 0x1a4443583d70726 0x288450b417f915a)) (q (w 0x21ac49d899111ce 0x1a463fb892912b2 0x16bc2df81bb15b9 0xd1c12a89b90572) (w 0x264444685e91976 0x24a44ac886b1276 0x5fc45683f70fee 0x2b5a0bfc6970d22))) (q (q (w 0x5fc4358847040e 0x6ee6a7838482ff 0x1240268b730fbd 0x1a5e28d8b5e8d23) (w 0xc7438380650561 0xdd454e8109169a 0x26e4226838d06e6 0x1e8e4e3834704aa)) (q (w 0x3dc27d8d570709 0x29bc37086cb0d9a 0x16ec3968b5d16ee 0x2564435899112d2) (w 0x161c59687f71252 0x33320bfc8ad02fe 0x34d40dd47eb86ea 0x7d410187009037)))) (q (q (q (w 0x24040bf897e9083 0xb3c19c8ca282ff 0xef414e807b0c7a 0x1294691898690cb) (w 0xa744328e01110f 0x46c3d7486582fe 0x23862de8ce4918b 0x219658f88651201)) (q (w 0xebc1f1832b054d 0xebc12483e2854f 0x67c5df80b48493 0x13c6e6491d802e) (w 0x12402685649267 0x258e24d8832929b 0xbda4bcc249054d 0x2a724c0c5d30bc2))) (q (q (w 0xacc0fe820f050e 0x271c541825515de 0x2e44ec4287868e 0x27c610b81c693bb) (w 0x288665d8c9115dd 0xf8c1d3832b1a51 0x15f4253856e949f 0x2b2e4328a67829a)) (q (w 0x4bc2098a7d00c9 0x77452787070722 0x13ec47386f507ea 0x1b8436786cb0d9a) (w 0x24a41da815d0dba 0x7764c8886b12b2 0x115418a835318f1 0x81c5a089bb089e)))))) (q (q (q (q (q (w 0x3b401781dd108e 0x26442dd8b091472 0x16442a084ab0d66 0xe4c2a58acb12ea) (w 0x24044bf87f702fe 0x31e20eec86510d6 0x77459c43418682 0x5fe0bf86ad02fe)) (q (w 0x7761d28ddb0759 0x6021d2c2171b45 0x26b2527c0750446 0x10ec05a4acb84b6) (w 0x47c5278a35158e 0x85c05a4ac7877a 0x46c527818115bf 0x4440104b1380de))) (q (q (w 0x1bdc3a2828e9673 0x2b7e5278ade96bf 0x14fa59cc11b1671 0xb1a29fc4890d4e) (w 0x54c0c04b658532 0x367c0ee4153877a 0x60405881f316d3 0x7cc10b8b6896e3)) (q (w 0x2da61de8a4f0302 0x14fe03d853f130d 0x282c163835d088d 0x2e2e14a83bd04c2) (w 0x104c5c589931119 0xef429f87950efe 0x1ec5b48149028a 0xd9405a453f9202)))) (q (q (q (w 0x2e2e13082c706ba 0x46c08889fd0f29 0x211c29f8b9782de 0xef42a58b430b22) (w 0x21940bf8a670952 0x8f4313453f92fe 0x158a5d3c9c5152e 0x2e9c5dfc54901b6)) (q (w 0x26ac4d884f30062 0x15c47384b90976 0x5740d68b69158e 0x1fe44ac89290fee) (w 0x145a25cc49b12d2 0x157c2b181030bda 0x1a8434f8613070e 0x104c1d6827d0c4e))) (q (q (w 0x211c10387eb089e 0xef41c9815d0972 0x126c5a889290fee 0x145e12683848973) (w 0x31f427d8bd11985 0x14bc3a785cb0cea 0x24a43fb82c70672 0x262c49d849b12b2)) (q (w 0x1a7c313827d0a2e 0x158c62985ed0d46 0xef409881770aca 0x161c49d849b16a2) (w 0x280a0bbc98b12d2 0x211c3ca82071b3e 0x12e408f8123022a 0x25a42c3893b02ee))))) (q (q (q (q (w 0x25d44c583bd0a7e 0x25fc432817f14ce 0x3aa0bbcb211202 0xa6405a84b98332) (w 0x54c03787950756 0xef44fe87f9149e 0xeae0988b7282a7 0x126c2c4896902a6)) (q (w 0x211c5cb858f1276 0xef42c4896911c2 0x145e2de884682a7 0x25d40bb81531689) (w 0x5fc4bf898b14ce 0x954158415390ca 0xa0c37b4177868e 0x24cc4c4417f8e4e))) (q (q (w 0xa0e21d8439016a 0xa0a158c3530e01 0xfdc0b689791b92 0x10e60f9818286a7) (w 0x61c0c280cb13fd 0x31ba29fc14d0877 0x1fac40d4589868e 0x1d3e0cd89f08b97)) (q (w 0x206e2a089bd1471 0x33cc089812108f1 0xed40a6853f0ada 0x25e613e8bfc90cb) (w 0x2b6c4fe811b08f1 0x26261de814d0a7e 0x5140c480d313fd 0x13442678489141a)))) (q (q (q (w 0x1ec1de86411446 0x27c60918830937b 0x61a501c49b1261 0x19042674a67809e) (w 0x2622563c07b090e 0x26261de853f0222 0x115c4fe8c6308f1 0xef40a68adb15c2)) (q (w 0x29d450f4ae1853a 0x11e250fc29d0c72 0x239a5a2c9eb0246 0x304a5b4c9b1025a) (w 0x2e9e2448b9784f2 0x1bdc0f98bbd0e2d 0x96407680f70306 0x26ac4d88c8f1776))) (q (q (w 0x1fdc11d812d11ce 0x2d0c42389591252 0x1e545d38986979f 0x22340b6814d179e) (w 0x1fdc4ac898b050e 0x25fc5a188470726 0x7f45de4bd190d6 0x3dc37b8717177b)) (q (w 0x26c46478bbb04b2 0x1e54473823b1356 0x2f440bd807106a6 0x24a40a6816d00c6) (w 0xa1c4468b43108e 0x25fc3fb89591316 0x12d20b6c39310d6 0x189a1a9ca390bea)))))))) (q (q (q (q (q (q (q (w 0x5fe4e2813d02fe 0xdd45e8c0f7070d 0x11f423f817f181f 0x157c5b985ed06a6) (w 0x2564494849b16a2 0x26ba0bfc5410fee 0x2eec12c80f70bda 0x26ac4d88bfb191e)) (q (w 0x4b45e788e70262 0x256449487f70476 0x26421a9cb43108e 0x26be2dd847f965a) (w 0x180c2a985271865 0x4440c181f3135e 0x22345d38795028a 0x2d0c4238353130e))) (q (q (w 0x1fdc4ac8287111a 0x24ec2a084a91202 0x21ac4c5897502fe 0xd4e0ae8393131e) (w 0x2f3e4738a171bd5 0xa0c153412d825a 0x264450b88e707ee 0x1fe44d7812d0d5e)) (q (w 0x261c141c88d12fe 0x24ec1a9817b02ea 0x5740b6897502fe 0xa1c5a1884702a6) (w 0x25fc3fb89591316 0x5b61c9890110d6 0x3b408d8b690f29 0x1e52031c53f00c6)))) (q (q (q (w 0x3b4141812d028a 0x22344bf89af15ca 0x5fc49d8071130e 0x5b4031897506a6) (w 0x2d0c423815302ba 0x25644c58287111a 0x2404435897f0fee 0xb6434040638726)) (q (w 0xa84134824b0c6a 0x60c0f98ae2825b 0x2e5c0968795028a 0x2b9451c80ed08f6) (w 0x5b64c3888d135e 0x5b41a389c70c55 0x1fdc1c9893b094a 0x25d45a1884712b2))) (q (q (w 0x180c098843882db 0x134c24c852716e6 0x155423d80ed099e 0x261c4d786371472) (w 0x7f43d141758a82 0x5b20bdcaef191e 0x13220b6c97502ea 0x2eec60a41758ff2)) (q (w 0x1e52141c9ab02ff 0x2a41118069123a 0x239c1fb81750156 0x17b407680f70506) (w 0x4b468e881b0aaa 0x2d0c423888d135e 0x1fdc48089870a82 0x12942c4892912b2))))) (q (q (q (q (w 0x15c4ba89011276 0x26bc0ba8bce825b 0x211c446897f130e 0x5ec03b897f1686) (w 0x2a340b6812d0956 0x54c1c9815d00c6 0x21ac4ac89290fee 0x24ea031c90112fe)) (q (w 0x126c096c5270996 0x4c40f985630c06 0x25e20b6c1870316 0x93409782b5028a) (w 0x4741da84090722 0x7f43338d70825f 0x323c37086dd1976 0x113415b831d15de))) (q (q (w 0x15c097888d068e 0x150451c847b02da 0x26444ba84a90b76 0x1fdc08e86b30a7e) (w 0xed44bf89591252 0x113a0b6c86b1316 0x2d046478ae70682 0x25d4359899102eb)) (q (w 0x211c10389d1151a 0x21ac3fb839302da 0x12b4096416d92fe 0x7cc2b186030932) (w 0x11ec0c3818b0262 0xadc18e8a20825b 0x17b44468347089a 0x206c23e85eb025e)))) (q (q (q (w 0x28e44ac89290fee 0x5ee35989910b76 0x32ec33386cd0ed9 0x4bc44686e10dba) (w 0xbc4ac892902f6 0x264458485bb1472 0x2742097c5410d66 0x4bc423820702ea)) (q (w 0x28e4076812d00ae 0x1acc4c885bb1612 0x5b443289750a82 0x21ac03188ad076a) (w 0x24043fb81530726 0x3b4096406392fe 0x26bc2a08a390aaa 0x211c4c48975077a))) (q (q (w 0x54c031897f1686 0x2b7c1878656825b 0x3b463f81850e56 0x4c42fa85310aaa) (w 0x157c5b984bb0bda 0x15c03d893b0936 0x26244ba8541025a 0x54c1c9815d1316)) (q (w 0xef43fc89590fee 0x25fc5a1884700c6 0x4b403d8886825f 0x54c097829d15c2) (w 0x18e59080630ff2 0x18a096c6210d19 0x18e58c89691666 0x2d12097ccb10e2d)))))) (q (q (q (q (q (w 0x53466e853f13fa 0x169c6dc4153877a 0x2340e881c70086 0xe7409c8c6882db) (w 0x3044ec41758736 0x18bc12282a482f7 0x1c9408542838c66 0x361c24f42878dfa)) (q (w 0xa9608d89d28543 0xa9e024804b0731 0x34d21a0c1fd1a85 0x41c57f85550a8a) (w 0x10e60388ba686a7 0xe6a269c11b1add 0x2f8c0324531863e 0x125c02084ce8b13))) (q (q (w 0x133e1338a24892f 0xa243148cad1385 0x102c206886c8beb 0x18ae0908bb28817) (w 0x2c0a3b6c1ed0351 0x151409f47a381ee 0x9e43e545458a82 0x2196244861a9037)) (q (w 0xfa61f1876d07d1 0xe123b6c49b197d 0x34fa443c91b04a6 0x3dc1be497986ba) (w 0x2626061860286fb 0x134e0d185d309a5 0xac622a85cb0561 0xbdc2f0866f0dc9)))) (q (q (q (w 0x35ea269c79509a6 0x113c50480bf0626 0xd3422a49af889a 0x94c37b8717041e) (w 0x22346ac84d293a3 0x239c1fd85e713a2 0x26bc209841b082a 0x3114582810901ee)) (q (w 0x1fdc5a18847070e 0xdbc36a89591252 0x24044bf80631196 0x4843ca44d39656) (w 0x1acc45649d38226 0x262438b44d389a6 0x1dd4649841b0896 0x1b2c36684fb135e))) (q (q (w 0x2ddc62286e10212 0x2f4457e8b050e5a 0x256449487f706de 0x2c8448089910b76) (w 0x232c4bf84d312d2 0x36c4d7406380c6 0x1e52269c02d11a2 0x2c6403149af84ca)) (q (w 0x281e5038c9280c7 0x281a510c11d19f1 0x2b0c4044a07988a 0x2896239846f121a) (w 0x19a546c91b0709 0x3512561c6f70e12 0x16cc5f34adf8ba6 0x5aa570cb5d070e))))) (q (q (q (q (w 0x33040b44afd80b2 0x2c26387877c9607 0x32aa590c31d0c49 0x49c42a4b2b850a) (w 0x3fe07f8afc968b 0x125257ec0491a75 0x2d14422403b8076 0x2da60188558968b)) (q (w 0x25da5d3c2090e2d 0x99c3c74bb38d6e 0x1e2a3c7c84904ee 0x1e3c135826304e2) (w 0x2f3e2a08d7e8f1f 0x2f4623884750c45 0x20fc442826b1441 0x18d424c85629443))) (q (q (w 0x231608888c48c6b 0x12e25f3c0750315 0x3204570414f829e 0x173c2ed801c8973) (w 0x72c043832c95c3 0x305616d836c9827 0x732619c061056d 0x45c5a24c439342)) (q (w 0x30346054b45908a 0x305e0fc8c169817 0x72625c1db13b1 0x732631cd1b0126) (w 0x305c66a4c65833e 0x1f6263ec91b1912 0x7e45d34c9186de 0x328e33688ba974f)))) (q (q (q (w 0x28824eec04713b9 0x3412655c3c50d6e 0xecc1c886b70efe 0x31f2656c3f304d6) (w 0xc42ab4c7d86e6 0xe1c55386a318fa 0x7fc2274c7d8202 0x32c61018454995f)) (q (w 0x1a2434684f70a6d 0x1ec41aa82b6997f 0xe1a660c0470096 0x1d41634ccd86ea) (w 0x2c5e1e18b16999f 0x231253fc3fd14fd 0xdc50448c5823a 0x234601b88d09413))) (q (q (w 0x1832664c22f1991 0xfcc267460d8772 0x1a5e0268696899f 0x27525e7c6c1179d) (w 0xfec56f49d5876a 0x334601b8b3095bf 0x1a9a37dc57d0df5 0x645c546a780d6)) (q (w 0x2c4e0078b129717 0x12510c3c51441 0xe8469640058552 0x19f6689867c99b3) (w 0x24720f4c1ef03d1 0x1b0465441ef87ee 0x5ee28c817a923b 0x423b6c6c10ed9))))))) (q (q (q (q (q (q (w 0x1b140ba40118152 0xd4e612835282eb 0x1bea31ac6bd0c69 0x1b3c6a346fb8c7a) (w 0x33ce0848d6a99cb 0x422fac6c30be9 0x96c4e8401189d2 0x113405f8c4a93a3)) (q (w 0x2a1444c4c4b889e 0x1a3a453c8a1114e 0xecc6864a8582f6 0x33de14e83ae8767) (w 0x33e6026804b0c4d 0x37624e0c4fd1381 0x10423b4d058246 0x11de08a89f08083))) (q (q (w 0x27c62cd85470abd 0x343608c81290041 0x1dc2689c12903a1 0x346e6458d3501de) (w 0x310a68ec6110c45 0x197c59d4c438126 0x34b62d78d298cce 0x34c612987031a51)) (q (w 0x34ce1fa83f31049 0x34cc41383f710d9 0x34ee1b986f69a6f 0x20c269eca6f15f1) (w 0xed456a4d43852a 0x2d8e5b185569a8b 0x29c44f3821f169d 0x202a535ca6b14ba)))) (q (q (q (w 0xe326a3c017001e 0x221c4d64d4d820e 0x42412d838c910f 0xea6a8c8871a9f) (w 0x304c0e7403b8a1e 0x355e046830a9827 0x12026acc255154d 0x1adc48c4d6b8052)) (q (w 0x170c6ba4d6f9906 0x2f744db8d6f1ae3 0x32b44614d6f88aa 0x218a656cc590d6e) (w 0x115465683550d6e 0x32b62098d6f083a 0x309436584fb0dfd 0x26dc36e86e116ee))) (q (q (w 0x1adc35689829adf 0x26dc6b88c829ae7 0x297e52f8b0a9aeb 0x3ec2e281b1031a) (w 0x11541a78413195a 0x6c633386e0831b 0x1dd231dc6eb0c75 0x17bc5b9878508e2)) (q (w 0x1e1620e871b026e 0xbb4175802b0101 0x206209863a8057 0x1e542ed80931535) (w 0x29c45cc85e705ee 0xbae4bf888d108e 0x2d461080891589 0x55c00c84f10bb6))))) (q (q (q (q (w 0x226378832f0632 0x276a0abc5c30361 0x2220d8c9110fbe 0x2e641f283e30336) (w 0xbe441a8c3d07ea 0x106c4db8cbb02ae 0x7fc0f984130726 0x634106820903f2)) (q (w 0x1c4c015408985ca 0x198c01543199676 0x55c015cb3b0e26 0x275c49489b71976) (w 0x7fc20983e305a6 0x13c60c6844b0412 0x26dc65d81570631 0x1eb43318a9d0636))) (q (q (w 0x22427883f5105e 0x8240fc81ff07ae 0xaa044c18d0896 0x55c65d89b71166) (w 0xc6412482de8633 0x157407483e305ca 0x8240ff83e502ba 0xfd4417802a81d3)) (q (w 0x2a74187831b01d2 0x26dc65d81570f0a 0x2242ae86bd0d22 0x7e40ff83d70826) (w 0x634225820d0412 0x275c175402b8102 0x7fc106802b1a66 0xae209818d03e6)))) (q (q (q (w 0xaa040c6bd18d9 0x320c61b402b97f2 0x26dc6408d7113b6 0x146c63689408113) (w 0x25643fb808881d3 0x239c20b84191252 0x6c2015c02b13ae 0x26dc4d340899282)) (q (w 0x6c60ec8be4831b 0x3a2124c55d0d21 0xc425c40e98a3a 0x2d742e18aa716c6) (w 0x40449489590fee 0xae4eb802b115a 0x25f216fc085060d 0x1552175c8450bb6))) (q (q (w 0x82466a43198a86 0xcbe197867e8973 0x2302278c4151191 0x20231dc8dd082a) (w 0x11fa389c51b0a3a 0x35d2015c9d70056 0x1e16227844d03f2 0xe9a41ac2e10495)) (q (w 0x22546ba4a9b887a 0xac1538c911136 0x22e41a28c7c958b 0x2b1444788b30f7a) (w 0x113c0fc802b089a 0x2ae412e4ac58056 0xac3c241418282 0x226c3dc88950f0b)))))) (q (q (q (q (q (w 0x113c0fc8c7c9617 0xac5f2c44d068a 0x2fe649289550fe6 0x113a610c43d1a2d) (w 0xdc44574c7d8056 0x26a44604cad86de 0x1306260856e99ab 0x307a2b7c0fb19dd)) (q (w 0x8246408d71068a 0x113c22689b703f2 0x261460fc6b70056 0x1202677c6b70d66) (w 0x1d8c39587430282 0xc438186fd001a 0x2a9c5678b63144a 0xdd42e181f9069e))) (q (q (w 0x11345b38c7d06e6 0xe4c58581010fb2 0xac2a5815d158a 0x27820a0ccef0aba) (w 0x182c37386e50a4e 0x209c45185dd0816 0x7cc0ff820d069e 0x102e455844f089a)) (q (w 0x1f9c48c894917c9 0x2fe44f0c6af0056 0xac67781410816 0x22a435488a48283) (w 0x2b1655188628817 0x11325b3cbf71821 0x307c5854bf78626 0x24445f24b0b96ce)))) (q (q (q (w 0x50401587df1282 0x28946ba4c119616 0x113463e81f901d2 0xac2a5815d17f2) (w 0x304412489e1006e 0x5065858141006e 0x22b2124c61d0cfd 0x1e144c8467f9972)) (q (w 0x50449489590fee 0x1acc5f288ac8f0b 0x25643fb802b0f0a 0x10a015c1411252) (w 0x310a035c06b04da 0x2b842f3801d087e 0x3140e54141833e 0x110c1d74785839e))) (q (q (w 0x45c3ca49e18532 0x96c6444117824e 0x49e5828253160a 0x1bca570c02b1bb9) (w 0x3bc4434b0b847a 0x13d43b94be5870e 0x2f9648d8be497f3 0x304656e86cd192d)) (q (w 0x2f262ef85d11791 0x260a11bc0d3046d 0x15c43044ae195c2 0xb7e13682de983f) (w 0x1aac0158dc315c1 0x248c0214c4395c2 0x342a491c3f7011a 0x2ba46104c7d8ba2))))) (q (q (q (q (w 0x264a610c43d1a42 0x379443f4cef8826 0x199c3b94d0b8056 0x285c61786db0b3e) (w 0x345e65d86cf19ca 0x115420e8209024d 0x8da093cdc11326 0x15a460f860503ce)) (q (w 0x7cc6ce42378ae2 0x1b9c19a89a09a67 0x16ac60f82370dd6 0x15c46e586630dc2) (w 0x307a11bc15d0892 0x113c41281f30bae 0x8de11b89d7195e 0x106c4d0c33d0899))) (q (q (w 0x1b342f78560983f 0x166c2b045ef8d36 0x1b7436d8d290a8e 0x195c38e87890bde) (w 0xddc20a8af88a8f 0x35d635c8d0a8bdf 0x11ce23884730ac5 0x151c28d851d0ac9)) (q (w 0x1ee41b78aaa8a3b 0x4dc2398c1f0a3a 0x2f9412d8c8a8a3b 0x244409388a08a8f) (w 0x11243ef8d031282 0x2bc40fc82090a3a 0x2a741908688824f 0x12e44c981f91a2e)))) (q (q (q (w 0x223c1a7866315e2 0x49c45987bd1172 0x49e5e085f30056 0x107411e84b91911) (w 0x35841cf8b050836 0xdbc09b838701fa 0x21ec437886d1102 0x35d409387b510ea)) (q (w 0x342c62182371782 0x8263c2832c824f 0x49e0938de51115 0x25da11bc0e10d49) (w 0x37c4441451d8d6a 0x2f062a38c169283 0x113c4518915128a 0xa9e60f893f054e))) (q (q (w 0x24544a287e31781 0x106c6d38af11146 0x49c6ba8941054e 0x21bc6d388c0854f) (w 0xbb2093c127054e 0x7646d842a789fe 0x13fe1d883a685db 0x18a4a0c6bd15e9)) (q (w 0x234257ac2311452 0x9141d34bc183c2 0x310e3678d8097cb 0x1b74681c6cf11bd) (w 0x299e0288a669a17 0x276c212813708e5 0x1b7427b86cb0d9e 0x1af432b87590dc2))))))))) (q (q (q (q (q (q (q (q (w 0x195c3c486030be2 0x17fc0f18bcd17ba 0x37c3524d17841a 0x5a4012810f01c2) (w 0xa545c540df82ca 0x157c09c82a0821f 0x317a150c54117f6 0x2f2c4584d7581f6)) (q (w 0x35226bdc413087a 0x35261fb8ccb05b6 0x113422781f51905 0x19d468e4d819932) (w 0x1b842df8adc9a3b 0x149c3464d879976 0x19dc0bd4d9f899a 0x27726d0c6890d1e))) (q (q (w 0x18746304da383b2 0xd5c1a189da9b63 0x39e07383e49b67 0xbc61f282f107d5) (w 0x1d921f5cbb911e9 0x1a5c24f805d194e 0xa04144828503c6 0x158c38d839f15f2)) (q (w 0x2332653c1370a82 0x1b3c3524db59356 0x36ee12a82b29b73 0xada6dec66d11e1) (w 0xb46444dbf86ae 0x373665683849b93 0x23f26e8c43f0dd5 0x320c6584ae195c2)))) (q (q (q (w 0x320464c85c713b6 0x32c420e8d809963 0x4fa6eccdc10b8e 0x376e1cf839b03be) (w 0x29ca609c1a31825 0x37762358463045e 0x14a437b805b0975 0x14a659389db0e2e)) (q (w 0x35126efc5c116e9 0x51c2b54ded8866 0xd0c1ab86568ad7 0x93c12b89a69be3) (w 0x219632088649beb 0x32ec0ab89b715b9 0x1ec2ba81529bf7 0x21dc6ab87ca82a7))) (q (q (w 0x23fa43bc3a1003a 0xb326abc8cd125e 0x23ca700c07b0c7a 0x1f2a701c1510bae) (w 0x7440e5808d033e 0x67c1044e0b8742 0x382e1fb8e0a8413 0x1b6a152c3a1054a)) (q (w 0x198c1c28e0d8d3a 0x36d415288731c1f 0x17cc53b88ff1c06 0x636607818c9b6b) (w 0x156c2cc848b11e1 0x63447987730b0a 0x196c4d886dd01da 0x233436786db0cc2))))) (q (q (q (q (w 0x9641288873054a 0x201c53b8db504aa 0x6b43e288ef11d2 0x23fc70185f311f2) (w 0x122e0778ccc854b 0x167c1ee8d5f07b5 0x122c36d86610ee6 0x285c36783711902)) (q (w 0x23c612a8e0e8ab7 0x23e453bc6b511e5 0x2ca62438b28999b 0x36f40a0881b0c35) (w 0xe841fb87c71b1e 0x4044d888cd1202 0x24046bd86ea8283 0x21cc0a0863711f6))) (q (q (w 0x23e44d888cd11e2 0xa94666810111fe 0x1f2c48f801c8283 0xe840a084850912) (w 0x233470188f110e6 0x40447f88f91362 0x31920a0c2a5199a 0xfc24a87cb0a1e)) (q (w 0xfe70583a107ee 0x7340498ce90039 0xdb224ac3f7033e 0xc3428a82db0a72) (w 0x68c6de88770616 0x1f2c0468279039a 0xe84705803f092a 0x3564439403f87ee)))) (q (q (q (w 0x23b456681f3007e 0x4044d888cd0282 0x380c1528ccd0a96 0xfe47c88ff0552) (w 0x21cc53b85bb0bd1 0xfc47b88f911fe 0xa9632686a48283 0x201c2f38b4f14a9)) (q (w 0x2bfc3b787cb01da 0xfdc3e3824d04f2 0x123c28a430b8742 0x73c0d18dbd10ee) (w 0x149c10487cb011a 0x1f1c70581f30c06 0x3132104c3a107ee 0x2c1c2ac8d3509f6))) (q (q (w 0x3b417ac2f5173a 0x16ec3d1830b0412 0x23cc4808d5702a2 0x1f1447788e91bf2) (w 0x23fc01f88f711f2 0x4e4294403f8282 0x1844349839f0642 0x18a42f686a10c26)) (q (w 0x126c3b6894116a2 0x224a0a0c6bd0512 0x120201fc03f18a2 0x19846214209805e) (w 0xc2e1b886cf0db6 0xae40ec831d13b9 0x1b6a1b6c44d0566 0x2fe2247c6dd1a5a)))))) (q (q (q (q (q (w 0x1b8434786cd0bf6 0x12563318c810db6 0xdc0c6854f0549 0x26c41b886dd09fa) (w 0xfdc6a481cc8a1f 0x14a60468d128a2b 0x75458284d3070d 0x6bc4e0455986ee)) (q (w 0x1b6c36e80e30b3e 0xe741ed81d5089e 0x1b3c20a83770d7e 0xf6e62284d2835f) (w 0xef40a28a4f1bf9 0xa546678dfc8bf7 0x31844c5476d877a 0x119421889f89037))) (q (q (w 0x16f4579487788d6 0x13cc38a848091f7 0x23ec25981350052 0x5944f78b9d0bfe) (w 0x3ee2de80fb02d6 0x329238ac313137d 0x127c34b8765050a 0xd601a80d691f7)) (q (w 0x2bba48fc66314a1 0x9c6d7498b892a 0x113c22a81df0176 0xe34106816502d6) (w 0x5fa4e0c38706e6 0xdc41ee417f991e 0xb6c0db830893df 0x3422528cccb1a92)))) (q (q (q (w 0x36540e54af380de 0x2d461e38ddc95ff 0x29ca5fcc19b1835 0x306e235846506ce) (w 0x2e0a0dac1b51a91 0xc843464b838afa 0x1ec1e382d0989b 0x31864438dfa98a3)) (q (w 0x4245b180310719 0x16ec3d182f498cb 0x2b1e2c38ac685eb 0x329651481731409) (w 0x31cc2d781e313b5 0x33361a2844b15c6 0x106420b812f142d 0x333e1368978825f))) (q (q (w 0x5fa674c29f074d 0x2a8c60783850832 0xd5c3474d0986e2 0x281451445358a6a) (w 0x2e0e03d814d1706 0x6ea689c69d070d 0x2b2e3f588411596 0x3182696c36d08a9)) (q (w 0x355e1c3810901ee 0x26ac36d82510a1d 0x303c6304d598d9e 0x356412c838498c3) (w 0x35ee00f82e29abf 0x1444a78de10ff1 0x2bc05680a700a6 0x1ae44f3494f8f7e))))) (q (q (q (q (w 0x36be21987f89b1f 0x35640c083bd0f65 0x1e840768109044e 0x14400b8705070e) (w 0x1f5c0228019001e 0xdc43df804f0f9a 0xac43d04db5929e 0x7cc11381d51776)) (q (w 0x5c1c380ed0306 0x11400c800f00a2 0xdc402787cd0fae 0x1eca6dec5850d9e) (w 0x36d44f38dbd1bfa 0x1efc0288bfd0f76 0x2b43fa894f00a6 0x36d63fc80a7015e))) (q (q (w 0x2eec4ed80e10549 0x1f5c0228c8f02fe 0x7541c380370f9a 0x352c1d642a586e2) (w 0xa943d983bd058e 0x1b7412684fd0b5e 0x36d401089ab0db6 0x13c00c800f002e)) (q (w 0x2ff43dd894f0d9e 0x1fd402987bf00a2 0x1f5c0228c46854b 0x1aac4f34bfd8f9a) (w 0x2b41528d470056 0x311e00c80a7015e 0x1dcc4e2864b0c45 0x206c3e9849b13e2)))) (q (q (q (w 0x17cc3f48d251652 0x1543e687d7008a 0x2bc05689e70f7e 0x1e8427e86bd014e) (w 0x5c00c894f185e 0x35f45f74b29801e 0x3b407e8b290042 0x2ff41c3848b0f66)) (q (w 0x1f343eb804506e2 0x1b7436d8bc30056 0x646a38017001e 0x253c36787f10fc2) (w 0x253c35c87ba929f 0x351c01589e7188e 0x2b40538019054a 0xa965b087f5015e))) (q (q (w 0x14c0288daf075d 0xa9615287c70f7e 0x1fa23dfc9c90f29 0xa96152894f8d5e) (w 0x5c1128d9d0f95 0x60c0f98019001e 0x2ca6027805101da 0x17b40cb86590365)) (q (w 0x26ec5a085c1120a 0x1e2c39786af0fea 0x1ecc4dc85cb0fd2 0x16c41e3845d08be) (w 0x2ca43d082390fd6 0x1f5c0228385049a 0x8405680a70f9a 0x1f8400c800f002e))))))) (q (q (q (q (q (q (w 0xa943dd836f1b96 0x3b40c181f314ce 0xdbc1c3804f00a2 0x1ae43fc82a50f76) (w 0x3c56b87ca832f 0x299c1e287b3002e 0x8e400c8381118a 0x6ce05680a703e6)) (q (w 0x23143d085bd1489 0x1440d9818301da 0x1e9c0108055009e 0x6400b800f032e) (w 0x14452241b38702 0x3b43d085bd00aa 0xf0c0c48a67044a 0x8402780510366))) (q (q (w 0x5c00781970f4e 0x3b44d441b38032 0x11764a787f48473 0x65c3d380210b76) (w 0x117e00c8017001e 0x11ec2658ae30fa5 0x149c2b687e11472 0x1440f9845f0c06)) (q (w 0x1e9c0108055009e 0x6400b800f032e 0x65c11c8182832f 0x13c02881b30f76) (w 0x7ec0b24197854a 0x4dc56c41b3826a 0x1ad43f441fb8e36 0x29c0fd845f93ce)))) (q (q (q (w 0x7ee15280af015a 0x1eec2b6c6b30fe9 0x29c22f81010b76 0x7ee0fd80af015a) (w 0x16c620986eb0f29 0x846e581fb0fc1 0x65c6a3800f002e 0x29bc53141fb8032)) (q (w 0x4043dd86b30fea 0x5c152879515ca 0x351c0fd8019001e 0x2b46c78019032e) (w 0x1e820fdc0a7015e 0xffc4f287f51682 0x3c00b83ed0802 0x331c15244018032))) (q (q (w 0x351c0fd87bb0f2a 0x640078017032e 0x7ee35887f4832f 0x15402881971425) (w 0x1c6e4d487ba832f 0x1c04381805905d9 0x1f5c0228d410502 0x1dac18e82a50f9a)) (q (w 0x348c3f442818ece 0x1fb424f82810f66 0x5c010805500a6 0xa062558019001e) (w 0x2b0a397c20b1605 0x1140d882ed004a 0x100462749bb8f9a 0x8343dd87e90f8e))))) (q (q (q (q (w 0x9c0b28a110803 0x1002509c2a5004a 0x284c0b3816901fa 0x1ecc39789bb08da) (w 0x159414082890516 0x3c00b80210956 0xe7c18e85490032 0x1afc3518af9026e)) (q (w 0x285c3fa4281854a 0x8342fb84230d62 0xc7402286570eb2 0x31a4033428b8fae) (w 0xa2c0b28169004a 0x1f5c02280a50e0e 0x100618e82a50f9a 0x5a405d80bd1465))) (q (q (w 0xa042f684010416 0x152457c839f0826 0x1e5425581370d46 0x6400780170042) (w 0x270a140c2a50d7e 0x5c3ca82a509d6 0x10062098019001e 0x19044cd80bb1b3d)) (q (w 0x188414487b31426 0x1f5c2438401063a 0x17b42558055009e 0x84140899d0ac2) (w 0x16542c9800f002e 0x4dc36381970aba 0x646a382a50d7e 0x14c6f744018fd2)))) (q (q (q (w 0x16447d405580aa 0x1fb402a87b31a82 0x12ac3e680450802 0xa042b085ed133a) (w 0x65c2ae85950b26 0x1afc6a381370d8e 0x3c00b8021054a 0x1f5c59540598032)) (q (w 0x1fb2200c2a50f9a 0x156152828d00aa 0x180c06f85c10ad9 0x1bf410580bd0e4a) (w 0x1ecc02a8a1308da 0xde41bd87bb0802 0x35841cc869d0d42 0x1f34022805915f2))) (q (q (w 0xa042b085ed0a96 0x65c2ae85950b26 0x1afc6a381370d8e 0x3c00b8021054a) (w 0x34f415240558032 0x29bc145839e80b3 0xa9409b86bf00b2 0x1fd42fb820b0bda)) (q (w 0x158402a81690d62 0x16542c981370502 0x351c36381970aba 0x5c15286bf0042) (w 0x1c6a02ac019001e 0x3b462f87a103a6 0x15742c9854b00aa 0x3c00b80210d8e)))))) (q (q (q (q (q (w 0xa9400c8d47032e 0x1545b087e080ab 0x2aa438a82b480ab 0x2aa202cc061161a) (w 0xd6450740df80c2 0xa943e687d7008a 0xe7c24d829083a7 0x43400380db177e)) (q (w 0x1c5c38087210e8e 0x74c22a8ae7041e 0xe14269802d0836 0xaa435887f5070e) (w 0x5743e687d7008a 0xdbc2c387d30a96 0x15d43f087cb1332 0x1eec35f819700aa))) (q (q (w 0x5c01082a50d72 0x2b5a0e9c019001e 0xe1c076818103e6 0xa941b7804f00a2) (w 0xe4c0e987b3079e 0x1f2c35c87bb0d8e 0xa9400c8017001e 0x11469841d380aa)) (q (w 0x269a140c7cd0fae 0x1f343eb80450b8e 0x1fac2e086dd0d96 0xe141c3802d1932) (w 0x1fb2145c2a506de 0x1fa41e38363155a 0x94411e87b31282 0x1a64140878b0516)))) (q (q (q (w 0x32643f586e10dba 0x5c01080530b82 0x161c3e98019001e 0x65c02a85750fc2) (w 0xe14016824d03a6 0x1ae43dd836f070e 0x19cc6334281854a 0x36c1cf82ab0c6a)) (q (w 0x9443f68a9701c2 0x23ac1e387b30282 0xb414087a1044a 0x1141c3838501da) (w 0x14c02787cd0fae 0x5c0108393015a 0x152c0ae8019001e 0x15d43f085870fa6))) (q (q (w 0x1eec1b7819700aa 0x74c15286bf0d72 0x24c0d18b46832f 0x7ea0e9c1d10396) (w 0x13c4f44197832e 0xf0c0c0405380a6 0x6402887bb118a 0xe120fdc225009e)) (q (w 0x1141b7838707b6 0x3c3e587cd0fae 0xa9435f8019002e 0x154c01782868503) (w 0x1a8c1bc837b0aaa 0xa2e15287cd008a 0x36c0858d6f0e49 0x2cd43fa815d0fae))))) (q (q (q (q (w 0x1fd2085c7f50b76 0x16ec5bb4359966a 0x1fd41bcc1970f4e 0x3c00b8021129e) (w 0xbc1ac43998032 0xa2c1ce83990216 0x16ec02a815d0502 0x253c3fa81970f4e)) (q (w 0x6400780170042 0x82085c2a50d7e 0x64007801706f2 0x276c22589888503) (w 0x1b8436584fb1926 0x1074140872d136e 0x1143e5810b0836 0x16ec15287cd0fae))) (q (q (w 0x65c3d3894f0fea 0x6400780170042 0x14c69a87b28217 0x13ec126878b15ba) (w 0x1b841c28c610d96 0x31943968b77136e 0xdbc3e687d7008a 0x1fd42dd82a50f46)) (q (w 0x42c0fd8021129e 0x65c3d380550f42 0x14e00c8017001e 0x1eea02ac6b70fd1) (w 0x14c1528055048e 0x5c00781970f4e 0x142429040538032 0x8cc59287ca8217)))) (q (q (q (w 0x1614076818303e6 0x5c61787ab070e 0x13c00c800f00a2 0x1543dd836f00a6) (w 0x1445244197854a 0x32143e341fb809e 0x1f840fd8d470bde 0x1e842eb82a51b96)) (q (w 0x5c00c89e5032e 0x35820cbc053001e 0x15c46a387e10b62 0x1543dd80530b0a) (w 0x3c00b8019054a 0xa2e07689b08503 0x1543dd8281032e 0x64007801713ca))) (q (q (w 0x15411c87ba832f 0x356422e4239854a 0x1eac0c083c70f66 0x1140288c9118ca) (w 0x1eec02787cd0fae 0x1e9c4f282a500aa 0x6400b800f032e 0x13e11c8053045a)) (q (w 0x2344028c1d7089d 0x10544d589b109a6 0x1eec3e687d7008a 0x279415286bf00aa) (w 0x8e600c800f002e 0x1f1c02782470f41 0x5c0cb87a70472 0x1543dd8019001e)))))))) (q (q (q (q (q (q (w 0x16140fd404f854a 0x7ee299868c832f 0x13a11cc5b30631 0xa063fc87c70a06) (w 0x117a18ccba908cd 0x29c05780ad048e 0x1e8402a82a50f76 0xd6600780170032)) (q (w 0x5c1408d330f29 0x74a1bcc019001e 0x65c4f341d387ee 0x1fd40938c610f56) (w 0x29c3e687d7008a 0x1edc1c980af015a 0x74c3f486af054a 0x3b4016879506f2))) (q (q (w 0xd645eb8387070a 0x1eec1b7804f0502 0x3c00b805300aa 0x1fa2007c2a50032) (w 0x3e00787f10d52 0x129a00bc61d0c8d 0x187432240198c3a 0x13e30e84a8808b)) (q (w 0x206a029c62f1035 0x18c440d40558c66 0x2b631b881a814f 0x206a057c63d1035) (w 0xa7440d41278c72 0x74e33d881a832f 0x206a140c4a31035 0xa6c40d4297852e)))) (q (q (q (w 0xa76151881a8537 0x206a151ca1b1035 0x242c40d42a59566 0xde65b6881a86b3) (w 0x206a1ccc7771035 0x28c440d43db9522 0x108e643881a8803 0x206a22ecc771035)) (q (w 0x29d440d445f8f86 0x128e691881a88db 0x206a253caf71035 0x364c40d44a994d2) (w 0x1486291881a8a13 0x206a291cc6b1035 0x115c40d456d8df6 0x164e4e7881a88af))) (q (q (w 0x206a2cac61d12dd 0x287c40d42838506 0x17be692881a8b63 0x206a317cae91035) (w 0x33dc40d43b38766 0x130630e84c08c63 0xcba319ce011035 0x1aa43cd432f8c3a)) (q (w 0x1e9c35a879a8c3b 0x12346b446358056 0xb6c00880b4891b 0x1d4c6cc830d1346) (w 0x1444046819b0372 0x6e600783f70a0a 0x2f0c6e484171341 0xdc41c28253070e))))) (q (q (q (q (w 0x33942cf8d288c6f 0x18e636786db142e 0x18de31b834d186d 0x241412d80f3110d) (w 0x1b8231ecb051352 0x3c05a46458b76 0x191e0078a72816b 0xcb2264c00f0991)) (q (w 0x3c29e432d801e 0x19ee00789fa8a7b 0x295237dc00f145d 0x3c5c34715801e) (w 0x139600784e48e37 0x24aa0dfc00f037d 0x3c2734721801e 0x1c96007890e89cf))) (q (q (w 0x13b2397c00f1419 0x3c3a944ed801e 0x1d6600788b48ea7 0xf6a3bbc00f1549) (w 0x3c66543db801e 0x1eae0078c748f43 0x2df23d9c00f1725 0x3c68f47b7801e)) (q (w 0x1f0e0078ce28f77 0x27e23e3c00f1531 0x3c29247cb801e 0x52e007814a8a4b) (w 0x24223e6c00f1451 0x3c4de47d3801e 0x1f860078d828faf 0x1023f4c00f1bb9)))) (q (q (q (w 0x3c1d24041801e 0x1fb60078d48874b 0x2bd23f8c00f1825 0x3c28a47f5801e) (w 0x1fe60078a508a2b 0x306a40dc00f16a1 0x3c0da48b5801e 0x23160078ca4836b)) (q (w 0x21da475c00f1705 0xe841f4400f801e 0x1d4a1f4c01b05ba 0x87645a87e9043a) (w 0xc940f380d10169 0x9243e741e788ca 0x14602884d2864b 0x1a84269c6771641))) (q (q (w 0x80c4d88387153a 0x264c0ec8107048e 0x1fa601b834f08aa 0x37f41d280a91be5) (w 0x21de1de85fb1a22 0x2c4c47dc1490169 0xef40cb8632920b 0x115412a836c9213)) (q (w 0x242e1de862e86db 0x32fa487c34b1b75 0x1abc4bb47798ef2 0x272c234492b92fa) (w 0x25be32383e4929f 0x264a4bec43d1591 0x33724c4c34f171e 0x6224ccc1530032)))))) (q (q (q (q (q (w 0x15cc151499b8f9a 0x15ae140856a9343 0x1d4c179819b0a29 0x1ad44af49a38e4a) (w 0x24543f18c611377 0x25ea4dec92b128a 0xf1c5a449cf9b6e 0x2c1412d89bc93cf)) (q (w 0x257a4dec9771106 0x1f8c2a38dfb0a3a 0x24ac4418945122a 0x2a8447b49e9902e) (w 0x237421e89891bfa 0x218433186db0d9e 0x2304441892b11e2 0x220e4bf89e9137a))) (q (q (w 0x2f9a4c4c22f07b5 0xddc6dc49bd845e 0x27e635b88a293d3 0x18ca197c32f0de1) (w 0x2ecc45149fb852e 0xa042b348839106 0xd2c015898a941b 0x167c11f89ee9317)) (q (w 0x25dc01589ba941f 0xf461e882d09427 0x220c50dc26f12ed 0xc1e55d8306943f) (w 0x18c1858dfd0c75 0x1d435b88a3006e 0x251448a87e305a2 0x28a649588dd0892)))) (q (q (q (w 0x37f4451863b0615 0x251448a87e30d6e 0x356a517c92b11ba 0x28c646e88c10c76) (w 0x1aec517ca2f00c5 0x17ec5bc4a338892 0x20f42cc83a5010e 0x3b420b8cb105f2)) (q (w 0xdc44d8830b03aa 0x1adc05b80a91146 0x9f451882991466 0x220c4a289150fc6) (w 0x1b742d586db09fa 0x237436789771902 0x1124509881700c6 0x28ca17cc6bb1256))) (q (q (w 0x49c17c82c700ea 0x205c4bb8a1f1452 0x112451742f99426 0x220c1b28a13102e) (w 0x287e01b89f88617 0x25dc50f830b05f1 0x5341d942f992f6 0x1afc451896b1182)) (q (w 0xc2e01b86bb0d7a 0x228c460863b0ab1 0xc2c17c83c5077a 0x251448a87e312f6) (w 0x23743678a13102e 0x1d46fe42f99256 0xbe66db82f88617 0xe721d9c1451475))))) (q (q (q (q (w 0xdc582838700a2 0xef41d9405186de 0x5b44bc83a48ab3 0x179c010806f011a) (w 0xfdc59c8b4f0e2a 0x27d42d5883d0742 0x220c49586d50dc2 0x30c412e416d92be)) (q (w 0x26a458281090a9e 0x1b5c3e988c106de 0xdc49582e50b56 0x18ee44183a11672) (w 0x11ec240894106b1 0x25f446047d39472 0x8f43e9896b1bb6 0x42434c8385134e))) (q (q (w 0x220c5ae86dd14de 0x284c40b806305f2 0x1ca43b080370892 0x26dc6b88add12ee) (w 0x228c60789451902 0x1f8c48a892b1766 0x171431d883c8fa7 0x9bc0b686590fa6)) (q (w 0x35c456e874112ee 0x251448a8c81136e 0x24ac17c82a91106 0x1124509881700c6) (w 0x257c5d988a3006e 0xef4610416d939e 0x1f8c41e8dd91182 0x24ac17c8945122a)))) (w 0x1124509881700c6 0x18e5d988a3006e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66498742336049359281397801),(6,14942159955973048942596),(7,7121289990349184639136),(8,4219248810406530747288944932692101),(10,14631403653),(11,1117020814115668071),(12,13423403111),(14,14631403667),(15,14631403683),(16,1008895386771816544),(21,5704785945),(26,62870636617056572025176197),(27,974901),(29,116561655931021),(31,9298023790597852626985),(32,108312969625746),(34,1117020815994978407),(39,14362927207),(40,23576488745471062898548742),(41,130857454583910),(42,127556637737062),(44,1744467986620241946654752729407504),(49,1008899235733307457),(50,9740205143287027277828),(51,9740205152083120300036),(53,59243748495756043683463301),(54,166075907614470545595699802427335911899159),(57,8449545644995675234437),(62,900812294115631236),(63,8117414157133615890445),(64,544987237797503046),(65,119860458881048),(68,529870376669163829950157144080),(74,61026049794084),(75,4501537032622934810643),(82,14351918195407746891782),(83,130857454321766),(86,128108474212454),(87,128106594902118),(89,103366643687583),(90,11678236816),(111,3800358072196287201305),(115,855787295843983507),(116,117655663714383),(120,118780098020886115820675078),(125,29319624348471642573479961),(127,382828510462550021),(133,114912388055181),(135,55617339989819574940057736),(139,1144013822027341973),(147,128108473950310),(150,463914746849394727),(151,20771337609741241701296168668869296134),(158,10256632915856673923090),(159,10256777031044749778962),(160,20106662764622693335685014427665768454),(161,55616491376532992417751176),(165,534855083523274103454310801556),(167,824246153520513171),(168,8154023897059201384501),(169,7933059328928938008729),(170,69218567076679453313663109),(171,68725181620269),(172,982944340424173133789904551940),(173,963870386419851410),(182,1008922876105719873),(186,14456936645536870513363243336462368772),(187,2398315445104255746056),(189,237708969987889299084955287558),(191,132042519677083010633278886074140510535686),(198,20771337580030681127386421645872775172),(203,100616656707686),(213,465521675725584822268471689356),(215,37783396326340058602233911),(216,34636696854548),(217,436879402505281556),(218,7121285480700766822549),(220,547231461933678811951114969221),(221,14647012061240264728582),(223,435807185773673309542933856309),(224,65289410679062857581273236),(225,140203706032315),(233,140203772993638),(234,549474892626935839),(238,57430765657765662059315344),(243,58337681405931764204232855),(244,495233748711197223085636001940),(247,463042169349179571497212215443),(253,60478038867985),(260,1459208065542299669),(266,14228562004),(270,7121289991998519222425),(271,729669461565677652),(283,4501537032620585689107),(284,68725584338964),(291,46732935602205),(292,16040444007),(319,12147949592),(320,118210990497894),(321,8560181062994285076582),(323,1338767789881998520019520950681604),(325,9999704117),(327,10846928735012546469922),(328,10847144907794660253730),(329,10847144912193109418018),(331,92919941062758),(333,96218610196582),(334,100617059360870),(336,1349355714737853091205345470804717856746422276),(337,972895730502123622),(338,1031442525658071142),(339,3984915597021027868714),(344,12961311758884995842554548889969729542),(353,4381418948600595886251992049705010),(362,982944340645534065972954054660),(367,71333117390393272435875973),(373,9298154421375527026716),(374,34636696854536),(376,855786745417277594),(378,2535541386516631822919820709625862),(379,17047437516),(380,1008908582454558785),(381,7895936133009253769302),(382,71636086715060426458071173),(383,53332488216599),(387,71333486338787194642399372),(389,1148518521636069513),(396,5030515483991691649145729809907864),(402,1148520721599021159),(403,7121289990347640987785),(406,846779545088639120),(407,140200484626535),(411,1026937273473998869),(416,123616244075262640916799494),(425,119989282180496616283414534),(428,8707894634869326946406),(429,1582186420220897410657437207363590),(437,797232803100295327),(438,1947304460243689019828881565384728),(444,1148545460073734246),(446,46733808017427),(447,8707732492637753811089),(459,19042611016973841802141704),(460,71938096822548198619160678),(464,102815948365981),(466,95668317429913),(469,680108420758151238),(473,9408681751889541537939),(488,41210773863784427099555458809297305736),(493,869295343665283174),(496,455615435660289574526656888980),(500,981888085410554019),(501,529896369865607174181993488409),(512,8560181062994285052006),(517,12080578612),(527,119686534117683002794442758),(529,69218936178212807294337126),(540,8449514104402369257605),(541,7969822202789545296020),(555,7010586999660439847014),(557,563017030879158357),(558,855784545454309478),(559,1071984269093052518),(566,8449369985366539518054),(569,64877025058838),(571,9150544416351278243960),(572,109412279795844),(575,2080892),(576,1459208065542299652),(577,1459212463857246212),(581,3556974611),(582,71334482607099954548801669),(583,123315045836203089296113709),(585,1026937276964864197),(586,309510400141546315402845626396),(587,574473094970082794893888233608),(590,179226167279687),(591,179227241021511),(592,179227241136199),(593,1031433177661751398),(594,14362935495),(595,842268249416818790),(596,118210990096486),(604,4362280977),(608,128107534270567),(612,842273747243344016),(615,8707705475438841536675),(617,531481387455733807),(625,14942340130748496445506),(626,12819243169),(627,112710814679172),(629,17114316911),(630,120407396073604),(631,409874299294556180),(632,9297978736455878959163),(639,869299193969549478),(640,663550369827195340507324743684),(641,17114341563),(644,69217792367483099657945190),(647,170161456398398071879948396075052544606212),(649,8154384221869138354346),(650,66498041364285305107202188),(651,1144000073769394261),(654,15034130528),(655,884815),(656,1071974370401108070),(657,824251650810232934),(658,869297544769118365),(660,66498779238551853317988485),(664,4353931535042644164655),(666,59380137795601),(667,12396644407632368042000),(670,131403519107230),(671,7969961814929762885780),(674,10256772556582583205911),(675,14647012061240868675590),(684,9408681751338846199955),(685,11419052091765045115556434909064227791387970551812),(693,7969961824273598406758),(694,7933005282983690838118),(695,562997787881611289),(700,17047527508),(708,653654103178505948025053118473),(713,1071982616738316390),(714,136353804116071),(715,131407545114697),(722,495452588020785193),(728,69217755442460957411967078),(730,46734747738132),(739,8389238813),(741,14647012061240600272902),(746,16980033590),(754,114903864623172),(755,855787295844049043),(756,563000534513328169),(757,35666890761363059643064389),(759,1031433178601300070),(760,1576312102422495262),(762,7969961774242463146025),(765,77075773269958246540673171),(771,9297888682611179692156),(774,968380035307593881),(778,1819512530419867682),(782,136900070490244),(789,6936804533563640979589),(790,16040927399),(791,855785096552456294),(792,855784545856962662),(793,60755311598653848641806438),(794,729663412841750553),(795,193138595802885435365980839942),(796,123315045638027661986406445),(798,2535568619081433145562902772817926),(802,68726725288021),(803,106115691405456),(809,4501537039771236974642),(811,14794640053176776130566),(828,1648378493627318318),(829,855784545856987280),(830,6899911046515465175184),(831,9371756706103365902361),(832,17047609518),(840,117655663714311),(841,54429986775078),(842,79791797634489647120973828),(843,3763460089245669244944),(851,69218235057809073017856133),(873,15053101678127867445306),(886,64079451742694310860136532),(889,163421384845592134983488684036),(890,14352044320389790793794),(891,14499438098204019703812),(892,58337054131054968615149713),(893,140200686117008),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,15089733908562725355524),(898,68725181423645),(901,3252489),(902,3318025),(903,3350793),(905,66526292648015),(906,140200551866512),(907,14462598659850004201478),(908,3186987),(909,140200551833744),(910,15089787958356128956422),(912,7121285486199130292377),(913,3252501),(914,7121285482900595490973),(916,3252503),(918,68727664812117),(919,70125667436400930001584260),(921,3350811),(926,3350817),(928,3252517),(931,3252519),(933,3350823),(934,3187007),(935,56826413320329801267052684),(936,6789181034780523896965),(937,106114751766686),(938,3219781),(940,986391133604241540),(941,71333523232275341860118673),(943,3219821),(944,3252549),(947,3252551),(948,3285319),(950,77075773301490041740353689),(951,414377898519330841),(952,14647012061240600199174),(953,2150173130585465956269840052797468),(954,14499618272979467206722),(955,9334921797192467718304),(956,14462742802528689586192),(959,855785096552456355),(961,900808995714924616),(962,8117414155484147122321),(965,774708206148550700),(967,815242252061605928),(968,46733204037657),(970,139648849559684),(973,125355198398596),(976,106114550341789),(977,50583239565331),(978,963859390498111574),(979,954852191243370580),(981,7121271975400248189085),(983,810737003167514676),(985,869298094457823389),(987,17114341520),(989,7121298999747529744541),(991,869295344269279364),(993,7121267468501817540761),(995,97318457319579),(997,106114751733918),(998,106114550341785),(999,140203705983159),(1002,9408708773487305949344),(1003,69218973071709751813152921),(1004,46732801359897),(1006,119860459126838),(1008,3914933431841384533235083862605877),(1010,986392784549552285),(1012,255041340644439986113729503238),(1013,3557007379),(1014,7121285480700766822554),(1016,66499000599488435286417556),(1018,9371729704300569567350),(1020,584366036150313937223810293917),(1029,729666712316706840),(1032,8449514108801221181593),(1037,7121289991997982318745),(1048,1116981777828708472),(1050,6862972516324257071267),(1051,119860458913820),(1056,119686534126683053747314694),(1066,1134996176338190460),(1069,119860459012136),(1074,8707894637617837539461),(1083,5172479970607750160716800273358996),(1086,8560158545546373832840),(1089,15033794656),(1091,119988322805685195720671236),(1099,119860996178004),(1102,563003285439717393),(1107,534845411969048621400455708724),(1114,7121289991998519222432),(1117,119860459110452),(1122,8006756223334684565657),(1128,34088551882774),(1131,1139532214243139642),(1136,436896998315434013),(1137,12483231802),(1141,64987179264699844814774425),(1144,68723033874473),(1149,824254399589310608),(1154,455617249233495442757501714565),(1155,869298635421351964),(1156,7416415369282788204646),(1157,855784545856987238),(1159,29140078370854),(1161,62870636635070970534658181),(1163,1148521271623344298),(1165,14647012061241271173124),(1166,463918596079820822),(1167,68724845813801),(1169,41875002483513201614377615823303934085),(1171,58337681405925716353351833),(1173,15033401440),(1175,68725986992187),(1177,905319193217540233),(1183,53330676531225),(1184,4464575990481239482406),(1185,56631425949743),(1187,17114259615),(1189,12147982364),(1190,64877494984711),(1191,7121271975400449507472),(1193,136354073247864),(1195,138553096503420),(1197,531454995149824019),(1201,7379400247656378327068),(1207,869298094726135952),(1212,56826413392396192471875724),(1216,139654957080733),(1220,869295344202227814),(1221,309508586310090530440891039769),(1225,4362584109),(1226,35738087776301),(1227,423386197889835030),(1228,7933059319032393703527),(1229,65289115531160426537730184),(1230,391858252256043033),(1231,1148519072331456665),(1232,968391031363125350),(1233,8117436689976502100125),(1234,8389492795),(1235,2150158270771006118228631549427716),(1236,3691421716),(1237,3959857188),(1238,14647012050793696116740),(1239,9371977406678926770308),(1240,3959857172),(1241,108311895253074),(1242,12027736550504988745796),(1243,8389353557),(1244,29140413947945),(1245,125909114552404),(1246,65289115531157677758644369),(1247,3763523139640452431888),(1248,240183944110109239443512786950),(1249,495452587550883862),(1250,255045572327589054522597621764),(1251,32439150157865),(1252,17114341559),(1253,106115691372688),(1254,4353927053985890885673),(1256,132042519677083008819631920249563324235782),(1257,1144013822027309205),(1258,855784546662293651),(1259,2089023),(1260,1947304454500553425822304321011718),(1261,2150158270771006118235229424582662),(1262,237708063293524588113074257929),(1263,1582191373794443236556237485244420),(1264,1148518522038853782),(1265,1026909235994951744),(1266,837758600931737658),(1267,70125113998057619821215897),(1268,4612217497064990793783),(1269,64382716314343088936083592),(1270,69218419556783805007446152),(1271,549471593689333786),(1272,531475889428029510),(1273,1582186419313723367543556622385158),(1275,47834460618772),(1276,125909114552372),(1277,60755311598652749063069798),(1278,828762948092846230),(1279,828762947555868816),(1280,23576378033474275484352518),(1281,7822320263809011974215),(1282,869295345141883030),(1283,17614238560734473457059873699915997190),(1284,34088551882790),(1285,6899906537418279641241),(1286,118761685852262),(1287,36875669002503905045946403),(1288,30240126828564),(1289,123151745294361),(1290,68725986992148),(1291,8389361723),(1292,68725181472797),(1293,1008901435629543520),(1294,88521357598816),(1296,8412530542063110160412),(1297,70126146975197199200444552),(1298,116558433640501),(1299,117659959255191),(1301,563003285440167968),(1302,8560118009301034098824),(1306,6899911046515867852950),(1307,1148521271623278762),(1308,50583374045252),(1309,1148520721666203798),(1310,35737349365785),(1311,247722721268752392),(1312,869298094726308013),(1313,7121298999747529793705),(1315,842274297670262934),(1317,4353679326865300561939),(1318,5030493195932348730587519055364216),(1319,55616823408919120069165201),(1321,19607695129203419520865495694713159684),(1323,8449514110450958409861),(1324,32439150084116),(1325,7010605009111549714582),(1326,846779546565206189),(1327,855786745685557292),(1328,549474892626976794),(1330,106115422715932),(1333,36558070225395202000857500425334759508),(1334,436889300727308313),(1335,8389361715),(1336,855787295844180131),(1339,125906966970432),(1340,40136872591377),(1341,531476438915391510),(1342,35738288791561),(1343,869294245496037524),(1344,59380137852945),(1345,35738289020969),(1346,2190737936190730283264697402851334),(1347,15905456176),(1348,2150098839976533167854894152990724),(1349,1148524020133863577),(1350,14647012061240264540164),(1351,10805059646),(1353,118761685508249),(1354,118761685434439),(1355,1703885825068828578298268649308164),(1357,1148520721666203814),(1358,193137688850243785514731831302),(1359,10773146265066383122436),(1360,869299193029795985),(1361,4362584105),(1363,46732801245209),(1365,64874877435911),(1367,8389091373),(1368,463904850171019305),(1370,968375087236694169),(1371,53331213467656),(1372,328785314464317460),(1373,12483649703),(1374,531457195314110505),(1375,71334187369106840803901597),(1376,455615133428830169469295992983),(1378,125355600388158),(1379,8449568162993812086937),(1380,968378385771602073),(1381,12961311758884995842572564388192165894),(1382,328785314934104084),(1383,1677885447),(1384,3579051196402905620505),(1385,101167351193639),(1386,968378385838825625),(1387,4362412064),(1388,3579096243393221804052),(1389,972895730301067417),(1390,14610298737421724516418),(1391,9335038892430503157900),(1392,136352327729177),(1393,53332488560672),(1394,50583374045204),(1395,53330676416541),(1397,102266461061291),(1398,71334187369105191335133341),(1399,35737148137504),(1400,4362444832),(1401,70126146975193350909665413),(1404,391847256133091353),(1405,864793387331919892),(1406,212949262803023434589264822288),(1407,64382236590912980722548883),(1408,53331213451272),(1410,3691421732),(1411,563009333223923732),(1412,2760969),(1413,163421384845601143832010866692),(1415,436871705521192977),(1416,139102986403949),(1417,55617007930405251917725829),(1418,382835107532316680),(1419,869294244891959449),(1420,2080981),(1421,2080852),(1422,139652809531549),(1423,2080949),(1425,2072696),(1426,35738087776288),(1427,436889300727308305),(1430,2081021),(1431,29140413816857),(1432,531454996156563478),(1433,2081017),(1434,68725651447828),(1435,1121502422839517334),(1436,8264871014483444801632),(1437,15053020595190753755202),(1438,71333560125763489614766213),(1439,68727664812061),(1440,68725986779165),(1441,53332018634781),(1442,9297974253752610160668),(1445,391843405828882440),(1446,14351864145614343290884),(1447,66497856833785376866992273),(1449,70125113957525223174881425),(1450,64382863906313925882445964),(1451,1015928),(1452,56826413396899792099238028),(1453,17114292407),(1454,68725651185684),(1455,1338772745269375909803418336673796),(1457,46733808017428),(1458,55617340003333672759754888),(1459,1015860),(1460,414377897445457925),(1461,16039903280),(1463,59380138057776),(1464,30575956017340629843616266903511695425),(1465,531472590490353686),(1466,8389361709),(1467,68725651447876),(1469,62870636635070971071570060),(1471,14227767359),(1472,9999654962),(1474,7969822190145161560087),(1476,472948712347018595385354674312),(1477,55616971036922052972101768),(1478,17113669695),(1480,30240126902313),(1482,855785096552431639),(1483,69218235075823471862808709),(1484,986392784616775837),(1485,7822230225905956069522),(1486,53332421550100),(1487,7822230220408129495172),(1488,680108418610380838),(1489,118761685459091),(1490,136352395354232),(1491,118477608307068424572575750),(1493,67078128689202),(1494,414379000178581529),(1495,4353895519990527082518),(1496,7121289985950198505625),(1497,15033868384),(1498,1947304459941199242945950717706246),(1499,869298093987987519),(1500,4612122915425703338009),(1501,35738087710761),(1502,53330676506655),(1503,531472589483319315),(1504,427876053152079903),(1505,35738087579673),(1506,97309530832932),(1507,5704802324),(1508,1008927826861334624),(1509,463904850171043881),(1510,6510207008),(1511,463922444504834121),(1512,64878568857667),(1513,14499438109751106387972),(1514,1787970838340345860),(1516,647216),(1517,46732801359901),(1518,2147688455),(1519,819722210310119483),(1520,60479649423377),(1521,26391030841349),(1522,855785096552423587),(1524,46733204037661),(1525,105564659392553),(1526,819754096349077556),(1527,53330676416537),(1528,53330676359193),(1529,16980017204),(1530,262469585527588075253608267780),(1531,35738289037351),(1532,1139515171880034461),(1533,544987237797502998),(1535,16979787800),(1536,16980279380),(1537,2080888),(1538,1148524020201087126),(1539,4353697344013394501654),(1540,90712930852872),(1541,88859811120687052333850632),(1542,26391030816776),(1543,5704687635),(1544,119688268305301607734149186),(1546,58035339221018021035573392),(1547,119686534126683053747281926),(1548,247724370804678691),(1550,16979918888),(1551,35737819275309),(1553,100063477383175),(1554,6174711875),(1555,6510313551),(1556,68727664771149),(1557,68727664713805),(1558,8264956585624875040796),(1559,32439150026777),(1560,4501537023824492797987),(1561,328789163828887577),(1562,436879402505281544),(1564,35736879570961),(1565,11544125607),(1566,76770700660638330011238416),(1567,212947450041573385342862540804),(1568,160627567726412864958653021312499385942020),(1569,2535494342074613157980039253737478),(1570,53330676473887),(1572,1135009372893569078),(1573,1947346554134476421414485649195014),(1574,43984693362735),(1576,70125113998057619821199513),(1577,495452589698629654),(1578,531457195313979417),(1579,119860459159610),(1580,12148113452),(1581,8707908163813372436644),(1582,13503494099596355174446),(1585,66498963701488990584733843),(1586,5704687621),(1587,60479649685552),(1588,1582191373794258791636246970105860),(1590,531476438915391558),(1591,238717171549937672),(1592,495449291700437025),(1593,53332622778400),(1596,1967628966458137380985054450286598),(1597,68726725304412),(1598,66196547783655892404306060),(1599,10256632915856673923093),(1600,1024107),(1601,2535524053240387856300673834663942),(1604,12961311729172318836749695477174288388),(1605,14647012061240264695814),(1606,2150175607069896720337866078683142),(1607,53330676359185),(1608,46732935602201),(1609,17614238560734473457059873699916021766),(1610,118210789040281),(1611,119688268377364150849486914),(1612,8389353501),(1613,8389402715),(1614,29140413898787),(1615,9150616477794412150904),(1616,68726725288027),(1617,8744788135111843749940),(1619,19607877717934596599143690807701348358),(1620,4353895519991534002198),(1621,815244451554623516),(1622,102266795630643),(1623,35738288889881),(1624,309508586310090530989908664326),(1625,3209981194294838632456),(1626,1765463836863447070),(1627,2535571098588731946571302363709446),(1628,563003285439946777),(1629,8389484589),(1630,55616823422429918951276689),(1631,12396707466273219805200),(1632,11274821639),(1633,1459212463857246217),(1634,7247896585),(1636,7121204404911619604625),(1638,1393940870750210089284631954974557265794826246),(1639,56826413392396192471679109),(1640,30240126844950),(1641,65288746528717261757423752),(1642,1008906378532003860),(1643,4362313745),(1644,76774906955189633609343124),(1645,563003283292266521),(1646,968391031162069145),(1647,64382716314359581811826824),(1648,7010591510957521100953),(1650,562982392571469850),(1651,15302607052),(1652,855785096552505507),(1653,954846687443263509),(1654,8560118005452542083217),(1655,12818325549),(1656,7969822190145161576581),(1657,118780356360881986638880774),(1658,8117526769666905841817),(1660,64878099054599),(1661,68727463485525),(1662,7121289991998519304368),(1663,463904850170945558),(1664,954868685662224433),(1665,125356808839291),(1666,65289853400915678338359429),(1667,68727664713757),(1668,1967604204937379291239029722652678),(1669,125356808839260),(1670,8265100700813488201824),(1671,8560118007651766509701),(1672,1148519072331587753),(1673,8254824468),(1674,68726725287965),(1675,20771641845889528602164894616936194064),(1676,101167352037535),(1677,14647012061240600240134),(1678,64878367531078),(1680,842274297670394025),(1683,60480387555345),(1684,123315045777652445849600045),(1685,980477830443131674390876635142),(1686,237708063994568422956298633240),(1687,855786745148711066),(1690,119988322805682997972582406),(1691,851283137400242204),(1692,68726725288013),(1693,118779396986073865080848388),(1695,56826413396900891879309452),(1696,436871705521209361),(1697,74960153085638142573183096),(1698,968378385771700377),(1702,46732801245213),(1703,46732801318917),(1704,119989023840511191697997830),(1705,828762947891437715),(1706,15952379012785535331404239574199746564),(1707,309510702373001221809254014982),(1710,58337681405931764137042073),(1711,2535511673839626036084656258228230),(1713,1008898681950707761),(1714,810740296265924657),(1715,16980295766),(1717,1459208065542299657),(1718,144294678971646624732074235431289633161220),(1720,8389304397),(1721,1482872),(1722,3579060210200169652249),(1723,66800973817955370804969525),(1724,8389402701),(1725,981896881436475563),(1727,4353895523839958990921),(1728,309508586679029926511235014662),(1730,123615100264523036400721926),(1731,980486294030817753450192322605),(1732,6510092305),(1733,60476360892425),(1734,109406306467848),(1736,1012654901366972714194714017796),(1738,121510330343571),(1739,1044961021390069893),(1740,507612242114560930430376452229),(1741,105784588312519601408966686),(1744,2190755281858463900940390925271046),(1745,237708063920772435063622270985),(1746,125908309475412),(1747,53330676391961),(1748,495449290224181289),(1749,139652338999399),(1750,108307264643080),(1752,2089063),(1753,2150158270771006118236879430336518),(1759,22542538645512),(1760,4362526767),(1761,16711843924),(1762,1026937266830196761),(1763,16711974996),(1766,102266795630628),(1767,16644743288),(1768,17114292399),(1769,20771013044145257318761072460461916166),(1770,14363041878),(1771,59928820064288),(1772,37781809852305973625200646),(1773,688330328327437770552456183826),(1775,68725986664477),(1776,1148520721598955670),(1777,216195324652560401),(1778,17113292845),(1779,16980115520),(1780,15302566012),(1781,17047527548),(1782,9408807857626910466201),(1784,14794640054826781884422),(1786,17614096554156082120578501895277133830),(1787,140200283398255),(1789,14610384303065865404461),(1790,1148518521636069520),(1791,824251651682672790),(1794,614079014797178797045266317432),(1795,9150314730021503279224),(1796,5030493192607359946244923663122552),(1798,8389492787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb63c2832d0395 0xe84010819f1b2a 0x2d231dc88307ee 0x248c3a7897906ca) (w 0x18ec136806f011a 0x5b4031811f07ee 0x1b54509881705f2 0x25fa031c8831256)) (q (w 0x2ec20b6c0870df6 0x18c47b840306c6 0x5b418142f99106 0x1b3c16983d882db) (w 0x1ecc46083771256 0x18c47b88830806 0xd8c0b642d38826 0x18c47b88830806))) (q (q (w 0x5b64418a1b05a6 0x285c2ad8a0f0ee5 0x196c08080fd1356 0x1b3c36d83870cc2) (w 0x5b43dd83c11146 0x1f8c3d988c106ee 0xb944958945122a 0x18c47b8403035a)) (q (w 0x5b617c88171106 0x14a2169c19f15fd 0x343416980211792 0x100c1b181bf12be) (w 0x24ac44183a111ee 0x6dc667802085a7 0x100c3d087ed033e 0x29fa17cc8830742)))) (q (q (q (w 0x11aa2adc883185a 0x228c169897b0792 0x23741d082f90ab6 0xd8c0d6840302da) (w 0x5b6441806311ee 0x20f440b80f919a9 0xfbc1b1881b02da 0xb4e03188f71106)) (q (w 0xbe6231842d12fd 0xfbc1db836319f9 0xb4c03188f71106 0x228c1e082f885a7) (w 0x220c1b183ef05a6 0x26ea031c06311ee 0x1adc451837117b6 0x5b441e806311ba))) (q (q (w 0x2b04502406392ee 0x253a0b6c7cd0532 0xd7405a42d380ea 0x1c1449542f986ca) (w 0x156e1b88d5e8793 0x21844a289150fc6 0x228c495895f00c6 0xbbc392463b9766)) (q (w 0x1e843a98d3e85df 0x25fa392c3ef0432 0x1e1631d88dd0a06 0x257c4bb83c913f1) (w 0x34b40848d6c8793 0x303c6b88c81136e 0x1f8c35b88a316ba 0x358c4958945122a))))) (q (q (q (q (w 0xac1e4806310c2 0x25dc4af878511ee 0x7440f984548793 0x1c542f38021011a) (w 0xe841fb8b39169e 0xf242d585c5107a 0x18ec46e897f1106 0x205c0318d631256)) (q (w 0x257c3c288f70056 0x34d40848a8c8043 0x35c46e940638ee2 0xf266078b05136e) (w 0x152010c51d0041 0xfbc10e451d8932 0x1c2c03382ec843b 0x30446668c8301fa))) (q (q (w 0x2f7422a893f1382 0x16bc2df820d179a 0xb412e463b9b12 0x25623c2c9a9070a) (w 0x4dc2b247b39b62 0x1f4e35489488f77 0x25223f1c0610975 0x2cc445c48178d6a)) (q (w 0xab42b48131029a 0x2f62156c57b006e 0x235428188ef06aa 0xab64ac82ad1356) (w 0x255440dc5bb184d 0xab4010883d8d5e 0x205c49e80e91292 0xdc3f1880f0976)))) (q (q (q (w 0x2552074c51b0a32 0x20f44a442ad8d5e 0x1f8c40b893c8fc7 0x11ec1ac89488fc7) (w 0x21ec28d8519096a 0x147c5ec8659069e 0x146607488590f66 0x26c44ac850311a9)) (q (w 0x24f428c88ef0202 0x198c43d451b902e 0x1f4c4a8851f0fc2 0x205c49e80e910b2) (w 0x8428d880f0466 0x3a628c88ef0fc6 0xab228cc6af1291 0x152074c94901d2))) (q (q (w 0x144462d42ad8502 0x147e2c080208a37 0x82116c22d0041 0x163401045818b06) (w 0x16162c280208b07 0x822c6c5dd0041 0x89c010422b8456 0x175e2eb8020844f)) (q (w 0x822ecc5d90041 0x14ec01045db8bb6 0x14e629c80208a77 0x822c5c58b0041) (w 0x15ec01045778aee 0x15c62b880208af7 0x82119c2330041 0x173c01045cd8b9a)))))) (q (q (q (q (q (w 0x88611080208b9f 0x8210dc21b0041 0x8c40104235846a 0x177630780208463) (w 0x82302c6050041 0x182c01046098c12 0x178e2f985e28043 0x1fd22c8c5f30b21)) (q (w 0xedc00745f38156 0x182e1dc88ea801f 0x26f22b5c57d0ad5 0xeec3ea460f878e) (w 0x1f563608d7e8777 0x2d7a0b6c3c702d9 0x11243f047e38096 0xa8636282a08fc3))) (q (q (w 0x92207dc20101f5 0x34c3024201866a 0x1c4c4a840d38c12 0xcd640b893d0fa6) (w 0x206c2b3c5770acd 0x205c49e851912aa 0x136419a80890502 0x26c05180a109aa)) (q (w 0x1adc44d408989b6 0x226044892d01d2 0x252204dc2810acd 0x2b6a044c7b30112) (w 0x92437740a18af6 0x19dc19f868c8147 0x41407a82d481d3 0x16845ce85a307ba)))) (q (q (q (w 0x1c74380878d0be2 0x8140fb85f901d2 0xac43940e98112 0x10c43a940f58ffe) (w 0x4163d5846508d6 0x132a16ac0870c8d 0xe5431343358a76 0x2c41b5433f8d42)) (q (w 0x20e43ec87fa8163 0x2364083882a86d7 0x1356675836a872b 0xe5226cc05f137d) (w 0xe561c2838d06e2 0x2a721c5c1010715 0x2244ef44db8112 0x159e04489c48a33))) (q (q (w 0x32da2d0c0891401 0x22438045a38112 0x1c060448adc8c0b 0x1c5a052c0890149) (w 0x22432b47138112 0x1c5e044871c8caf 0x1dd238ec0891675 0x22437f47758112)) (q (w 0x1bd604486f48dff 0x1dca271c08909c5 0x2244ed47738112 0x1eae0448a528f1b) (w 0x107a3d9c0891769 0x2245fa441f8112 0x1b6044806c8fa7 0x32223fac0891925))))) (q (q (q (q (w 0x224634480f8112 0x206e0448c96902f 0x34aa41ec0891905 0x2241ad48598112) (w 0x218604489d886b7 0x27ca420c0891081 0x2241a0487b8112 0x5d604481748683)) (q (w 0x2bf2158c0890561 0x22450348838112 0x228e04489d09137 0x312a45cc08913b9) (w 0x22460b48c18112 0x23760448ba691ab 0x34a2475c089134d 0x22462148ef8112))) (q (q (w 0x24560448df491ef 0x32c2495c0891b01 0x2246d1492d8112 0x25160448db2927b) (w 0x37c24a4c0891bf5 0x2246c349518112 0x636044818c92ab 0x27020a0c0890281)) (q (w 0x2240bf49598112 0x4be044812e82ff 0x18f24afc0891a59 0x22424a463d8112) (w 0x18de0448636892b 0x143a31cc0890c71 0x2240d7450f8112 0xbd604482f4835f)))) (q (q (q (w 0x34224b5c0891595 0x2246ec49778112 0x123e044848e92f7 0xdb23f4c0890fd1) (w 0x2246ab436d8112 0x25fe044898a92fb 0x156a028c08900a1 0x2241e4455b8112)) (q (w 0x2260448c108793 0x10a4c5c9ad0c09 0x173c44b49a780d2 0xc8449649bb8bb6) (w 0x7643318689092a 0x1d84380449588aa 0x1da63b48788925b 0x4c44ba8dab1951))) (q (q (w 0x1e523c4c3a915aa 0x8c44ff49bd822a 0x121c2eb8cf49383 0x162c0a682a2890f) (w 0xcb60d1832c938b 0x1bb24e7c2950495 0xe840e581d1033e 0x274606580b48ddb)) (q (w 0x138c4758615046d 0xdc38087711236 0x118c11a8646846f 0x1bc245ac3ef116a) (w 0xb2a4ecc2f90882 0xd2428c42cb80f2 0x30cc51f82570676 0x95e144806101be))))))) (q (q (q (q (q (q (w 0x8d611082350169 0x19c219dc3c30439 0x924373434989d2 0x19c638d86ea89d3) (w 0x118c23282210f95 0x64447542218782 0x191c1f1418f831e 0x276e4778d388323)) (q (w 0x1132115c22b0169 0x2dfc47b4495892a 0x24344d28a1709fa 0x1f6c10a889f06e2) (w 0x105c4c549dd91b2 0x25824c5c99304a6 0x1424eec9dd1b4a 0x126c31149df882a))) (q (q (w 0x148c0a285b093e7 0x235401689ac8a47 0x26c42458311047e 0xf64226844f1356) (w 0x106c226431186e2 0x46c088879487b3 0x27d66078d508b63 0x27e6018802f0719)) (q (w 0x444527814f0169 0x192c4f9414f828a 0x280636586db0c9a 0x281e4c8815112d1) (w 0x281a507cadf0ba2 0x283c17b85df0bc2 0x71c28a8117115a 0x281e1d0890107de)))) (q (q (q (w 0x68c3ca8d9905ed 0xfbc50383df033e 0x10a43d0842b0ea6 0xe844808647010e) (w 0x17602e8dbe8853 0x234215c5e70f29 0x1e523d0c3a1061a 0x6e61d0819f0372)) (q (w 0xfbc17787f908cd 0x68c0dc82f685df 0xbbc2148c028373 0x32e42ed42ef8892) (w 0x10a43f282f68853 0x45c45685b11042 0x1e841f382f3038e 0xfbc177837f0c8e))) (q (q (w 0x25a44c089910742 0xbbe0dc87ed163a 0x45c2d8867f1041 0x25a44c089910742) (w 0x144417b85cf163a 0xb540e3411785de 0x144417b81170fca 0xfbc0dc87ed05de)) (q (w 0x1e5413c8986822f 0x1fb40db819f0e4a 0x6de08b83a119b2 0xb6c28380d70169) (w 0xf46cc8033061a 0x7340cf819b0f2a 0x25ba019c3a10126 0xbdc0d18515010e))))) (q (q (q (q (w 0x268c0db81b50066 0x2842019c3ef022e 0x17f208bc25901fa 0x13b20dac5ff0182) (w 0xd843e641b7852e 0xb561e18d5c8373 0x20451c84ad0bf9 0xfe01f882c85df)) (q (w 0x70217bc13717f5 0x161430441c18b16 0x9f40988cd086c3 0xab21bfc2ad0546) (w 0x88c0f74429852e 0x179c38a843f0882 0xac2256c3f70222 0x33c60a42b19082))) (q (q (w 0x19b42468aed157e 0x2340218c7d002a 0x1812246c3f70922 0x1772283c34d067a) (w 0x141c42c45158a76 0x26ac5de8253135a 0x19fe4fa89488bbb 0x2b1c392c04f0a45)) (q (w 0x2d20a9c07b02a6 0x12d23d0c231143a 0x136a3f6c4fb09ee 0x5b416947f98362) (w 0x14824c0c3bd058e 0xf6c05586818d02 0xef455a890b0866 0x5b423443db832e)))) (q (q (q (w 0x268e03a89cb077a 0xb064d182c10f85 0x25cc45588e11089 0x1f0e0768a150c0e) (w 0x211a4d1c47712c9 0x1aec5d749f591c2 0x334c3e54a078936 0x284e545898e941f)) (q (w 0x283e1de8a0f08d1 0x22b20b6c1b902d9 0x274c2d8896913ea 0xda422c867a8373) (w 0x26f24e9c16d001e 0xe8c66481b90246 0x260423482951396 0x5b454583bd13a6))) (q (q (w 0xe8c55080b48373 0x116467049bd8292 0x3c1de89810f96 0xa644de445982da) (w 0x162c0c4498188b2 0x1a6431249bd80f6 0x78433b8c3c93a7 0x347431484ef0b6a)) (q (w 0x15043608a070faa 0x16c447388470936 0x3b414a827d1276 0xea44e580b7084e) (w 0xf6c54584590302 0x26040dc89bd0582 0x160c4c783bd02da 0x2a2c4c081890372)))))) (q (q (q (q (q (w 0x25a416083bd02da 0x26040c481b90b0a 0xb041de816d1516 0x180c074888c8373) (w 0xdc44c887770bfa 0x239c2978a150b7a 0x18342bd893b12d2 0x16c4423860b1332)) (q (w 0x2c7c3fb8929115a 0x116414a8a8b12ea 0xb040c080ed0312 0x6e40b68981077a) (w 0x10cc59b40e987b6 0x272c1d6416d9666 0x3a41de82bd00ea 0x5b4602898e8373))) (q (q (w 0x994022416d877a 0x261a160c831057b 0x1f2c35484598776 0x28b2277c16d0292) (w 0xf6c27788310582 0x5243e581450956 0xef40c5803d02da 0x272c33d42c181d2)) (q (w 0x13ba2dac07509df 0xb062da82c1045e 0xb0446287cb08b1 0x26ba22cc16d0292) (w 0x3a41dd845904ea 0x23140a487cb028a 0x260a0b6c16d0582 0x5b450942c1993e)))) (q (q (q (w 0x28143e6818082db 0x13c24b43bb877a 0x190c35586a90b1e 0x3a41ed807b0c16) (w 0x5b4354893488b3 0x266a0b6ca1308b2 0x1b1c0224459940a 0xeea24bc16d07b6)) (q (w 0x125a277c145022a 0x62a24bc0e904ca 0x1122c7c2330b0a 0x1b1c07485b584ea) (w 0x1efa305c3db02da 0x125e277860b092e 0x182e0a28c0512d1 0xaf43d3460d877a))) (q (q (w 0x3a40b686c707b6 0xf6c24b860d0b6a 0xaf6074816d0d8e 0x261a22cc3bd08b1) (w 0xaf615e86411392 0x2d416783a31541 0x13bc3df44978f96 0x16d62188ce089df)) (q (w 0xef41228a2d0f96 0x52424b424581d2 0x13bc24bc03d0776 0x91443e80e9077a) (w 0x3a41de849689df 0x11a224bc2bd10fa 0x1e9a306c2bb077a 0x91427784970c16))))) (q (q (q (q (w 0x1832122c3bd057a 0xaf607482990f9a 0x3b41268a5911cd 0x3a415e84270866) (w 0xeec1c788ad0776 0x3c15e843301d2 0x244a15ec2990f9a 0xe8c23440398072)) (q (w 0xa6415d87cd057a 0x11215dc0e9077a 0x253c13a8039098e 0xf6c36380e90f7e) (w 0x16d43e582cf02da 0xe646282bb077a 0xef43bf8433130d 0xe215ec0e904ca))) (q (q (w 0xaec1de82bd1aa6 0x190465487828073 0x1f2c16783db0d76 0x4c415d83bd0b6a) (w 0x914074803d028a 0x5143d2879b02da 0x8cc0c5803d08b2 0xe3e0748039077a)) (q (w 0x3c4e581c50a29 0xef4119818b141e 0x152c1c782631736 0x62c22c8145048a) (w 0xef407480390466 0xf6c1c78265008a 0xb3c0b686c701d2 0xaec1de85b50f96)))) (q (q (q (w 0x272428b8602801f 0x1b1c02284cb0a4e 0xaec2da87cb059e 0x91400783db009e) (w 0x51415e804102da 0x8940f980e908b2 0x3e01c83bd0316 0x3a400782750f7d)) (q (w 0xaf401c8459028a 0x3c01e87be801f 0xe422c8145057a 0xef415d8ab501d2) (w 0x6e40b882d2801f 0x3a400782c5077a 0xe614c80b4801f 0x20cc1188b4111a5))) (q (q (w 0xef452781811476 0x20cc5f488d28083 0x3a61de8b131476 0xef416686b50089) (w 0xd9457541718d8e 0x6e61258dfd1536 0x62c1a78ae70b09 0x214062883310f2)) (q (w 0x24d424880430d4e 0x251c05a40c58246 0xa543c180c5038b 0x23b41de81710532) (w 0x24d2062c93b001e 0x99449a417184ea 0x3140b8c1710f06 0x103a062c93b0616)))))))) (q (q (q (q (q (q (q (w 0x19ac1248b970f9e 0xcbc16f83030c2e 0x1d4468780850746 0x3a40a480b505f2) (w 0x5c449d830b077a 0x24c40078381126a 0xd745b240e9818a 0x3a433f8878848b)) (q (w 0xef43578d111272 0x226449d89030fa2 0x31449889350d6e 0x3a6575824a818b) (w 0x1e0c14a81b90ed9 0xef449d8171018a 0x41c2fd8832818b 0x1d4020417181da))) (q (q (w 0xa640f6893b016a 0x24e46a983a901d6 0x5141de81130d66 0x5c44d888d28083) (w 0x24c449d83bd0766 0x104c547818082e3 0x37f41d480750373 0xef40b881151276)) (q (w 0x23b40208899028a 0xea2020c0c5001e 0x3160a283bd0372 0x5c61b98c650de5) (w 0x23641c681b9870e 0x4544d887c1119e 0xaa41d980c501da 0xb9403a80d9077a)))) (q (q (q (w 0x211c0dc8d4c8577 0x3b408a811112d2 0x24a42f981810373 0xaa417282bb0fee) (w 0x1d40a280d9077a 0x25a43f488468577 0x17cc0c081150222 0x45635d888d0fee)) (q (w 0x113c226833d12d5 0x33e446788711056 0xe1c350837306e2 0x104c07681110d76) (w 0x4541d983a9018a 0x1aec1de80750576 0x104c3c440c5828a 0x261c35a89691326))) (q (q (w 0x3146fe8041077a 0x28d452380b4822b 0x1fdc06c81b88577 0x184c37941b99252) (w 0xc3c22342bd9282 0x8f41d687e303da 0x3ac4ba82bd04fa 0x41c08189691332)) (q (w 0x3c1de83930552 0x24a43fb814501b2 0x2ad414c814e83db 0x2c2c15e414f877a) (w 0x211c0a78975058b 0x26c44d581ed005a 0x4540dc82bb11ce 0x3146fe87f71252))))) (q (q (q (q (w 0xef415480d9028a 0xb416240c58082 0x1fdc4d889ab177e 0x45624d86bb1252) (w 0xbe425a85271225 0x1d3c23d83a5016a 0x9b40468043048a 0xfdc3ca85b100de)) (q (w 0x223408a88e71416 0x126c42383bd0552 0x4c45b98b1a822b 0x6e61de8a4f029f) (w 0x53e1de814f0301 0xd340988c790ac9 0x1154227830f146a 0xe4c0f983a5044e))) (q (q (w 0xa5433e41ed877a 0x6e40a7806f0f2a 0x1fdc47381ed077a 0x250418f87e2829f) (w 0xdd412d81b993e6 0xe1c1c6823b0d42 0x1aec49480ed0b62 0x2dcc0f0813c83db)) (q (w 0x1bdc54b8727179e 0x26ac5df802d04a6 0x4540f6814f1362 0x5741c982a90936) (w 0x211c35d89290fee 0x2c4c5278b70822b 0x27f43ca85b100de 0x211c08a8975029a)))) (q (q (q (w 0x27046784115877a 0x27f45a187950af6 0xef44cc814d12d2 0x261c5a18578829f) (w 0x17cc1de81dd143a 0x1a8c64e41ed8d76 0x2ebc2b182bb8fc6 0x104c18a81ed0262)) (q (w 0xaa40f98455089e 0x126c35d89290726 0xc7c15d41ed8fd6 0x1aec5d78c530ac6) (w 0x1a841b981b88577 0x4c40c080ed070e 0x8c03781ed0576 0x24a41de83930552))) (q (q (w 0x6e63f5849b0d76 0xe1a0f6c3bd13f9 0x158c15d86a30206 0x6e43ca81ed0262) (w 0x53c4ba849b0fd6 0xe4c1548929022a 0x40c15d41158d76 0x158c3518549070e)) (q (w 0x53e35d849b08e6 0x2a6c13e8df70c49 0xef4350837111b6 0x37544ae41b98d76) (w 0x6e60dc8387020e 0x28ec0508b4313b9 0xef40dc8999029a 0x19fc4b941b98032)))))) (q (q (q (q (q (w 0x186468788810d5e 0x12444ae89110fbe 0x228417d8dfd0d4e 0x10f43bf87a50d6e) (w 0x7b64ba8559077a 0x6e415dc6a912e1 0x22844ba800f11ea 0x35403941b98d6e)) (q (w 0x20ec0dc807394ae 0x1dfc02787a503da 0x10f42ac8dfd1216 0x264a0f6c975077a) (w 0x22044c58af103b2 0x2dc48887df06ca 0xb3c5c486ea859f 0x23d41de837d070a))) (q (q (w 0x1bc0118975001e 0x7b446d837104ea 0x11ec4ae86b71142 0x20ec17d86a7149e) (w 0x17bc1de86b50372 0xef448241b9894a 0x25d40dc8dfc859f 0x228406282ba8373)) (q (w 0x23d40dc87a50d6e 0x6e625285ef001e 0x34641258b8b05c1 0xa54132830b1a22) (w 0x7b44ba83bd0372 0x51467783a88373 0x190451184890f4a 0x1ec00788f5077a)))) (q (q (q (w 0x9cc4d588a08577 0x149c54342d3849a 0x220216fc4cd0c36 0xb7c15d8dfd06ca) (w 0x190416982d10672 0xef403d8523009e 0x7b446d81b912ea 0x484042806a8373)) (q (w 0x1434045830683db 0x6e60dc896c8577 0x2b6a15dc2bb0925 0xb7e0cb82d38032) (w 0x62217dcac90371 0xcbe03a83078462 0xcbc4ff89bd05a5 0xef42bd8ab5032e))) (q (q (w 0x2ad2169c1b9029a 0xef40c4807b05be 0xb4216fc1b9029a 0xbec272803d0982) (w 0xb7c0a6853f02f2 0x6e41de8ab5032e 0x27f45d18478807b 0xf40dc83bd029a)) (q (w 0x6e201ec1b915b6 0x65c55a4179992a 0xf42be81790032 0x13a201ec3bd0372) (w 0x37fc45681970532 0x124413a804282f3 0x226465485ee8373 0xb7e35e855d094a))))) (q (q (q (q (w 0x9d403980390599 0x148c511804f0f5e 0xef416f807b0c82 0x514098803d0aba) (w 0x227c45488a50292 0xe645286a902f2 0x43c3d742df8d56 0x5141de80750ea2)) (q (w 0x1c6c37842fb8292 0xb1c06380b50652 0x1bc09182750372 0xbec1704275877a) (w 0x34446fe8a9b0496 0x22b413a87af04ca 0x22642f78a0704fa 0x22a44528153094a))) (q (q (w 0x5140a4803905be 0x15741de81790262 0x1dd465a4039807a 0x9d635a889e82f3) (w 0x11216fc74b0e39 0x343c04280d70a76 0x1d441d180a285c3 0x43c05587831276)) (q (w 0x28e0a283bd0152 0xbee29d864309a1 0x28c355891d12c1 0xef4197813105f6) (w 0x28e01e855d009e 0x1e6c170c36505c1 0x514054810f0146 0x2792051c3bd065e)))) (q (q (q (w 0x1d4434089b11536 0xf42ae80a3032e 0x2a408780ab0072 0x62c076832f028a) (w 0x281c02040a3877a 0x247449b42fb807a 0x18fc17d847712ca 0xb1c168827d0c82)) (q (w 0x4c4051826f0a46 0xd9401e832f0316 0x28e1de80a9021e 0x1ac06b847b0bc9) (w 0x5140b78831010a 0xef4054810f06ca 0xcf6654803c82df 0x210c57285c516ad))) (q (q (w 0x4c40c08e0901da 0x2a40878037067a 0xf42c28965077a 0xcf62c58583126e) (w 0xcf40cb8d531499 0x1e6a19ec583077a 0x65c2918d530ea2 0xd361de80a9021e)) (q (w 0xb1c13780c50f35 0x2a408783650ea2 0x2e040c0435d877a 0x189c5d786a10262) (w 0x126c1ae837d84fa 0x162c19e834d0082 0xdc01e83bd0146 0xef41be40a38072))))))) (q (q (q (q (q (q (w 0x162c01e80410936 0x25a219ec039006e 0x1c6c5ca434d9bfa 0x3141a6811516e6) (w 0xef4020849b067a 0xe40518037007a 0x115a020c58b0b0a 0xce40a4844d0826)) (q (w 0x93412282c7016a 0x19f46fe88e71356 0x28c1de8041032e 0x26c44f240418072) (w 0xa64122826d0cfa 0x51407680b5021e 0x1040c4818b19a6 0x1060518039077a))) (q (q (w 0x9141368dfd0f29 0x5140a480b5021e 0x19c44c740c5877a 0x3140c48583022b) (w 0x1061de80a30082 0x77438d8d530f29 0x9b414c810f018a 0x28741de80b5048a)) (q (w 0x2c7a020c0410462 0x10ea051c3b5133e 0x24cc18340c5876a 0x7761d18331016a) (w 0xcd40c484990755 0xc1e05a89330462 0xcc61da857b0a7d 0x6c14a8a4d1bf9)))) (q (q (q (w 0xe447089a2866b 0xb8426181ed00d6 0x214687807316f6 0x13c1de806f06ca) (w 0xf42ae826d1212 0x602170c98f1bfa 0x1bc682847702de 0x5be01e849b077a)) (q (w 0x16440c48131175d 0x37f4037804102de 0xef40b688fd131e 0xf424d855d0b2a) (w 0x1ae415d416f926e 0x18ac35b81ed07e6 0xd9413e819702de 0x263c1de8dfd149a))) (q (q (w 0x5be418826d00de 0x62c03584c51a1d 0x210c703808d059e 0x9b4122816f05c2) (w 0x1ae1de883100de 0x263c1de830b0669 0xe4470804082df 0x60442181131346)) (q (w 0x5146fe80751c12 0x263c01e83bd00d6 0x1ae0b7816d11fa 0xef403a83651c09) (w 0x7b6433898f1bfa 0x7b413588e10071 0xef401e89eb12ca 0x210c6fe823100ea))))) (q (q (q (q (w 0x5144c789e1074a 0x15520f6c86700d6 0x15042de818701da 0x210c03a89650b22) (w 0x8c40a289e1074a 0xef44c7806b1bfa 0x7b46e7803d0aba 0x2140e241ed90ce)) (q (w 0x5bc4c784770372 0x1bc1de826d048a 0x6e447089648373 0x260c35b80390082) (w 0x210c0b688fd007a 0x1bc1368245074a 0x5bc418806b077a 0x260a01cc86703da))) (q (q (w 0x242402783bd00e6 0x263c6fe803d0aba 0x2ac274898e8083 0x1ac2f7898280d7) (w 0xf42ae8041094a 0x2d5a020c11510ce 0x16140f98ae30b82 0x61c0c089371086)) (q (w 0x268c0a28cdf0bf6 0x1d41de82951062 0x1ae4b2898f1bfa 0x354c54d88351061) (w 0x263c1de8d1100d6 0xecc6a18a9a80d7 0x3a208ac98f077a 0x4544c7876d052a)))) (q (q (q (w 0x5be50c8b5681d3 0x20c40a28e091086 0x37f403a83bd01d2 0x454471806b131e) (w 0x10601c88670082 0x1142035c8670582 0x3a6421834f040e 0xcbc2c2816f12c9)) (q (w 0x3824209884301d2 0x1ac00d81450752 0x263c1de8dfd00ea 0x219c0b688fd11c6) (w 0xb0200dc0391112 0xef4020801b0766 0x2d4a00dc867131e 0xedc21889cb0f96))) (q (q (w 0x20745d28ae08073 0x8b4208401b8036 0x1b7a020c46908c6 0x1aa4442406b89f2) (w 0xa2466840e99112 0x5b60778816822b 0x7720b7cc5910d9 0x2a6c44641878b16)) (q (w 0x71605784288373 0xb120eec6b51109 0xe144d88c0f0212 0x1ed443c84a50bde) (w 0x5bc438837110ea 0x212407a803d0aba 0x221407481dd10fe 0xa6403982ce83db)))))) (q (q (q (q (q (w 0x3b42fd82cd0f16 0x26ac1c38825049a 0x13c3eb858b1686 0x1ec32085231446) (w 0x21c41b8888503da 0x15740b7888d077a 0x21fc42480f5007a 0x11b467641dd83ba)) (q (w 0x49c0cb8d530cfa 0xef40dc41ed877a 0xbea0dcc84903ba 0x28ec3c5813100e6) (w 0xef407483b31bfa 0x77444281ed009e 0xa5413e803d0aba 0x1ce44688490372))) (q (q (w 0x122c3f183731939 0x77635a887e8373 0xa3a039c07301ea 0x3d63118627063e) (w 0x9ae19083170899 0x192039c0731109 0x1d8c5a6870f0916 0x13ec25984810eba)) (q (w 0xacc344868d04a2 0xaee4fc831d0642 0x12bc5b787ed1985 0x58c109806512ee) (w 0x1c2c2e587710e6a 0x181405284db0ec2 0x2a8c0ec89f90576 0x220215dcad70172)))) (q (q (q (w 0x19e424c849b19ba 0x2dbc297864b096a 0x19449e887f1b52 0x1c2c3cf8c0f0ffe) (w 0x96469a816301e6 0x26ac4d886050e2e 0x2e455181d91776 0x1cc5f582bb15ae)) (q (w 0x21d41c9887302de 0x303c0ee40f38f6a 0x1ed40eecd3502c7 0x41c5b142c190ea) (w 0x1ce410986b510fe 0xaec4428da90582 0xc74159832110ea 0xe4c3da80f309b6))) (q (q (w 0x2a8c56b80b903b2 0x5bc039887317d6 0x1c240b186f68577 0x221443a82bb00ca) (w 0xc74159825117c6 0xe4c3da80f309b6 0x2a8c56b80b903b2 0x5bc439807317d6)) (q (w 0x18437b87788577 0x94415d848b17e2 0xc7419082b317c6 0x21d43da80f309b6) (w 0x2a8c0ec8beb0726 0x5bc4398ad70172 0x58c44240f380e6 0x11ec25b416382de))))) (q (q (q (q (w 0x1a3432c86210c36 0x83c0608da1002e 0x1d1438988410526 0x12ac0b186f7135a) (w 0xe4c36388750f6a 0x2b5c0ec88850552 0x2a8c15b831d181a 0x3cc15c8259049a)) (q (w 0x1cc074887317d6 0x156c212401782de 0x1bdc35787571116 0x2094243887f181e) (w 0x21d43da820f0406 0x58e5518ad703b2 0x21e40b181dd0c09 0x21d43da87ff002e))) (q (q (w 0x2b5c0ec88850726 0x2a8c15b831d181a 0x2fac07982b904b2 0x5e0b7807310e6) (w 0x5c0b1cc39101d 0xae4606831d04b2 0x2a8c0ec80f3056e 0x2fac43a87b515ae)) (q (w 0x27240b7887300e6 0x172c6408700802f 0x2a22039c5c71932 0x13dc25e40f38916) (w 0x2bc01c416f89f6 0x5c4464039832e 0x7760f38462802f 0x1dc18389b30315)))) (q (q (q (w 0x79e2a0858b0156 0x221435b89a910d9 0x2732149c01710de 0x4ec1cf42bb8d7e) (w 0xd5c15587131bb6 0xdec52542ab8e4e 0x9401682b48583 0x1b2c3668700858b)) (q (w 0x21d43da83c8859b 0x21b400b886f059f 0x2a1422a42e198b2 0xfc4439883d1b82) (w 0x77c36786d710e2 0x90c5048cd10d4a 0xe1464088eb047a 0xdbc35f88750f6a))) (q (q (w 0x40400b886f01d2 0x41c41280f70212 0xa4c2a78c5910da 0xbee2d985bb0b86) (w 0x12046ed8941024d 0x8f43b087290c36 0x19644758701110a 0x1a643658d7108f6)) (q (w 0x1b745bb86e1136e 0x212417d8385049a 0x1afc43a87b505c2 0x5c43780e906de) (w 0x21b408080f70212 0x376a170c29318b2 0x8f416682bd0e52 0x1ed43798d710dba))))))))) (q (q (q (q (q (q (q (q (w 0x424080836f10ea 0x21b435f829301ee 0x3a400b886f18b2 0x21e42c5818285f7) (w 0x33444a0806f0262 0x8ec11e8ddb0f16 0x23ac1c28729033e 0x1b3c36582cd10e2)) (q (w 0x89c2b381cb0d4a 0x153c2e185bb0b66 0x1afc43a87b50b56 0x21bc074836f01da) (w 0x1ffc07b8109002e 0xc1e08388250202 0x3204185c92d0901 0xbec5bb89b71ae2))) (q (q (w 0x21b4149810910ea 0xdbc183838518b2 0x316443682e10526 0xbee154801710de) (w 0x1e3405b8a5b0169 0x2c4c1e388731b82 0x1b3c43885e70f16 0x15141bc86a5074a)) (q (w 0x49c20981df0262 0x1ca44428a0919a2 0x1c0411d823d0486 0x26dc6b88c8111d6) (w 0xdbc35f88750f6a 0x42400b886f01d2 0x209408087ff01ee 0xdbc17d8385020e)))) (q (q (q (w 0x316443682e10526 0x2122074c01710de 0x5c43780e9059e 0x5e4468c5910da) (w 0x2342074c54f0d49 0x21fa149c1810262 0x198447b4017802e 0x1b3c20a83770db6)) (q (w 0xb862c482b6859f 0x1a4a17dc41d0739 0xa364a1828d0836 0x1bdc6798b691421) (w 0x1abc44243078f46 0xcbe20d8530862f 0x5a19ac6550ca5 0x221418b888b0d6a))) (q (q (w 0x8140fb835a802f 0x8cc0c542058d1e 0x15c42b443178b16 0xd361a88a80867b) (w 0xe12115c21b0455 0x1b6c443869d04b6 0xc74147435192aa 0xde62d6855286bb)) (q (w 0xdf60fe820f0e25 0xe3e237892d0905 0xe8e1f7840511c9 0x1f2a1d9cc2f11bd) (w 0xeee232846b086e 0x290a1edc405002d 0xf1c1dd87cd086a 0x103e3b386048777))))) (q (q (q (q (w 0x5a213c3ef1481 0xac40043ef87de 0x1462218c89f0853 0x1b0c4e689c30c26) (w 0x1ddc00b443b8512 0x2e4515838e888f 0x128453c84bb0052 0x14bc3ba878d0eca)) (q (w 0x11462df8c28871f 0xd3c44a87b90929 0x197c64d889a88af 0x349a22cc6450cce) (w 0x1074378878d0ce6 0x32ec6b889b70826 0x198c60f844d08aa 0x115c4568477869e))) (q (q (w 0x115e44988950f72 0x115423ccb6f1509 0x307c331834f12f6 0x162c28f8430890f) (w 0x1074015817a8863 0x2bc422684950d1e 0x307c331834f12f6 0x76c0eb8996892f)) (q (w 0x130611984688977 0x1a22261c6bb13a5 0x163441b44c58cc6 0x176417544c792ae) (w 0x13b42f142eb898e 0x9bc00b44c789ce 0x2054015895c8997 0x1b344ed87f4899b)))) (q (q (q (w 0x2062247ccbb091e 0x9a400b44e98056 0x13b62c5860884d3 0x339a277c5cf05d5) (w 0x46463144f98b9a 0xe842eb85290f36 0x4a408c879a8a1b 0x19041378c508a2b)) (q (w 0x13ec017830a84df 0x1b845bb8b350d96 0x1e32185c9b70dba 0x11040f745179902) (w 0x7ac6f045318bce 0x10f415f82f905e2 0xafe0f0817883d7 0x181201cc0390c5d))) (q (q (w 0x36245de8859068a 0x14fe1ab887a85e3 0x2a5a2a7c2c11881 0x6322b2c2c50582) (w 0x184c54b86dd0b86 0xaec1628c810d32 0xa2408a838701b6 0x1ea4404856986de)) (q (w 0x9fc5ff881f1002 0x20043d4880900e6 0x9fe5ff881f04fe 0xb141cb83150a31) (w 0x30fa0afc16102be 0x25820b0cc3317c6 0x1d640d443978d72 0x2ac44eb89868353)))))) (q (q (q (q (q (w 0x1ac44b045718d42 0x15c62b882ba8b13 0x2f4402e8be30875 0x16361aa8289051a) (w 0x1bdc38b82c5161d 0x103a2cac7650ed6 0x58424e81350686 0x18a44e18613009a)) (q (w 0x1afc4ad8bd10576 0x15c2207c28900ba 0x34d45b345718d5e 0x4d41a185b18c0a) (w 0x256c4e18c3301be 0xa2402e86bf081e 0x24943f985b584fe 0x16dc36c45718ae2))) (q (q (w 0x12f429586850f1a 0xd0c3d9843b0062 0x30cc06f815f02d6 0x1a64309861100c2) (w 0x1742078049026a 0x270c5e882bb0b4a 0x103e14486bf0b1a 0x40424184fb00d5)) (q (w 0x2d343b1873f04be 0x2b3425e82c50e06 0x1ae03080bf0186 0x2fe13f840f0ae1) (w 0x30e14481371385 0x1ac58080310875 0x95c06f80610d32 0x58418a8595093a)))) (q (q (q (w 0x4d415d86130b4a 0x2fc314895b0092 0x9fc35f8bd10186 0x1242da82891386) (w 0xa2435f89c317a2 0x5a035c27f0186 0x1c2205fc4051372 0x13dc17086690ebe)) (q (w 0xadc344868d017a 0x172c41f40c398ce 0xd5c2338605044a 0x30c2098339062a) (w 0x1ac0ae80bf121e 0x270c0ef804917a2 0xa2415d86110d42 0x229436a85a50d7e))) (q (q (w 0xd5406140bf8d66 0x229405f88f91372 0x1ac0ae86d50d66 0xaec30886a10512) (w 0x323c27e878c817f 0x106c36d8c9b0dba 0x77c02486bf17a2 0x184434c82891386)) (q (w 0x2fc4c285a50576 0xb541268bc481bf 0x22940b0c3ff162e 0x23e459f8569107e) (w 0x57405f898501be 0x12435f8bd100d6 0xaec34c82891386 0x9d205fc5a50826))))) (q (q (q (q (w 0x2d9c39680df8d6e 0x2fe05f82bb0d32 0x1afc06183150555 0x26a416083851372) (w 0x34d437b881b0d7e 0x26a41c282c1058a 0x2f44035815d017e 0x270c02485a50d7e)) (q (w 0x184c34c86a10512 0x284205fc2bb0c22 0x366c30040c384b2 0x9d6385860484af) (w 0x18a210ac215113d 0x9642a7427f8936 0xaae1b783851352 0x2f4258827505c1))) (q (q (w 0x106c1aa868d056e 0x27dc53b4275809a 0x26b4162802905ab 0xa61ab85a1083e) (w 0x2f8c33080bd1aa9 0xa601486890d1a 0x26b4162803105a9 0xadc1ab85a1083e)) (q (w 0x9fc09c8029056a 0x2f4405f88f511f2 0x9d402682bb0c26 0x1afc31489c303be) (w 0xa24035815d0b4a 0x22941e184c08053 0xb1401889f701be 0x1ac09c8d35135a)))) (q (q (q (w 0x184c5e88413017e 0xce415a80290576 0x270c0ef83570c0a 0x13415b83430b4a) (w 0x2f635f82890c52 0x406d89a904bd 0x1cac3a080bd1bb6 0xd5c4a883430c0a)) (q (w 0x1a8415a82b70696 0x77c02682bb0c26 0x169435f86291386 0x6035828902ba) (w 0x257450886b91141 0x12bc3468557055e 0xd5c6c540bd8962 0x14dc58482e081bf))) (q (q (w 0x1a2434686610962 0x13d463d425f81be 0x119a13ac6850a6e 0x19844a28c99120e) (w 0xb1450882750d0e 0x18445e8841300ca 0xd2c19c82330576 0x1c1c38b877d055e)) (q (w 0x2fc12f8343014a 0x18a4026806b02ba 0x1afc4e181df01be 0x2f213ac5a50512) (w 0x9d424d8ddb01b6 0x412f89510e56 0x1a7c02681df0052 0xaec31489c30d42))))))) (q (q (q (q (q (q (w 0x57414486bf0b4a 0x25ca000c0bf00d6 0x2edc2d240299ace 0x1ac05f82330672) (w 0xe8c4d588aa817b 0x405e840507fa 0x23fa05ec34b002e 0xd5415780bd1bce)) (q (w 0x2c2465f40bd8002 0x37c34684b105c2 0xa2435f80bd0c52 0x2f605f806b02ba) (w 0x1340ef81390b61 0x1afc5e886291386 0xd0c1ab82b50b4a 0xa2405e82b70052))) (q (q (w 0x3940c540018002 0x15ec2fa40298312 0x603580bf0002 0xdbc15582510709) (w 0x2f620a890080d7 0x211c0b0855b1159 0x104c6118289017a 0x1b3c5ef83771562)) (q (w 0x1bbc50c86bf0726 0x19cc1bb8ab10826 0x184c0af40bd8002 0x30f42a182390d4a) (w 0xa2435f882100ba 0x30ac37780010cea 0x2af40008673017a 0x10842098289073e)))) (q (q (q (w 0x1b3c5ef83771562 0x2ac202ec6bf0726 0x458d8377171a 0x63c1ee405d80ba) (w 0x205ec2e70cca 0xddc558841309d6 0x6d202ec05d08fe 0x1ca432b87870be2)) (q (w 0x2e742aa85450e56 0x1e4c33440bf95ca 0x87400b40e58dea 0x57e18180168273) (w 0x28220b0c1e31781 0x1120c7c31f0642 0x11616382c900f6 0x5a10ec2db002d))) (q (q (w 0x9d64be825f8fc2 0x9fe46081e302f1 0x18e4129825b1b21 0x2d52155c3851362) (w 0xd42157c129011e 0x94c0778d8511de 0xdbc1c28c9b070e 0xaae1b882aa856b)) (q (w 0xb3215dc4cf002d 0x5a164c667110e 0x2a5419f42d58676 0xb6e5588cff0262) (w 0x5a173c3fd002d 0xfdc00b43038812 0xcee2018016863f 0x5a19fc367002d))))) (q (q (q (q (w 0x9e400b435786ca 0x9de13b801684f3 0x5a133c267002d 0x9b400b426184c2) (w 0xd961f9801684db 0x10421b3c3f9002d 0xc3400b43a385ca 0xc161828016861b)) (q (w 0x5a1f9c66f002d 0x22c00b43f78cda 0x24604880168117 0x5a049c093002d) (w 0xb9413d43098612 0xd8e1b1801684f7 0x5a1fcc40d002d 0x23400b42dd85ba))) (q (q (w 0xd7e1af8016811b 0x5a179c2f3002d 0xb6400b43018602 0x216042801685b3) (w 0x5a043c087002d 0x132400b43fd93da 0x101652e80168807 0x5a204cabf002d)) (q (w 0x1be400b440d969e 0x10465ac8016881f 0x5a0dfc1bf002d 0x1d6c00b441f8e42) (w 0x12c628980168877 0x5a260c753002d 0xbf400b44c9924e 0x133e1728c3a85fb)))) (q (q (q (w 0x5a275c751002d 0x29c400b40118022 0x13de66c801689eb 0x5a289cd97002d) (w 0x7bc00b43a18742 0x14de5c5801683df 0x5a21cc439002d 0x29ac00b4545967a)) (q (w 0x15564bc80168a9f 0x5a2b4c923002d 0x1fc400b410f821e 0x109e21380168ae3) (w 0x5a2c6cd2f002d 0xc6400b45298a52 0x129e25380168633 0x5a1acc359002d))) (q (q (w 0xbe400b4105820a 0x16561728d0085f3 0x5a2d0c7e5002d 0x18ac00b43e987d2) (w 0x16c643b80168b4b 0x5a058c2e50161 0x318c00b448d891a 0x16de37680168b6b)) (q (w 0x5a2f2c8b5002d 0xcc00b44ad895a 0x17ce4ec80168067 0x102122c245002d) (w 0x328c00b404185ca 0x1436286801685cb 0x5a137c26f002d 0x7ac00b45318a62)))))) (q (q (q (q (q (w 0x7ae19685b4802f 0x202a196c4e911f1 0x177c67344e98c6a 0x13a22fac83f0ba2) (w 0x258200ac01d002a 0xac401432d865a 0x301a300c8b1117a 0x52305c37705fe)) (q (w 0x19444f74015803e 0x1ff45dc8868803f 0xac498460d90be 0xac4b34611901a) (w 0x9e43d34613903e 0x307c1a0848e8c2f 0xbea247c34715de 0x173417542fb8276))) (q (q (w 0xc7c5cc801485d7 0x95401988e6802b 0x206a019c38d1362 0xd4465d88870592) (w 0xd464c4841e8593 0x20aa20fc2430de5 0x1aa441f45cd94ca 0x10bc1af84628c33)) (q (w 0xee41ed84470f9a 0x111e357883e885f 0xe8c41183bb108d 0xe041b583d7138e) (w 0x208a310c54b06e2 0x269412f850f04a2 0x26ac367882f0f5a 0x186442189b10212)))) (q (q (q (w 0xdac39682330c42 0x21142a586cf06e2 0x209a1b5c5cd088e 0xdae1b5850f9296) (w 0xd5420e88b9056d 0xa245518dc115ae 0x3a22e6c5bb0056 0x303c4d486218ace)) (q (w 0x18a635d8c6506de 0x208c3148cab104d 0xac3fd87ad0b9a 0x1864421836b105a) (w 0x173636b85b30b86 0x13d42d2899f0351 0x34dc1da8a5f13aa 0x9220d4c43d104e))) (q (q (w 0x10f454d86f10666 0x24f46064333908e 0x2b5c1aa84d3031a 0x16ec0158aa30cb6) (w 0x303c2e18c650ace 0xef441185b30d76 0x1fec41787ad0666 0x20b430c88430056)) (q (w 0x173441481a906d6 0x20b4423802b0ff6 0x42431041a986d6 0x1aec1b8838701ee) (w 0x143c199c5b30b86 0x1eb436b81a91056 0x6a633186191086 0x25046ed803d1051))))) (q (q (q (q (w 0x34d4394823d1046 0xe1418582cd11d6 0x42434e86990d9a 0x303c36e86610cb6) (w 0x6a44a5882716ba 0x1fec35d882f0f5a 0x210c1b5882d0056 0x34d44af41a98c32)) (q (w 0x61c55a450f86aa 0x61e1da80a31a8a 0x17cc1e288110089 0xa2433988230f1e) (w 0x11dc313862304fa 0xb343b38ba3093a 0x1b6c42385c30d32 0x1aec41787ad0dc2))) (q (q (w 0x269441584ab0af6 0x1fec2ae81871052 0xdac41681a90056 0x211a022c6191086) (w 0x1aec16d84130de2 0x186442180010ce6 0x1160228826830f 0x61c41184971955)) (q (w 0x1fec2bd882f0f5a 0x61e1b5882d0056 0x640c380a11051 0x20b401587fb008a) (w 0x5e200cc82706d6 0x26dc0f085c30d96 0x2f3c5b986e10db6 0x1aec417883312c6)))) (q (q (q (w 0x11630c88430352 0x2a6c13e8df70985 0x6a44d286db1056 0xed442386191086) (w 0xdac416802b0ff6 0x378c56b40a1904e 0xa24197871306aa 0x11520c3c6bb0002)) (q (w 0xf144de81f3107a 0x2fec09881871046 0x1b2c17d877502f2 0x1b6c4db85c30d3a) (w 0x28441480450dc2 0x20bc3d680191076 0x20b401587fb0d76 0x6a430c884306d6))) (q (q (w 0x6a43704019904e 0x1a3a00cc0190b76 0x19042688527107a 0x114027858b00f6) (w 0x33446ed813b0aba 0x1aec322802b0ff6 0x208c41f8729136e 0xe1c084825d047a)) (q (w 0x170c16687411a6a 0x20bc33f8c0f0dc2 0x1b6c34e83850f5a 0x210c1b5882d0352) (w 0x79a027c0190c32 0x37f43d080450152 0x20a41de8d21007a 0xe1469a8823009e)))))))) (q (q (q (q (q (q (w 0x20ac2e1869d059a 0x303c4d286e10db6 0x6a400c8645108e 0x210c35d882f0f5a) (w 0x20b401587fb0c32 0xdcc1c2401986d6 0x111c422404584a2 0x50409f40198032)) (q (w 0x29f40eb821300ca 0xdec67f802b08a6 0x2f4c39b87270e12 0xa245f182b71562) (w 0x28636a82ea809f 0x21ea09dc5031059 0x205a0a0c9bf14da 0x8741cc418785fe))) (q (q (w 0xb420f80e88353 0x1b3c4d88371142e 0xdc2a5882b072a 0x303c3d6882f0cfe) (w 0x1a320f0c447108a 0x20f43c684550182 0x19e411e8a09083a 0xdbc5828dc10f0a)) (q (w 0x208c0f081ed1052 0x1e743a0867f0032 0x35c4380883f09c6 0x20bc3d689b71902) (w 0xd020f0c447108a 0x34d428782b3063a 0x784551835515ae 0x35c464087010e3a)))) (q (q (q (w 0x20bc3d68c0f136e 0x7860ae8447108a 0x35c464080630e01 0x20aa031cc0f136e) (w 0x20bc3d6855b0a06 0x7844168447108a 0x1b2c32d845a83cf 0x1bec0e981a885b7)) (q (w 0x8bc3e6882b06c6 0x16ec13a8a1712fa 0x211400c882f0f5a 0xdbc30c8843088e) (w 0x79c411800f1052 0x97a00cc1e1105a 0x208c00c82330cfe 0x1eb40f0882d03ce))) (q (q (w 0x211430c8843105e 0xac09d4019888e 0x1fec08089b11056 0x1cba00cc8470032) (w 0x2bc03d81c50ad6 0x26433c8d26815f 0x76439d879d0426 0x115432286ff09c6)) (q (w 0x26dc6b88c81089a 0x209a09dc663069e 0x6641f80190d6e 0x20e20d4c36304dd) (w 0x302a00cc0190d6a 0x181202fc09900be 0x12520f0c8610a8e 0x22c18641e7869e))))) (q (q (q (q (w 0x69405a801d05f2 0xf8c1f2821d034e 0x974003810c803b 0x6966c4878c8117) (w 0x9642b28c390a31 0x14408a841b04a2 0x1aec4d48b050512 0x2eec5e18162834f)) (q (w 0x58e4d5825904a2 0x126c2fc812d05c1 0xd544308bbf0ac2 0x38406d86bb15ae) (w 0x20fa070c6050e16 0x196418240198032 0x7c3a0881a825b 0x1b3c00380dd04ba))) (q (q (w 0x1c0a00fc02d134a 0x96c12987730326 0x26ac50b863919ca 0xc4c18a8a088327) (w 0x62117c18f0d12 0xc9c0c2422d845a 0x1ca137c58b062e 0x2c7c45689290fee)) (q (w 0x41c5ce42e19bd6 0xb86170898685d7 0xc9e1a5866316dd 0x2c6a082c33b0209) (w 0x22b4019832f8202 0x412019c019163e 0xcc41083b911e2 0x11fc58f88ad0032)))) (q (q (q (w 0xce46582e11202 0xacc18e8d3b06f9 0x11544dc8c0f1a9e 0x4161a382551546) (w 0x2c7c45688f11321 0x18c6f5436b965a 0x1a4021849112d2 0x22b449487f704f2)) (q (w 0x18121bdc087163e 0x11545518d3503b2 0x7bc47389ab1776 0xd5449487f701b2) (w 0x21820f7cb1f115a 0x26440ec8c81025e 0x2eec1fc84551546 0x1e541d088e70356))) (q (q (w 0x88c043837b03de 0x1fdc05b80ab0152 0xd540ae80191252 0xa7c16c824a8157) (w 0x2184070817e825f 0x2eec4d58aa303b2 0x1b3c3e986a481c3 0x2644330865b0c3e)) (q (w 0x1abc6d082b70d1a 0x38464780b90182 0x2a8c0ec89290fee 0x26c41b8835508aa) (w 0xdc4d5825104b2 0x25a2070cb1f115a 0x22e40c189770aea 0xebc13e82b700ae)))))) (q (q (q (q (q (w 0x52422e80e112ea 0x24a43fb812f016a 0x76420980ab02ba 0x2eec1aa84551546) (w 0x2c7c45689ab049a 0x2a5c2ad8dea8157 0x944055879501b2 0x1fdc4d589b104b2)) (q (w 0x2c7c456815d1252 0xc7c1d0842a8157 0x2a8c20980ab11ce 0x18c4b440ab8032) (w 0x1abc246899101b3 0x2c7c45689290fee 0x15e2070c2790552 0x22b449487f70ab6))) (q (q (w 0x2ac07088e7163e 0x26440318969023e 0x263c22a81f30d5e 0x22b422489290fee) (w 0x1aa400c8355163e 0xb84465836b130e 0xac2bc40ab8066 0xcc0558821130e)) (q (w 0x61403a88fa8067 0x1f5a055c7a10316 0x15742c5807b0e4a 0xccc2bc40e185a6) (w 0x1fdc25285ef0dba 0x2c7c45682d30aba 0x263c46589870d9e 0xcc43589911666)))) (q (q (q (w 0x89c5ed8018825f 0x4bc0a981c112d2 0x21ac1de8371130e 0x2c7c45688cb0066) (w 0x54e69080aa825f 0xcc43583bd0b16 0x3b409788e71196 0x6ae2eb8018830b)) (q (w 0x54e1de858502a5 0x2dcc6b889b7057d 0x28040a98969179e 0x239c49481ed0936) (w 0x61449d80ed025e 0xcc435899105a6 0x2c7c45680371196 0x27c416f412f930e))) (q (q (w 0x7b424d8a0101ea 0x1b6c47384fd130e 0x1a74350837306e2 0x24a449d838716ba) (w 0x21ac1698991006e 0x2c7c45688cb0066 0x38446540f5825e 0x261c019886b01ea)) (q (w 0x1f640b88aa681eb 0x1fdc35a89690cfe 0x208424580331252 0x2c7c456899101ea) (w 0xc5426d40f5930e 0x30bc6578a3d0362 0x2cb407a412f81f2 0x132c1ab843a81eb))))) (q (q (q (w 0x196400c89870806 0x19145a1867f11ce 0x264458c8969125e 0xcc43580f5165a) (w 0x22b449487f71196 0x35e461e4033963e 0x36246e08c451902 0x239a07ac0331936)) (q (w 0x1b8450b86630272 0x7c2dd810c8273 0x149438f88e7155e 0x17042df80190dea) (w 0x24041e38c810272 0xaa40ae892901ea 0xe1c1c2802d1936 0x2c7c456803306de))) (w 0x1f88fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(2,66498742336049359281397801),(6,14942159955973048942596),(7,106115154387097),(8,4219248810406530738278445800792108),(10,61662227405353549721772076),(11,77075920915982725516959788),(12,1277980),(13,136351723749416),(14,584365129455949222403034472492),(15,139649319379041),(16,120960239009888),(20,7969822190145161552008),(21,5704785945),(25,2080822),(26,62870636617056572025176197),(27,974901),(28,7416460413526674317414),(29,116561655931021),(30,100616656592982),(31,9298023770802817933340),(32,5111645122406224552872423432388653),(34,3557105699),(39,164713781124348191151046815471914577002502),(40,2435262985793991778310),(41,130857454583910),(42,127556637737062),(44,1744467986620241946654752729407504),(46,544992183720534057),(47,88859811206258743922991121),(49,4612068860683155218438),(50,9740205143287027277828),(51,9740205152083120300036),(53,2393537278866959599635870523785222),(54,20272937941218944191049868701333684247),(57,4611983285142604193798),(62,900812294115631236),(63,8117414157133615890445),(64,544987237797503046),(65,119860458881048),(66,79724056453164),(67,86321394720812),(68,14610384314612012646466),(69,48522419999187263481891788723312566276),(70,86321126219820),(72,112709405286444),(73,112710479093804),(74,61026049794084),(75,4501537032622934810643),(77,118210989703264),(80,139103052759068),(81,100617461948569),(82,1751925545827958790),(83,130857454321766),(85,534845714311278601930317922400),(86,128108474212454),(87,65289927264458114644082790),(88,97318054649901),(89,103366643687583),(90,11678236816),(94,1360493837835955270079763040977488186601160708),(95,1967621538212811443480300559171590),(97,247727119315140613),(98,7969817698090406297748),(105,120960775757920),(108,76774611528002446305861638),(111,60475891130377),(112,8449514109900732702816),(114,37480722275692616723480620),(115,855787295843983507),(116,36876591371251481760382997),(120,118780098020886115820675078),(121,17613609714419524760906453405908647940),(125,3579055706600542281753),(127,382828510462550021),(130,240186059730293565045910872070),(133,114912388055181),(135,55617339971801877559967788),(138,463901001746030614),(139,247727119315181573),(147,128108473950310),(150,6936768498718703722540),(151,19647037055804409567641606),(157,309515840565989007611914321944),(158,10256632915856673923090),(159,10256777031044749778962),(160,1137470048974108833401286815145516759265705990),(161,55616491376532992417751176),(165,534855083523274103454310801556),(167,2454426603986774954110712390328342),(168,8154023897059201384501),(170,69218567076679453313663109),(171,68725181620269),(172,982944340424173133789904551940),(173,963870386419851410),(175,6936768498718703976492),(176,52230493741087),(177,19949674366112481449025542),(182,10967246628987793886212243917952385028),(183,59928551694344),(186,1764733062343260568157081175195652),(187,2398315445104255746056),(188,32040076422541273087885342),(189,237708969987889299084955287558),(191,16118228248875984687684932382610309126),(195,16118755594000350341136228266096590852),(198,2535563669437265172788473585778692),(199,61026586763311),(200,869298094726267024),(201,170158797678732700716189392381754069975046),(203,100616656707686),(210,2150175605558333572413411970760710),(211,20106662732429904974015732619615109126),(212,8449514115398290841644),(213,121510329843740),(215,4612230990270546010167),(216,34636696854548),(217,436879402505281556),(218,53332622934033),(219,8080435104440829116518),(220,163424407639797053169464451076),(221,14647012061240264728582),(223,435803255473469442647319289900),(224,60755311598650549368684640),(225,140203706032315),(226,968384432145981542),(233,140203772993638),(234,549474892626935839),(238,7121298999747529728151),(240,15952074719688379956625144532881768454),(243,4612064357084333187078),(244,495233748711197223085636001940),(245,66497856896835771314626604),(253,60478038867985),(256,16040583271),(258,17946545534917669292305831405145006086),(260,1459208065542299669),(266,14227767348),(269,88521357631584),(270,102816082649132),(271,729669461565677652),(272,7121298999747328417888),(275,88521223381088),(277,95668317429856),(278,106113677393948),(279,59377319321647),(280,88520954880096),(281,106113677860960),(282,106114550341728),(283,166075409397390752057010317171359576276996),(284,68725584338964),(290,55617339998826774261727276),(291,46732935602205),(292,16040444007),(299,12913157748044910034974),(303,477895938183556624260329283628),(304,92919806844972),(307,99516876611628),(308,125905155678252),(309,7449616431),(310,92919806599212),(311,497710233400323798384554180704),(314,32071053521712708533785545637638848518),(315,99516876365868),(317,8412471993069535789101),(319,144295676237479092024951573615214206320646),(320,118210990497894),(321,8560181062994285076582),(323,1338767789881998520019520950681604),(325,9999704117),(326,56629211357231),(327,10846928735012546469922),(328,10847144907794660253730),(329,455610297135174820400791478325),(331,92919941062758),(333,96218610196582),(334,100617059360870),(336,164713615153442403996075804781166853144580),(337,972895730502123622),(338,1031442525658071142),(339,3984915597021027868714),(341,37781367098916409463480326),(342,1044953324540182630),(343,7859236316688711655557),(344,8031997630778247288877060356022278),(346,309514328707688668331512111110),(349,8707705475438841454636),(350,1349335295303109360193269401199977921891057668),(352,531454995149791251),(353,4381418948600595886251992049705010),(354,22542538678277),(356,2535541388027346317029143402823684),(357,70125113921492577663877265),(358,1783494180170465346),(359,4611983291740882132998),(361,824251650809790550),(362,869297544567660588),(365,68726658179157),(366,102815814148140),(370,8744788135111842758700),(371,106115557138476),(373,436899197338689565),(374,34636696854536),(375,36573585135081780534747209),(376,1783478783115223046),(377,97318255829036),(378,309514329408714482728107671558),(379,4464535452037144829977),(380,97318121750572),(381,4353823450300854714399),(382,71636086706040582014279724),(383,53332488216599),(384,130304007315500),(385,103915996815404),(386,8707709976289287110700),(387,973048679308403792887886921734),(388,8707709976289286914092),(389,563000536661033026),(390,8707709976288884260908),(392,302077319260012413655057637382),(395,60755643707594021924831328),(396,5030515483991691649145728937426988),(399,103916399468588),(402,1148520721599021159),(403,563003284634574889),(406,125358554218648),(407,139641533702165),(408,7932924209942987178080),(410,531485786106380338),(411,1026937273473998869),(413,106115556941868),(414,118211795402848),(415,106114751537196),(416,15089873537195483340806),(420,138554371768539),(422,59380137828369),(424,7121285486197787639852),(425,119989282180496616283414534),(427,97318121644076),(428,8707894634869057962028),(429,158471136067117589551607054342),(430,10846969271807239315490),(431,106114751782956),(432,990909026748538976),(433,106114751733804),(434,103916399665196),(435,139100906020908),(438,237704134542932819841810399256),(444,436899197338927172),(446,14462684238689358585862),(447,70125667499472762308059189),(453,382835108740366361),(455,1393940871581362987098924235152798838513975302),(459,15302303828),(464,102815277228076),(465,9298010295745849294893),(466,95668317429913),(469,680108420758151238),(473,1026922973178863641),(477,1148524020469407897),(484,37782068106717507866664966),(488,41210773863784427099555458809297305736),(492,35737819283503),(493,139101174472748),(496,455615435660289574526656888980),(500,981888085410471980),(501,529896369865607174181993488409),(503,106115557187628),(505,139104127393836),(507,130307497500716),(508,139100905775148),(510,69218419556781605782618156),(512,8560181062994285052006),(513,842273746169495596),(514,846779546565206060),(516,71334187369106840199864364),(517,12080578612),(518,66497856761725583470239788),(519,58336906543589930118029356),(520,56826413396897592673140780),(527,245132076678022578625117732868),(529,69218936178212807294337126),(531,106115422871596),(532,810731501515186228),(535,1139516820878991404),(536,8006792250477536354356),(540,8449514095606007636012),(552,68727664812109),(555,7084360440960562659373),(556,309514329408714489326117167110),(557,563017030879158357),(559,1071984269093052518),(566,8449369985366539518054),(569,64877025058838),(572,2190680990948923155772052043137030),(576,1459208065542299652),(577,1459212463857246212),(579,2535481959651868816607225837715462),(581,3556974611),(583,309514328707733705427297574918),(585,1026937276964864197),(586,37782031213234857670189062),(591,179227241021511),(592,179227241136199),(593,1031433177661751398),(594,14362935495),(595,842266049990410284),(596,118210990096486),(598,9408681737044121247788),(600,8154384221869138329644),(604,4362280977),(605,391847256132952095),(608,106114751643692),(610,68726859104301),(611,76170481051454408871673953),(612,58337681405923516726059052),(613,125905424130092),(614,963886878691082305),(615,11476983853),(617,531481387455733807),(618,7822122132361160572949),(620,252565762612883706233334513673),(621,19042721724462630468452358),(625,1824016129241743426),(626,12819243169),(627,112710814679172),(628,729666712316706881),(629,6789163018731337588780),(630,990902429678772320),(631,995381837633945628),(632,9297978736455878959163),(634,855787295844098092),(635,76774906955182486582362156),(636,1139536064883032160),(639,869299193969549478),(640,663550369827195340507324743684),(641,17114341563),(643,14610114067294798987270),(644,69217792367483099657945190),(646,4624929195871945994971649441267756),(649,1044961021389742124),(650,1026937823901753493),(651,309512213456488759951251079174),(653,1044961022464073892),(654,127554489729095),(655,119311307448416),(656,1071974370401108070),(657,8449433037409784758374),(660,66498779238544706290884652),(664,5172479970909649515673737965494316),(666,59380137795601),(667,55616823449457014810411052),(668,114912723607648),(669,114912455172192),(670,131403519107230),(671,1298195546661716581617126145720326),(674,71333560125761289786007596),(675,14647012061240868675590),(679,36558070225395202000857491628972736556),(682,56826413392393993112879148),(684,9408681751338846199955),(685,37782068106719706889920518),(692,41875002483513201282304692350532755500),(694,7933005282983690838118),(695,562997787881611289),(696,66499000599488434212601900),(699,119311441666144),(700,17047527508),(701,119311441272928),(704,136903762026592),(705,136903761535072),(706,119311307055200),(708,16980410452),(709,119310501748832),(710,855786744074944556),(711,64382421166437909448949856),(712,9150562459341049888865),(713,1071982616738316390),(714,954868679756357677),(715,131407545114697),(720,986392784549421100),(721,309517956370640773950334025734),(722,6936804533562298638380),(728,5172479970607750142695804425633836),(730,66498963701480193887723564),(731,4462655056206437819338353069948972),(739,8389238813),(741,14647012061240600272902),(743,121510732996704),(746,16980033590),(747,121510330343520),(748,139103053652064),(749,121509793472608),(750,1967557159286619224573112345477124),(753,9298154428528259072097),(754,7121285486749086908460),(755,855787295844049043),(756,563000534513328169),(757,35666890761363059643064389),(759,1031433178601300070),(760,1576312102422495262),(762,125359158370332),(765,77075773269958246540673171),(768,954868686333870134),(770,1783450743219552262),(771,9297888682611179692156),(772,120960775880800),(773,4353868501140803870751),(774,623986463529971650451793682472),(775,7969862727489610219665),(776,954873082366459969),(777,1135023664531472449),(778,1819512530419867682),(779,69218825335607781858377772),(782,136900070490244),(790,16040927399),(791,855785096552456294),(792,855784545856962662),(793,60755311598653848641806438),(795,19949674366112481717460998),(797,2535563673064669820937465579765785),(798,309517653253692608561742585862),(802,68726725288021),(803,106115691405456),(811,1805968741356404742),(828,1648378493627318318),(829,855784545856987280),(831,4612068860683155251206),(840,117655663714311),(842,79791797634489647120973828),(843,3763460089245669244944),(873,15053101678127867445306),(889,163421384845592134983488684036),(890,1751958535203815490),(891,14499438098204019703812),(894,14794586003383372529668),(895,1806001730732261442),(896,1783483732595408962),(897,15089733908562725355524),(898,68725181423645),(901,3252489),(902,3318025),(905,1765436344710070278),(906,140200551866512),(908,3186987),(913,3252501),(916,3252503),(918,68727664812117),(919,70125667436400930001584260),(921,3350811),(926,3350817),(928,3252517),(931,3252519),(934,3187007),(938,3219781),(940,986391133604241540),(944,3252549),(947,3252551),(948,2875719),(951,414377898519330841),(952,14647012061240600199174),(953,262472305979671137239836409884),(954,1769972933713297474),(959,855785096552456355),(966,262470491963644309505084358662),(968,46733204037657),(970,139648849559684),(973,125355198398596),(976,95668317397088),(977,50583239565331),(979,954852191243370580),(981,2393487760056462351299445629517828),(983,810737003167514676),(985,237703832053155936910962720774),(987,17114341520),(989,4353854987593880887321),(993,623986463972738575007717531733),(995,97318457319579),(997,106114751733918),(998,106114550341785),(1002,463922444504809545),(1004,46732801359897),(1006,119860459126838),(1013,3557007379),(1018,2150175605558333572413412574887942),(1020,155997976366797866049051164678),(1029,729666712316706840),(1031,1338770269389075937576639440928772),(1032,8449514108801221181593),(1035,163424709428498568361369796612),(1037,14610384323408709820482),(1048,1116981777828708472),(1054,309512213456488770397886726150),(1066,1134996176338190460),(1069,119860459012136),(1074,8707894637617837539461),(1089,25993897577256564964868112),(1099,119860996178004),(1102,563003285439717393),(1105,16118228248874171040719107805424009222),(1107,534845411969048621400455708724),(1117,119860459110452),(1128,34088551882774),(1130,14610114065644726198278),(1131,1139532214243139642),(1134,14462540113055049785350),(1136,436896998315434013),(1137,12483231802),(1141,262470491963644302907209203716),(1144,68723033874473),(1147,309507981847180732473360662534),(1157,855784545856987238),(1159,29140078370854),(1162,2150158270166174178968100162125830),(1163,1148521271623344298),(1165,14647012061241271173124),(1167,68724845813801),(1173,37781736065329679256756230),(1175,68725986992187),(1177,905319193217540233),(1182,29016544167688114276597769),(1183,53330676531225),(1186,262470491963644311155090112518),(1188,1783494177620246573),(1190,64877494984711),(1193,136354073247864),(1195,138553096503420),(1196,29318886388635601662541830),(1199,29016617963676006952960024),(1207,869298094726135952),(1211,240186059730293568344982626310),(1213,4611983291740613484550),(1214,37782068106716408153743366),(1215,37781367125933608912781337),(1225,4362584109),(1226,35738087776301),(1227,423386197889835030),(1230,391858252256043033),(1232,968391031363125350),(1234,8389492795),(1235,59243416382305122873606277),(1236,3691421716),(1237,3959857188),(1238,14647012050793696116740),(1240,3959857172),(1242,12027736550504988745796),(1243,8389353557),(1244,29140413947945),(1245,995412076418302036),(1247,3763523139640452431888),(1250,7933005275835791097952),(1251,32439150157865),(1252,17114341559),(1255,824252201639903395),(1256,95668317438089),(1258,855784546662293651),(1262,116560715481153),(1263,2435262984144724336646),(1265,1026909235994951744),(1267,70125113998057619821215897),(1268,4612217497064990793783),(1271,549471593689333786),(1275,47834460618772),(1277,60755311598652749063069798),(1279,828762947555868816),(1281,7822320263809011974215),(1283,4464575984432985718806),(1284,34088551882790),(1286,118761685852262),(1288,30240126828564),(1291,8389361723),(1292,68725181472797),(1296,8412530542063110160412),(1298,116558433640501),(1299,117659959255191),(1302,8560118009301034098824),(1307,1148521271623278762),(1308,50583374045252),(1309,1148520721666203798),(1328,549474892626976794),(1334,436889300727308313),(1335,8389361715),(1341,531476438915391510),(1345,35738289020969),(1346,2190737936190730283264697402851334),(1353,118761685508249),(1357,1148520721666203814),(1359,10773146265066383122436),(1361,4362584105),(1365,64874877435911),(1367,8389091373),(1371,53331213467656),(1372,328785314464317460),(1373,12483649703),(1374,531457195314110505),(1378,125355600388158),(1382,328785314934104084),(1383,1677885447),(1384,3579051196402905620505),(1385,101167351193639),(1387,4362412064),(1388,3579096243393221804052),(1393,53332488560672),(1394,50583374045204),(1399,35737148137504),(1400,4362444832),(1401,70126146975193350909665413),(1404,391847256133091353),(1405,864793387331919892),(1408,53331213451272),(1410,3691421732),(1411,563009333223923732),(1413,163421384845601143832010866692),(1416,139102986403949),(1418,382835107532316680),(1420,2080981),(1423,2080949),(1425,2072696),(1426,35738087776288),(1427,436889300727308305),(1430,2081021),(1431,29140413816857),(1434,68725651447828),(1440,68725986779165),(1441,53332018634781),(1442,9297974253752610160668),(1445,391843405828882440),(1446,14351864145614343290884),(1453,17114292407),(1454,68725651185684),(1459,1015860),(1461,16039903280),(1465,531472590490353686),(1466,8389361709),(1467,68725651447876),(1469,62870636635070971071570060),(1472,9999654962),(1474,7969822190145161560087),(1480,30240126902313),(1484,986392784616775837),(1486,53332421550100),(1487,7822230220408129495172),(1488,680108418610380838),(1489,118761685459091),(1493,67078128689202),(1494,414379000178581529),(1501,35738087710761),(1502,53330676506655),(1503,531472589483319315),(1505,35738087579673),(1507,5704802324),(1509,463904850171043881),(1513,14499438109751106387972),(1514,1787970838340345860),(1520,60479649423377),(1522,855785096552423587),(1526,819754096349077556),(1527,53330676416537),(1528,53330676359193),(1529,16980017204),(1531,35738289037351),(1532,1139515171880034461),(1533,544987237797502998),(1535,16979787800),(1536,16980279380),(1537,2080888),(1540,90712930852872),(1541,88859811120687052333850632),(1543,5704687635),(1548,247724370804678691),(1550,16979918888),(1551,35737819275309),(1553,100063477383175),(1554,6174711875),(1557,68727664713805),(1560,4501537023824492797987),(1561,328789163828887577),(1562,436879402505281544),(1570,53330676473887),(1572,1135009372893569078),(1574,43984693362735),(1578,531457195313979417),(1579,119860459159610),(1582,13503494099596355174446),(1586,5704687621),(1587,60479649685552),(1590,531476438915391558),(1591,238717171549937672),(1592,495449291700437025),(1593,53332622778400),(1599,10256632915856673923093),(1600,1024107),(1605,14647012061240264695814),(1606,2150175607069896720337866078683142),(1607,53330676359185),(1608,46732935602201),(1612,8389353501),(1613,8389402715),(1616,68726725288027),(1619,19607877717934596599143690807701348358),(1622,102266795630643),(1623,35738288889881),(1625,3209981194294838632456),(1628,563003285439946777),(1629,8389484589),(1630,55616823422429918951276689),(1631,12396707466273219805200),(1632,11274821639),(1634,7247896585),(1640,30240126844950),(1641,65288746528717261757423752),(1643,4362313745),(1645,563003283292266521),(1647,64382716314359581811826824),(1650,562982392571469850),(1651,15302607052),(1652,855785096552505507),(1653,954846687443263509),(1661,68727463485525),(1665,125356808839291),(1667,68727664713757),(1669,125356808839260),(1673,8254824468),(1674,68726725287965),(1675,20771641845889528602164894616936194064),(1677,14647012061240600240134),(1680,842274297670394025),(1690,119988322805682997972582406),(1696,436871705521209361),(1698,968378385771700377),(1703,46732801318917),(1705,828762947891437715),(1714,810740296265924657),(1717,1459208065542299657),(1720,8389304397),(1721,1482872),(1722,3579060210200169652249),(1723,66800973817955370804969525),(1724,8389402701),(1725,981896881436475563),(1732,6510092305),(1734,109406306467848),(1738,121510330343571),(1747,53330676391961),(1750,108307264643080),(1760,4362526767),(1761,16711843924),(1762,1026937266830196761),(1763,16711974996),(1766,102266795630628),(1768,17114292399),(1771,59928820064288),(1773,688330328327437770552456183826),(1775,68725986664477),(1776,1148520721598955670),(1778,17113292845),(1779,16980115520),(1780,15302566012),(1781,17047527548),(1782,9408807857626910466201),(1790,1148518521636069520),(1798,8389492787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe146228dc11145 0x1d414940f586de 0x43623084130c8e 0x62057c57d015d) (w 0x25ec48041398742 0x1fdc11382330032 0x264400f80331252 0x16ac1854153965a)) (q (w 0x19fc00c80ed09ee 0x24a43fb8705070e 0x2c7c456803306de 0x616244856c82e3) (w 0x239c35a817112d1 0x26440198929035e 0xc5a0b8c153165a 0x5c448083c71702))) (q (q (w 0x7c019836f1276 0x25a20b8cb1f115a 0x1bcc27b80f70bae 0x8f44738019090e) (w 0x33444ef897b083a 0x4c40168901073a 0x62c0c18385078e 0x1fdc0b8838701da)) (q (w 0xcc1b780371252 0x2c7c456801f02ba 0xaa40a98b2d1322 0x11540608c5c82e3) (w 0x20f43c682bd0f3a 0x35c46e0823d09c6 0x1bcc17d8c81136e 0x42407b8b051202)))) (q (q (q (w 0x25a44ba82750cfe 0x16142bd83871276 0xdc49487f70b16 0x22b400f803306de) (w 0x54c5968991163e 0xc7c2f3401f8552 0x8ec47384130f2a 0x6437989df00a2)) (q (w 0x19fc08380f71202 0xaa449487f704ea 0xdbc1c38385005a 0x15e458f88ad0066) (w 0x54c00f817100de 0x7e4c38b2d1322 0x24a43fb8b1901b1 0x2c7c456801f10d6))) (q (q (w 0x2f8200fc9871bd6 0x3063cc86050cf2 0x208458f832f1159 0x331458a401f803e) (w 0x7c1c340d98416 0xcc58f88ad06de 0xce2bb837e803f 0x234200fc01f1805)) (q (w 0xcec00c415383ae 0x15a20ebc24702e3 0x47c00c41ed8252 0x7be19180b4823f) (w 0x7a113c2270031 0x36540f5424b9476 0x4ae095801883d7 0x2fb201fc03f10a1))))) (q (q (q (q (w 0xfc47e4275806e 0x223c22b88aa807f 0x23e047815484f3 0x55617c826d02bd) (w 0xca414fc6e9003d 0xafe375801e857b 0xb664558c6f10d1 0x23fa16fc1ad09dd)) (q (w 0x23ca170c8931aee 0x224c47487c50cfe 0x1ea4404867e8647 0x133447a4329903e) (w 0xcce4ee88f2865f 0x217219dc61111d9 0x2a4a1b5c8510056 0x15ec0a5437b8af6))) (q (q (w 0x4dc45e414b8f42 0x184c47f437f92ba 0xa7614e80a6872b 0x620e9c1d3003d) (w 0xb7c00c43998ba2 0xee62e9801885bf 0x56a215c1450f35 0x13440c480290502)) (q (w 0x56e054853b00ee 0x1de03b82310315 0x1da0e8c1d10031 0x10f400f40778b16) (w 0xa061a482ba8463 0x1eda15dcb990031 0x23e43588337081a 0x3b42b888df13be)))) (q (q (q (w 0x1acc452836f070e 0xfe41f98ce70ba6 0x5ea1a4c7e71232 0x107448f897b12fe) (w 0x2464577844d183e 0x123c4c283470fce 0x10ee3f38919130a 0x10ec36a8b9116cd)) (q (w 0x111e2ec84f88877 0x1b9222bc2471149 0x644dc83f90692 0x111c452836f08ae) (w 0x75a1a4c01f12c2 0x75e1b7838504aa 0x7a0e1c1c3003d 0x37b4461445d8a06))) (q (q (w 0x1afc452801f12da 0x7a23bc0370d7a 0x269446f43bb8776 0x198c6ef801907e2) (w 0x170459a447f8776 0xbc5ea448792c2 0x32046bc8089091b 0x1512044c5bb16ee)) (q (w 0x2464188448f85f2 0x195a188c6cf0fce 0xf740ca87310972 0x10641b88007047e) (w 0x3bc4d84007882e 0x18da003c0070de6 0xe1a077c7e71232 0x1c248c37101fa)))))) (q (q (q (q (q (w 0x1b3c3f3891901de 0x1e18889ab035a 0x1a941ee824301e5 0x1b742cf859d0922) (w 0x1b3c01b87e71232 0x3bc20b84e106e2 0x1432077c3111356 0x7cc0ff8019063e)) (q (w 0xd545f888f108aa 0x574224832d0b32 0x1e6a079c0ef11be 0x14342da821b091e) (w 0x641d0831f0a2a 0x1b7464d8c990b56 0x166436d86590cc6 0x237c07988630d9a))) (q (q (w 0x574224832d01de 0xc746198cbe81df 0x346c3bd88d504d6 0xd545518ad71982) (w 0xdaa079c4b90552 0x3bc07984490d6a 0x1cfa188c4dd1936 0x8fc12e82d70e32)) (q (w 0x26c41ee841701fa 0x167c27083711356 0x3cc36d86630dba 0xb5e26e8c9b0d9a) (w 0x274555874d0849 0x90c12e86f30e7e 0x123e01b86a5070a 0x1d345a6809d0849)))) (q (q (q (w 0x125e35a87da8923 0x1a0c34286251369 0x1dac22a856100ce 0x1c0c0fc81df05da) (w 0x1d742418497101e 0xdbc0dc84910e0e 0x3f424786a106e6 0x122c01b84b90056)) (q (w 0x26a456787f880cf 0x167425c84d700ce 0x1b6c33186dd0b36 0x326c36680ef01e6) (w 0x22f2033c2d709ba 0xc7431286b50c62 0x104c188806704d6 0x4c435089a90056))) (q (q (w 0xdcc379802702ce 0x122c64d80f3070e 0x137436d8663159e 0xdc36680ef071a) (w 0xa3c31286968373 0x220c25e87470abe 0xd14341868511aa 0x59c0fc81b9089a)) (q (w 0x1bcc013803102d6 0x26a456786a106e6 0x167425c8387071a 0x198c24586dd0b36) (w 0x1b3401b80f30db6 0x30c20b3c4dd1936 0x23544078c8b1236 0x1134227834503f2))))) (q (q (q (q (w 0x3f42ce84b909ba 0x3bc36e8167092e 0x6e601586cd006e 0x2364135c31f0b6d) (w 0x19c187822b0d6a 0x59c07681b905ae 0x1b742d586db0cc6 0x326c64c801901de)) (q (w 0x2442033c6cd0056 0xdc45d540ef88e6 0x10220b3c0370d9e 0x7a0dcc015063e) (w 0x43c3d3428f8dce 0x354c054807509d6 0x2a61de81971bfa 0x1e9a16bc21d146d))) (q (q (w 0xbb621c84ad0742 0x1252187c3f50031 0x24343ed84490b2a 0xc464b086af12ce) (w 0x2d404780cd0619 0x66c3d3809107ee 0x163416b85e7112e 0x641d0831f0b42)) (q (w 0x2364126841301da 0x2c1402889a912f6 0x7c48687db13be 0x259c35b889f0622) (w 0x1022048c9610d5e 0x1e9c1fb808f019a 0x168420185e7112e 0x23e21e83a1063e)))) (q (q (q (w 0x1cc1fac0a910b9 0xe0c047801909aa 0x93448687db01da 0x9c0188d8c8807) (w 0x1f6c42e86f30bde 0x153c4094027921a 0x8dc00c8067063e 0x1984013807304b2)) (q (w 0xdcc1ba85ab0db6 0x100c1c38b5d0d3a 0x3204188890d0fb6 0x1abc4b386b7113e) (w 0x24445e843d12c2 0x179c30b4027803e 0x10f41d0831f011e 0x1cc1fa8cea8063))) (q (q (w 0xe3407680310032 0x7c48687db004e 0x259c35b889f0622 0x24445e89610d5e) (w 0x9e49884490666 0x2174054812f1025 0x25ec03988bd19ae 0x227c00f890d0fb6)) (q (w 0x258435789670d6e 0x166444b408f8622 0x198430d8773090a 0x345a048c24d0cb2) (w 0x24fc5f7863b068a 0x2774176881317e2 0x7c4868d891936 0x23c00c80270622))))))) (q (q (q (q (q (q (w 0x259435b889f1902 0x258435789671b86 0x14c443287a68153 0x2d7437080ed0cb2) (w 0x4be265831f0742 0x19840768d130db5 0x4bc2d5877304d6 0x8ac03380f310ba)) (q (w 0xc7c17682d71026 0x9c188801f121a 0x227c640808f0032 0x258435789670d6e) (w 0x2444d240678152 0x19c46c89ab142e 0x2b40478c810152 0x1adc4b3889f004e))) (q (q (w 0x9e4b0890d0d5e 0x62033c34706d9 0x2d6c4ee408f863e 0xac40d34091803e) (w 0x107420d80db1a6a 0x2f2c58281151352 0x2594013890d0fb6 0x217404888bd1b86)) (q (w 0x26ec13540a9842a 0x1e9c04685550456 0x104c18f83a10bce 0x26a4028801901da) (w 0x1f6c18884cb12f6 0x2a44ee8961121a 0x3ce6008967042a 0x2584018821f0029)))) (q (q (q (w 0x277407988bd087a 0x3845014015803e 0x90c26a862705a6 0x246c12e8387047a) (w 0xaa435d890d0fb6 0x1a0c22a40318e82 0x1b6c31284d311ba 0x156434e86a11026)) (q (w 0x40c3d3835d070e 0x6ec01880230006 0x24ac38087750e8e 0x5400c85c71932) (w 0xaa44ee86bb12c2 0x7c07988bd0152 0x32043ed890d03ce 0x8546008967004e))) (q (q (w 0x273a001cdc312ca 0x59200ac4cb05ba 0x6e400c8ceb03fe 0xef400b81311026) (w 0x7c21e8a9b1bc2 0x5400183f70996 0x277405480f3117a 0x85448681e712c2)) (q (w 0xe60089670fb6 0x9c00182990649 0x277407988bd0152 0x2d6c00f4003803e) (w 0x5e0ac8506802b 0x320464d8c450349 0x24343ed89671af2 0x22f40018027051a))))) (q (q (q (q (w 0xe4b086af0122 0x2aac1cd831306f9 0xc60fe85a2804f 0x2465b9803d1981) (w 0xc402687a91846 0x7f4393802718fe 0x13ec227844d0eea 0x1a743658b3508de)) (q (w 0x1b7464d864516ee 0xdf2013c5bb0056 0x2b8c297844b189a 0x2aac21240318b76) (w 0xc2c018809d013e 0x13ec01387750eae 0x19145bb8a6f0d96 0x309449786dd1936))) (q (q (w 0xc67d80030b76 0x2d438a8bf8804f 0x9c5f988aa8063 0x27e16b801e813b) (w 0x62a054c4150735 0x1bc2218591074a 0x2154375855d0872 0x23242fd83bd007a)) (q (w 0x8ec11e89850152 0xbc42ee8869135a 0x207c3f9892502fe 0x2d0c00c86c70056) (w 0x303c5de89ab06e2 0xdc4d880ed18ca 0x16c2070c003003e 0x94c1288c1d07f2)))) (q (q (q (w 0x26ac1eb8b430032 0xac5ff89b101da 0x214c2fb8ad681e7 0x330417889ad184a) (w 0x26b463f84728207 0x157434882f10e52 0x2ffc0798103007a 0x2ef44d8802b0726)) (q (w 0x40e01b8c65181e 0x309445985f71649 0x8f405485d4822b 0x308c1788115135a) (w 0x319400f80e10206 0xdc1b889ab181e 0x46c20640e18006 0xcb425680310f36))) (q (q (w 0x3d2081c6af11be 0x45601b836f1846 0x4543de8c4d09b5 0x78c2fc85f7184a) (w 0x2bc41a78c0f1b12 0xb5c08141159326 0xfe435788df0742 0x174c3578ce68207)) (q (w 0x1124081812f8bc2 0xc00f8b430032 0xb5c206803082cb 0x38408a81648063) (w 0x456001809d004e 0x11240818b5b11ad 0x7c08a802701c2 0xc04e8b430032)))))) (q (q (q (q (q (w 0x124026809082cb 0x136c1908c70809b 0x2bc41a78d8903c6 0xdc02681651326) (w 0x2ffc1c9802701c2 0xc015809d022a 0x228c00b83d88123 0x5541e74017960a)) (q (w 0x23240e3829307be 0x10f41d2808d00d2 0x215420987150882 0x12b437582d70c0e) (w 0x456363831f0742 0x207c472801f1bca 0xac22480e10122 0x2745a18019004e))) (q (q (w 0x4c45fd40918006 0x21a41de803d1476 0x177446488e5020a 0x207c6a78c0f01ea) (w 0x38649287f30056 0xf207ac115003d 0x2a4464813d17f6 0x319439489ad047a)) (q (w 0x26ac1788bbd181e 0x6407a88e506e2 0xac40f80371686 0x7c07089250fe6) (w 0x9c04e80910892 0x45447240f58006 0x38407a886912ee 0x2d0c00c8449003e)))) (q (q (q (w 0xac40f8091013a 0x9c49287f30006 0x5e622801681c3 0x83c1be831b0a01) (w 0x1c442838455089a 0xe141b9891b0dee 0x3784267891681eb 0x217c427814d07f6)) (q (w 0x1c9c09e8bfb007a 0x3d412982550dee 0xe4c5a180190bba 0x353c015801f17fe) (w 0x1fc17440f5981e 0x7cc467831b07f6 0x271c12a8c8f09b6 0x214c5418aef068e))) (q (q (w 0x20407685ab007a 0x3d42388bc7184a 0x2ffc1c98b430032 0x5dc3d8407f8056) (w 0x11c025894d007a 0x7f45784047806e 0xac5ff804700fe 0x4bc00c40478006)) (q (w 0x27407080031686 0xbc448c89ac80ff 0x3cc0268c0f18ca 0x112403f86af0206) (w 0xac00f8bff006e 0x2d0c00c8091008e 0x11e0708003013a 0x6422485ab0205))))) (q (q (q (q (w 0x136001801f1686 0x1752018c3f90061 0x11c04e80e1160a 0x1ca409f88d080ff) (w 0xc446782f1082a 0x20407685ab188a 0x20245e38c251166 0xac23887c90012)) (q (w 0xc00f8b430032 0x8f405488c28013 0x319461182f1135a 0xc601b8371181e) (w 0x132079c3350f19 0x2400186af0062 0x244070804700fe 0x106c5fb4031813a))) (q (q (w 0x13611e830706fa 0xbbc51c84f30901 0x18143aa87291bb6 0x134504841b06fa) (w 0xac1b78c2318ca 0x7f43d185fd036a 0xc42ea80370bfe 0x27407080910012)) (q (w 0x2603f80470006 0x1240258cd10f79 0x353c00b85d48063 0x5e0018031181e) (w 0x37044ca83410da5 0x22cc1c18bab15e2 0x5c26e84df178e 0x11c03f80090062)))) (q (q (q (w 0x9c04e803701c2 0x5641c240098006 0x7a00bcd4f181e 0x7741d440479392) (w 0x2742024c3b109fe 0x2340af81ed043a 0x13604f80b48097 0x6c456780bb09b5)) (q (w 0xc541b8836f02d6 0x7fc07c8caf070e 0xac358800280ff 0x7fc03f84548123) (w 0x14a46e8822a80ff 0x640b18006813b 0x1f9c48c8c9b00fe 0x12a003c091130a))) (q (q (w 0x144415781cf03ca 0x23418f830d19ce 0x9b45f888628097 0x179c2d0879b0096) (w 0x1c46f831f0742 0x104c19c895901da 0xc106893f08aa 0x1f9c03f80190056)) (q (w 0x1e6a003c0911232 0xe8428a81eb013a 0xac00185d7063e 0x65439987808097) (w 0x8fc1ee859f0b92 0x269407e86f309fa 0x26c40b189ab142e 0x237c36783711786)))))))) (q (q (q (q (q (q (q (w 0x2614003848b0096 0x7c04887e71232 0x1e03f80190056 0x1b8418d82a70599) (w 0x198c0f085470db6 0x12e44c98de903f2 0x1f9c003834f15e2 0x1fc01580031232)) (q (w 0x24643f381e68097 0x1c6d3804a80ff 0xac35a8002800f 0x19cc14f4007800e) (w 0x24611580188097 0x35e4640883d0fe9 0x22a04ecc45136e 0xe143918741005a))) (q (q (w 0xdc400382f1070e 0x1ae01b806a8117 0x2a60548aaf1615 0xf42f7855d0949) (w 0xe740718a608177 0x10541b780370152 0xc47940a98d9e 0x326064810a81c7)) (q (w 0xde201cc3b70071 0xef405540f58a86 0x3f636282fa8157 0x107a081c1d90975) (w 0x1c033410588ea 0x42e3628ca680cf 0x1eca05ec65d0179 0x10cc00f41158282)))) (q (q (q (w 0x4f6216801e825f 0x7a09fc445003d 0x10d400f41418886 0x56621b801e829b) (w 0x7a0b1c441003d 0x67c00c401f887e 0x5ae0d0801882cb 0x620bbc1990031)) (q (w 0x67400c417f8336 0x66e0de80188333 0x620cec1a30031 0x177c00c419f8bc2) (w 0x24e04980188343 0x6208ec11d0031 0x44400c41198232 0x68e1ff80188223))) (q (q (w 0x620d2c4070031 0xfec00c41a787e2 0x6d611280188363 0x620dcc2230031) (w 0x4a400c41bb8452 0x46e08d80188253 0x62046c08d0031 0x86400c4087810e)) (q (w 0x73e10b8018837b 0x620eec5cf0031 0x86c00c41e18bb6 0x7961fc801883c7) (w 0x620f3c3030031 0x72400c41cb8396 0x7360e680188393 0xe8a00cc1c70031))))) (q (q (q (q (w 0x3240e841ad835a 0x34c0f180b4838f 0x50405a40d38c12 0x80415f41e38cf6) (w 0xbe416541eb851e 0x21c06b41ed816a 0x201a03cc0790a76 0x46c0c540d79972)) (q (w 0x504674407180e2 0x19cc209829e83f3 0x4241b988ea83fb 0x1a1a0ffc38d070a) (w 0xc4c346404b8096 0x836118829e8403 0x23fc03186b501c5 0x23a43e288f91bce))) (q (q (w 0xbc0128b00841f 0x73417983e6804b 0x85e0ce85a8842b 0x73210cc1310951) (w 0x13941d6421b810e 0x14dc163814919a6 0x87e14a858700f6 0x67e0d2819f0dc9)) (q (w 0x88e1e381b508d5 0x6960d283b90dc9 0x8960ac814d0169 0x10ec47c422980ea) (w 0xac001422b9186 0x83e107885084d7 0xa5614d81d30b25 0xf9214ccd7501f5)))) (q (q (q (w 0x12a44b942a782ca 0x9f46688131026e 0xabe40f81971192 0x2d1413981a30721) (w 0x9ce15788ab0782 0x46c157c11110a9 0x11b408881428563 0x279c47086330f96)) (q (w 0xa5447f83c70f9a 0x20444b388ab0012 0xab44b986b500f6 0xe1c07682c28287) (w 0x2ba14ac36f0d7e 0x1adc45540af830a 0xa8c098818599a2 0xa8e0cb88c904fa))) (q (q (w 0x259c1ca829904e5 0x207c15185730aee 0x232414b8985015e 0x4dc0c24273832e) (w 0x232413e8185903e 0xac40c04299832e 0xf1c3e68cd10262 0x2445588ff11c2)) (q (w 0x1ec2c586b712ce 0xa6c13e82990d6a 0xa660cb88c9052e 0x23fc0da83c70311) (w 0x22ac4b3800911c2 0x6243d082948313 0x1adc4558cd10262 0xa6c13e86b500f6)))))) (q (q (q (q (q (w 0x61414c81971192 0x65c464827312e6 0x2614434893904fa 0x4dc28e8b72830b) (w 0x259c1ca80391192 0x25cc35e881f0d6a 0x21a449c8641055a 0x50e32081428073)) (q (w 0x3b424c83ab0305 0x26a411384a30313 0x22ac0a1858b048e 0x148c40889671192) (w 0x1af401c86b500f6 0x19040c282ad12e6 0xe64348939130a 0x50e046811b03a1))) (q (q (w 0xc320c2c1d3053d 0x2142888505006a 0x2160308b00806b 0x9ce3dc8895059d) (w 0x261448c82cf1185 0xa8e27888e48533 0x5ce0b981b913fd 0xf92156c0870169)) (q (w 0x742158c08f02fe 0x4ac19642c78b56 0xe045b3412b823a 0x25b42c58a0c8597) (w 0x142c51c85e30926 0x9dc034804308f6 0x16ac0ce81650f36 0xd9404381d10032)))) (q (q (q (w 0x9de0b182b080d3 0xa3415b809d1279 0x7cc0348289009e 0xac36a89190fce) (w 0x218c1aa812b0006 0x260c165832d1442 0x27c13b80b50d5a 0x2027c44906ca)) (q (w 0x6e4034845303fa 0xd5413b80b5009e 0x1b540958a2110c6 0xd9404f80030596) (w 0x112419686ad1306 0x24643f3897b0272 0x27543cd40018596 0xed411885a509ea))) (q (q (w 0xcb41b280011186 0x341c0f340018892 0xea40a2879b0b4a 0x446f86cf0006) (w 0x112419683b50596 0x1a650c8002809f 0x104c0348a211589 0xb2c00088df009e)) (q (w 0xe42027c449065a 0x99c50c81e70256 0xc16583b5009e 0x446f8449065a) (w 0x1f9c00088df0532 0x635c82cb0daa 0x9ec499814117c9 0x10aa027c0710316))))) (q (q (q (q (w 0x1a61da80c500e2 0x8c41f184cf074d 0x162c034409d861e 0x27446f4069844e) (w 0x1ae4001872d0d9e 0xb2c1da801300d2 0x112409588630456 0x340c396409d8002)) (q (w 0x2f942c5823103cf 0x2d2027c27b009e 0xed403b806903f2 0xc3c027839080d3) (w 0x1b3c22a88df03e6 0xb2c1da83470e5a 0x8ac0518069013a 0x112409588630002))) (q (q (w 0x2b4c541404f872e 0x8ac1da83470566 0x1a643184490002 0x138c3ea8615012d) (w 0x2eec65d827f122a 0x170c4b686bd0a82 0x1cb436e83310b66 0x1ae446f80030d9e)) (q (w 0x9341278391061e 0x57448c87e700d2 0x411582cb076a 0x1ab44c184490256) (w 0x13e431804f126a 0x4c40a3899712d9 0x5941f280eb0826 0x9fc13882630f36)))) (q (q (q (w 0x55c4db8cbb0722 0x2abc46f830f183e 0x448c87e708b2 0x13c1e2815d0256) (w 0x78a034c0030892 0x31409f8173197a 0x1e6a04bc3c50752 0x237a04ec27104c6)) (q (w 0x31611880a3955e 0x281c49a892f0381 0x18bc1d388df04fa 0x2741c880c5061e) (w 0x5240a281e30372 0x230c01e80970262 0xb2c001800100d2 0x1124095804f078a))) (q (q (w 0xcb2027c6b91ae6 0x13e224804f0d72 0x81c0fa815702f1 0x1b7422a86cd0d96) (w 0x3514098896d17f6 0x8ac1da82310496 0xcb40008919068e 0x1acc4c285c50892)) (q (w 0x602786b90006 0x24d403b8089090d 0x1e6c13e8121140e 0x1dfc1d38131028a) (w 0x92c01e890b0cf6 0xc02789190462 0x218c1e286b3130a 0x112435c832d0002))))))) (q (q (q (q (q (q (w 0x44bd88c28003 0x246402786b3130a 0x26142e28d0b0fce 0x13c35c80030d66) (w 0x14f414f40019ae6 0x13e23184650162 0x23e4034c13d0145 0x88402740778002)) (q (w 0x13e00088f900ee 0x118c232835f0469 0x23e40a6823480ef 0xcfc11240978002) (w 0x13c03b809708d6 0x2d2027c00111f2 0x4bc02440778376 0x2d041f288de8093))) (q (q (w 0xd7c26087c7037a 0x447c846308ca 0x2d040dd846a812f 0x4f411288df067e) (w 0x13c00088f9012e 0xe74333806c812f 0xddc5a089a51936 0x104c09e88df0d9e)) (q (w 0x1afc00088f91232 0x642036c6ad1306 0x2abc46f80b303de 0x1b4231846501a2) (w 0x447c80491186 0x230a024c097009e 0x11c47c404f808e 0x237c55782e680db)))) (q (q (q (w 0x23e4024809787da 0x4dc1cf40498002 0x82411c409d8d7e 0x28e44e878d01ea) (w 0x2c64b7817f0169 0x162059c08d0f35 0x28c1218a6d0bd6 0x150c3b080f113d2)) (q (w 0x30438980f5173a 0x16ec16d889d0f1a 0x74202cc05d0d7e 0x339a051c1a10126) (w 0x3502062c1dd03c2 0x3463c688eb0266 0x29b44b089a11269 0x114402c896d0262))) (q (q (w 0x2af457c839d137e 0x1b3c1bb805d18aa 0x4f411288df016e 0xf0443189190fce) (w 0x1241d888c30d7e 0x1ab44c1800111f2 0x3fa02ec2bf0826 0xcf44b08a190f66)) (q (w 0x2af41ce87ab0262 0x218c48c87e718aa 0x2dc02e86bf0782 0xddc57c896d044a) (w 0xafc209813d11be 0xec446186ad1306 0x12600088f90092 0x130202ec23304dd))))) (q (q (q (q (w 0xe441dd81e900d2 0x206408e83c30346 0x17400088f90092 0xf0c0d1823308ca) (w 0x206408e800111f2 0x30241c8405d8092 0x1a600088f90786 0xf0c0d1805d08d5)) (q (w 0x23e402488190466 0xd44141405d8002 0x15042b18b750936 0x25b425285c511be) (w 0x4c42bd89611432 0x62c2c789350c92 0x8cc23b83170302 0xeec1e1839100ba))) (q (q (w 0x12440c800111f2 0x11aa075c6ad1306 0x93411982b90672 0xeec43183c30722) (w 0x12440c800111f2 0x23e404b80eb00ae 0x130414040978002 0x237c173837b07d2)) (q (w 0x2b9450c8b7512da 0x3b400088f90daa 0x171409081130f36 0x206404b812512c2) (w 0x1a202ec05d0092 0x1a6c3ae85531ad6 0x16ec16d845b0dea 0x14b408e86b912c2)))) (q (q (q (w 0xd2c48f8ddf1942 0x17448c8663064e 0x447c83bb10c6 0x342a034c0491032) (w 0x12440c806905aa 0xe5a024c00111f2 0x12602e80490b76 0x1241738ddf0345)) (q (w 0xb2c00088f900ba 0x82c64681148003 0x14bc571847d0bfa 0xe1c4524049810a) (w 0x26a4461405d8002 0x22940838069808e 0x1ac44b080978002 0x422b40eb834a))) (q (q (w 0x339c04b819e81e3 0x238a04bc58901d6 0x89415f40eb88ba 0x44e0e8808701ff) (w 0xdbc08580611695 0x6d4089410b8202 0xe1c07681070772 0x229421788c306de)) (q (w 0xfcc67386b112c2 0x44e00083db012e 0x1ac4089833700d1 0x2292034c001114a) (w 0x218c03480011722 0xb8c0aa4069809e 0x1b8c1dd40138026 0xaea034c069012e)))))) (q (q (q (q (q (w 0x2b6417b4097827a 0x2292089c137175a 0x1a440c80011922 0x432027c589009e) (w 0x6d40e5817f0f96 0xa2c0e84069878e 0x67406488df021b 0x18242d480210b16)) (q (w 0x28437283f319ce 0x22940038819044e 0x79402788f90002 0x4863588008823b) (w 0x23e40008b23023a 0x2c44344411d809e 0x8341b38673088e 0xd244d888c311be))) (q (q (w 0x152c02788f906aa 0x47400088a5020e 0x4ae078811c824b 0x83420282491215) (w 0xd9c09588c30462 0x445280071032 0x494431804f11f2 0x4944d888de824b)) (q (w 0x408e88a5020e 0x459181210b12 0x2a1208ec04f11f2 0x14422a841b083a) (w 0x2dac1064125800e 0x1b9432c81251186 0x24643f380a10362 0x408e834f114a)))) (q (q (q (w 0x1622050c04f11f2 0x230a050c0a101e2 0x277a00ac0a1002a 0x445289190fce) (w 0x5446f804f11f2 0x2f4368878c8143 0x14ac299817b0cba 0x7043468689126a)) (q (w 0x94c14f83bd0ce6 0x105c20c886304b6 0x264c4dc89ab0826 0x11544d881f301da) (w 0x1c40c89190fce 0x237c1b8811d069e 0x230c00088a5002a 0x5602788f90142))) (q (q (w 0x400a81211645 0x23e200ac04f11f2 0x46c30e404f88ba 0x1d4208818b0052) (w 0x2a8c43183cd05f2 0x58c00f80b5010e 0x160c113808f0826 0x445280071032)) (q (w 0x13e4c1804f057e 0x11ac1e587911031 0x445281590982 0xafc4b08171045a) (w 0x2f60d586088143 0x237c11680a10b02 0x2a408489b08143 0x1872054caa3160a))))) (q (q (q (q (w 0x1d408d8111021e 0x2d41df85830156 0x230c09f8141158a 0x24643f384130152) (w 0x1c40c8015130a 0x2a2078c001114a 0x18b414f40a9882a 0x230c1df86c9074e)) (q (w 0x1f9c00180f10152 0x160c00a89851232 0x445280071032 0x20641138583017a) (w 0x237c05088f9000e 0x260c00088a5009e 0xcfc1af80b0809f 0x23e40b8813d08ce))) (q (q (w 0x2f647c822d0143 0x5c411280870219 0x218a078c001114a 0x24643f3825f0ab6) (w 0x544c28001114a 0x6ac078410d91f2 0x2f446f810d12c2 0x3c602788f9045a)) (q (w 0x84069851f0191 0xd7c1c380ed03a2 0x25840d580f108ce 0x2f446f8371021a) (w 0x229447c8171045a 0x230a027c04f0002 0x24643f3823100a2 0x2f62098001114a)))) (q (q (q (w 0x261448c87e70151 0xc00088a5002a 0x1b742e188f681e3 0x22941b889190fce) (w 0x544c286cf0002 0xc20980bd11be 0x7440b280b2817b 0x1e6a059c08f0396)) (q (w 0x2ca073c0e70236 0x23c27a80e7018a 0x4141c240c5844e 0x1a941c3810901ee) (w 0x1f9c431803d0a82 0x22940038819006e 0x3c4461855b0002 0x31446f83710d9e))) (q (q (w 0x24643f38003017a 0x1c40c8015130a 0x2f600088a5009e 0x2f4062c1ab06c1) (w 0x13c0038819044e 0x852027c001114a 0x4a43cd40bd82fe 0x4b2073c0b30232)) (q (w 0x1dbc583821d049a 0x206419b84c1016a 0x2840da81bb037a 0x16ec0b88001114a) (w 0x544c288f912c2 0x544c281e7009e 0x131a050c961009e 0x178c258803505ba))))))))) (q (q (q (q (q (q (q (q (w 0x74400c819d02ca 0x17d40734035810e 0x6f402640f18142 0x4f427a80f10376) (w 0x339a078c8f902e2 0x28c0e8810d8732 0xa2c05088f902e2 0x3c446f8225010e)) (q (w 0xafc47c8001114a 0x2840dd80fe8143 0xf2443140a191f2 0x1f9c1df83cd1186) (w 0x206400a89851232 0x3c600088a5000e 0x2d443183570069 0x104c0b1801f1546))) (q (q (w 0x23c050804f002a 0x6042bf8a26803f 0xd400c80cd0316 0x12c2066c08f010e) (w 0x5fc2f180b5043a 0xf9207fc08f033a 0xaf405a410f811e 0x43c0bf80cd01fe)) (q (w 0x2d400889a6819b 0x1414066840507c6 0x66c2f1879b0a16 0x43c0ce816502fe) (w 0x206400a801f0166 0x3c400088a5000e 0x23c02780a10006 0x4443cd40118272)))) (q (q (q (w 0x206409c80110236 0x445280a1000e 0x544c2800303ce 0xe35580a1009e) (w 0x73c05a808f013d 0x206400180118372 0x445280a1000e 0x237c497804e8007)) (q (w 0x371c00a89850006 0x39c051810c8007 0xc4c18009023e 0x2840038819009e) (w 0x4e40478001114a 0x6e40e7804c803f 0x1c40c808f003e 0x7e0508001114a))) (q (q (w 0x7546c48bbb0a2d 0x1b7464d808b0b7e 0x24643f386cf06e2 0x242a58015130a) (w 0x28402780031306 0x7c46f8001114a 0x22945c888628007 0x1f9c4be401f8002)) (q (w 0x544c280031232 0x445288c306de 0x16ec5ba404d92c2 0x22e20e8478809f) (w 0xc48c87e70cfd 0x44528015130a 0x28e0da80c48143 0x2614478847f10c5))))) (q (q (q (q (w 0x28c00088a5002a 0x152c03f40a38006 0x28c47c8015130a 0x3712026c003009a) (w 0x4452881906de 0x119c0bf87ca8147 0x3b409e81a70396 0xc557838711be)) (q (w 0x4452800711f2 0x6ac1168015130a 0x4452800711f2 0x199c32f81928167) (w 0x2cc00f40c5934a 0x20641b780030146 0x206415a8001114a 0xc48c87e7009a))) (q (q (w 0x44528015130a 0x23c4431401f9186 0x544c28001114a 0x1fc4c2404d8006) (w 0x5447c80a10006 0x6ec1b484608143 0x237c69081a70162 0x3c1db88190556)) (q (w 0x1f9c02680a1025e 0x261400088a51232 0xe00f8003002a 0x261448c87e700e5) (w 0xc00088a5002a 0x1f9c4bd401f90c6 0x544c280031232 0x11a43078224809b)))) (q (q (q (w 0x25841e389e30b0a 0x3b407c81071032 0x7c0018001114a 0x7c1b189a911f2) (w 0x4452804d11f2 0xeec22e81ac8143 0x7c00a80010006 0x230c050804d11f2)) (q (w 0x1345978818809b 0x4452836f0006 0x2b9401e404d9186 0x544c285c5065a) (w 0x44528961020e 0x7c35580470006 0x4c40a740a1809a 0x24ac209862f0752))) (q (q (w 0xc48c87e70b8e 0xf41de83930552 0x229449a80071032 0x260c0008015130a) (w 0xf6050804d003e 0xedc1b185e50765 0x20640018001114a 0x7c01e88f9001e)) (q (w 0x383402e40a1809a 0x28400a89850cc6 0x23e4007881901f2 0xc00088a5007a) (w 0x1e6a01ec04d003e 0x2aa02ec26104da 0x87c122879b0246 0x258466f858b00ba)))))) (q (q (q (q (q (w 0x544c280030e0a 0x1c40c83bd00f6 0x13400f8001114a 0x1c1403f4007807a) (w 0x261400088a50006 0x1340368007002a 0x1e1c0fb85f0800f 0x375c301403d8bfa)) (q (w 0x170447c82071a2a 0x544c28003000e 0xfbc5a088de809b 0x1c66d88190776) (w 0x26144528003003e 0x206423f8001002a 0x4452800319b6 0x7c0038015130a))) (q (q (w 0x127c6364001809a 0xab2001c1790ece 0x1e0e8809f04ee 0x5604f82770169) (w 0x22ea00fc6bd114d 0x1eba026c1dd03c2 0x1f7202ec13902ca 0x257a036c1dd03c2)) (q (w 0x2ffc40f407f86aa 0x1aec00f82748143 0x21c29d8b7a803f 0x9dc04f82f9016a) (w 0x5204fc08f044e 0x3b41634015811e 0x7440be80d28147 0x5c423340ab810e)))) (q (q (q (w 0x742059c363045a 0xfa066c21b173e 0x4400340d39686 0x39e11882ba800f) (w 0x44400880350029 0x4609c808f10aa 0xd60dc81cf0169 0x3c617f85ed14f5)) (q (w 0x3e608d81111061 0x3fe0e781990395 0x70a025c52f0095 0x6ec112410d8ce6) (w 0x1da08cc46308d6 0xce42338077837a 0x70c0c28673098a 0x88a08ec1a7027a))) (q (q (w 0x61a08fc17106c6 0x89450488d1016e 0x48615f80b78826 0xa4c20784eb055d) (w 0x894504807504fa 0xf1c26488c90826 0x6d44558171001e 0xa440c78200801f)) (q (w 0x5c404b808280eb 0xf940ce80828247 0x56426081188107 0x1304231411982e2) (w 0x5c408c8465037a 0x72c046805c8233 0x4f427a405d83a2 0x59404684e88253))))) (q (q (q (q (w 0x1e9a095c1cb03a2 0x7440e5808d02ca 0x254a096c0e302e2 0x7440e58093033a) (w 0x5c405e84c0825f 0x5c421380b0817b 0x4e407c812e8163 0xdd407b83888267)) (q (w 0x51632c830c8283 0x20a3c45d1121 0xd0c15b41498d6a 0x1e1c12b414d850a) (w 0x12844df87670416 0xb441148468829f 0x49c2658363078e 0x1adc00041558002))) (q (q (w 0x5ce354800082c7 0x20bcc6af0001 0xfdc00041818c36 0x61e2448000830b) (w 0x20c5c2650001 0x144c000418f87fa 0x64e28480008323 0x20ccc2a50001)) (q (w 0x2b4000419d8846 0x67e2518000815b 0x20d0c5ef0001 0x49c00041a38b26) (w 0x69628d8000824f 0x20d5caf30001 0xb9400041ad8a46 0x6ee13480008363)))) (q (q (q (w 0x20dec3590001 0x132c00041a98352 0x2ee05d80008383 0x722000c0af0001) (w 0x943b840af82d6 0x3204022881b046e 0x21444c402588a2 0x255a022c84b1002)) (q (w 0x2e444344085830a 0x70e14d81a282d7 0x200444c8ad11095 0xec18641c9913e) (w 0x2264536884a839f 0x21c05841e39002 0x5c40e08363061a 0x54450b88d88163))) (q (q (w 0x6dc0c941e58b56 0x6f20c9c1270356 0x5240e08363039e 0x16ac07680688357) (w 0x6de23d818080d3 0x14bc58084d90969 0xb8c09e801c839f 0x6640c3832b0f4e)) (q (w 0x6f40d58305038a 0x760e083630292 0x664254827d1741 0x1a1c08688d8830f) (w 0x61c498852f134a 0xdbc0a4801d0cb2 0x1b8403488d8803b 0x204c55783870c7a))))))) (q (q (q (q (q (q (w 0x243400e82b50cc6 0x761b781490fb6 0x17e432c835b0d15 0x5a43dd81bd0416) (w 0x126425f86731966 0x63c0cf852100ae 0xdfc1cf827d063a 0x11240d4881315f2)) (q (w 0x5244ae87db0552 0x165c029405786c6 0x15c49884a50356 0x67a029c1270292) (w 0xb045df827d0932 0x326c1c3802d0592 0x744ae8053160a 0xdbc3ed890d04ea))) (q (q (w 0x236200ec149113e 0x5240b883ef1682 0x69c67288d880a7 0xb416487eb01ba) (w 0x14c64d8387070a 0xdbc0a487db121a 0x5244b3889f003a 0xc140588aba803b)) (q (w 0x2e82029c1c106c6 0x196422d84a90d3a 0x200413e80fb00a6 0x14e2ae81a90332) (w 0x14c0d586590c89 0x1dc12f40539156 0x74c01c80578e0a 0x49c15484ab08be)))) (q (q (q (w 0x404571880c80d3 0x97c58381f3036a 0x6cc1ad40778b76 0x40406c822f0d1e) (w 0x3c01c881f0a5e 0x1de154844900ee 0x2b8c297822f0409 0x1dc38285bd0072)) (q (w 0xc403481ab0cb2 0xaa413a844900a6 0x12ac027803880a7 0x198c02540698552) (w 0x22644978891027a 0x6dc07a404b9156 0x5c1c28701049a 0x24941b786650cba))) (q (q (w 0x77c00b860480ef 0x68c13e839b073e 0x8bc1a686870ce6 0x196403b401786de) (w 0x249401c852f002e 0x1a40258031009e 0x14c09382a904ea 0x22445a088aa802f)) (q (w 0x14e0b883ef048e 0x2ddc59a84ab0919 0x12c2dd894902ae 0x376a025c8ab112a) (w 0x14bc395874900ea 0x249401c86fd001a 0x353c1c28253009e 0xc41b78c91181e))))) (q (q (q (q (w 0x157400b80530096 0x2002006c2a904ea 0x15bc3ac82fd00de 0x129c04b83e507c6) (w 0x116c3678891027a 0x3b40de86590362 0x16ec51c8ae508f6 0x70a00bc8ab1142)) (q (w 0x404089404f83a6 0x25cc470800f103e 0x3e027801700ae 0x5e2dd8c250cfd) (w 0xb0a034c2a90071 0x4dc40f81b50f86 0x67c13e8297073e 0x1a425584a50b22))) (q (q (w 0xdbc5a1801712e6 0x1a44007804b8096 0x52400e800d04ea 0x1a440258052801f) (w 0x9d400e800d001e 0x5c02b400d8292 0x22f43de88c9111e 0x360a4804f001a)) (q (w 0x2af462a8c2b00b1 0x3ec09c88910d9e 0xa1a007c7b9112a 0xe7c05f80db058a) (w 0x22441bb8abd0c16 0x8ec3dc88950272 0x2d040948890802f 0x66413e800f002e)))) (q (q (q (w 0x16ec4258275033a 0x3e2ae8149113e 0x2004257814d0091 0x227c02281c903c6) (w 0x212c3dc88950292 0xc841cd40179132 0xd0c39b8c6717a6 0x16c08a8211050a)) (q (w 0x84200ecab7164e 0x1d9c39e80c10132 0x11600e84a10ed6 0xd0c3308c9b071d) (w 0xa7c3398c670d0e 0x1145a08891027a 0x17f40ed801702ba 0x2264571852f05b6))) (q (q (w 0x9d4224855d001e 0x212c2dd87b9112a 0x222007c149113e 0x16ec57288950956) (w 0x5d200bc149113e 0x26404a8321153e 0x1e5c3a08c670cf2 0x11f43ba8701128a)) (q (w 0xbc00b88990bd6 0x22845728a3901e2 0x9d4029800f05b6 0x212c2dd87b9112a) (w 0x3e4558149113e 0x1a6c380848d0aa5 0x116c5838ca10a5a 0x198c19382db123e)))))) (q (q (q (q (q (w 0x225442585bb001e 0x3e0a4889f1156 0x326c09a82c501a1 0x2af40358d791902) (w 0x9f446c8cd11362 0x6740cc823b0272 0x21743ed890d0aba 0x152440b40178292)) (q (w 0x12643dd899d02c2 0x2746a0827d00aa 0x24341b7811706fe 0x2d2024c14912ba) (w 0x74c44b804b81fe 0x24c0438225053e 0x6d40b8814903a2 0x1e9c09c88d880ab))) (q (q (w 0x15407681111362 0x6d40b881490286 0x178c0c887a680ab 0x4e408785a702ca) (w 0x204c02a81e5027a 0x23c422480170092 0x21743ed890d00e6 0x9d400780ad0292)) (q (w 0x5340a74017801a 0x14bc0308a6d186a 0x15609c812c8093 0x243446c86cf0049) (w 0x1e9a012c1490fb6 0x9409c80550222 0x23c42d585af0286 0x5243ed890d00e6)))) (q (q (q (w 0x1b2c32d86d8804b 0x2b8c2fe81db008a 0x12440981b5004a 0x243403981710892) (w 0x52429788f10fb6 0x2d2c6a0816c80ab 0x1841bf809d1966 0x1574486836f022e)) (q (w 0x319c1a1853e80af 0x40c09e829f0ce6 0x9450b8ae311b2 0x15402b8813036a) (w 0x1cc0b880171262 0x24343ed885d11e2 0x3400782750892 0x2f40df40178292))) (q (q (w 0x183402ac1b5004b 0x213c09e8139033a 0x48a02bc44902a2 0x4e4153880b0322) (w 0x3fc62b4059900a 0x74426080bd0126 0x2dc02c81b5037e 0xbd407681090202)) (q (w 0x11240a880ad00ae 0xdbc018897d0f46 0x15e38285bb142e 0x4f457181f30049) (w 0x5442dd884f10ae 0x76c02240258892 0x1662978ae30bfa 0x544406805511a5))))) (q (q (q (q (w 0x60c402405b8892 0x2f4513808d00fa 0x72c0e88591018e 0x1640f9855d037e) (w 0x40405b805b15c6 0x9417a80ed0212 0x25f4029805705b6 0xc43d18c25142e)) (q (w 0x5c2dd81510e0a 0x3c1b782750892 0x334200bc149001a 0x960cc827d0432) (w 0x6d409e80bd0021 0x74c02589568023 0x24c0438225053e 0x292025c1b503a2))) (q (q (w 0x1d740b086590a6a 0x11ec24082a10302 0x27dc126825904a2 0x2af402580ed1422) (w 0x16e40a1801111ca 0x75c05684ab0b56 0x25cc085881f036a 0x24943f9814912ce)) (q (w 0x178c0c8885480a7 0x4e408785a702ca 0x640f882ac80af 0x139c0bb84c080b3) (w 0x2142f183090322 0xb8c02c85a70336 0x100424c8b730262 0x14d202cc14912ce)))) (q (q (q (w 0xc1c0c087130cb2 0x74c02c823b0376 0x15c4728abd053e 0xbc07680b70096) (w 0x28e457280f108f6 0x2b40da80530f46 0x25cc085881f03ae 0x21a40a48967004a)) (q (w 0x25cc47089250fe6 0x960a48967004a 0x1c1c33980df00c9 0x9f40848b4d014e) (w 0x28441c582d91832 0x9541a5890f0282 0x9d425580ad004a 0x5244b3800f06de))) (q (q (w 0x9643489250fe6 0x584210815318e5 0x14d407986868097 0x193432786a480a7) (w 0x1534029c05301ca 0x239455e804b039e 0x207c0da81430022 0x24943f9836f0092)) (q (w 0x16b42d5852f03ae 0x15e0a489670b72 0x239455e804b00a5 0x207c0da81430022) (w 0x16e402b85410216 0x1fcc1b785ab0b5a 0x5244b381d7124a 0x1da42f840118a5e)))))))) (q (q (q (q (q (w 0x11400e84e10942 0x424090401d8092 0x17f40b0801d15ca 0x112400887a315c6) (w 0x5244b389250fe6 0xf457140118a5e 0x23842de835305d6 0x259c3f9852f0022)) (q (w 0x9449c89b90292 0x3c1b7801710d2 0x200a007c00d04ea 0x22bc080813d00aa) (w 0x17a43828a1705ea 0x223c42685bb02a2 0x22f43de88b31192 0x11240a4800d001e))) (q (q (w 0xf42006c16302f2 0xd5c0df81b90196 0x1c1450b88cd002a 0x25f42dd81270382) (w 0x23a407188ff01a6 0x22c4449836f0f8a 0x5e400681490012 0x285c075400d82c6)) (q (w 0x344b285bb001f 0x6942f140118292 0x34008898c802f 0x24843f780628023) (w 0x21c00a401d92ca 0x4bc00b85a70032 0x24bc4714017811e 0x13c0e08035002e)))) (q (q (q (w 0xac40e898d024e 0x219a00bc14912ca 0x24843f780170792 0x231c4d4810701da) (w 0x102c4c6801111fa 0x19fc0a4800d12ca 0x259449087ef0816 0x58c006898d0292)) (q (w 0x62c4fd400d82f2 0x1ec01480710e5e 0x8b409383c70b16 0x2cc03c82248023) (w 0x2694448401786c6 0x1f6c06288d88033 0xa60a48025921a 0x1f6440487a912f9))) (q (q (w 0x646568029006b 0x1a422e80170cc6 0x13c04884ab0022 0x27c4484011801a) (w 0x22ac0158801035e 0x224c13c888f112a 0x38a00bc14901c6 0x120200cc36f0fb2)) (q (w 0x16ac37a8a390eba 0x3b40958d711902 0x20541c389b718ca 0x12ac5128019100e) (w 0xdbc1ca804f0122 0x26c04780170c02 0x660a480e30272 0x64014c7d90651))))) (q (q (q (w 0x524071860106de 0x4c40774019802e 0xe1c07681830276 0x2441b7803d82ba) (w 0x1ef4459867e808b 0x9d419180450093 0x27c01c814901c6 0x642c5807b0002)) (q (w 0x5c02784ab0552 0x1ea405488048033 0x38c3ec88071012 0x18041ca80458292) (w 0x26aa025ccad0292 0x42407b89e9020a 0x233447a8541070e 0x2a446d40538f8a))) (q (q (w 0x67a02ac7df1222 0x15414a83870312 0x52407182a900a6 0x1a940828dcc80ab) (w 0x15041c3810901ee 0x1543de8c49117e 0x32b40a480e30552 0x15401e832280ab)) (q (w 0x162c03d80010072 0x5c00c8cad0096 0x13c048801101c6 0x52413a800d0956) (w 0xc040de40018552 0xbe40bf81cd0076 0x8c149037e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5111781299134944356669853375709212),(1,4426858552799855364190994160144752239004106782),(2,66498742336049359281397801),(3,66497856896833572290527260),(4,954862085170012225),(6,136351656493153),(7,106111261671516),(8,164641815295944148948462948907114867974894043930132508),(9,465521676242143196477459046444),(10,102814001233948),(13,136351723749416),(14,9150539892408470380585),(15,65288635776173782300426292),(16,120960239009888),(18,524942796319731726988513484828),(19,116556621946945),(20,9297843607025775689773),(21,5704785945),(24,12214247431),(25,70125630542879793877540917),(26,5608373195093926363181),(27,974901),(31,9298276011421592977436),(32,5111645122406224552872423432388653),(34,58035302214913486867570738),(35,1581239),(36,6715177839516566593581),(38,995394480138256412),(39,11745435750),(40,2435262985793991778310),(41,2386441104007658452263553537135914137952813096),(46,4462595634782062411759514439483420),(47,88859811206258743922991121),(49,4612068860683155218438),(51,3542067625268091363356),(54,995395579649900572),(57,4611983285142604193798),(63,3542067618670417510424),(64,544987237797503046),(65,61662227409873642023256088),(67,79724055724060),(69,147014113033819574880327727437111498047494),(70,77524495597596),(71,103916398542876),(72,95668316930076),(77,118210989703264),(80,10201563160),(81,6936696424627225985045),(84,309510701930274863739467898886),(85,36557583435181081731285568373806956572),(86,15638012006),(87,66499000473366203498332188),(93,900820542130692198),(97,247727119315140613),(100,14027391117),(102,299483711245852860381699629910595715039260),(107,58034047714703893529624629),(112,9298113875234784026689),(113,14228652116),(115,986391685038006300),(116,36876591371251481760382997),(124,9150314727822211350556),(126,391848905400533023),(130,29922537529104885782462468),(136,84122639949852),(140,106115220471836),(141,84122639835164),(142,7121285454308527415324),(143,869287647083069468),(146,2190737941631597546897167180070918),(147,15637749862),(149,36557583440129215110963743633439031324),(153,5030582332149313157291073589313564),(156,102815276302364),(158,12953575611),(159,12819292319),(161,66497856775236381344890908),(162,6936768495418558226476),(163,106114952151092),(164,213),(165,64986551989824697419333728),(168,8154023897059201384501),(170,7121204408760111251500),(172,12953575583),(173,38551993375944462170782623698919407712),(175,6936768498718703976492),(177,181),(179,68723973513269),(181,9297915686060424601645),(183,59928551694344),(184,106115556016156),(185,249),(188,253),(189,237708969987889299084955287558),(192,129757942939812),(194,15906480172),(198,2535563669437265172788473585778692),(201,66195477818446525848764518),(203,100616656707686),(204,118210990227558),(207,108862993907814),(208,108863933456486),(213,71334002924190698646061100),(214,824251650810118246),(222,1062957275541192748),(223,435803255473469442647319289900),(224,11342749740),(227,66498631718650705507155996),(233,16040452198),(234,549474892626935839),(238,121510732496924),(240,121509792972828),(245,103),(246,574464933171080219927644454956),(253,60478038867985),(255,2150158272886626302564679173685254),(263,105564391079989),(267,120960977428508),(274,12953575568),(275,88520954478620),(278,106113677393948),(281,106113677860960),(282,106114550341728),(291,46732935602205),(293,102816686727318),(309,14227611673),(313,6641390852226947670068),(314,100067638714487),(315,102815007866908),(316,9298023804345707298861),(319,144295676237479092024951573615214206320646),(327,238),(334,1071984266945355878),(337,9297996782744185086015),(351,190),(358,1783494180170465346),(359,4611983291740882132998),(367,121504357154844),(368,76170481051470903827701824),(380,97318121750572),(396,5030515483991691649145728937426988),(404,9297843607025775648792),(407,963886881375977558),(413,954873085051469896),(433,106114751733804),(437,954868685393428505),(445,118208171548768),(458,1135023667216056444),(484,37782068106717507866664966),(496,455615435660289574526656888980),(501,529896369865607174181993488409),(517,12080578612),(532,810731501515186228),(536,8006792250477536354356),(558,1581243),(569,64877025058838),(576,1459208065542299652),(591,179227241021511),(592,179227241136199),(594,14362935495),(595,842266049990410284),(621,19042721724462630468452358),(625,1824016129241743426),(630,990902429678772320),(668,114912723607648),(701,119311441272928),(709,119310501748832),(741,14647012061240600272902),(768,954868686333870134),(772,120960775880800),(798,309517653253692608561742585862),(828,1648378493627318318),(831,4612068860683155251206),(840,117655663714311),(842,79791797634489647120973828),(890,1751958535203815490),(891,14499438098204019703812),(895,1806001730732261442),(896,1783483732595408962),(898,68725181423645),(901,3252489),(902,3318025),(916,3252503),(944,3252549),(947,3252551),(954,1769972933713297474),(966,262470491963644309505084358662),(968,46733204037657),(983,810737003167514676),(1004,46732801359897),(1054,309512213456488770397886726150),(1069,119860459012136),(1099,119860996178004),(1137,12483231802),(1141,262470491963644302907209203716),(1144,68723033874473),(1165,14647012061241271173124),(1182,29016544167688114276597769),(1193,136354073247864),(1213,4611983291740613484550),(1214,37782068106716408153743366),(1225,4362584109),(1234,8389492795),(1236,3691421716),(1240,3959857172),(1243,8389353557),(1250,7933005275835791097952),(1263,2435262984144724336646),(1271,549471593689333786),(1291,8389361723),(1292,68725181472797),(1298,116558433640501),(1302,8560118009301034098824),(1308,50583374045252),(1361,4362584105),(1367,8389091373),(1372,328785314464317460),(1382,328785314934104084),(1383,1677885447),(1387,4362412064),(1394,50583374045204),(1400,4362444832),(1405,864793387331919892),(1410,3691421732),(1446,14351864145614343290884),(1465,531472590490353686),(1467,68725651447876),(1474,7969822190145161560087),(1480,30240126902313),(1489,118761685459091),(1507,5704802324),(1541,88859811120687052333850632),(1543,5704687635),(1551,35737819275309),(1553,100063477383175),(1554,6174711875),(1572,1135009372893569078),(1586,5704687621),(1600,1024107),(1622,102266795630643),(1631,12396707466273219805200),(1632,11274821639),(1653,954846687443263509),(1690,119988322805682997972582406),(1714,810740296265924657),(1720,8389304397),(1725,981896881436475563),(1750,108307264643080),(1760,4362526767),(1773,688330328327437770552456183826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4c6bd81dd0199 0x8940c2808702be 0x5c418c81ab02b2 0x2440a483630382) (w 0x4e006845d009e 0x5e4558aaf028d 0x6622e80350049 0x259c050879111c9)) (q (w 0x4c00b8cad0032 0x3422e80010292 0x664d288d88027 0x2abc46787c10cfd) (w 0x10200cc6630032 0xe7c209813107c2 0x12940cf827d0736 0x23241c380ed0296))) (q (q (w 0x47c00b8cad0032 0x9d422e8013078e 0x13c04880010292 0x10a44494013801a) (w 0x104c0f08082802f 0x201c07680510256 0xdbc07187d9070e 0x660a48a25011e)) (q (w 0x62008c2e10021 0x24413a84a71846 0x38c00b836f009e 0xe5402281490c02) (w 0x1804071801706de 0x5c1b780290292 0x4c071800d0c02 0x21c0a240198292)))) (q (q (q (w 0x9dc00a86db05f2 0x9604781c10d3a 0x1bc021847b0d29 0x1ebc011808d0236) (w 0x15742bd84a11746 0x1d9c0e0815d0552 0x7ec3c640238e16 0x8c45080fd107a)) (q (w 0x1dd43cb8679004a 0x26dc6e08c810e02 0x129c3dc88951ae2 0x22ac44c82731122) (w 0x38c4498279111e 0x2046ed40238292 0x1d9c394823d093e 0x9fc0168701031a))) (q (q (w 0x26a46b889b71902 0xdbc6e08b05181e 0x23b43e889030053 0x5740a480e3116e) (w 0x23c00880e2806b 0x19e40fd40118292 0x10743cb883d0f1a 0xe664080510eea)) (q (w 0x97434a870d0e85 0x2e238800b08de 0x1a01dcdc10071 0xec0368007811e) (w 0x308c6b889b70016 0xe1c1c280ed0212 0x38c1548035004a 0x9d4008814902ba))))) (q (q (q (q (w 0x96011804f0122 0x6fc029837b05f1 0xd665682a91162 0x1f4446989030151) (w 0x3a450b403d916e 0x41401d88af1892 0x308c6b889b70016 0xe141c3802d01ee)) (q (w 0x946568035007a 0x13c04882a904ea 0x524011815d01c6 0x3b416f80068017) (w 0x277c1b7838711ca 0x1fcc49288c911fe 0x25f2005c0230016 0x23a43e2802586de))) (q (q (w 0x240c33f402d9162 0x22c4c940358fa2 0xd45788c23183e 0x1241a7866306de) (w 0xb60a480e3005a 0x19640bd8dad0301 0x93420d841d127a 0x2bc45828051024a)) (q (w 0x232447f8939069e 0x2c01687f3124a 0x4c00c815d0046 0x9d400681270002) (w 0x2e08480c28003 0x84009c17d038d 0xf4c02684ed0c12 0x3411681710232)))) (q (q (q (w 0x269408e88908033 0x1eba00cc0190cc6 0x23c02e81430222 0xb3c448804d0272) (w 0x224c13c8017044e 0x22543dc88ab0032 0x340a4889f111e 0x8b430440198002)) (q (w 0xb7c0a888968047 0x4a016c1dd03c2 0xb401180210b16 0x5240b8811907a6) (w 0x4e006822d0892 0x2132016c8f110b9 0x9642987b1004a 0xd64788149005a))) (q (q (w 0x9601688f10049 0x94016c16b1191 0x6400081490026 0x1ec4014884c8027) (w 0x9d41b5885110a6 0x960a484ab01c6 0xa60718a2500c5 0x24440768b8508e5)) (q (w 0x162c1b783c9070e 0x38c0198029044e 0x18a014c0ad0292 0xc401480339166) (w 0x5240718275004a 0x56c00a82a2804b 0xe5402882270b16 0x1fcc49288c911fe)))))) (q (q (q (q (q (w 0x960a480ad004a 0x37046b889b70071 0x2144429884d10ae 0x12da014c14901c6) (w 0x11bc481893d02f6 0x2b5c6e0841d08e2 0x83c0158aa30792 0xa4019814901c6)) (q (w 0xa60a480e30062 0x5bc3c9864b0cd1 0x24f40bd8b4d0d1a 0x94420d841d01ee) (w 0xe1c0058455024a 0xac1aa8b0500a2 0x23fc49c886906de 0xa43f989251192))) (q (q (w 0x2e0a480e3004a 0xf3c00580350059 0x3400080190026 0x11744bd88928003) (w 0x22544478a191122 0x52444f88ab0f72 0x1cc42e400b8002 0x26a2009c90d0fb6)) (q (w 0x13c11a815519d6 0x18f200cc14901c6 0x24343ed80190cc6 0x19640de40198292) (w 0x661238018804b 0x640a487051179 0x91c4b34019801a 0x64014c8c90292)))) (q (q (q (w 0x4a00cc00b0002 0x6401487050292 0x216a000c0010016 0x58c000400b83c2) (w 0x7844a9400182f2 0x4f43c888e28027 0x40a48965057e 0x89429c89528033)) (q (w 0x840068001057e 0x102c00c881c8053 0x77430440198002 0x40098022805b) (w 0x34119858b005a 0x3e405740238032 0x49c1e38a2d0326 0x89406780d50002))) (q (q (w 0x8cc0ee8021057e 0x5c4055402d801a 0x219c5c882330232 0x74c11280c9005a) (w 0x77414782bf0042 0x64119840b118e 0x860008023001a 0x34119800d0051)) (q (w 0x8400980210032 0x3a009c00d0002 0x4c0a489650b8a 0x3e0b18001131a) (w 0x102c054821711c5 0x263446389210fde 0x259400788fd03ba 0x91c00680010292))))) (q (q (q (q (w 0x259446381630816 0x102a009c1490002 0x4ca00cc163048e 0x254c0f0867f011e) (w 0x1fbc20580a911c6 0x4c4c688c71242 0x23f4015881d044e 0x40a48965001e)) (q (w 0x231a006c163001a 0x5244b2800d0032 0x11c000c1790002 0x3e0e9829c801b) (w 0x201c0cb819907d5 0xe540008009007e 0x340a480e3002e 0xebc09f81ec8027))) (q (q (w 0x289433f81310382 0x1264197869116e6 0x38c0cb81a10136 0x524056800f006e) (w 0x661b587fc801f 0x524071820f002d 0x330440480628043 0x3c00c80210056)) (q (w 0x5c1ca80010026 0x3e0a4800d01c6 0x5c1ca800901ad 0x4e0a4800d01c6) (w 0x2b3c33f801115f5 0x524071826b0202 0x11ec01286e08023 0x1c2c1c386950aa2)))) (q (q (q (w 0x7fc38088eb0482 0x320460789b718ca 0x4419487a91ae2 0x68402784990122) (w 0xe5419d8a250552 0x460a480e3002e 0x7cc00281310495 0x40456682e11572)) (q (w 0x16071801704d6 0x6400287a900c5 0x4c512801107aa 0xe54000800f0676) (w 0x52400680e3002e 0x38c1ca80170e0a 0x6b2002c149001a 0x1c02007c0bb00f6))) (q (q (w 0x26dc6b881d90006 0x228422a844d1902 0x12ac21889c5003e 0x5240138d65112a) (w 0x17c1094003801e 0x1bd427187350e92 0x32044db8d7103b2 0xc44c844d15ae)) (q (w 0x212c44a815d0726 0x3c0a480271aca 0x52407188ab1126 0x26004803e8007) (w 0x23c073800b000d 0x7540ca89ee800f 0x3b4003884f0d9e 0x97448d823f070e))))))) (q (q (q (q (w 0x7fc39f873118ca 0x214c37a86ff0e02 0x21c0514007981e 0x23c00a8c25178e) (w 0x1c0318167119e 0x214c33f4007844e 0x26dc6b8800700ce 0x1e0078cc11902)) (q (w 0x84c04c80b91815 0x34d437b87390e8a 0x9445518c0f03b2 0xd5403f845504b2) (w 0x1c3f9892510d2 0xe4c0018009041e 0x52400680e302ba 0xe0008005001e))) (q (q (w 0xbc24087610599 0x28e457286610dba 0x12ac4e288a10dc2 0x12cc15b4007912a) (w 0x136c190831d0d1a 0x1b7410181f50d9e 0x226422a8aa316ee 0x17140138d65000e)) (q (w 0x1ee445588931096 0x3c0a480e30726 0xadc2598556800f 0xc8418e868d197e) (w 0x2a8c2e584db0ef6 0x1154351820303ea 0x21a41aa89b1070e 0x38438287f3124a)))) (q (q (w 0xc0038107041e 0x1400680e3001e 0x58c00083930292 0x7400d400382f2) (w 0x26340a4840b0002 0x5cc0b181790006 0x3d6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3942,(R u1 Z5 1),(R u1 Z5 1)⟩,Z771,Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z269 u5 5),Z4009,(R Z269 u5 5),(R Z269 u5 5)⟩,Z919,(R Z1735 u50 50),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z456,(R Z4078 u63 63),Z456,Z456⟩,Z1118,(R u37 Z1915 37),Z3325⟩,⟨⟨Z593,(R Z4153 u50 50),Z593,Z593⟩,Z1288,Z2260,Z3749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3959 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z794,Z1565,Z2613⟩,⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,Z958,Z1791,(R u57 Z2927 57)⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),Z3413⟩,⟨Z632,(R (R Z1366 u28 28) u155 155),(R u37 Z2290 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z819 1),Z1595,Z2689⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1002,Z1852,(R u57 Z3013 57)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,Z1187,(R u57 Z2067 57),Z3491⟩,⟨Z693,Z1431,Z2345,Z3907⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,Z891,Z1653,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z396 1),Z4060,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1885 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z548,(R Z4134 u50 50),Z548,Z548⟩,Z1213,(R (R Z2193 u44 44) u171 171),Z3635⟩,⟨(R u7 Z723 7),(R Z1494 u89 89),Z2375,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3946,(R u1 Z16 1),(R u1 Z16 1)⟩,Z775,Z1543,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,Z926,Z1754,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1126,(R u101 Z1935 101),Z3352⟩,⟨⟨Z597,Z4159,Z597,Z597⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2265,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3963,(R u1 Z39 1),(R u1 Z39 1)⟩,Z798,Z1581,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u71 Z320 71),Z4031,(R u71 Z320 71),(R u71 Z320 71)⟩,Z970,Z1817,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z484,(R Z4101 u63 63),Z484,Z484⟩,(R u71 Z1165 71),Z2022,Z3425⟩,⟨(R Z647 u69 69),(R (R Z1390 u89 89) u123 123),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z849 65),Z1606,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z364 71),Z4048,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1018,Z1865,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z525,(R Z4120 u50 50),Z525,Z525⟩,Z1194,(R u57 Z2080 57),Z3505⟩,⟨Z700,Z1438,Z2351,Z3911⟩⟩,⟨⟨⟨Z178,Z3997,Z178,Z178⟩,Z897,(R Z1657 u128 128),(R Z2778 u50 50)⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1891 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4139 u63 63),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1225,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3647⟩,⟨(R u71 Z739 71),(R (R Z1498 u89 89) u125 125),Z2381,(R Z3928 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,Z779,Z1551,(R u57 Z2499 57)⟩,⟨⟨Z292,Z4018,Z292,Z292⟩,Z940,Z1758,(R u57 Z2919 57)⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,(R u7 Z1132 7),(R u101 Z1939 101),Z3375⟩,⟨⟨Z609,(R Z4167 u63 63),Z609,Z609⟩,(R Z1335 u89 89),Z2270,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,Z802,Z1585,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4035,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z991 u28 28) u148 148),Z1825,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R u71 Z1172 71),Z2029,Z3446⟩,⟨(R (R Z675 u30 30) u142 142),Z1421,Z2333,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3984,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z866,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,Z1869,(R u57 Z3124 57)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R u56 Z1198 56),Z2135,Z3525⟩,⟨Z704,Z1443,Z2362,Z3915⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,Z904,(R u37 (R u1 Z1672 1) 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z444,Z4069,Z444,Z444⟩,Z1104,Z1905,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z577,Z4144,Z577,Z577⟩,(R u57 Z1242 57),Z2250,Z3665⟩,⟨(R Z754 u111 111),Z1529,(R Z2408 u63 63),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3954 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z787,Z1556,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z305 7),Z4022,(R u7 Z305 7),(R u7 Z305 7)⟩,Z948,Z1765,(R u57 Z2923 57)⟩,⟨⟨Z473,(R Z4091 u50 50),Z473,Z473⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),Z3385⟩,⟨Z626,(R (R Z1362 u28 28) u155 155),Z2276,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,Z808,Z1590,Z2677⟩,⟨⟨(R u7 Z339 7),Z4039,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,Z1182,Z2052,Z3471⟩,⟨Z682,Z1426,Z2340,Z3903⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z878,Z1634,Z2753⟩,⟨⟨Z387,Z4056,Z387,Z387⟩,Z1050,(R u37 Z1879 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z541,(R Z4130 u63 63),Z541,Z541⟩,(R u56 Z1202 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610⟩,⟨(R u7 Z713 7),(R (R Z1469 u30 30) u157 157),Z2369,Z3920⟩⟩,⟨⟨⟨Z186,Z4005,Z186,Z186⟩,Z909,(R u101 (R u65 Z1698 65) 101),(R Z2832 u63 63)⟩,⟨⟨Z452,(R Z4073 u50 50),Z452,Z452⟩,Z1108,(R u37 Z1910 37),Z3321⟩,⟨⟨Z583,Z4148,Z583,Z583⟩,(R u57 Z1250 57),Z2255,Z3690⟩,⟨Z764,Z1535,Z2444,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,Z772,Z1540,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,Z921,(R Z1737 u50 50),(R u56 Z2863 56)⟩,⟨⟨Z457,Z4079,Z457,Z457⟩,Z1123,(R u101 Z1932 101),Z3327⟩,⟨⟨Z594,(R Z4155 u50 50),Z594,Z594⟩,Z1296,Z2261,Z3750⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,Z795,(R Z1577 u63 63),(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,Z961,Z1799,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4098,Z481,Z481⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),Z3415⟩,⟨Z635,Z1384,(R u37 Z2291 37),Z3866⟩⟩,⟨⟨⟨Z87,Z3977,Z87,Z87⟩,(R u1 Z821 1),Z1597,Z2693⟩,⟨⟨(R u7 Z344 7),(R Z4044 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1004,Z1856,(R u57 Z3014 57)⟩,⟨⟨Z520,Z4117,Z520,Z520⟩,(R u56 Z1189 56),(R u57 Z2070 57),Z3495⟩,⟨Z696,Z1432,Z2346,Z3908⟩⟩,⟨⟨⟨Z162,(R Z3993 u50 50),Z162,Z162⟩,Z892,(R Z1654 u128 128),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z398 1),Z4062,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1075 u69 69) u117 117),(R u37 (R Z1888 u5 5) 37),(R u122 Z3202 122)⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,Z1219,(R (R Z2194 u44 44) u171 171),Z3641⟩,⟨(R u7 Z725 7),(R (R Z1495 u89 89) u125 125),Z2376,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,Z776,Z1545,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z289,Z4015,Z289,Z289⟩,Z932,Z1755,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z461,Z4084,Z461,Z461⟩,Z1127,(R u101 Z1936 101),Z3353⟩,⟨⟨Z598,(R Z4161 u63 63),Z598,Z598⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2267,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3964,(R u1 Z41 1),(R u1 Z41 1)⟩,Z799,Z1582,Z2626⟩,⟨⟨(R u71 Z321 71),Z4032,(R u71 Z321 71),(R u71 Z321 71)⟩,Z971,Z1818,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z485,(R Z4102 u63 63),Z485,Z485⟩,(R u71 Z1167 71),(R u56 Z2023 56),Z3427⟩,⟨(R Z651 u69 69),(R (R Z1391 u89 89) u123 123),Z2329,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z859 u89 89) u113 113),Z1614,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),(R Z4049 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,Z1866,(R u57 Z3110 57)⟩,⟨⟨Z526,(R Z4121 u50 50),Z526,Z526⟩,(R u56 Z1195 56),Z2117,Z3506⟩,⟨Z701,Z1439,Z2356,Z3912⟩⟩,⟨⟨⟨Z179,(R Z3998 u63 63),Z179,Z179⟩,Z901,(R Z1658 u128 128),Z2797⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4066,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1895 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4140,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1231 u120 120),(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨(R u71 Z742 71),(R (R Z1499 u89 89) u125 125),Z2383,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,Z780,Z1553,(R u57 Z2503 57)⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,Z943,Z1759,(R u57 Z2920 57)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u7 Z1135 7),(R u101 Z1940 101),Z3380⟩,⟨Z618,Z1341,Z2272,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z803,Z1586,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4036,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1831,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,(R u71 Z1174 71),(R u56 Z2030 56),Z3449⟩,⟨(R (R Z676 u30 30) u142 142),Z1422,Z2335,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z869,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,Z1870,(R Z3129 u63 63)⟩,⟨⟨Z535,Z4127,Z535,Z535⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3545⟩,⟨Z705,Z1444,Z2365,Z3916⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,Z905,(R u37 (R u1 Z1677 1) 37),Z2806⟩,⟨⟨Z446,Z4070,Z446,Z446⟩,Z1105,(R u37 Z1906 37),Z3317⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u57 Z1244 57),Z2251,Z3666⟩,⟨Z758,Z1531,Z2435,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1558,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z306 7),Z4023,(R u7 Z306 7),(R u7 Z306 7)⟩,Z950,Z1773,(R u57 Z2924 57)⟩,⟨⟨Z477,(R Z4092 u50 50),Z477,Z477⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),Z3386⟩,⟨Z628,(R (R Z1363 u28 28) u155 155),(R u37 Z2278 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,Z1591,Z2682⟩,⟨⟨(R u7 Z340 7),Z4040,(R u7 Z340 7),(R u7 Z340 7)⟩,Z997,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3001 57)⟩,⟨⟨Z512,(R Z4113 u63 63),Z512,Z512⟩,Z1183,Z2055,Z3472⟩,⟨Z685,Z1427,Z2341,Z3904⟩⟩,⟨⟨⟨Z157,Z3989,Z157,Z157⟩,Z881,Z1637,(R u56 Z2755 56)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,(R u37 Z1880 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z545,(R Z4131 u63 63),Z545,Z545⟩,Z1203,(R Z2165 u105 105),Z3613⟩,⟨(R u7 Z714 7),(R (R Z1470 u30 30) u157 157),Z2370,Z3921⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,Z913,Z1712,Z2850⟩,⟨⟨Z453,Z4074,Z453,Z453⟩,Z1109,(R u37 Z1911 37),Z3322⟩,⟨⟨Z586,Z4150,Z586,Z586⟩,(R u57 Z1251 57),Z2256,Z3691⟩,⟨Z765,Z1536,Z2450,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3944,(R u1 Z10 1),(R u1 Z10 1)⟩,Z773,Z1541,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z285,(R Z4011 u50 50),Z285,Z285⟩,Z922,Z1750,(R u56 Z2875 56)⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,Z1124,(R u101 Z1933 101),Z3328⟩,⟨⟨Z595,(R Z4156 u50 50),Z595,Z595⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2262,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,(R Z1579 u63 63),(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4028 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z964,Z1813,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z482,Z4099,Z482,Z482⟩,(R u71 Z1161 71),(R u101 (R u71 Z2000 71) 101),Z3417⟩,⟨Z637,(R Z1388 u89 89),(R Z2299 u173 173),Z3868⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R u65 Z840 65),Z1598,(R Z2694 u120 120)⟩,⟨⟨(R u71 Z362 71),Z4045,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1008,Z1858,(R u57 Z3015 57)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u56 Z1191 56),(R u57 Z2074 57),Z3500⟩,⟨Z697,Z1434,Z2348,Z3909⟩⟩,⟨⟨⟨Z163,Z3994,Z163,Z163⟩,Z894,(R Z1655 u128 128),(R u56 Z2769 56)⟩,⟨⟨(R u65 Z415 65),Z4063,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R u101 Z1889 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4137,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1220,(R (R Z2195 u44 44) u171 171),Z3644⟩,⟨(R u71 Z733 71),(R (R Z1496 u89 89) u125 125),Z2378,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z777,Z1546,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z290,(R Z4016 u63 63),Z290,Z290⟩,Z935,Z1756,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z462,Z4085,Z462,Z462⟩,Z1128,(R u101 Z1937 101),Z3357⟩,⟨⟨Z599,Z4165,Z599,Z599⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2268,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,Z800,Z1583,Z2627⟩,⟨⟨(R u71 Z327 71),(R Z4033 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z973,Z1819,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,(R u71 Z1169 71),(R u56 Z2025 56),Z3430⟩,⟨Z652,(R Z1392 u123 123),Z2330,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z864,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,Z1867,(R u57 Z3111 57)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1196,Z2122,Z3517⟩,⟨Z702,Z1440,Z2358,Z3913⟩⟩,⟨⟨⟨Z180,Z3999,Z180,Z180⟩,Z902,Z1659,Z2798⟩,⟨⟨Z440,Z4067,Z440,Z440⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1898 101),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z575,(R Z4141 u50 50),Z575,Z575⟩,(R Z1233 u120 120),(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨(R u71 Z745 71),Z1527,Z2389,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,Z782,Z1554,(R Z2511 u50 50)⟩,⟨⟨(R u7 Z303 7),Z4020,(R u7 Z303 7),(R u7 Z303 7)⟩,Z945,Z1760,(R u57 Z2921 57)⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R u7 Z1137 7),Z1957,Z3382⟩,⟨(R Z621 u5 5),Z1355,Z2274,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z804,Z1588,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4037,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z499,(R Z4108 u50 50),Z499,Z499⟩,(R u71 Z1175 71),(R u56 Z2031 56),Z3469⟩,⟨Z679,Z1423,Z2336,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z875,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1028,(R u37 Z1873 37),Z3158⟩,⟨⟨Z538,Z4128,Z538,Z538⟩,(R u56 Z1200 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3606⟩,⟨(R u7 Z707 7),Z1446,Z2366,Z3918⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z906,(R u37 (R u1 Z1678 1) 37),(R u56 Z2807 56)⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,Z1106,(R u37 Z1907 37),Z3318⟩,⟨⟨Z580,(R Z4146 u63 63),Z580,Z580⟩,(R u57 Z1245 57),Z2253,Z3668⟩,⟨Z761,Z1532,Z2437,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z790,Z1559,Z2594⟩,⟨⟨(R u7 Z311 7),Z4024,(R u7 Z311 7),(R u7 Z311 7)⟩,Z952,Z1787,(R u57 Z2925 57)⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),Z3390⟩,⟨Z629,(R (R Z1364 u28 28) u155 155),(R u37 Z2281 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3973,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z814 1),Z1592,Z2683⟩,⟨⟨(R u7 Z341 7),Z4041,(R u7 Z341 7),(R u7 Z341 7)⟩,Z999,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3002 57)⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,Z1184,(R Z2060 u120 120),Z3475⟩,⟨Z687,Z1428,Z2342,Z3905⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R Z887 u50 50),Z1644,(R u56 Z2757 56)⟩,⟨⟨(R u1 Z392 1),Z4058,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1054,(R u37 Z1882 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1209,Z2170,Z3632⟩,⟨(R u7 Z716 7),(R (R Z1472 u30 30) u157 157),Z2371,Z3922⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,Z917,Z1723,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z454,Z4076,Z454,Z454⟩,Z1112,(R u37 Z1913 37),Z3323⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,(R u57 Z1253 57),Z2258,Z3696⟩,⟨Z768,Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,Z774,Z1542,(R Z2483 u111 111)⟩,⟨⟨Z287,Z4012,Z287,Z287⟩,Z924,Z1752,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1125,(R u101 Z1934 101),Z3351⟩,⟨⟨Z596,(R (R Z4157 u50 50) u63 63),Z596,Z596⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2264,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3962,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1580,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,Z966,Z1814,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,(R u71 Z1163 71),Z2011,Z3424⟩,⟨Z644,(R (R Z1389 u89 89) u123 123),(R u101 Z2311 101),Z3872⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3979 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z843 65),Z1603,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z363 71),Z4047,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1017,Z1861,Z3052⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,Z1193,(R u57 Z2076 57),Z3501⟩,⟨Z699,Z1437,Z2349,Z3910⟩⟩,⟨⟨⟨Z164,Z3996,Z164,Z164⟩,Z895,(R Z1656 u128 128),Z2773⟩,⟨⟨(R u65 Z418 65),(R Z4064 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1083,(R u101 Z1890 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4138,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1222,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3645⟩,⟨(R u71 Z736 71),(R Z1497 u125 125),Z2380,(R Z3927 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,Z778,Z1549,(R Z2487 u128 128)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,Z938,Z1757,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,Z1129,(R u101 Z1938 101),Z3359⟩,⟨⟨Z605,(R Z4166 u63 63),Z605,Z605⟩,Z1331,Z2269,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3966,(R u1 Z44 1),(R u1 Z44 1)⟩,Z801,Z1584,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z328 71),Z4034,(R u71 Z328 71),(R u71 Z328 71)⟩,Z982,Z1822,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R u71 Z1171 71),(R u56 Z2028 56),Z3445⟩,⟨Z656,(R (R Z1393 u89 89) u123 123),Z2332,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z865,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2708 37)⟩,⟨⟨(R u71 Z367 71),Z4051,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,Z1868,(R u57 Z3112 57)⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,(R u56 Z1197 56),Z2124,Z3524⟩,⟨Z703,Z1442,Z2359,Z3914⟩⟩,⟨⟨⟨Z181,Z4000,Z181,Z181⟩,Z903,(R u37 (R u1 Z1666 1) 37),Z2799⟩,⟨⟨Z443,Z4068,Z443,Z443⟩,Z1103,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R u57 Z1239 57),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3663⟩,⟨(R u71 Z748 71),Z1528,(R Z2406 u63 63),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,Z785,Z1555,Z2579⟩,⟨⟨(R u7 Z304 7),Z4021,(R u7 Z304 7),(R u7 Z304 7)⟩,Z947,Z1763,(R u57 Z2922 57)⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u7 Z1139 7),Z1958,Z3384⟩,⟨(R Z625 u5 5),Z1358,Z2275,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z805,Z1589,Z2676⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z1841 u52 52) u164 164),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z503,Z4111,Z503,Z503⟩,Z1177,Z2033,Z3470⟩,⟨Z680,Z1425,Z2339,Z3902⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,Z876,Z1633,(R u37 Z2719 37)⟩,⟨⟨Z386,Z4055,Z386,Z386⟩,(R Z1046 u5 5),(R u37 Z1875 37),Z3166⟩,⟨⟨Z540,Z4129,Z540,Z540⟩,(R u56 Z1201 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608⟩,⟨(R u7 Z710 7),Z1447,Z2368,Z3919⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z907,(R u101 (R u65 Z1692 65) 101),(R u56 Z2813 56)⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,Z1107,(R u37 Z1908 37),Z3319⟩,⟨⟨Z581,(R Z4147 u50 50),Z581,Z581⟩,(R u57 Z1248 57),Z2254,Z3670⟩,⟨Z762,Z1534,Z2439,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3958,(R u65 Z33 65),(R u65 Z33 65)⟩,Z791,Z1564,Z2607⟩,⟨⟨(R u7 Z312 7),Z4025,(R u7 Z312 7),(R u7 Z312 7)⟩,Z954,Z1788,(R u57 Z2926 57)⟩,⟨⟨Z479,Z4094,Z479,Z479⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),Z3412⟩,⟨Z631,(R (R Z1365 u28 28) u155 155),(R u37 Z2285 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z817 1),Z1594,Z2688⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1001,Z1848,(R u57 Z3003 57)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u56 Z1186 56),(R Z2061 u120 120),Z3488⟩,⟨Z691,Z1430,Z2343,Z3906⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,(R Z889 u50 50),Z1649,Z2762⟩,⟨⟨(R u1 Z395 1),(R Z4059 u50 50),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1883 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,Z1210,(R (R Z2191 u44 44) u171 171),Z3633⟩,⟨(R u7 Z722 7),Z1487,Z2373,Z3923⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,Z918,Z1727,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,Z1114,(R u37 Z1914 37),Z3324⟩,⟨⟨Z591,(R Z4152 u63 63),Z591,Z591⟩,(R u57 Z1254 57),Z2259,Z3746⟩,⟨Z770,Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
