import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 96768366002312) (lf 136352864600136) (lf 96768366002312) (lf 96768366002312)) (lf 5436448781) (lf 68726792429645)) (node (node (lf 3288604689) (lf 12482723847) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 972894631594852500) (lf 16577781975)) (node (node (lf 119307817394327) (lf 126454307012636) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 53332555767837) (lf 3162371)) (node (node (lf 87045020344130017658339344) (lf 123157516910646) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1597507) (lf 6778560549) (lf 3375405))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 663631) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 15033171975) (lf 29138736029715) (lf 29138736029715)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 119857371906203) (lf 123156577386536) (lf 119857371906203) (lf 119857371906203)) (lf 139101174472891) (lf 123709890928845) (lf 3326217)) (node (node (lf 8265006124671624773776) (lf 125356808634426) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111747322053) (lf 135255904018630) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 139653010145376) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (lf 103366442524820) (lf 136903762026649) (lf 16980353213)) (node (node (lf 121508719730837) (lf 117659287601196) (lf 121508719730837) (lf 121508719730837)) (lf 139100905906333) (lf 69825498701855) (lf 3211543)) (node (node (lf 24741763391493) (lf 136352327729216) (lf 24741763391493) (lf 24741763391493)) (lf 40136939708425) (lf 8121098341) (lf 3227975))) (node (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 1744981) (lf 679987)) (node (node (lf 118209782161559) (lf 138548666662936) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297269) (lf 14832853203) (lf 17114603713)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 8523309087) (lf 1585320401457348640) (lf 3178785)) (node (node (lf 127005338443943) (lf 15436636262) (lf 127005338443943) (lf 127005338443943)) (lf 745549) (lf 7449960491) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 14228774996) (lf 1400875) (lf 1400875)) (lf 7315628109) (lf 110016824881924623630630988)) (node (node (lf 10805715081) (lf 548871) (lf 10805715081) (lf 10805715081)) (lf 132504104607913) (lf 47834326425623) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 139648446742556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433495704) (lf 68725718556749) (lf 3252619)) (node (node (lf 106113677910173) (lf 136351656640566) (lf 106113677910173) (lf 106113677910173)) (lf 811075) (lf 1933541) (lf 3522861))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (node (lf 11068262641749675245580) (lf 139652204838996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1712335) (lf 1957999)) (node (node (lf 15944596496389) (lf 15435874311) (lf 15944596496389) (lf 15944596496389)) (lf 102266796671155) (lf 119311441764505) (lf 17114816731)) (node (node (lf 51129237020685) (lf 136350717116456) (lf 51129237020685) (lf 51129237020685)) (lf 103916399599773) (lf 139103053717709) (lf 3326221)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 1026932878649893058) (lf 1108016365720617126) (lf 3326271))) (node (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 385067) (lf 138553766936676) (lf 385067) (lf 385067)) (lf 132505178546321) (lf 7584210993)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 136903761928345) (lf 8523735135)) (node (node (lf 8117414155484147122316) (lf 131952938975276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362559543) (lf 105785658228184424664121374) (lf 3375385)) (node (node (lf 29140078338053) (lf 13423370312) (lf 29140078338053) (lf 29140078338053)) (lf 5436416069) (lf 8120999977) (lf 3490121))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 1531274456545771540) (lf 2023603)) (node (node (lf 963870386419851398) (lf 98966515908636) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107875993) (lf 14698569883) (lf 16980517089)) (node (node (lf 53328528793625) (lf 131953475846196) (lf 53328528793625) (lf 53328528793625)) (lf 11732696719620588290078) (lf 15101321377) (lf 3506467)) (node (node (lf 1035923583082487942) (lf 16644595832) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12175328519692063703106) (lf 16040943787) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 15435874383) (lf 58827831861283) (lf 58827831861283)) (lf 14832771277) (lf 139104127639781)) (node (node (lf 1543675923) (lf 13422362631) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 1540278906820018198) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1126003273486450858) (lf 105180088500219139439820828) (lf 3350935)) (node (node (lf 106113677893785) (lf 12482797626) (lf 106113677893785) (lf 106113677893785)) (lf 1613893) (lf 15839568068) (lf 3375413))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 131955757547606) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1712209) (lf 69826438324327)) (node (node (lf 46730922074117) (lf 16643981319) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 136903762043081) (lf 2072701)) (node (node (lf 10478164982626875768844) (lf 100067101294636) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3260687)) (node (node (lf 6644097059) (lf 109964048269376) (lf 6644097059) (lf 6644097059)) (lf 98531217785703672605851654) (lf 6913040457) (lf 3440961))) (node (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 6107603027) (lf 16175194349)) (node (node (lf 47830836387863) (lf 10201194520) (lf 47830836387863) (lf 47830836387863)) (lf 1107986675685277862) (lf 9150593986187708924056) (lf 17114833137)) (node (node (lf 6375596059) (lf 100067638165556) (lf 6375596059) (lf 6375596059)) (lf 4362526767) (lf 140202833862871) (lf 3522841)) (node (node (lf 88255274414891845003001860) (lf 14228676692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12101424440460528091144) (lf 7583899689) (lf 3260747))) (node (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 121510599237843) (lf 137455463973042)) (node (node (lf 18143619751945) (lf 10469531676) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703129) (lf 53332555817045) (lf 16712081601)) (node (node (lf 53328528777241) (lf 102266795671606) (lf 53328528777241) (lf 53328528777241)) (lf 175926222913568) (lf 7181475939) (lf 3309861)) (node (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (lf 1794243) (lf 68726792478821) (lf 3539287)))) (node (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 17046683727) (lf 102816082665643) (lf 102816082665643)) (lf 13758931085) (lf 132507057823917)) (node (node (lf 3422740499) (lf 14227767303) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 10404369013426501156891) (lf 109962437656616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1126002723126591642) (lf 123709890977949) (lf 3547567)) (node (node (lf 123708011454621) (lf 13893058618) (lf 123708011454621) (lf 123708011454621)) (lf 55531042086981) (lf 6912794663) (lf 3506485))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812916909) (lf 126458870415456) (lf 130304812916909) (lf 130304812916909)) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 46732801122309) (lf 17046683655) (lf 46732801122309) (lf 46732801122309)) (lf 103366442524850) (lf 136904298930389) (lf 208915598884956)) (node (node (lf 121506572230797) (lf 13087637548) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472861) (lf 53332690034775) (lf 3358995)) (node (node (lf 29139809902627) (lf 123158187999296) (lf 29139809902627) (lf 29139809902627)) (lf 8486466157489704943750) (lf 7584145449) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 125354526933016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107986125593821334) (lf 6376087579) (lf 17114800353)) (node (node (lf 10805829783) (lf 13087703092) (lf 10805829783) (lf 10805829783)) (lf 8523358239) (lf 1843297) (lf 3326235)) (node (node (lf 56628540153895) (lf 15033983072) (lf 56628540153895) (lf 56628540153895)) (lf 972888033719779464) (lf 7449976939) (lf 3211601))) (node (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (lf 132504104607919) (lf 121510599237781) (lf 16712130743)) (node (node (lf 1261025489527685128) (lf 116558702215196) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280857) (lf 51133398294557) (lf 1144052860462039232)) (node (node (lf 35736342700049) (lf 109963377180726) (lf 35736342700049) (lf 35736342700049)) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3522857)) (node (node (lf 3288670217) (lf 123158724870216) (lf 3288670217) (lf 3288670217)) (lf 1679437) (lf 62129722662957) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 101166412513416) (lf 138551887888456) (lf 101166412513416) (lf 101166412513416)) (lf 6241755205) (lf 68726792429613)) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (lf 132504104607917) (lf 990909030104334484) (lf 16577781943)) (node (node (lf 119307280507017) (lf 131951865233436) (lf 119307280507017) (lf 119307280507017)) (lf 7084382990303170461848) (lf 68725987057741) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 125356540198966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 565315) (lf 59930162274341) (lf 3391789))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (lf 647239) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 123709622509781) (lf 16980599003)) (node (node (lf 119859250970779) (lf 125355600674856) (lf 119859250970779) (lf 119859250970779)) (lf 103916399665325) (lf 139103322218709) (lf 3178765)) (node (node (lf 8265006124671624741008) (lf 126456320278586) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377215173) (lf 135255904018598) (lf 3211583))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025420) (lf 126459138850916) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 132505178579145) (lf 1974385)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 123156845821996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401697964) (lf 69825364451415) (lf 3227927)) (node (node (lf 55528357437477) (lf 138551351017536) (lf 55528357437477) (lf 55528357437477)) (lf 5436416071) (lf 7584129097) (lf 3260743))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 35737416605713) (lf 51132995624981) (lf 1666398938913718322)) (node (node (lf 118209782210711) (lf 139648178307096) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 16846135515) (lf 16980582641)) (node (node (lf 18144022470681) (lf 123157382692916) (lf 18144022470681) (lf 18144022470681)) (lf 8523276335) (lf 1585320401457250336) (lf 3244321)) (node (node (lf 127005875314855) (lf 16107044931) (lf 127005875314855) (lf 127005875314855)) (lf 876621) (lf 109412288176133265261609002) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 32438613270563) (lf 14362001487) (lf 32438613270563) (lf 32438613270563)) (lf 6241755149) (lf 110016382146554406048989228)) (node (node (lf 11879456905) (lf 1597447) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 1540282755446358086) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 94569274638376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 51132995575837) (lf 3285391)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 1614019) (lf 15839568068) (lf 3178801))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 123159664394326) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1695943) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 123709622509769) (lf 17114816699)) (node (node (lf 10477894764999764770828) (lf 138549740404776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100906021037) (lf 121510330736797) (lf 3162383)) (node (node (lf 6644080675) (lf 139650460008506) (lf 6644080675) (lf 6644080675)) (lf 1026937276964839618) (lf 1108016365720617126) (lf 3350935))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 385063) (lf 139653278580836) (lf 385063) (lf 385063)) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 30238247673875) (lf 10201096216) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 9150593986187843240136) (lf 1720444884832075870)) (node (node (lf 8117414157133615890572) (lf 136350985551916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362559535) (lf 105785658228184424395685918) (lf 3408153)) (node (node (lf 55528894341157) (lf 1597519) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 6778593321) (lf 3162443))) (node (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 16846119067) (lf 16980517057)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 11732696716321784971294) (lf 15101272225) (lf 3522851)) (node (node (lf 1035927981531652230) (lf 16912449603) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1679555) (lf 1941613) (lf 3408215)))) (node (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833058) (lf 16107044943) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15906513101) (lf 130307900350637)) (node (node (lf 3422724115) (lf 13422878792) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 1540282755446259734) (lf 8523849851)) (node (node (lf 7969822190145161560200) (lf 105564391079976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1126003273486450842) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 123705863938201) (lf 13087752250) (lf 123705863938201) (lf 123705863938201)) (lf 46734412161093) (lf 1892455) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3359091) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068532859376786243596) (lf 136353804124246) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 53331750395977) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 119311441666201) (lf 68727732019293)) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472885) (lf 8265136760400524181660) (lf 3293455)) (node (node (lf 6644129827) (lf 12885549120) (lf 6644129827) (lf 6644129827)) (lf 127008023060679) (lf 6913040425) (lf 3473729))) (node (node (node (lf 9887797121270329483268) (lf 3441021) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 5704933395) (lf 16175177905)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 1107986675685277846) (lf 6376104027) (lf 17114833121)) (node (node (lf 253975) (lf 102266661453876) (lf 253975) (lf 253975)) (lf 4362526751) (lf 140202699612375) (lf 3195163)) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (lf 972891882211819716) (lf 8120770601) (lf 3293515))) (node (node (node (lf 1140957193) (lf 11275395112) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 119311307530437) (lf 17114800375)) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 68725987057755) (lf 16711950529)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 106115557171361) (lf 6778806307) (lf 3227943)) (node (node (lf 26940786663433) (lf 13422420040) (lf 26940786663433) (lf 26940786663433)) (lf 1925315) (lf 59930565189677) (lf 3490139)))) (node (node (node (node (lf 2483200005) (lf 3391851) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (lf 15906611405) (lf 139104396091597)) (node (node (lf 82814444134824463330082835) (lf 14228185172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 9076798002144061571222) (lf 8523833451)) (node (node (lf 10404369013426501148690) (lf 11274936360) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187765) (lf 139103053766869) (lf 3178761)) (node (node (lf 106113677861009) (lf 116560715481146) (lf 106113677861009) (lf 106113677861009)) (lf 55531042021381) (lf 61029808365639) (lf 3522869))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580123788) (lf 131956428636256) (lf 846773498580123788) (lf 846773498580123788)) (lf 53331750363153) (lf 140203907735783)) (node (node (lf 83418980732527781374738436) (lf 17046757502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571348) (lf 123709622493337) (lf 1711436586065690716)) (node (node (lf 103914654638229) (lf 109962706092076) (lf 103914654638229) (lf 103914654638229)) (lf 103915996946589) (lf 69825498701915) (lf 3178773)) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (lf 1646665) (lf 8121016393) (lf 3178821))) (node (node (node (lf 112160656195725) (lf 3359103) (lf 112160656195725) (lf 112160656195725)) (node (lf 35737416622125) (lf 138555109113976) (lf 35737416622125) (lf 35737416622125)) (lf 14698586323) (lf 1007667)) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719541) (lf 6107586587) (lf 17114800321)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 3959873583) (lf 53332690051153) (lf 3391773)) (node (node (lf 56628540137507) (lf 15301640259) (lf 56628540137507) (lf 56628540137507)) (lf 972891882211819656) (lf 7315742819) (lf 3244369))) (node (node (node (lf 2214731785) (lf 12080701492) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 119311307415701) (lf 17114783975)) (node (node (lf 1261025489527668744) (lf 117658213859356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288604825) (lf 68725718605853) (lf 1144052859925168320)) (node (node (lf 53328528744465) (lf 12214460470) (lf 53328528744465) (lf 53328528744465)) (lf 12953526433) (lf 1876069) (lf 3195179)) (node (node (lf 10920688686960707141640) (lf 125357748158536) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448837) (lf 68727060930637) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 828759099802173576) (lf 139651399532616) (lf 828759099802173576) (lf 828759099802173576)) (lf 7315497029) (lf 59930162339885)) (node (node (lf 5436219409) (lf 12885426183) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 990910679573102740) (lf 16577650871)) (node (node (lf 119309428007061) (lf 136349911810076) (lf 119309428007061) (lf 119309428007061)) (lf 9150449853405433594024) (lf 53332555702301) (lf 3195139)) (node (node (lf 87046201075363972919820304) (lf 126456051843126) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 581699) (lf 13134568224772871192612) (lf 3440941))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 136353669906516) (lf 59926672416805) (lf 59926672416805)) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 29139004465171) (lf 15301640199) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 119311441764553) (lf 16980598971)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 123709890928797) (lf 3195149)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 130857387475110) (lf 3244351))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 132506252353737) (lf 7584211053)) (node (node (lf 98966516727957) (lf 100065759117336) (lf 98966516727957) (lf 98966516727957)) (lf 3691405335) (lf 123709622395033) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 125355869110316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401632412) (lf 69825364418591) (lf 3277079)) (node (node (lf 29139809902597) (lf 139650862661696) (lf 29139809902597) (lf 29139809902597)) (lf 44535120453641) (lf 7584129065) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 51132995510293) (lf 2056439)) (node (node (lf 819742003801809030) (lf 92369446043676) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115288719513) (lf 14832853147) (lf 16980582625)) (node (node (lf 35736342749213) (lf 125356405981236) (lf 35736342749213) (lf 35736342749213)) (lf 8523276319) (lf 1585320401323032608) (lf 3277089)) (node (node (lf 127005875364007) (lf 16107724912) (lf 127005875364007) (lf 127005875364007)) (lf 745539) (lf 16040960235) (lf 3490133)))) (node (node (node (node (lf 1589382) (lf 3514795) (lf 1589382) (lf 1589382)) (node (lf 58826892337187) (lf 15033172047) (lf 58826892337187) (lf 58826892337187)) (lf 7315496973) (lf 132507057873125)) (node (node (lf 14026940553) (lf 1105987) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 12617996332616565440534) (lf 16711884985)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11585104749883086422042) (lf 68725718556701) (lf 3293443)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 1630403) (lf 1876164) (lf 3309873))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 125358687682646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1827023) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 16107044871) (lf 46731190542357) (lf 46731190542357)) (lf 169328347856932) (lf 136904298930391) (lf 16846250171)) (node (node (lf 10478164982626875818004) (lf 139649252048936) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139100906021021) (lf 139103053717661) (lf 3211535)) (node (node (lf 2886000675) (lf 12885450816) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 7584145509) (lf 3375425))) (node (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (node (lf 909359) (lf 131956831289446) (lf 909359) (lf 909359)) (lf 1728595) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 13087473688) (lf 47830433718291) (lf 47830433718291)) (lf 135801968320663) (lf 9150593986187843240088) (lf 1148555360443678942)) (node (node (lf 270367) (lf 138550008840236) (lf 270367) (lf 270367)) (lf 4362559519) (lf 105785658223678075989245982) (lf 3424537)) (node (node (lf 55528894275589) (lf 1695939) (lf 55528894275589) (lf 55528894275589)) (lf 4899512329) (lf 8121098313) (lf 3195211))) (node (node (node (lf 1433735) (lf 10469212167) (lf 1433735) (lf 1433735)) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 18143619768341) (lf 102265050841116) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297241) (lf 9224371956933029675162) (lf 16980385985)) (node (node (lf 18143888220177) (lf 138550545711156) (lf 18143888220177) (lf 18143888220177)) (lf 1581121) (lf 8302034753247350751392) (lf 3178789)) (node (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (lf 1794253) (lf 68727060930667) (lf 3424599)))) (node (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318609451) (lf 16643981391) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832738501) (lf 139104127639725)) (node (node (lf 5570207763) (lf 1105999) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 122610110881991) (lf 8389615723)) (node (node (lf 1269787) (lf 11274838056) (lf 1269787) (lf 1269787)) (lf 1126003273486385306) (lf 105181121517887267174711324) (lf 3449251)) (node (node (lf 106113677893777) (lf 109963645616186) (lf 106113677893777) (lf 106113677893777)) (lf 55531042054213) (lf 7449927751) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3391859) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 138552827412566) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192781) (lf 110621361574202983892762670)) (node (node (lf 29139004465157) (lf 16912449543) (lf 29139004465157) (lf 29139004465157)) (lf 169328347742228) (lf 136903762043033) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 105564659515436) (lf 121506840682651) (lf 121506840682651)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3326223)) (node (node (lf 87650737709102135901454371) (lf 116561118134336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7896134315035445444742) (lf 8121098343) (lf 3506497))) (node (node (node (lf 9887797121271134789636) (lf 3473789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 9076626847213796245654) (lf 6241869907) (lf 17114833089)) (node (node (lf 778271) (lf 105565196386356) (lf 778271) (lf 778271)) (lf 8523358263) (lf 8265145767599913156766) (lf 3244315)) (node (node (lf 30239321546787) (lf 14362894422) (lf 30239321546787) (lf 30239321546787)) (lf 7969930299079227113608) (lf 13282160192310947151912) (lf 3342667))) (node (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (lf 106114751783081) (lf 121510330785989) (lf 16712130791)) (node (node (lf 1261025489527685140) (lf 109961632350236) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 53332555816989) (lf 16175079617)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 106115557105825) (lf 7181492323) (lf 3309863)) (node (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (lf 1925339) (lf 68726792478765) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 128654538801323) (lf 123159530176596) (lf 128654538801323) (lf 128654538801323)) (lf 14832738445) (lf 139104396091565)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 9076770979996205891734) (lf 8523833435)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 121510733455517) (lf 3211529)) (node (node (lf 123708011454617) (lf 117660227125306) (lf 123708011454617) (lf 123708011454617)) (lf 97926681079912863791333380) (lf 61029808136231) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877965025450) (lf 136354475212896) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 62128917192721) (lf 140203773485287)) (node (node (lf 99516339658901) (lf 85772107743256) (lf 99516339658901) (lf 99516339658901)) (lf 101167217918100) (lf 136903762026697) (lf 208915598770268)) (node (node (lf 121506840682645) (lf 11543371820) (lf 121506840682645) (lf 121506840682645)) (lf 139100905971885) (lf 69825498701911) (lf 3195157)) (node (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (lf 44535120453701) (lf 8121016361) (lf 3227973))) (node (node (node (lf 112161729937549) (lf 3383707) (lf 112161729937549) (lf 112161729937549)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 14698602707) (lf 811091)) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974313) (lf 104576584825608357357961242) (lf 17114734817)) (node (node (lf 14966579355) (lf 12080242740) (lf 14966579355) (lf 14966579355)) (lf 8523309111) (lf 53332690051105) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 15302418532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 972891882211803272) (lf 7315742763) (lf 3342673))) (node (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 990910679573217476) (lf 17114783959)) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184553) (lf 53332555767885) (lf 1144050660901912768)) (node (node (lf 53330676293657) (lf 116560447045686) (lf 53330676293657) (lf 53330676293657)) (lf 12953460897) (lf 59930162520101) (lf 3244331)) (node (node (lf 828759099802173576) (lf 126457259802696) (lf 828759099802173576) (lf 828759099802173576)) (lf 6241787981) (lf 68727060930605) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 101166882300040) (lf 14227767375) (lf 101166882300040) (lf 101166882300040)) (lf 5167947789) (lf 68726792233005)) (node (node (lf 82209907429036952849055752) (lf 12886007872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 1761367) (lf 9372063017957162926262)) (node (node (lf 119309428072601) (lf 138548935098396) (lf 119309428072601) (lf 119309428072601)) (lf 9150449853405433594008) (lf 68725987057693) (lf 3227907)) (node (node (lf 88521357631641) (lf 131953610063926) (lf 88521357631641) (lf 88521357631641)) (lf 680003) (lf 15839568068) (lf 3457325))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 138552693194836) (lf 59926672416781) (lf 59926672416781)) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 136903762043093) (lf 17114816747)) (node (node (lf 51129505521677) (lf 131952670539816) (lf 51129505521677) (lf 51129505521677)) (lf 139100906021045) (lf 123709890863261) (lf 3244301)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 954875284611965122) (lf 135255433986214) (lf 3277119))) (node (node (node (lf 756688309946753158) (lf 3539321) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 401455) (lf 136354743648356) (lf 401455) (lf 401455)) (lf 123709085524113) (lf 7584211025)) (node (node (lf 116558702772373) (lf 102264782405656) (lf 116558702772373) (lf 116558702772373)) (lf 3691307031) (lf 136904298930329) (lf 8523833455)) (node (node (lf 8117414157133615939724) (lf 126455380754476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808193998979228) (lf 105784551419033653416149022) (lf 3326231)) (node (node (lf 55528894308389) (lf 13422362691) (lf 55528894308389) (lf 55528894308389)) (lf 4899528713) (lf 8121000009) (lf 3424585))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 1531274456545771588) (lf 2023635)) (node (node (lf 963857191877664902) (lf 94568469331996) (lf 963857191877664902) (lf 963857191877664902)) (lf 136902151184567) (lf 14967070875) (lf 16980582593)) (node (node (lf 35736342749209) (lf 126455917625396) (lf 35736342749209) (lf 35736342749209)) (lf 11732417493144888000542) (lf 15101321437) (lf 3457315)) (node (node (lf 819750800968704134) (lf 16643981379) (lf 819750800968704134) (lf 819750800968704134)) (lf 876611) (lf 15906726059) (lf 3539285)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 15301640271) (lf 58827831877675) (lf 58827831877675)) (lf 14027432133) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 1597575) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 1540282755446358038) (lf 136905708208312)) (node (node (lf 7969822186296669536392) (lf 100066832859176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 68725718491165) (lf 3326211)) (node (node (lf 88521223381137) (lf 105565599039546) (lf 88521223381137) (lf 88521223381137)) (lf 1728707) (lf 15839568068) (lf 3309875))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 126458199326806) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1958095) (lf 69826572574767)) (node (node (lf 29138736029701) (lf 16107233392) (lf 29138736029701) (lf 29138736029701)) (lf 169328347856916) (lf 123709622509721) (lf 16846119099)) (node (node (lf 10478164982626875817996) (lf 98967589650476) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557138605) (lf 139103053652125) (lf 3244303)) (node (node (lf 3422871587) (lf 13087801408) (lf 3422871587) (lf 3422871587)) (lf 56630687899719) (lf 8121016421) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 9150593986187843141784) (lf 17114833145)) (node (node (lf 253979) (lf 139649520484396) (lf 253979) (lf 253979)) (lf 8523358267) (lf 140202833862875) (lf 3490073)) (node (node (lf 88255274378863047984037892) (lf 14227767363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5436416009) (lf 8121098281) (lf 3244363))) (node (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494649641645491159056) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703145) (lf 1810525) (lf 16712081633)) (node (node (lf 35736342732825) (lf 139650057355316) (lf 35736342732825) (lf 35736342732825)) (lf 4362477601) (lf 6913040483) (lf 3227941)) (node (node (lf 26940786663461) (lf 17046683715) (lf 26940786663461) (lf 26940786663461)) (lf 1925325) (lf 62129722712109) (lf 3490135)))) (node (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 16912449615) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15906480325) (lf 139104396091621)) (node (node (lf 1812127763) (lf 1695879) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 13087604776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224218816401005428890) (lf 123709890978005) (lf 3514795)) (node (node (lf 123705863938193) (lf 12482895930) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 7449927719) (lf 3473717))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 125359358771296) (lf 130303739125901) (lf 130303739125901)) (lf 53331750395921) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 123709622493385) (lf 208915598884972)) (node (node (lf 121506572230805) (lf 11543273516) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472877) (lf 1826911) (lf 3457297)) (node (node (lf 24741763391523) (lf 117660629778496) (lf 24741763391523) (lf 24741763391523)) (lf 8486430125394151096454) (lf 7584145481) (lf 3522881))) (node (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 5839151123) (lf 1007715)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (lf 1107986675685179542) (lf 8255168603) (lf 17114800369)) (node (node (lf 10805829787) (lf 12080144436) (lf 10805829787) (lf 10805829787)) (lf 8523358255) (lf 9371954918371161129118) (lf 3277083)) (node (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (lf 936859236700815496) (lf 1925227) (lf 3178833))) (node (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (lf 132503030849705) (lf 121510599237829) (lf 16712130775)) (node (node (lf 1261021641035644936) (lf 10469629980) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 68725718605909) (lf 1144052860462170336)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 12953559201) (lf 7181459491) (lf 3424553)) (node (node (lf 3288670245) (lf 117661166649416) (lf 3288670245) (lf 3288670245)) (lf 1053962173398220994) (lf 68727060930661) (lf 3195229)))) (node (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 128655344124075) (lf 125358553464916) (lf 128655344124075) (lf 128655344124075)) (lf 15906480269) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 14362402902) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 9076798002144061472918) (lf 17114833147)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 139103053766813) (lf 3227913)) (node (node (lf 8264866511433774596240) (lf 123157785346106) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 97926681115943859833552900) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062946280693907596) (lf 138553498501216) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 103366241173652) (lf 119311307448473) (lf 16980484317)) (node (node (lf 121508719763613) (lf 116559775957036) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971869) (lf 53332690001951) (lf 3227925)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 4899528773) (lf 6912811049) (lf 3211591))) (node (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (lf 981902380739748034) (lf 811059)) (node (node (lf 118208171548823) (lf 136349643374616) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 14967087323) (lf 17114734785)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 8523309103) (lf 1585320401457348688) (lf 3522845)) (node (node (lf 100617059377319) (lf 15435874371) (lf 100617059377319) (lf 100617059377319)) (lf 630851) (lf 7449960547) (lf 3375445))) (node (node (node (lf 5435957257) (lf 12214919222) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 990910679573217428) (lf 17114783927)) (node (node (lf 119307280507029) (lf 125354795368476) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184537) (lf 68725987057749) (lf 1135043461647171776)) (node (node (lf 53330676293649) (lf 117659958689846) (lf 53330676293649) (lf 53330676293649)) (lf 869298094524989600) (lf 7315693605) (lf 3309867)) (node (node (lf 101166882300070) (lf 131954818023496) (lf 101166882300070) (lf 101166882300070)) (lf 7315529805) (lf 62129722466349) (lf 3277151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29862e085af1499 0x298452185b51489 0x298e1d1847c94c3 0x299627a85390ac1) (w 0xae2533c0d30921 0xbdc3474a6985ea 0x29b60f1820494d7 0x62e0cb818b00dd)) (q (w 0x1e2a0cbc32f0571 0x194136872b1092 0x29c6428879294df 0x1c443874a73907a) (w 0x1a6435b470f8016 0x29de38a879494eb 0xaf253cc5eb0b11 0x20e43e74a7b85ea))) (q (q (w 0x29f600583e90e0e 0x162253fc09d057d 0x21443f04a818c2e 0x1ede38c87b69507) (w 0x802542c293055d 0x20c440a4a8784b2 0x2c3848706902b 0x1c14425872c8e0f)) (q (w 0x1ec2384c00b00ca 0x2a2e41f8a899082 0x32546c2df0579 0x1e724e4c8931392) (w 0xfc103479d90ba 0x2a4606082bc951f 0x1ebc549c851109d 0xaba54bc6b9152b)))) (q (q (q (w 0x1c5c3f24a99852a 0x2a7653b88529537 0x162254fc1c70559 0xe442354aa18c32) (w 0x2a960e582ac9547 0xab2047c057011d 0x141c2b04aa7837e 0x19438887349553)) (q (w 0x2aae19282be8e6b 0x1c6a556c0c3057d 0x19401e872b1092 0x2ac64198662955f) (w 0x1e62559c50d0d71 0x21744264ab59536 0x20ce33186b91066 0x1e4c55bc8510e95))) (q (q (w 0x2aee22c84969573 0x19c255ec7190f35 0x21043f64abf88b6 0x78c2d3486190c2) (w 0x2b0e29686c29583 0x1582562c16f06e1 0x56c0724ac78a7a 0x2b2e420883e9593)) (q (w 0xb4a566c6a50ce1 0xa8c15c4acf8546 0x216e42e885a95a3 0x1582569c4c10d1d) (w 0x2b5e2808ad582ee 0x1e7a121c04b0485 0x19dc347479f8e32 0x2b6e33782bc95b3))))) (q (q (q (q (w 0xae256ec6790d1d 0x2b861518adf864e 0x1272571c5e50b41 0x1ebc1b84ae588b2) (w 0x213c428880695cf 0x202a575c56115d3 0x2bb63da880b901a 0x11fa577ca9506e1)) (q (w 0x184c2c44af18a4a 0x2bd6239858c95e7 0x2bde15182e10579 0x1f3257cc3f50a69) (w 0x1941f4872d1096 0x2bf60ae812095f7 0x80a57fc85b1009 0xbbc1014b0185ea))) (q (q (w 0x13242598a329607 0xbe417a8928960b 0x2c2658289c8960f 0x287451486d91449) (w 0xbc417a89129617 0x1c543f1846e961b 0x2c4606082c0961f 0x32589c3a30b0d)) (q (w 0x1ba4c9c9931106 0x2892504c89b1412 0xf6a58ac4c9097e 0xa9415c4b17888a) (w 0x2c6e1d183d89633 0x245e48b88730019 0x1b0a58ec61f0b11 0x2a0c41e4b1f8cda)))) (q (q (q (w 0x2c8e13d81fc9643 0x2c8a592c3a30b19 0x212c3bd4b2385f6 0x2c9e53887ae8ef7) (w 0x2ca649a82891291 0x2ca413d827f137d 0x2cae13f82009653 0x2cb613d82ef03f9)) (q (w 0x32597c8410f09 0x324f4c8b313d2 0x1e524f2c8af13ca 0x21443c14b2f965e) (w 0x1d4e42587528f07 0x169a598c50108dd 0x26bc0064b338766 0x19f424d49af910e))) (q (q (w 0x1af259bc551166b 0x103c2254b398a1a 0x11aa225c3db07b2 0x6740854b3b889e) (w 0x2cfe2838130967b 0x159438ac7151011 0xf6420783aa9683 0x116c23f43ab87b6)) (q (w 0x2d0e1c5858c881f 0x32409c8511025 0x1ba49cc8771272 0x20c43c3427584ea) (w 0x1d7e38c875e8f0f 0x10a6214842b07b5 0x215a5a2c02d0405 0x19a416b4b47901a)))))) (q (q (q (q (q (w 0x1c5c42242d7859e 0xe2c1c683d89693 0xac25a6c00d1697 0x23340064b4f8526) (w 0x201c2b148cd90d6 0x2d4e332831296a3 0x19dc1dc4b5585a6 0x196435c4b578cea)) (q (w 0x2d6e34c86b896b3 0x1ada5a1cb430019 0xdc25aec6930c06 0x25640064b5f9516) (w 0xecc340849c92b3 0x2d8e355831896c3 0x1f0e3a288270f85 0x2d963c9871315cd))) (q (q (w 0x78c1014b67856a 0x2dae13f820696d3 0x1d6a5b6c6170b21 0x187c2c3475b90a2) (w 0x2dc655a82b296df 0x1ba44dc89b0019 0x13fc2b24b7383be 0x2dde42d884c96eb)) (q (w 0x25625bcc86f0019 0x23cc5bc495990f6 0x1c4c41e868a91e7 0x226a5bcc7930e27) (w 0x274625f889b93a2 0x325bdc4c913d1 0x85a4ecc8a313b2 0x2df611482330bba)))) (q (q (q (w 0x1f525bfc1df059d 0x1c463a383e90e22 0x2d56153811d16a9 0x11fa5c0c1930215) (w 0x25dc0064b8388b2 0x26ec30b89be92ef 0x27364e6800c970b 0x1a2a5c3c2950565)) (q (w 0x1c5c3ae4b5f96be 0x1d7619183128e2f 0xb4a5c4c7cd07d1 0x13dc2364b8b8d0a) (w 0x8641884b8d88a2 0x2e4608e8312971f 0x1ae25c9cb8f00de 0x18c43654b958cb6))) (q (q (w 0x2e662628b80972f 0x214c3f1c8410fc5 0x2e76330846a9737 0x123a5cfc0b3055e) (w 0x139c2ab4ba1889e 0x9541884ba382ba 0x214a5d2c5e50c82 0x2a7435b4ba79082)) (q (w 0x2eae34986b69753 0xab25d6c84b0e09 0x1f2c1f44baf852a 0x9e403747038e06) (w 0x1141034279851a 0x16823e5c2fb051b 0x78c2d14bb18766 0x9de13b806e9767))))) (q (q (q (q (w 0x16225dac0dd00dd 0x116c2414bb78c22 0x1c04424873a9773 0x1e9a39dc00b0176) (w 0xdac5ddc731104e 0xc6c58c4bbd80ca 0x2efe27281209633 0x1fa25e0c2a70625)) (q (w 0x2cc15a47e990ba 0x2ee628d8bb89787 0x2f160be8aef0d6d 0x2f1e01180250591) (w 0x2cca539ca73055d 0xa545534b338d02 0xcac10d82409793 0x2a26544874c9797))) (q (q (w 0x1d3a5e6c6190b15 0x3d44228bcf901a 0x2f4e0ad812297a3 0x27c64f888bb0019) (w 0x1f425eac253043d 0x1fe4385c3e90e16 0x2f5e34f89f08fa3 0x11aa539ca730d15)) (q (w 0xba41694bd98166 0x3ea5eec0e117b7 0x3841694bdf8076 0x14041ca846e97c3) (w 0x3d25f2c0b717c7 0xbac1694be782fa 0x2fae2ae80f497d3 0x12725f6c4c90d1d)))) (q (q (q (w 0x2adc3f04bef81c2 0x1f3e3e783e897e3 0x29025f9c4390ac9 0xbbc15c4bf58dca) (w 0x1dde420877697ef 0x1caa5fcc1e305a1 0x110403287d71092 0x90602c824097f7)) (q (w 0x120a5fec15d0245 0x2ffe335847d020a 0xaea600c0c30575 0x2ae407d4c038182) (w 0x1cb63968064980b 0x1d3238cc7190ea1 0x17dc35b474d9082 0x301e5a3874e8ea3))) (q (q (w 0x1ba23dc47b0b19 0x11a2140c28104e6 0x1aee35d8c099736 0x11a2605c5370941) (w 0x303e1588c0d8cc2 0x2d3a3c9c7930fc2 0x32c3844c11838e 0xa4c1564c13819e)) (q (w 0x305e32c8468982b 0xae260cc4ff08d1 0x30763348c1b864a 0x3ea60fc03103f9) (w 0xcc41604c218166 0x2d065a0883e9847 0x1204612c66f057d 0x30645cd86b8984f))))))) (q (q (q (q (q (q (w 0x1c4e389884e9853 0x213e29284b70909 0xb22615c52d08fd 0x2ae41574c2d8526) (w 0xdc2618c0fb185f 0x30d607c8c339512 0xb6261bc2e1159d 0x2adc3c94c3983a6)) (q (w 0x1e4e05984ff01f6 0x2ade1528323057d 0x1d3e3a78b490d15 0xb023eac7d507d1) (w 0x141c35c4b4985de 0x133a61ec6991877 0x30fe241848508b2 0x1f8405b8c0d14e5))) (q (q (w 0x3106345883d10a2 0x1a3a621c41d00b5 0x2ad42344c458cea 0xb02623c2af156b) (w 0x11742ab4c4985ee 0x1fb2625c49d093e 0x123c38ac5610e2a 0x16823f6c0d302e2)) (q (w 0x119a626c67b0c76 0x20e438f4b219642 0x2cc05b81808e3f 0x1ef641c87bc989f) (w 0x1c0642487010015 0x15e02b818f0295 0x314622a85390915 0x126a629c5e90439)))) (q (q (q (w 0x2e5262ac0c90a6e 0x2e9c35c4c578e26 0x315c53947958f2a 0x315e2c48982974f) (w 0x29ca441c88300dd 0x1c4c35c4c598cc2 0xaba62ec69318b7 0x78c59947958f2a)) (q (w 0x31865bc82ac98bf 0x12424eac9d50019 0x1141014c63889e 0x319e38986bc98cb) (w 0x31a635c865908cd 0x210442888530fc2 0x1af241fc83f107a 0x2d6a3f2c7e5168e))) (q (q (w 0x1fa441d4b478e26 0x9d6143827498d7 0xf6a143c8530d71 0x224a636c029005e) (w 0x27f2637c8730ba6 0x2492638c9190b7a 0x31c663885d30b76 0x31ce016802f0b51)) (q (w 0x31d60e581bf1245 0x16825d8c6811761 0x137c24b4c778c52 0x162c51b44e189c2) (w 0x31e60ef82d08b17 0xb4c16880dd16e5 0x27864f0800c96e7 0x31724bbc87f12ed))))) (q (q (q (q (w 0x113c2344c7b89de 0x31fe2c689ba98fb 0x113c590cb210d15 0x21bc5cc886a9903) (w 0x32437c02b0052 0x112404743f187e2 0x26ac29e899c811f 0x13941894c83933e)) (q (w 0x107402e44e389c6 0x71c4a2441d8286 0xc54336830e990b 0xc564138730861f) (w 0xda4398cbbb00c9 0x2eee1c883d6904f 0x127a643c0310215 0x1ae2644c6810766))) (q (q (w 0x199c24f4c8b8d26 0x13bc35c44998932 0x1a4c143449f8d26 0x32362e78910850f) (w 0x1d823cac0b70f29 0x6043b0c72b1092 0x19a4250418180ca 0x324634085aa991f)) (q (w 0x324e44f85370931 0x122a64ac2fb06fd 0x1921dec55f077a 0x150c57d47618ec2) (w 0x1145b545438a8a 0x2dae0e38a448a8b 0xc422d4c63b0b51 0xa9c64bc6ad0436)))) (q (q (q (w 0xa9c1948c969933 0x2ece3418bb2992f 0x1ae2441c9991105 0x154436649999812) (w 0x22ec33f82d89813 0x2e9a64dc02b005a 0x2a7415a4c9d816e 0xaba650c6b9193f)) (q (w 0x1e6c3f08c0d981a 0x211c41e87b910a2 0x1a1407182d28f37 0x328e42d883a8fc3) (w 0x18cc3e6884b1045 0x13fc5a347cd87d2 0x106020808e968f 0x1c22047c6ad0621))) (q (q (w 0x45c1864ca5814e 0x2ac642e8ab0994f 0x1ad2654c0451361 0x1e82655c6930e26) (w 0x1c4c35b47a190ba 0xa545394cad8d32 0x32c629b86cc995f 0x2912659c09d169d)) (q (w 0x2a65ac5c90b9e 0xb8c1bf47058e0a 0x32e60598a98996f 0x1c1a1b3c73106cd) (w 0x1cc614c8297038a 0x32ee33f86ab0d99 0x1e5265ec6290d99 0x2eb43a047958a1a)))))) (q (q (q (q (q (w 0xc540324bad8016 0x113c069848e862b 0x32762868c9c997f 0x32660cc170d71) (w 0xac56449dd93ba 0x2e8e2168ba29593 0xeda629c25518a5 0xe341da43b7871a)) (q (w 0xee61c683b8876b 0x19022aac42d0aa9 0xe2c1d44641885e 0x117e1c7845e8753) (w 0x7aa216c42d0aad 0xb40f341eb805a 0x155e217863e83cf 0x3920f4c02d03d1))) (q (q (w 0xac07440e58056 0x39e01580e681d3 0x11a024c0290091 0xe2c1d340478052) (w 0x18fe1c68b56874f 0x36a5abc679186d 0x10942a540db8046 0x10fe210843e8a97)) (q (w 0xf21d8c0270761 0xe0c1cf403d8042 0x15262128548873f 0x15322a3c4250a8d) (w 0x109c31a454d884a 0x18ce21386328c6b 0x11021cec3830739 0xe242bc44418842)))) (q (q (q (w 0x77601281dc8af3 0x2c0206cc02301b1 0xa9c5bf4b01808a 0x2e3e1538b8e96ff) (w 0x2aba5e5c6151795 0x2d2c1d54aaf8042 0x10be2178ba48757 0x2e4a3e6c4270f99)) (q (w 0x8c6094b4b854e 0x2dce1748b729727 0x192005c70d0015 0x1cac032470d8e5e) (w 0x19639980648e57 0x26a043c737010d 0x1d9c0da409b8e72 0x1cce3b481b48e5f))) (q (q (w 0xa820dac76b0369 0x1f4c1f442a18f1e 0x13763f984dc87d3 0x178a2bcc8110af1) (w 0x20642f147379036 0x1ce641a86628bc7 0x26a331c8370cc5 0x21742f1409b90ba)) (q (w 0x1d9e418882e8bc7 0x1cba043c831010d 0x20343e4472f9062 0x1dae40687ee8ed3) (w 0x1cda26ec80d09b9 0x214439c473790a2 0x1e3e42087c68e73 0x1e22331c8410cc5))))) (q (q (q (q (w 0x1ee43bc47898f72 0x6d63dc81b48ef3 0x1caa3dcc8490ff5 0x212c392472b9092) (w 0x1cf6425873c8e4b 0x207a3e3c84b0fed 0x212c38247c99096 0x1f4e4258b888e0b)) (q (w 0x1f022bcc84b0af1 0x20e439f47c19072 0x1d0e41c87428e7f 0x1dca3b7c8390edd) (w 0x20e440b47739072 0x2e400800a8fdf 0xfa2032c80100c9 0x1eac39043e99002))) (q (q (w 0x1ca63d587288e43 0x1d623a3c7ab0e8d 0x1eac3d447598f56 0xe2e1c5800c8f53) (w 0x321f5c3eb0019 0xfcc006438f871e 0xe061c0800c87e7 0x321c6c38d0019)) (q (w 0x272c00647ab9116 0x364f6800c8fe7 0xec21fbc88f07ed 0x27321d8c423070a) (w 0x10ac1db47f7912e 0xed621583b4876f 0x18fa1dcc42b0771 0x22341c0442b8856)))) (q (q (q (w 0xe36017838c8703 0x1fca31fc01f0f55 0x225c1fb47ab912a 0x1fce45389dc87ef) (w 0x27523fdc8ab13c1 0x22dc0064801913e 0x20361948b4a801b 0x73a408c6831581)) (q (w 0x1c1c3b687cf0c02 0x1fdc03748178e02 0x206e1c584829033 0x12a4074481f8cde) (w 0x1202417c1130212 0x1a543e748318cd6 0x1af435b84fb0a1e 0x20de3348b52906b))) (q (q (w 0x1c1a41cc4190905 0x2d8a420c2970532 0x1abc2764849854e 0xb4c34181e89097) (w 0x3252167c2a7059e 0x374167485184f6 0x21441bf82730502 0x212a139c31d05ca)) (q (w 0x1c22167c45b0a9e 0x2bea2a7c3810f56 0x11fa42ec25f0bda 0x2454384488b8cd6) (w 0x5dc096488f9236 0x2a2407d48978a0e 0x162420b83a69397 0x14f43f649cd8b1a)))))))) (q (q (q (q (q (q (q (w 0x14dc2b047ed889e 0x27761a4899293ab 0x2bea4f0c6290b45 0x2cc15749ed886a) (w 0x2d4e27e85649697 0x26a5b1c45308d1 0x28e25c4c4530196 0xdc5c94ba58b66)) (q (w 0x3ea609c0fb01ea 0x2bea61bc03702f6 0x11a264ac53b0a82 0x2f3c54d8cbf17d6) (w 0x113c3c887990fd2 0x1f041d84cc381a6 0x12c43474cc58e1a 0x33261c78670998f))) (q (q (w 0x332e21d84331929 0x32960dc81c51949 0x218636588610915 0x79a666c3390295) (w 0x2ccc0f3c5a104ae 0x95c3204ccf8766 0x2b4212bc5a10b4e 0xb843474cd185c2)) (q (w 0x335606482d299a7 0x335e056850108d1 0x38e071842d092d 0x1d2266cca8308dd) (w 0x5bc47e4cdb8fd2 0x1c0c3eb4cdd82fa 0xd643864cdf8882 0x150406d4ce186ae)))) (q (q (q (w 0x33964208ce099c7 0x31da673c1bf16cd 0x33a624586cb075a 0x2a62071c0e30939) (w 0x17444fc4b6596ca 0x8c01080f699d7 0x32160df8c8499db 0x23b2677c61d13c9)) (q (w 0x113c66b4cf1869e 0x33ce47389431282 0x1b0a67acb270559 0xae267bc6a10c22) (w 0x13c42344cf985b6 0x18b43654cfb88a2 0x33fe261868e99fb 0xf641e9808d008d))) (q (q (w 0xe1c1c48ab0808f 0x109c21286ca811b 0x11ac201839c9a03 0x1eec382845308d2) (w 0x36a681c72b0e5a 0x14f406d4bad975a 0x114426984689a0b 0x342630f86c29a0f)) (q (w 0x342e36a86eb14b1 0x333a686c0b312b1 0xe0c2354ccf8d02 0xa8c67c4d0f870e) (w 0x3446683854699f3 0x2cec23484030a25 0x1fd43ff8547089e 0x1fd6683872b062a))))) (q (q (q (q (w 0x144e38587f90a25 0x341e234840308d5 0x344e21a84fd0abd 0x158a68ac26916bd) (w 0x3d268bc421084a 0x326c6644d1982a6 0x347630f8a449a37 0x347e07d81f906e1)) (q (w 0x348636986d11475 0xafc16082a30611 0xa8c16d82ba9a47 0x349e36a89f09a4b) (w 0x34a6011802101f1 0x348a695c4f10ac1 0x341c2894d2d86da 0x348e04e8d228a27))) (q (q (w 0x34be01b817901f5 0x1f3a698c70719c1 0xd8c3964d339082 0x185c4a24d3586ca) (w 0x187468e4d379292 0x25a430b89649a3b 0x34ee30b89e49a73 0x5b601b816d01f5)) (q (w 0x1fca69ec34f135d 0x2a2c3454d3f9a76 0x35060bc870c9517 0x1a2a6a1c7e90921) (w 0x9944854bd197a2 0x276c4528afa9a8b 0x24dc57d4d47941e 0x2bea6a4c93d10ea)))) (q (q (q (w 0x21f26a5cced1a1e 0xe0c2334d4d978e 0x10942af4d4f870e 0x17ec35a4d518842) (w 0x1f442884d538a12 0xdfc3f082808a23 0x355616d8c228fa3 0xdc26abc6dd13c9)) (q (w 0x356e1338d5982f2 0x357645089d715f5 0x357e45689e315f5 0x358645c89ef15f5) (w 0x20826b1c6f513b1 0x1c12410c60b07d2 0x359e3968d658372 0x1cb405080af1ac9))) (q (q (w 0xd346ad8a99055a 0xa543db8abd0696 0x35ae01d839c9ad3 0x2bea6b6c4ff13b1) (w 0x1c1a6b7c86d11e2 0x2aca2b9c7cf0ae6 0x141c47c4d718d32 0x2b2e565868a9ae7)) (q (w 0x2f126bac6dd13b1 0x13fc62d4d7784c2 0x35765068d5c9af3 0x35ee42987e308cd) (w 0x31726beca790d6d 0x328c3454d7f89fe 0x2c3e58788529947 0x181c2fa84f70fa9)))))) (q (q (q (q (q (w 0x143462e4d818e6a 0x9a457786b89b07 0x15826c2c69902fa 0x14f460c848f01da) (w 0x36126c3c4ff089e 0x5ec5ba4d8589fe 0x9a45624b75887a 0x362619d8cd0958b)) (q (w 0x1ad26c5c2a30579 0x334a587c4ff161e 0x19dc6634cd38cf2 0x36362618cd2998f) (w 0x114427b8d7b0d71 0x19d40f385a69af7 0x363e54e8b5a83cf 0x216c6744d919972))) (q (q (w 0x2a741564ce98fd2 0x14f43654d938d6e 0x365e19888ec9b2b 0x32fa6cccaef0d79) (w 0x154455d4d9b8e2a 0xa7414f87049b3b 0x34406687089b3f 0x115422b8a7c9b43)) (q (w 0xa8c16f82d49b47 0xb4c0f28bb49b4b 0xaba0f2c2e505a2 0x2a407d4bb58156) (w 0x10544454da78066 0x1c9439648319062 0x4b4098814f00a6 0x359e0e28d669b53)))) (q (q (q (w 0xf526d5c2a705a5 0x2a0c5cf4dad8722 0xc8c15c4daf94e2 0x9da6d9c2a51b63) (w 0x73415842778516 0x36d6129821c8517 0x2d9c1b880131395 0xbdc6d949cb815e)) (q (w 0x19dc2538aba9b6f 0xc4418f81209b73 0x1a644c54dbb8632 0x2b8c2c44dbd92e2) (w 0x11fc20a83a895c7 0x37060b880f49b7f 0x3d26e1c4590ce1 0x2fc60b7846917e2))) (q (q (w 0x37162c4861f1265 0x11a42458a830fd5 0x2a0c2344dc7889e 0x2a7e1498a9e9b93) (w 0x123a6e5c3ad0925 0x10f44f64dcd8cc2 0x373e28d847e93db 0x11f26e8c69d15f5)) (q (w 0x26406c4dd388b2 0x375e227848a9bab 0x193a6e8c69b1ba1 0x1c8c0284dd994f2) (w 0x19bc3f04ddb8e56 0x158a3f0c49d1896 0x57c0724aed95da 0x116424e8db91bbb))))) (q (q (q (q (w 0x203c3db83709bbf 0x12746ee84969bc3 0x378e21c85629bbb 0x2ef267cc32f19f1) (w 0x31426f2c53d0a7e 0xbe45f64de78762 0x19e4176868e9bd3 0x37b63a180d89bd7)) (q (w 0x19bc1694def88ae 0x119a6f8c0e117de 0x3626f9c80b077a 0x131c3474df58122) (w 0x2dde5bb8baa9bef 0x1a3a6e4cdc9100d 0x5c45544df9894e 0x37f655e82ac9bf7))) (q (q (w 0x30a2575caeb0d71 0xaba614c44f09fe 0x2bea398c2b50e62 0x1a3a317c62f0c56) (w 0x1a5435b4dff897a 0x97c42e8afb1c03 0x38062f68e009c07 0x38161ab835915f5)) (q (w 0x7140dc82990e09 0x196455a4e078e5a 0x2cc5ca86b91696 0x2af43f18c0c956b) (w 0x2cc55a885910a6 0x210405082ae956b 0x1cb438687051c13 0x383605788409c17)))) (q (q (q (w 0x11fa707c2b5055a 0x301415a4e1189de 0x384e055816f180b 0x385629f853915f5) (w 0x42270bca930fd5 0x5fc1b84e1982c2 0x2bea70ec2671c37 0xd4c1a88e1f82fe)) (q (w 0x5841bf4e2186e2 0x102427987ce9c47 0x1ae2712c6b90d6e 0x9ec0ff4e278d2e) (w 0x314470b86b89c53 0x367c1644e178d2e 0x38b627b8afa9c57 0x38be05180b10e09))) (q (q (w 0x2bc2718c6750b4d 0x137c2164e338186 0x129c33b8ddc9c6b 0x158271cc4591c6f) (w 0x38f60be8e3b89fe 0x65a71fc4591bb9 0x7c407b419785e6 0x390e3f484929c83)) (q (w 0x7560eb81d50e11 0x2172384c3af0925 0x3916135885d8bf6 0x3062723c6771bf1) (w 0x2a4c54184ff16b2 0x3926256868e96b3 0x392e49986031341 0x2aba726c7ff0a99))))))) (q (q (q (q (q (q (w 0x5f41b84e4f8782 0x2bec303826c9ca3 0x1af434a869710ba 0x2176395878b0d72) (w 0x394e34a85f50d6d 0x140c70187d504da 0x1cac3c5885d09e6 0x21761a883530e6a)) (q (w 0x395622c84a708fd 0x395e16481d30405 0x158a72cc62b0c9d 0x51272dc07f00f6) (w 0x624037441d883a 0xa2417781fe80df 0x397e34085a69cbb 0x1b0a037c19500dd))) (q (q (w 0x9b2730c52f0c36 0x6f4383426d8396 0x9b60e3826c9cc7 0x1c14732c0a5055d) (w 0x399e0de81cd1082 0x78c34182e905a1 0x39ae4208e649cd3 0x39b62a8867d092d)) (q (w 0x158404281550e19 0x43a737c2470aca 0x29b20acc11302b2 0x1f45de4a6d85d2) (w 0x2da61748b689ce3 0x792620c5011881 0x196c35b41e58d06 0x39ce0e58603055a)))) (q (q (q (w 0x2e9a27dc4fb1c4d 0x2b92713c5070156 0x39d607086850952 0x15ca73bc66b0905) (w 0x10e42af45718ae2 0x13d429d85608ae7 0x1a542f886b689eb 0x39ee19d8aac9cf3)) (q (w 0xb2273ecc170d69 0xaa46644e419c82 0x12bc07242a987ee 0x154433e84a1092e) (w 0xfdc1c7838d1002 0x39fe32c86ca81cb 0x2b8e33a8ae304ad 0x2b023aec2a50eb9))) (q (q (w 0x1a4c61d4e81871a 0x3a0e2838aea9877 0x3a1605b80ab11a5 0x22e0ff808b0405) (w 0x3ea743c50d18f9 0x39a744c0af006a 0x5f45ef415b82b6 0x297429e8a329d17)) (q (w 0x2702746c67f0d0a 0xc9c19989a7069e 0x27b432585e2934f 0x3a4619d89389d1f) (w 0x35c2749c33b0581 0x1bc44f24e959526 0x1bc452c4e97935e 0x37242b04e998db6))))) (q (q (q (q (w 0x307e0e98c1e9b93 0x3a6e014802d0409 0x2aba74ec38b08f9 0x1b8c4e14e9f8736) (w 0x1b9c52b4ea1937e 0x2502750cea10de2 0x288a751c9b704ca 0x2962752ca270dc6)) (q (w 0x28ea753ca570d9e 0x3342754ca3f0dc6 0x2e142c44eab864a 0xc9c1894b859376) (w 0x264a756c6a5054a 0x3ac61938eaf869e 0x315a759ccd11301 0x266262bc5eb0bee))) (q (q (w 0x11a275ac0ad0a1a 0x3ade056850d0fca 0xaea75cc6d913b1 0xa9415e4ebb864a) (w 0x3afe6c4893e9d7b 0x27c2760cc530d99 0x14046e44ec38db6 0x17f45d54dc982ee)) (q (w 0x3b1e36b89e49d8b 0x141c2b28ae90d79 0xb416a4ae982e2 0x36fc2404ec98056) (w 0x2a0c5498c689b7f 0x2ba621c8ae898d3 0x80a765c6930d95 0x29e45d540498092)))) (q (q (q (w 0x3b3e73c8e249d9b 0x1592768c43b0ac5 0x122769c43b02fe 0x2a4c35e40498116) (w 0x3b5e15289929dab 0x11844e64ed98572 0x3b7615389929db7 0x31e276fc6791d01)) (q (w 0xbc1da4c79854e 0x3b8676f8a42876b 0x161a771c02d1685 0x1a140ad4aa39546) (w 0x3b9e15382d09dcb 0x3ba604180810c9d 0x3bae51284591465 0x3a3a776c4ff1569))) (q (q (w 0x16dc4fd464d8c9a 0x3bbe2db895a9d1f 0x1522339c67313e1 0x3d2778c7351006) (w 0x17f476a4c2f985e 0x3bce54e86bc9dab 0x3d277ac6590d6d 0x2d46b24ef794fe)) (q (w 0x37026b2c2af055a 0x86c18b4ef981a6 0x3a60ac80e8862f 0xeda5f8c50d17e1) (w 0xbc1dc43b7805e 0x10ae017842a8773 0x233268ecd1d1a6d 0x30c44d4d37817a)))))) (q (q (q (q (q (w 0x3a3633c8e8c9df7 0xb3a77eccef1271 0x19d467f42cf8a2e 0x2fbe3428bee8a2f) (w 0x2e22146c3010519 0xa545da4b89853e 0x35ee34b8d7a976b 0x38a447c871111d)) (q (w 0x23dc6b740e38d0a 0x357e5098d5e9adf 0x368a6b0ca191ac1 0x10a42254da3870e) (w 0x112e2128c948853 0x150a2a7c63f0a9d 0x8c6d04543884a 0x75601281d4992b))) (q (q (w 0x27b26d0c4251c29 0x109c31749ed8842 0x37962128de48c5f 0x377a665c4251995) (w 0x345c7374ddf8cee 0x1fd621287f49c2b 0x340a326c4210c99 0x9ac7014d039a1e)) (q (w 0x1f5c31684409c07 0x1f041d883fb0e56 0x15842af80830e1a 0x2e840a984270046) (w 0x215c40583bd049a 0x122c42987e308ce 0x36543f4844f0a7a 0x1a4c35c884d10b6)))) (q (q (q (w 0xbc2d24e6f89fe 0x1aac4c94eff805a 0x3c0e3418e809e03 0x2fc25c4c0a31711) (w 0xa8c4bb4bf1815a 0x212e08f884a9e0b 0x2ada783ca7f08d5 0x18842c74f09813a)) (q (w 0x1d863b081828c43 0x3c2e0e281b90e0d 0x37da75dc0bd1d75 0x38347674f0d8cf2) (w 0x29c454982b5055a 0x3c3e01d80f89c1b 0x1ae430084f315f5 0x3c463498e791756))) (q (q (w 0x1804789c5030d79 0x3c5e3578abe9e2b 0xa9c342845901c6 0x3c6e1aa89829e33) (w 0x1d1406d4f1d9496 0xd544bb4f1f862a 0x3c8e0e388169e43 0x3c9619282a51559)) (q (w 0xc4a047c5e7011d 0x303a2f3c6af023e 0x2a4c73e4f279506 0xa9415f4f299506) (w 0x3cb676b82be9e57 0x3642797c24d0d95 0x27472a4d9189fe 0x3cce22684689e63))))) (q (q (q (q (w 0x11a279ac0a316c5 0x1a8c3614f378166 0x210279cc3410c3e 0x99c6708f3b816a) (w 0x3cf61b882b5055a 0xaea57cc3ef15f1 0x2e541574f3f854a 0x249a7a0ca711526)) (q (w 0x1b7452a4f438b6e 0x3d1e52e8f45947a 0x3d264c686d91301 0x3d2e45c86d91141) (w 0x3d364a586d9129d 0x3d258fcb1f057d 0x13241da4f4f992a 0x5bc5b34f51896a))) (q (q (w 0xd5c7884f538156 0x21a446888e311b2 0x5fc0be88531196 0xad45b38a7702d6) (w 0x29142e589fe9eab 0x17142e889fa9eaf 0x4dc2404f579eae 0x16b44924f5988fa)) (q (w 0x29327adc923124e 0x29127aec5b30b8a 0x3d6c7ae8a430b72 0x24647a189249eb7) (w 0x3d5c2e189229e87 0x9a451d4f5d8c86 0xd544c34f5f9242 0x249c5b589689ec3)))) (q (q (q (w 0x3d8e05988de96d7 0x3d966a780a70e09 0x3d9e33c82e71dcd 0x303a55ccab901e9) (w 0x21644298abd0fc6 0x303e05984ff0d6a 0x247450f85c91449 0x3dae2e589789ed3)) (q (w 0x28ea7b6c5bf13fd 0x288c4b488dd1dda 0x3dc627f8d989edf 0x3dce26184ad0769) (w 0x3dd67238dff0769 0x3d3a747ce8f1485 0xbcc15c4f4f9a5e 0x3de60a588f29eef))) (q (q (w 0x8aa7bdca951755 0xae27bec261037e 0xb745684f7f85ba 0xf4e1d183d295a3) (w 0x1f4c12d82630e59 0x3e0e0b78b5e9f03 0x2c627c2c26315f5 0xb746d94f8785de)) (q (w 0x7ae2c981ea9f13 0x15827c5c0c11691 0x3552711c53d1c46 0x3c2c7124d558186) (w 0x3e3e2838c5c9f1b 0x39427c8c17f0e69 0x98c70d4f9384c2 0xc9c15d4e1b99c2))))))))) (q (q (q (q (q (q (q (q (w 0x3e5e0428afa9f2b 0xaea5f0c68517c1 0xae27ccc2a305be 0x23ca7cdc2a305be) (w 0x2f455b4f9d817e 0x3e861d385909f3f 0x308a7d1c4d30d71 0xa946004c23817a)) (q (w 0x3e9e78587ce9f4b 0x5f41348de11bc5 0x3eae35286c29f53 0x3e627d6c65919f9) (w 0x3cec15a4faf817a 0x3ec629e8ba09e77 0xdfa7d9c5eb0459 0x3ede1728fb58322))) (q (q (w 0x3b961688ee505ad 0xae27dcc2f11805 0x17f435b4fbb85e2 0x3efe0ea82c89f7b) (w 0x17ec7e0c50f0d79 0x3f160d282c89f87 0x122a7e3c5fb0d79 0x1c3c3e24fc9875e)) (q (w 0x3f3606482d69f97 0x5fc7e7c26b06e1 0x1a141538bdc9fa3 0x3f4e0de8e0a97bb) (w 0x3eba097c243025d 0xbac56e4243867e 0x19d41808ad29f5f 0x3f5e1ca8bd89fab)))) (q (q (q (w 0x23ca7eccd1d0d85 0x14b444c4fdb8a5a 0x15841fe85629fbb 0x33d667a83709fbf) (w 0x2b327f0c6e31205 0x3f964c98fe3854e 0x3c664bb838d1e31 0x38e07184df1d39)) (q (w 0x374a7f3c3b315c5 0x16245234fe98716 0x3fb60b080f49fd7 0x169a7f7ca931d99) (w 0x1622165cae50596 0x12945314ff18ca2 0xb2e1d982ca94c7 0x3eaa7f9c2eb1bfd))) (q (q (w 0xbac7234fab8656 0x3fde7ba85a69feb 0x315607a8c551bc5 0x205a7fcc0b317cd) (w 0x1b3c4f84ffb837a 0x3ffe1fb8cc89ffb 0x27c2800c1e70ff5 0x139409150038d56)) (q (w 0x62a0a1c1430296 0x1fdc406418b8fee 0x9e63fb8278901b 0x2dca625c7f71895) (w 0x1fdc1394b738fee 0xa063fb828084e7 0x9da3e8c7f70fa1 0x1fdc0f242778fee))))) (q (q (q (q (w 0x1be3fb806e83cb 0x9d23f0c7f70fc1 0x116453142758fee 0x1532531c5250fef) (w 0x3214485500594ce 0x34fc2c3500798ea 0x402e1328e50a013 0x403636786d9147d)) (q (w 0x2fd68068bf514bd 0x3fda806c4b90d1d 0x91c7054ff783c6 0x3fde7fb87faa01f) (w 0x2732808c15301f1 0x1b6451b5013998e 0xb416b50159496 0xbc24e50178056))) (q (q (w 0xd0468450198056 0x1aac1538670a037 0x1c6406480f8a03b 0x408668e8588a03f) (w 0x1202811ca8114a9 0x295a531ca63018a 0x1882812c6d30dba 0x184c2c74621874a)) (q (w 0x409e2778b5a8c27 0x40a61d283f70715 0x3e32815c4410abd 0x40a42c64f8d9c02) (w 0x27ea354c6a9205b 0x2aea817c5d30b92 0x264a55dc4a3071a 0xcb41895031976a)))) (q (q (q (w 0x40d60ef8818a067 0xb6281bcfdb0019 0x33bc3615039854e 0x40ee353867099df) (w 0x87281eceed0019 0x5545de503f8c46 0x18f631e85aaa083 0x3c2a531c3a314c5)) (q (w 0xbb44665043814e 0x411e7f885a0a08b 0x3aba824c4c71889 0x30e40fd504b865a) (w 0x41367a885a69873 0x39d2827c38b0901 0xbb46f84e75871a 0x3b245b94df1896a))) (q (q (w 0x414e66388cea0a3 0x10265eccbd0c9d 0x81a020c285031e 0x1474814428584ee) (w 0x1b5c36c8a3aa0ab 0x41660c78818a0af 0xf625f6c30117d9 0x3846d5505b8716)) (q (w 0x66c0c68818a0bb 0x1284351842c831b 0x16420a814aa0bf 0x78c16b43a7874e) (w 0xe343f0506185d2 0x418e1c68ae48fc3 0x14dc23f84ef0ac1 0x2bea832c4590936)))))) (q (q (q (q (q (w 0x2dc6e450679fa2 0x41ae25a89e8a0d3 0x24c14b80b91a61 0x216455e82ad056a) (w 0x24e34984ff0d72 0x34c61a783291325 0x3b4c04981bf1296 0x1a4c35c88571016)) (q (w 0x22c44f38a1509fe 0x41b48258a5aa0db 0x1e543308998a097 0x339a836c0b70d26) (w 0xcac4a58ce784c2 0xd3c4c9906d14b6 0x24140bb80b70a02 0x113c834504ba096))) (q (q (w 0x41be4b58a2520db 0x2b8a838c6931d05 0x172c5169047a08e 0x39bc44d507393ee) (w 0x1a0c83984c120eb 0x3322839cf510992 0xa9c34190778d4a 0x3b24839800d20f3)) (q (w 0x41ce1768683054e 0x3aba080c10105a5 0x3b2483c5073a0e6 0x3abc83dc683054e) (w 0x39bc495507d85da 0x41cc48f891d20fa 0x17444df50738982 0x37ca83ec9b10dc6)))) (q (q (q (w 0x217c4328a830ed6 0x31dc7654df3889e 0x41f44e184ff1be6 0x244c4da89b10a7a) (w 0x13243419073136e 0x1b2a63bc4c11ea2 0x27626f9cf2f0f9a 0x411c5254c7798ee)) (q (w 0x31dc4968a050b96 0x292e7a884c90d06 0x31de48f8e6f1239 0x23947a8c53d20d9) (w 0x23fa823c91f123a 0x23d2836ca2d1ea2 0x41c2839c9f71ea2 0x292c4f4507d82ee))) (q (q (w 0x1a0c8264a4ba0d6 0x292c4f4904d83c6 0x2bdc07f8b569497 0x420629e907ca0ff) (w 0xb4a841c6510b41 0xa9c75750858d06 0x42266bf800ca10f 0x15825b7c3a716dd)) (q (w 0xb416c508b82d6 0xa9c3418cc9211b 0x132c070908f8d4a 0x4246525868908c2) (w 0x3aba849c34f12a5 0x424652590892122 0x2564657ccaf1325 0x24b42e98a04a12b))))) (q (q (q (q (w 0x42465259091212f 0xd3c84cc5d31329 0x42761a78910a137 0x2f244d5509ba136) (w 0x25bc496909f929e 0x2af41a0832d2136 0x26a2850c68b108e 0x174c50150a3869e)) (q (w 0x1bf43218efca14b 0x1a9444d852d0d86 0x1b0c30e86fca14f 0x52c7ee8ddaa153) (w 0x8a4025840d002e 0x340418882091efa 0x5840b5817f013a 0x2a9c5af82b50cb6))) (q (q (w 0x4941ab8261037e 0x2af441d885b0d4a 0x5e34588470f12 0x1a241538917214e) (w 0x3f7684889591496 0x40ba853c34f1335 0x1a2436186fd0c2e 0x10641d450ab8a5a)) (q (w 0x1a8c5ff9029215b 0x14b405f814b0d42 0x512350c1072156 0x1a8c080908517a6) (w 0x4262080c6830cda 0x4048554bd39792 0x429c05f852d0d42 0x42745258fdd2122)))) (q (q (q (w 0x40652590971fba 0x2f4c350c34f1265 0x42840804bd3a13e 0x174c49d41019496) (w 0x3f7662e800c97ff 0xac846509989de 0x2034335881aa11b 0x2fc1538057211a)) (q (w 0x19400080ba80af 0x2df43be877f0e7e 0x5fc680814b0096 0xa5c14c816102d6) (w 0x2a9c1b882b50cb6 0x15c5ff8261037e 0xd5c44d80bf2132 0xc2c092868301d6))) (q (q (w 0x2af43db883b10b6 0x27c434588470f12 0x17f46f940019496 0x14f448585d90097) (w 0x15c6ca84f30a06 0x1a4c62e8bab123e 0x247449584a92132 0x2a4c000892d122a)) (q (w 0x1a2c41d883d10b6 0x424452586830b26 0x3f446f940018202 0x13cc28185d915f6) (w 0x3cbc1ac8c5d1756 0x1edc549853d1b2a 0x211c41e896110b6 0x1a2c34984a91076))))))) (q (q (q (q (q (q (w 0x25744b7896d12be 0x164c000887912ae 0x608090911496 0x27d239fd09b212d) (w 0x274a846c91d0ba6 0x15742fe8df319d2 0x2eac72984f30a06 0x196c33090a518ba)) (q (w 0x2ffc1308aa706e2 0x216c19486830b26 0x211c55e87b71076 0x2ffe345883d1526) (w 0x14f427985030095 0x1a4c62e8bab1ca6 0x2454495891f1216 0x164c84684a917fe))) (q (q (w 0x2a4c41d885b0652 0x12e84b868b107a 0x2ffe48685d312b5 0x40439f80010096) (w 0x2392000ca4b2122 0x12e62088f50ba6 0x34540e39021200d 0x24dc49e81771e7a)) (q (w 0x19c2080c8e710ea 0x420c37e447188e2 0x12a41da84710d86 0x1a94344804b211a) (w 0x292c34182a717fe 0x33c4484404b8002 0x12c39f44719882 0x174c47a404b9496)))) (q (q (q (w 0x9841b881772043 0x3cec15641018202 0x3cec5408c749e77 0x98c1328ce1124e) (w 0x242c472817716be 0x40448d891510e2 0x1a2c4238abd0f6e 0x292c39f832b212e)) (q (w 0x292c5ff804b0002 0x4066bf89068097 0x3e3c852473f9882 0x3e3c4724bffa042) (w 0x2ffe84b8bff1256 0x25bc4b68f8f11d1 0x40258bfea107 0x318c44e40019496))) (q (q (w 0x41e2025c023004e 0x2e8406482d9005a 0x12cc34188010a7a 0x2ffe153883b0fd2) (w 0x375a662c4231989 0x2ffc345508d8a7a 0x410c54c4bff9496 0x274c4ce870d175e)) (q (w 0x5fc662908d1416 0x4232821c04b02d6 0x99c1ac899d198a 0x2ffc8218b5f069e) (w 0x2af41dd859306ae 0x20ec3f4804b108e 0x2ffe2598a4b0d16 0x37d406c809914e5))))) (q (q (q (q (w 0x2e841d887c30133 0x247c3e1c53d211a 0x164c16180eb17fe 0x20ec3f484b30776) (w 0x226c525868b06b2 0x22ec83c4bff897e 0xd2c6528a98a087 0x5fc82189ab175e)) (q (w 0x28644f788b902d6 0xd3465250439452 0x20344d58baf1532 0x98452c894f0082) (w 0x2d7c68a826704ba 0x24b45eb8a292086 0x22e44f78a191176 0x2af400084bf17fe))) (q (q (w 0x26ae525868b108e 0x1fa46bf87c31469 0x1f325ffc68b1076 0x13cc28185d920ce) (w 0x31745d58ecb194b 0x2264513853d06ae 0x2ffc50d8a07139e 0x1edc41d885b06b2)) (q (w 0x1a2c41e8a93108e 0x10147d382ac97ff 0x1af434a8697014e 0x35e45d3883f172a) (w 0x24b452f8a2909fe 0x2ffc45c89ef1432 0x164c16180eb1356 0x425f84b30776)))) (q (q (q (w 0x20f45498847157a 0x23ea4d5ca4b0d16 0x20ec3f48c410f86 0x11023e1c68b06b2) (w 0x99c5fd4a198fba 0x2d7c68a8fdf0ac6 0x226447c853d02ee 0xd5c3e18a1b140e)) (q (w 0x21144058359208e 0x31045144a5f8d16 0x3ac4d58a5f1212 0xeec52585930586) (w 0x26ae00084bf0966 0x177c1ac8dd51561 0x297e42d869b1b2a 0x15847ef84f10fa5))) (q (q (w 0x5fc1ab8cc49bab 0x1d1c52f8dd502d6 0x2e841d887bf0f8a 0x21143f4880b211a) (w 0x14f4227868b1076 0x25744b7896112be 0x12fc4d5887912ae 0x3ac00083bb0966)) (q (w 0x652585930586 0x29ca4aec32b1a11 0x3cea4d5c299014a 0x5cc3864a4b9e16) (w 0x99c6704a5f82ca 0x600089d89bab 0x26ba04dc1190135 0x6e439d40018002)))))) (q (q (q (q (q (w 0x115c53982ad038a 0x1a2c4238abd0cc2 0x123c3a08df48233 0x196c32c8a731aca) (w 0x211c55e883b0fd2 0x3b4239dc9ab0d16 0x3cbc3864d6582ea 0x292c41d885b0e76)) (q (w 0x1a2c4238abd1356 0x1a0c4f086ca8e77 0x24f0c53d03c6 0x2dc63e40019e06) (w 0xa8c75d4df58a02 0x410e63b892a9f4f 0x2b3e07082df159d 0x419e16f82a32109))) (q (q (w 0x283cc26106e1 0x3ec45135085a0ce 0x35fc6b95091946a 0xaf26b9d09118ba) (w 0xa8c84280ff81fe 0x3a0a000c00105be 0x5cc39a4e8382ee 0x394c83c87d502ca)) (q (w 0x94c0f4416589f6 0x424616c8311210b 0x425e34286a5065a 0x51284cc4b32135) (w 0x425c757509b8a3e 0x310444d50978002 0x266a84fc8f312b2 0x11c61a7895308e2)))) (q (q (q (w 0x425e2549097213d 0x428600084b318e1 0x425e84b82a72131 0x2e42068d011bb5) (w 0xad4114817f0cb6 0x98483c8aa71efa 0x12c49c8229837e 0x20ec42d87e9024a)) (q (w 0x211c3c48abd0f6e 0x1a9419683110412 0x24fa84cc35706b2 0xcb484c8017802e) (w 0x426684b89590d16 0x1bf41fb80411031 0x32d2852c6c30a5e 0x47c852861d0c3e))) (q (q (w 0x2e3c3449033192e 0x426419686a51722 0x426684b86890996 0x429616b82530621) (w 0xd6404c87431c35 0x386e34588470f6e 0x257a84cd099122d 0x123a00bc32d002e)) (q (w 0x386c5d050ab98d6 0x320c4ce88811336 0x1fa41a78953132e 0x42a2857c68b1076) (w 0x426475750b18cca 0x24e47be8958a133 0x1bf430e83110412 0x1a9419686c30bd6))))) (q (q (q (q (w 0x3df642387890a5a 0x1a247be8bd32125 0x2f4e4238abd097e 0x4264638c4bf18e1) (w 0x310450d50998002 0x239a859c96111f6 0x259a85acc411c36 0x108c85a90b78b7a)) (q (w 0x1fa4025908d1742 0x42cc29e868b1076 0x42e60bb9078a16b 0x1edc85a88f9127e) (w 0x259a85ac68b108e 0x42ee16185bd0f86 0xdc41ac82670e75 0x281c44c89cf02ee))) (q (q (w 0x14f485d895f11f2 0xeec42387b72166 0x1a2416184cb0d16 0x23ec85c8940a177) (w 0x8c0138492a17b 0x24041d788f4a17f 0x3ac63890baa183 0x42ee84c90970002)) (q (w 0x42ec4868c71208d 0x425e84b80012132 0x42661a785bd1345 0x484b82a7213a) (w 0x250284bc9d913e2 0xc4410482291f62 0xcb400b835906ae 0x216c3f481250d4a)))) (q (q (q (w 0x1e2455e87b71076 0x1a82114c68b108e 0x12c1144fb1a15e 0x3ac5e98fb1002e) (w 0x1a2c41d87e90586 0x203402086fc802f 0x266a020c6890d4a 0x267464182299742)) (q (w 0x1a242658041069e 0x4262020c83b0fd2 0x10434480011efa 0x38401580c9002e) (w 0x426200bc68b212e 0x42da020c001054e 0x245c0008041002e 0x31c485a401793e2))) (q (q (w 0xd6439d404181d6 0x2e841c2842311f2 0x1fa4859853d0926 0x2064038868b1076) (w 0x1a941958b8f217e 0x31c485984710a7a 0x3ac345883b0fd2 0x10406e802b0192)) (q (w 0x484b80e1002e 0x10600090b70586 0x20ec238c3af1c85 0x14f425f868b1232) (w 0x2494486891f208e 0x38406480010082 0x294a00bc017212e 0x1cee49680418b7a)))))))) (q (q (q (q (q (q (q (w 0x5e4ec8001002e 0x2e3e36186170df9 0x41e200bc017135d 0x387e7298bd39c3e) (w 0x262721d0890081 0x123c31887d30e82 0xd646ca850309e6 0x1a4c645853d0232)) (q (w 0x289c50d8a07139e 0x20ec42d87e91442 0x3ec6345883d1526 0xe1c4e9853d0915) (w 0x14f44005047870a 0x3ac6388fb0a12f 0x428472181250586 0x42fa721c001002e))) (q (q (w 0x1fa4721889d0a7a 0x104850868b1076 0x1d0c04c40418002 0x18c42498e439c4a) (w 0x246429e8d95075e 0x247425484bf123e 0x24ac1ac86931afe 0x24b4492891b122a)) (q (w 0x1fa442d8a930082 0x3ac345883b107a 0x10600b80010586 0x25626f6cded19c1) (w 0x3e3c51340418082 0x1cfc6388fb191f2 0x402090830e76 0x5e4d789d9002e)))) (q (q (q (w 0x41aa020c2a72121 0x4214168473b802e 0xcb4841c2a70622 0x132c33c82ed0d4a) (w 0x45bd8eaf08c2 0x286a39dc73b002e 0x3a925bdca330982 0x130451089f50b6e)) (q (w 0x2c543588ea593d2 0x1cee00b80010e76 0x30365388a831819 0x1a14070904b2121) (w 0xa9c23084cb1402 0x412c29e8b04a097 0x1a9460688070ac2 0x140405b834f1326))) (q (q (w 0x420a825c90502ee 0x30343d790bd0656 0x1a9447d8501016e 0x24042db8fe0a107) (w 0x41a629e844f20d2 0x41cc83490831d5d 0xbb425a86790992 0x130447c504ba096)) (q (w 0x2c547525069920a 0x5c000873b2096 0x1b8c7a1473b8d62 0x439d89290992) (w 0x306239dc9f1002e 0x7147858f6508a6 0x24c396870d0372 0x202c1ab83591da6))))) (q (q (q (q (w 0x24e42988570fc6 0x13fc5828c8b1402 0x22c44948a5b1cde 0x322a582ca1513ce) (w 0x27dc51a84ff0126 0x24e44e8a0b13a6 0x280a58ace6f14a1 0x24c58a85bf1cde)) (q (w 0x410c58284c9096a 0x24e2308b05096a 0x27a4582c4c11135 0x439d89f10126) (w 0x39bc4b64093802e 0x257c4b486e30e77 0x132426089611dde 0x25ac4b78967096a))) (q (q (w 0x276400b80010126 0x16dc7378ea08127 0x13044db89b1136a 0x26f44b7c4b50992) (w 0x24c4e089c51372 0x2b8200bc001002e 0xd3c4ce409385be 0x1a8485c8cf095c3)) (q (w 0x1edc7cd833d064e 0x1a86121868b108e 0xb7c1518be11465 0x1a844d382b89d4b) (w 0x1a8600b82df0546 0x28d4567c685159d 0x5c75280171afe 0x16f45284ea58d42)))) (q (q (q (w 0x39bc52d4f659afe 0x43508ea51eca 0x28cc2548a248d43 0x31c42de8a209d4b) (w 0x3044d38f9898e3 0x5a4d3cc71144a 0xcec4a04acf959e 0x13cc2838e1f11f6)) (q (w 0x3e6462e83590a06 0x274c50d80c106ae 0x2b3c51a889d1416 0x211c41e87b71526) (w 0x5c35089a70d16 0x3a963508ea50002 0x3d961a783251325 0x3e647b28e8320d1))) (q (q (w 0x296c51286930182 0x269c752853d18e2 0x1a8600b80010d42 0x27da4d3c0931d5d) (w 0x132425a8a2f0b7e 0x3a961d7908c98e3 0xb7c1518ebb1d5d 0x140438a908c9d77)) (q (w 0x280c48383af02ee 0x14f475d8e6f14a2 0x1c5626489a718e2 0x1a4c75d8e8311f1) (w 0x3e6c29e8eb1144e 0x12d4260871516f6 0x5c00086a10d12 0xd3c19389108d43)))))) (q (q (q (q (q (w 0x113c6e4809d1f32 0x2394567891f0a7a 0x90e35080170486 0x90c4958acf18ed) (w 0x2392121c6a108c2 0xc9c192892b20fa 0x3e6429e834f1222 0x247425480c1123e)) (q (w 0x276435080170486 0x26f42de8912802f 0x2702121c001002e 0x26e44de824312de) (w 0xb0200bc001002e 0x16f452e4243864a 0x400b8a53125a 0x13242df8a048d43))) (q (q (w 0x5c4968a530d42 0x1a145ed40178002 0x268a38ac0e10d43 0x421c38a496f869e) (w 0x269e23084cb0e2b 0x26e64b38c411201 0xb5a4d3c9a7002d 0x61c4ded017206a)) (q (w 0x5c174818f14a7 0x42404e9094959f 0x5c02282e9159e 0x31048494acf854e) (w 0x2f6c1538acf11e6 0x2b3e4d389e9002e 0x40cc6da81372161 0x19a401683f30622)))) (q (q (q (w 0x63c084832d0cca 0xb5c1968b55137a 0x27470c413785d2 0x42c427784690ac2) (w 0x123c70d89330682 0x21143f48a831016 0x113c345883b107a 0x22044ce89971906)) (q (w 0x3ac1a7813712a6 0x11425982e90586 0x2b3e5678017134e 0x2dee4b28d390b0d) (w 0x119c2da83910b5e 0x14042b088071506 0x31044794bdb91d2 0x113c29e89b917b6))) (q (q (w 0x123a5edc4612166 0x1d0c3f4829901b2 0x274670883b14e6 0x23a443688f70d16) (w 0x5840bf81770212 0x14f4227835917b6 0xb0c0758acf2166 0x12cc23082e90002)) (q (w 0x27a400b89a7008a 0x2b3e022828481b3 0x344c34d869d1c09 0x282c5678a3119fa) (w 0x202c823804b1742 0x20ec42287e910b6 0x31e45704bdb80e2 0xba45ed88191742))))) (q (q (q (q (w 0x28c25edc83b0fd2 0x14f41748acf0b6a 0x1a2a567c68b17b6 0x31ae5d08bdb98d6) (w 0x80a638ca2f0a7a 0x3246388acf059a 0xac06e80010966 0xba44d3804501b2)) (q (w 0x1cea06cc9e9002e 0x118485981011882 0x1cee6bf8a34859b 0x28ca4d3c0d92111) (w 0x269c52d8e6f0e2a 0x42206cc01701b2 0x3a6a38ac03f031e 0x1b0c37e88190ca6))) (q (q (w 0x2dfc352832d16aa 0xe3c40d49a78a5a 0x294e5298108959f 0x12a41a78bdd1335) (w 0x23cc2778ad498ef 0x21144059017159e 0x256a56ac2e90d16 0x18c43ea4d398b76)) (q (w 0x374439a84f50d96 0x3f7c68b889d11f6 0x3a6e2dd89c89c33 0xba405f8715134d) (w 0x2a041368a42934f 0xd5c79d80650f1a 0x378c1ac8ce1149a 0x24040bb8d6516be)))) (q (q (q (w 0x211455e880b134e 0x27f44b7868b108e 0x22a44ef8a111442 0x5c0008e9b12ce) (w 0xd3c641478d81b2 0x28bc2dd89f6934f 0x43c6853d18ee 0x2bea3c6c0d9002e)) (q (w 0xd5c0428dd1172e 0x3644e8878c9503 0x1bf432982068f1b 0x14b4352832d0d86) (w 0x2654384899c8ca7 0x1a2c41d87e9069e 0x269e4d3870992de 0x35941ac83571c31))) (q (q (w 0x27464fb88fb02ee 0x2d7c2b18fdf1f2d 0xd5c0bb83590c62 0x115421190c10d96) (w 0x42fc24784930cb2 0x216c405904713a2 0x1a2c41d88450fd2 0x124c1e18562972f)) (q (w 0x20ec42287e91016 0x28bc48081770d16 0x425c5cbcb9713fa 0x194e26589a70ca6) (w 0x196467e82851445 0x20ec3f4885b091e 0x286c510853d0d16 0x3740818653097e))))))) (q (q (q (q (q (q (w 0x1e34064802b01c2 0x36400b82e90002 0xca41f98db481b3 0x4745aa86650632) (w 0x405c16b89bd05a6 0x194e15382e90e2a 0x18c4388478d817e 0x26420484f31a02)) (q (w 0x2eac64586931d96 0x2a4c82390a306b2 0x20ec41e87e910b6 0x1c244b790930d16) (w 0xebc7128a028e13 0x3654680848b0c62 0x274539865b0cc2 0x274404c874315aa))) (q (q (w 0x2a4c405904706b2 0x20f442287e910b6 0x3ac69c868b1076 0x41f448047118586) (w 0x1e345cb871114a2 0x1c2616180eb0e12 0x18c457d817f1da1 0xd5c1ac850309e6)) (q (w 0x22744fb8c5d1d96 0x1b2a388ca0b146a 0x123c24986590b2a 0x2114405885b0e22) (w 0x1a2c41d87e9208e 0xd647978ca48e23 0x1a4c62e8ecb1756 0x1c444548a1114a2)))) (q (q (q (w 0x216c3db8a93208e 0x20ec423883d0fd2 0x34e44b347118d16 0x27a406c86f88f1b) (w 0x1a8400b40d9935e 0x2a4426546a18546 0x1a84151801705d2 0x2b5c47d46f981b2)) (q (w 0x113c6e449bd9436 0x3e6404e88f31136 0x39bc48349d1864e 0x2b56422880b15ae) (w 0x2b545138c3b11f1 0xba47d389bd13a2 0x2114405883d1526 0x2f438a8a52937b))) (q (q (w 0x2b5c4cd471585d2 0x26f438a8cf1069e 0x12fc34588451016 0x5c3509097008a) (w 0xaf2350c0d90df2 0x1be606082a305d2 0x2112350c6a113d1 0x3fc35047159016)) (q (w 0x364151801705d2 0x279206cc9d9135e 0x194c75740ff8b6e 0x3d444794653802e) (w 0x194c4ac88011136 0x194e06c84c1096a 0x26ba350ceef12d1 0x12d440046538ca6))))) (q (q (q (q (w 0x16dc14289e4937b 0xac26482e91392 0x36400b810301ba 0x5e00087fb0ca6) (w 0x371c37184ff0019 0x27242db83af13ca 0x26f429e809d1136 0x5c3fd84c10992)) (q (w 0x36483f80d90002 0x1242000c9f113b2 0x312a00bc4570122 0xe345f740d9871a) (w 0x14ec69541038cde 0x27a42de8916850b 0x194e83789048983 0x1c324dec68b13d1))) (q (q (w 0x58464349d184ce 0x9840df90791872 0x3424f805694a7 0x2b567ed88f8893f) (w 0x33840e28e6b1495 0x285c4f588b51e7a 0x5dc1b882671876 0x2504194805697df)) (q (w 0x30e6153907680af 0x2a0263bc0850ac5 0xd642b18fdf14ca 0x20ec422885b1016) (w 0x5dc29e868b16be 0x13cc5e988209503 0x1a4c64586b70a06 0x20625e9c35906ae)))) (q (q (q (w 0x43c08690a50112 0x3843f04089854e 0x4172643c6850fc3 0x46434ca58d0a) (w 0x5dc68b8a80990f 0x34ae445880c99e3 0x40e070810305a5 0x34e67ef8a6515f5)) (q (w 0xd5c52f8dd506e1 0x292c14c8e6494bf 0x3626e3ca5f1497 0x1a945c8868501c2) (w 0x3726400832d054e 0x294e3bc87b714a5 0x322c2778b831135 0x2a4c000800d1afe))) (q (q (w 0x387c02b4dd5907a 0xd5c27784f30812 0x286c5d58c8b06b2 0x274c39d8a350d06) (w 0x37545178a0b113a 0x20f454988470f6e 0x15e26080011b92 0xc4a39dc4ef1705)) (q (w 0x3841538c891746 0x2b5656a847e9707 0x1a941958b832041 0x23e439d8c8a9707) (w 0x239c5c18101120e 0x23ec34180e114a6 0x402b890111d2 0x2a4c42382a70982)))))) (q (q (q (q (q (w 0x2e8444d4057907a 0x1fec29e908f0192 0x20ec3f482a71efa 0x390c247473b8982) (w 0xd6408cc1190bb2 0x2e0e3498bab1d96 0x28444b38b1514a2 0x121c823853d217e)) (q (w 0x2eac08c8eca962b 0x253449e86931afe 0x121c823853d217e 0x2a9c0648dcc8233) (w 0xd6408c8a5394a6 0x14f455e82c301d6 0x2036038880c8233 0xb0c07585d317fd))) (q (q (w 0xca4341849f090e 0x2c5434182a70232 0x1cec4ac80eb0586 0x211c42d84c10002) (w 0x20ec3f4883d1526 0x2af4529411980ae 0x1cee2308ad4893f 0x294e19586a50625)) (q (w 0x294c090806b1991 0x1a0c153873b08b6 0x1f0a39dc8e70d4a 0x1cec47c90210776) (w 0x23a448084870586 0x4045c189068e77 0x23dc341849f0e76 0x411c08c890111d2)))) (q (q (q (w 0x15c243853d217e 0x20f43f4885b1526 0xb0c075883b108e 0x1a2c15384c10002) (w 0x277c5088dc680af 0x40655e87b71152 0x281c44c89cf1b8d 0x2b3208ccabd0f6e)) (q (w 0x1a0c24fc2a708b2 0x22744e98dc68e77 0x46439d87c39416 0x2af43db8c410202) (w 0xe441ca8b7a8203 0x11344ad846717e6 0x140429b849b1912 0x20f4541817715ae))) (q (q (w 0x257a39dc8451016 0x1a0c070873b20ca 0x5dc080896712c2 0x294e422880b108e) (w 0x211c55e87b717dd 0x25b256ac83d1526 0x20f45498ad51876 0x24bc1958cee95ab)) (q (w 0x13bc6e390791a2a 0x158485f90471a2e 0x1a9452984870a7a 0x1edc55e880b15aa) (w 0x20ec42388450fd2 0x15c34581770002 0xc8c4a640578982 0xa9c546805694a7))))) (q (q (q (q (w 0x5fc5af40579d5e 0x1d1404c4a8d84ce 0x320c4ce83151742 0x2a341a7804b132e) (w 0x429c161835906ae 0x32023a2c83b0fd2 0x245a58ac44f077a 0x2e4406c405780ae)) (q (w 0x3843428001065a 0xad206cc6a5054e 0x2a3415783591c0e 0x40443688f706ae) (w 0x2dee4238abd090e 0x26e45bd873b11d1 0x13040008d0f01b2 0x3843428057013a))) (q (q (w 0x425444d883d1506 0x418c02b809d0d16 0x366000868501c2 0x211c55e81c70569) (w 0x256404e87f30e77 0x113c23484ef171e 0x20f454186a5013a 0x26e644d8801065a)) (q (w 0x41b45b685cf1205 0x2b5c1c888e90e76 0x202c41e8a831676 0x1cee859853d108a) (w 0x1cec4af811911f1 0x36402b809d1372 0x40447d4119908e 0x5dc68b8dc68203)))) (q (q (q (w 0x14f485f90471f3a 0x1edc55e80bf0202 0x1fa4405811912b2 0x130441d8847108a) (w 0x40634580d900ae 0x264405f8dc711e5 0x2a643a289971102 0x211c3db8abd2126)) (q (w 0x36402b809d01d6 0x294206cc68b0202 0x226a080ca211afe 0x2b547ce8119a112) (w 0x36602b80d90d16 0x329456b853d145d 0x202c83d89011442 0x1cee34582df108a))) (q (q (w 0x8a23a2c6830fc1 0x419c29e834f0192 0x1fa44b787451002 0x1cec34582df1076) (w 0x1fa466a8d728453 0x1a0c3a2868b1076 0x2f406082290202 0x406c82a305be)) (q (w 0x27a448b80570982 0x1edc55e8dc680af 0x40661d885901b3 0x26ba114c4e908bd) (w 0x54c247405780ae 0x15e02b89d88983 0x13a649d85b71291 0x2af43db87c311f5)))))))))) (q (q (q (q (q (q (w 0xbb4000868e8e77 0xf6a02bc0570cf2 0x16dc47a47458892 0x25be48087c39206) (w 0x22944ed810111fd 0x251a4dcca49141e 0x1a844b344e989d2 0x2dee2dd89fa95ab)) (q (w 0x25aa5c1c0451699 0xba4081478d8f1a 0x2fbe1748c868207 0x276c47f8a811459) (w 0x2a065218a0f114a 0x259a5ffcc391d5d 0x405c5ff4c398b5e 0x15a5ffc05705d2))) (q (q (w 0x405c5c14bef97de 0x44485290589907 0x321e33286691722 0x2e8424983af13e9) (w 0x4de09b80569913 0x4dc09d8b8f1341 0x3240878111027a 0x200429e834f1912)) (q (w 0x199402b82e90002 0x1a14345883b0fd2 0x200429e8c888277 0x2e4440c8b7f0192) (w 0x199433482e9065a 0x4f601f80290d0a 0xd3c4cd8ea51329 0x15c09d813d15c2)))) (q (q (q (w 0x1a14345883b0fd2 0x13bc1968b8e8277 0xd3c29e8b151346 0x28845218a2f13fa) (w 0x211440586650276 0x1a14345883b0fd2 0x2fc615413b97fe 0x1afc7308fa0827b)) (q (w 0x16dc1968a55171e 0x293c5238a011d5e 0x199c09e86650276 0x2d3209dc00117fe) (w 0x15c02281370056 0x386c6e241378002 0x266c4d089971742 0x42fc16180eb026e))) (q (q (w 0x20ec1a7853d0fd2 0x22cc82d41378d16 0x1a1409b88008d7f 0x4de0008667027a) (w 0x1afc09b887b20b5 0x15c000813b008a 0x4de5ff86850772 0x43a09dc6851001)) (q (w 0x27404486bf8052 0x2cec064832d16aa 0xd3c1ca8c711346 0x16bc5108a2f13fa) (w 0x4345883d1506 0x1a1402b82e90cca 0x26862d88a008113 0x321a044c089149e))))) (q (q (q (q (w 0x268c064832d1156 0x16bc510834f18e2 0x22402282e90002 0x4dc4f4868500ae) (w 0x2ffc3338001027a 0x23d209bd09f0113 0x14f485f8cf10b76 0x411c422880b0276)) (q (w 0x1a14345883b0fd2 0x26ac1ac8dec827b 0x240429e8d65172e 0x22a45088a2f13fa) (w 0x1a2c422880b027a 0x1e3434282c301d6 0x11458d8a80827b 0x15c0008137027a))) (q (q (w 0x2245ff86850772 0x4f62db9022826f 0x28043c6c0451635 0x28cc7468653027a) (w 0x409b8a4f148e 0x2ffc34283b900ae 0x4ec5ff41378112 0x3654315826c8277)) (q (w 0x1cac6e88f3b0f16 0x2141ab8d3919c2 0x158c7ef835916be 0x16bc508890102ee) (w 0x2af44059047217e 0x211c42287e910b6 0x30e429e868b1076 0x2245ff86850276)))) (q (q (q (w 0x1f82044c9e9026e 0x22209bc68305d2 0x123a044c0571e06 0x216c4f086591f9a) (w 0x78c345883b0fd2 0x4ee29e805705d2 0xba41a78ee71339 0x26ba09ec1e30d06)) (q (w 0x1cfc7d840898112 0xb4c337904e84db 0x269a329c0bf05d2 0x63c40c8c791706) (w 0x32405f82e90226 0x269a39fc65301ba 0xfc022881918f2 0x194c06480dd0e7e))) (q (q (w 0xba400090170232 0x194e0448bef00ae 0xe2a08cc0890231 0x1204174810f0056) (w 0xe2a39fc667017e 0x2fc240873f0052 0x432986670232 0x9b44af411980ae)) (q (w 0x3e3c47d426d859a 0x199c74e42cd946a 0x158480b82d309de 0x29cc42282911016) (w 0x41f44b646538d16 0x584329473f91d2 0xba40878111013a 0x1c43258bfa8ca7)))))) (q (q (w 0x6845af85631fbe 0x365404e811302c2 0x198432c8423055e 0x2e5c24784930776) (w 0xba432980c901ba 0x211c55e885b04da 0xd5c1ac88451016 0x1a2c41d87e9217e)) (w 0x376166853d0e7e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371954915070881226905),(5,14942159955973048942596),(6,2064508),(11,1540278906014310419),(30,9740205152083120300036),(32,619044377066945490596765434006),(35,7969898772232433631384),(36,900821091886612632),(37,188030850342919),(43,76775054551665719517585535),(50,14942214005766452543494),(55,869290396399935622),(67,128451320029296518781566984),(68,42208120929886769253134150404817281121),(69,101166412513425),(70,227057338966066),(71,1067482316921069746),(73,1139513522344337561),(76,84024808818506084303175703),(77,562193327265861663952377045139369488449555),(108,8782597818727640525625098340900870),(109,10256777044239291965458),(110,12656047162073577478394305739105202282874665557625522612871233),(113,42207532678108844387468964806379626630),(114,631420150498008126055739801686),(115,117658348617879),(116,534854781291855219797339046024),(127,16106971209),(128,21104029974469940051260169932947824646),(129,9076770979994393714841),(140,23204104098129701469574195542136766765292359262273),(151,5760788691961624654865603942916122),(155,628943363688170165234767831193),(157,42207674657444695291953122881934467159),(158,571992982433464593100126732353),(161,56826376431345803499569292),(172,7969822189595405746312),(173,117658147291287),(178,4237577169921246848400250581401117624841248774),(182,10330361344806667583505),(192,1582186419313723367543556622385158),(197,1013405584475791494),(198,869290396399902854),(203,1121502422235496621),(218,130869835760325128897200163),(234,1582191373794258791636246970105860),(238,10847144907794660253730),(242,69822587350213885338714246),(243,1121523314097307816),(244,126455515512999),(245,100067236438119),(276,117661972979867),(288,8707786544080223551645),(289,842274297536028820),(299,9372054006909886062790),(310,623986465153411262166212747361),(313,58337570702943275355152518),(314,869292046204256390),(315,1085464828318040198),(316,1085473624947933318),(320,869292046472691846),(322,12987079838376621940768),(323,230905965682780),(325,11363649242107861958661),(326,1121506819946389657),(336,122103647846613067556470802),(340,619044377214654560521313239220),(357,609136322764451670959098110135),(358,76170222544816554673709142),(359,9408852907918848647322),(363,101167352037526),(391,103366643761306),(394,14794640053176776130566),(395,75566534542408513138040986),(435,193137991081698689172025507846),(448,67),(453,1613958),(454,199),(455,1728646),(462,11953940561512800755716),(463,11953940565911115702276),(467,524947030216845904905967476884),(468,125358017413317),(469,8412688191692790612104),(472,179227241021511),(474,14362935495),(475,15436677319),(476,15436792007),(478,7140254960792178717257078313394245),(489,8449581680390435315910),(500,14942340130748496445506),(501,1679494),(504,1794182),(505,1925254),(507,128657491853447),(519,990912329042010260),(526,56825859922511189674983568),(532,72543814291110806080848008),(533,16712130759),(534,1144037465621479582),(535,628949106676212739968446455986),(543,12396644407632368042000),(544,12396716465226405969936),(549,2576128492272046993798200480104454),(559,119861130461395),(568,15237474527328594370582),(573,125908645748885),(588,999917878962077846),(591,9335160505017161965751),(608,1540282755446358047),(622,129661795582611912733114394),(624,9076793500193768792262),(625,995415926790119602),(628,1080990367829295148),(634,12987079838376621506589),(637,208915598630941),(648,2150173130585465956269840052797468),(649,3791295481418417005295087090829540971006623764),(651,1121523315909402808),(673,2576128491667288936085706539925510),(674,8892235968219786322073),(675,12913153249393756520478),(676,12913288357932669026334),(677,12913288357932668993566),(678,12913288357382577635358),(679,1697253593662491852804),(682,1008928926708973726),(683,1080995317913796782),(696,2048768509300306193827614299308036),(697,12987016787982040137801),(700,14499618279578013556770),(709,1062972670515904608),(724,9408947495606859382950),(753,124826092376219787239112746),(755,986391685037965469),(777,129207985799341),(784,125908377247917),(791,2576145827663652890332513010057222),(793,13503521126143666995246),(794,13503584176538450182190),(798,9408947492308324499622),(799,7),(800,1144046262788374702),(806,37726371512884956802973384372658518878577282498566),(817,1896082519909613618),(825,16712130686),(848,1080973873812135988),(852,1148555909394112725),(861,37783433354950489835978772),(863,7969822186296669536391),(892,959367338091946137),(896,14351864145614343290884),(897,14352044320389790793794),(898,14499438098204019703812),(899,14647012050793696116740),(900,1544927631175587757273634790038819876971097036873871900737),(901,14794766178158820032578),(902,14610172612439680614406),(903,15089733908562725355524),(904,41875347351332477671808902991947767830),(905,3121273),(906,3088737),(907,3514653),(908,3547417),(911,3252489),(912,3350793),(914,3219725),(916,3350797),(917,14351918195407746891782),(918,14462598659850004201478),(919,128451984121095870547787811),(920,119997251088368065889599494),(921,129358678485806842428817443),(922,15089787958356128956422),(923,126035018195834416413818922),(924,1878068121400131634),(925,1072120757308444856156907020329),(926,3219733),(927,623976187217670478344699256884),(929,3252503),(930,8892303531561723240584),(931,3350807),(934,3449113),(935,2302073),(936,1711436586065731685),(937,3219739),(940,3350811),(941,3416349),(942,1126002723327942810),(943,3547421),(944,1947304454500553425822304321011718),(947,3481969),(948,3514697),(949,3514711),(951,3252517),(953,3252519),(955,3449129),(956,3547433),(957,3219755),(961,3416365),(963,3481901),(964,3547437),(966,69218973125754597615673497),(967,3449161),(969,309514329408655926586499080200),(970,4612235504314728464413),(973,1697907642758242324),(974,3383607),(975,3547447),(976,3383611),(980,3350847),(981,79),(987,3547457),(988,3187039),(990,3252549),(992,3252551),(993,1080973872201523228),(995,3219805),(996,3219821),(997,905329639786094745),(998,277332120402588647808542720046),(999,14610298737421724516418),(1000,4361195966466576045898066369446022),(1001,14499618272979467206722),(1002,15053020595190753755202),(1009,3449173),(1010,187475122028636),(1012,3383639),(1014,314466089824205014044938313753),(1015,3252585),(1017,1867876),(1018,462804623993757532755614960456840637448198),(1019,1031445275377049801),(1021,1884262),(1024,1753174),(1029,3514721),(1030,75564763632451740893233169),(1032,127006882062505),(1033,3416421),(1034,3481957),(1035,11419197076555677939049360733958707010131013451780),(1036,95668115996806),(1037,990909030103941254),(1039,990909028023566470),(1040,2271899778577775274351287710793772),(1043,311984466314842790047477006342),(1047,527418074038609775691406934152),(1048,1130522268021661844),(1049,4612235511464171552818),(1050,119697676230353639839383581),(1051,135802304028826),(1052,8117526774615312072845),(1055,1697925785170124868),(1056,14647012061241271173124),(1060,1148520721598988442),(1061,8191345281055680061597),(1063,8301994210404001357972),(1064,7121289984300931088537),(1069,3383679),(1070,517249968874847473924858423823256049025030),(1072,38387896273766103323918406),(1079,8301940138067320078360),(1089,837765198806908986),(1093,1130524467246309524),(1095,415961757322706005379592093700),(1099,85838345315541998721253396),(1101,1736788),(1126,1245208),(1145,1277980),(1163,1376296),(1180,1409068),(1196,1474612),(1198,9335178527112722604205),(1207,1080990367829164060),(1211,1490998),(1225,1523770),(1228,4612235508165166907412),(1232,1117002666804568165),(1237,66524010487827),(1239,1572928),(1244,5111731767930927968618614777880617),(1246,3080440),(1252,1638472),(1253,2398315446752919101445),(1254,15369666760),(1256,980472087565801094244515168262),(1258,1585389670891225120),(1260,1835104),(1262,12482781239),(1266,1966192),(1268,2031736),(1270,2292174757820739162940200003551238),(1272,2080894),(1284,954858789118541908),(1292,15053047611840581402640),(1317,119997251088368065889673222),(1321,9298010296295671955500),(1327,980545229865414659284123492358),(1328,131956832239737),(1329,4645228937543838266731478532915352),(1330,12986944727088997072925),(1331,12617964804669589348377),(1332,846776247694729369),(1333,1121531561642467497),(1334,8523220017553987543176),(1335,2271823009066154195719340926566406),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1340,1876077),(1341,815249400431583380),(1342,2150158270771006118228631549427716),(1343,103366241173525),(1345,3416405),(1346,169328482099220),(1347,92919873732657),(1348,2629913),(1349,2629753),(1350,544988885588189201),(1351,828759099802067089),(1352,959367887847833753),(1353,3416445),(1354,3121473),(1355,176480005865564),(1356,169328750534676),(1357,3514709),(1358,3121461),(1359,1387164214258737193),(1360,16175112365),(1361,12544848945534340841492),(1362,1387164214124494893),(1363,1387137825644060713),(1364,12987070831177568092189),(1365,842272648067260564),(1366,959370086871089309),(1367,193140408490553001469529890820),(1368,1860053722890649650),(1369,1711436586065502237),(1370,563000536660877337),(1371,102816485318804),(1372,1391629878721429524),(1373,1108009218291196117),(1374,3547445),(1375,1126035161471426738),(1376,1108012515215204521),(1377,9335178530960543547549),(1378,11806425149668885504025),(1379,12987079838376689066016),(1380,100065961246871),(1381,3448953),(1382,1139545959749345458),(1383,120960574455942),(1384,103366375415977),(1385,1121531561441165465),(1386,1080990367829360692),(1387,12986944728738130567197),(1388,136903694934200),(1389,116010826244244),(1390,136903694680247),(1391,1139513522411446450),(1393,9372067517708566831302),(1394,9076770979996407218326),(1395,228702781046816),(1396,37783101313559911037378585),(1397,4612235510914550038560),(1398,1445708813008764960),(1399,209461327560736),(1400,8302007727800892760212),(1401,15772459181),(1402,125908645748947),(1403,136901480063124),(1404,1135036313747824796),(1405,2150158270771006118235229424582662),(1406,122610177507483),(1407,3137889),(1408,905323042246541465),(1409,869294245227577480),(1410,136903761535060),(1411,833265447134494760),(1412,977365239832690760),(1413,954832398288945236),(1414,833265447134036008),(1415,37783433354953238614933524),(1416,959370087072440473),(1417,129757741752521),(1419,8892344072204908544136),(1420,106115422945461),(1421,8449581680389965529224),(1422,16980418733),(1423,9335115471767989559444),(1424,544986138151632964),(1425,7121222428107295891592),(1426,15369674953),(1427,2629941),(1428,797230050293841964),(1429,1085462629294850184),(1430,7121258459103539544200),(1431,2531629),(1432,12544222866020157857812),(1433,127008023060646),(1434,9408839395470833500310),(1435,9408852906269715611798),(1436,1711436585125978141),(1437,1531271707766587412),(1438,68010047216041584393093256),(1439,85838345315523856779345932),(1440,1697910392007295008),(1441,1876102),(1442,101166412267655),(1443,563016480385048635),(1444,869298094323605652),(1445,1387155418031472665),(1447,1387138925356941332),(1448,1873550777608962080),(1449,12986944723789992796192),(1451,136901480063126),(1452,1878069770600488980),(1453,208915598639163),(1454,1711437685778587693),(1455,66524815949856),(1456,8523368657784919367830),(1457,1531274456545263635),(1458,2398342471100536193044),(1459,2398315446753187594260),(1460,1040432130579177608),(1461,8855464075062946955301),(1462,139104396026052),(1463,5132016670342313305401236894490772),(1464,1535756613347213332),(1465,74355690216364324613652614),(1466,106390084321065884673318929),(1467,210565000568940),(1468,2531449),(1469,1026930674324267108),(1470,6085460710890110692861538700902412),(1472,68010047053911997807755400),(1474,1139516266358014016),(1475,1387141124380196884),(1476,15237393441090730926099),(1477,968375087236792470),(1478,12544348970109400285204),(1479,5152358512554417032524058875920572),(1480,9224218816401005338781),(1481,1582191373794443236556237485244420),(1482,208915598639155),(1484,68009493651589786521206920),(1485,3121493),(1486,1531270607113969684),(1487,12545173125541533229081),(1488,1540282755446382614),(1489,139653010940059),(1490,1035951066376306729),(1491,563016480049242132),(1492,169882936098924),(1493,208915733127276),(1494,1744450650320982405170890815881220),(1495,169328750534692),(1496,130857387614409),(1497,130857387352233),(1498,1387141124380139545),(1499,16980467941),(1500,1139531116543770772),(1501,936859236700323909),(1502,311984466093463846764452904966),(1503,121506639347867),(1504,1126003273486491802),(1505,1387155418031357977),(1506,37783433354953237272592409),(1507,170427993702407),(1508,1387141124380270633),(1509,1139539910891774092),(1510,132506520682669),(1511,3514649),(1512,544953148775776276),(1513,34714232178724923062203388365883866148783446630406),(1514,128655344099495),(1515,16980598910),(1516,12544168821175362166809),(1517,2809977),(1518,968376736504160409),(1519,10330505466592283009044),(1520,968375087236792473),(1521,102762421346442267177754644),(1522,102762421346442267177951261),(1523,10330613566177009647636),(1524,9187586534832950550678),(1525,84628386469267435451236372),(1526,1121531560635736217),(1527,76775054655253459756064895),(1528,37782068178780597851987990),(1529,12987016787981905764384),(1530,136897654390880),(1531,869298094323679401),(1532,9076838516946374115497),(1534,122610177753243),(1536,7859159753297432559773),(1537,7859159753297432559769),(1538,1955517018993661739016),(1539,3121433),(1540,9408965512754617917655),(1541,9076766473646993752159),(1542,1878051627853062164),(1543,309521886043776930732528926745),(1544,11363649243207575085076),(1545,381129212263185203158231723975436505612292),(1546,169328482099236),(1547,1531291499445788692),(1548,12544348973407935283220),(1549,842274297536200861),(1550,1112491924647223453),(1551,828759099801133065),(1552,10330559516384881221640),(1553,869295895300251801),(1554,116011094679700),(1555,7969952814327913685140),(1556,4612235510914080219156),(1558,1396146124611698710),(1559,1955580069388444942356),(1560,1955580069388444925960),(1561,154485746171936),(1562,2398292919958219440136),(1563,10330613552982870097937),(1565,1711437685778554909),(1566,1711436584387567645),(1567,614085967448973804700899147924),(1568,544988886930464797),(1569,121506505031821),(1570,136904701575352),(1571,3394583760614417907732),(1572,1121499673456353428),(1573,628947897159993720095179522198),(1574,140203907670214),(1575,713079154663467799570886598672),(1576,1540284404982276166),(1577,16040427691),(1578,3925312312070483527227606915794411110178955284),(1579,819723859242360886),(1580,66526023950356),(1581,68727665008732),(1582,69827377963100),(1583,1040449724912951465),(1584,66524010659876),(1585,1540278907021344790),(1586,905324691513983129),(1587,68727597793372),(1588,1878069770264944708),(1589,544987237797502998),(1590,118761216090247),(1591,109962438172793),(1593,135255904018567),(1594,1026913077574344741),(1595,12986944728735714377745),(1596,9076640358562769789097),(1597,121504558719097),(1598,1531274456680013844),(1599,107765025243200),(1600,544986138285875268),(1601,7969898764534979829913),(1602,1026915276597567525),(1605,208915733127260),(1606,837761897788743738),(1607,8191322758108935512214),(1608,1071983719337214118),(1609,7969885235041178214486),(1610,1764762774112797123438590556241924),(1611,1058448729051603101),(1612,1058449279075934381),(1613,100617260425342),(1614,563016479579480093),(1615,209460522156052),(1616,4612235508163019046932),(1617,3137657),(1619,52177918776150750376049100243536674834),(1620,7084310916763327463488),(1621,572025880273846364),(1622,68727597793339),(1623,102262701989908),(1624,1148555360443678815),(1625,1387190602537803812),(1626,131956697145385),(1627,7121289989798959063200),(1628,1387155418434150425),(1629,1148548761762881719),(1630,7464558159130790783812622476771376),(1631,12617996332616766644249),(1632,14021056788618216644628),(1633,93393098625440303915671572),(1634,30830265051100522454581254),(1635,136903627710648),(1636,137455463710854),(1637,2576128492272047016320048250077190),(1638,76472675527300427052908684),(1639,1040449724912943272),(1640,136901815623861),(1641,136903694672053),(1643,12544222866021097381913),(1644,1878051627853185044),(1645,2810137),(1646,1008892082800304153),(1647,2271892346101135253292025345753104),(1648,14610393306415956623366),(1649,688333048816540436867087261714),(1650,2576059158259565002253967672000516),(1651,2398315445104255696916),(1652,1022612829910598193043928178770),(1653,1008916275277856809),(1654,153933305774087),(1657,841866934455938174616395415577),(1658,2398315447853504561184),(1659,1139539913710731452),(1660,106115154485421),(1661,1531277205727518740),(1662,14093884496544566927454),(1663,1121531562246611128),(1664,210015244730447),(1665,3791262810821603970887542994623255882623926276),(1666,688333048816540419273290604562),(1667,1531270608053706772),(1668,9335178527112722612397),(1669,139101173956720),(1670,98961750958101),(1671,186922681524244),(1672,866660789736636187310775582740),(1673,12987016787982040080461),(1674,544997681681211424),(1675,193520556695584),(1676,1261025489930362900),(1677,1126035159055220862),(1678,1139541005369638956),(1679,96724396038608129240539156),(1680,140204712001632),(1681,74960485212607560323104789),(1682,869298094457921684),(1683,16980123774),(1684,153933775577095),(1685,36558151411978556035592787819758747782),(1686,74960337607122625355743297),(1687,10330469437794794242065),(1688,851275447865958465),(1689,2150158270771006118239079124484100),(1690,14462819353825609121798),(1691,99516339626008),(1692,32154218092820564882544938410919758646215176224774),(1693,139104127590512),(1694,12885942331),(1695,139104126632036),(1696,980472087565787576298069237766),(1697,1860034480363323414),(1698,6346436628220253446184),(1699,564532698138107373520033136656),(1700,425883413369146834369548369936),(1701,3791507817615253956627998588333557120564887568),(1702,170436516528135),(1703,186923151433795),(1704,193520556802127),(1705,14020088513050473832525),(1706,959372835784401053),(1707,17114603632),(1708,1441187618107891729),(1709,1441187617638129681),(1710,554629177676250378731163729936),(1711,594245072691046850945888796688),(1712,628911625031406149845175746576),(1713,16174817376),(1714,12986944728737324965905),(1715,12961311729172319095035640455412973574),(1716,8782476496976976179004525519249414),(1717,802215371406632653983806726148),(1718,123153691680853),(1719,386269332112014665571836854288),(1720,1711436583582261277),(1722,17114734688),(1723,309521886043776919736875819033),(1724,563017031751573589),(1725,68725584339012),(1726,208922578231418),(1727,572025880273756245),(1728,170159296078386367733228142054230097788934),(1729,572025880273657885),(1730,309519165554800374005033672729),(1731,7140255034235639892578951104208921),(1732,1121496924677316765),(1733,101167352160404),(1734,1121520015763759285),(1735,169882935853115),(1736,4612122914324446879769),(1737,4612235516959112183844),(1738,14093884496544365551703),(1739,7121294495048188510236),(1740,4612172457769041264672),(1741,240188780772717486579109855257),(1742,77078097811945552831226054),(1743,14499438109751106387972),(1744,2150175607069896720337866078683142),(1745,262469585527588075253608267780),(1746,9076622342513851834518),(1747,10330361346456203501573),(1748,3166831055063889927389216783328923367818444804),(1749,1107988325019869334),(1750,7969930299079226622021),(1751,1878047778421514265),(1752,842274297536200877),(1753,102816686710957),(1754,128654404575399),(1755,1121499123700572329),(1756,1121518367436087494),(1757,75565907375628005150113950),(1758,1135009372893569078),(1759,8412688192243150422164),(1760,10330613546385800347668),(1761,1126035161202991282),(1765,1540340480276619286),(1767,9335038908376978964628),(1768,2576170576490284032236265043787782),(1769,990910679707459780),(1771,1540282755446382662),(1772,13577835024694687432752),(1773,1582216129874555527191914881269764),(1774,74356907868128918665347224),(1775,75263602232841539813818520),(1776,194068164771872),(1777,12987016787982039982112),(1778,240189082819574328067079929862),(1779,103375185313607347478388808),(1780,1121531560635834521),(1781,136903694672025),(1783,119989097704049228950732823),(1784,9187586552426478887065),(1785,63473212966840620113051787593081520194),(1786,12544222867120810532893),(1787,1121531562246471833),(1788,1121531561575620792),(1789,12987070831177568067609),(1790,238047824592932),(1791,1121531561441304760),(1792,208915598811243),(1793,517249969199395741771411336494911381028870),(1794,2576128490155799620174094574682118),(1796,983017480915911186971438923780),(1797,419240837358325359305714266051415610802180),(1798,567611759686263561220191520715571594469382),(1799,119997251088368065554096134),(1800,972894631594459229),(1801,2398315440155648008200),(1802,119696643086575924498661382),(1803,4612122918174885339206),(1806,1441205211434917905),(1808,435579043897361967706576557386363226685446),(1809,7139886082166854862425599756697687),(1810,980563363679120083354257047618),(1811,4612231007312170688537),(1812,869295894763479206),(1813,973114565064546966433114931204),(1814,170158797617887948390144828080598986915846),(1815,118780098020886115820675078),(1816,136904701427878),(1817,8302007727800892956829),(1818,1144037465621504158),(1819,75263565330344543872532632),(1820,9187446939738518765720),(1821,12987070831177568526368),(1822,106390084249006641368277017),(1823,74356907868130567932788888),(1824,6288240240178592523154040880807956),(1826,20771479616322655426023469252228661254),(1827,136903627808952),(1828,1121531562246725816),(1829,8412553061708635938874),(1830,14757962764753532796958),(1831,1582203757426076486034534661431300),(1832,1441205211434975257),(1833,208915598762029),(1834,1121517267924459668),(1835,93698540183135993662423062),(1836,111225861386506745001148464),(1837,1585320401456734217),(1838,1085473625216458918),(1839,127008023036070),(1840,9335178533708785746077),(1841,982954919004746136508650536964),(1843,8053089726611606117099180201844742),(1844,1040432131183288473),(1846,9408852906269715611846),(1847,572025878663061589),(1848,2555776746237655846213994112163846),(1849,14020912673430744506413),(1850,118211795673241),(1851,1130524467044843668),(1852,208915598762085),(1853,959366238379024541),(1854,114860497212369227316109332),(1855,1720444884026638419),(1856,135255433863337),(1857,4612235510914549817373),(1858,954846687443263509),(1859,12544348967910376710164),(1860,10330505473189352775685),(1861,84628386370172851560062996),(1863,1035953272043479140),(1864,103915996815404),(1865,828761848849604756),(1866,1878069769794969629),(1867,16711024704),(1868,136902150701168),(1869,13422764135),(1870,990910679573217414),(1871,16783227644741282626526855608829870089),(1872,136897520074816),(1873,7896071249241727221809),(1875,1121528257067319408),(1876,1121519460839981152),(1877,1121499123834855581),(1878,139100771754138),(1879,12483289153),(1880,1139514621721305153),(1881,9187487458390128197686),(1882,4612235504316674449433),(1883,4612172453921891262489),(1884,17114800224),(1886,102816686710932),(1887,75263454514756167123238956),(1888,9408965512753543741611),(1889,16711688318),(1890,1711437685778685997),(1891,17114800240),(1892,1107986675685277831),(1893,1720444885033402462),(1894,208922578247805),(1895,980563363679120080605477978178),(1897,12986944727637813633041),(1898,1878069771674288173),(1899,12148170810),(1900,103366442524730),(1901,15369568341),(1902,12282388538),(1903,136904701305001),(1904,9187505470039053353060),(1905,1876135),(1906,6789226075724600008856),(1908,13577312605488510410769),(1909,1117008714118381652),(1910,563003285439946777),(1912,2555821323262962247516906628186118),(1913,169882935984220),(1914,208915598770259),(1915,84631744164045148257460246),(1916,84628386433217747979804692),(1917,99516339626068),(1918,139104126631980),(1919,15973802119),(1920,17114816570),(1921,15503646889),(1922,12148170806),(1923,102765631458264589435289668),(1924,102816485318677),(1925,119988322805682997972582406),(1926,1121520014622908569),(1927,10330505466592283009046),(1928,517250301749810843667535316035428029693958),(1929,1711436585126076493),(1930,1711436584656314445),(1931,1108005919152103602),(1932,76775054659769705780699190),(1933,1026920779122245697),(1934,1144039661892304961),(1935,1744480360882367976155257424183302),(1936,12214853697),(1937,93546062451159088094922321490890741448934485527674884),(1938,117110539198621),(1939,126041880303552395066245140),(1940,15385147566806989971476),(1941,103366643851412),(1942,103366240927802),(1943,1720444884831944751),(1944,1121517267924459541),(1945,1531339877957410836),(1946,1531274456545304595),(1947,12544200348022960726041),(1948,9335083946572678275229),(1949,119997251088368065554128902),(1951,846779546632364180),(1952,1878069770264682516),(1953,1080990367829262376),(1954,1148554252475301984),(1955,1116961984874414176),(1956,1121496371229884470),(1957,136897654161415),(1958,1013404482615050284),(1959,3122222759019287485283165850405414220266110980),(1960,38386973832974677137858589),(1961,2398315446753187569689),(1962,42207613631932265999132208283949236244),(1963,131956697792553),(1964,7969952822025031753883),(1965,131956832239784),(1966,1026930677478465609),(1967,8855446054062535483441),(1968,1080963974650789953),(1969,9150269673679700271125),(1970,851279845912469569),(1971,1121502422638190758),(1972,1117018066141904980),(1973,900819987810664489),(1974,1080973869248733225),(1975,72543814273084859612110960),(1976,37782916796572980434305056),(1977,136904298930375),(1978,1121531561441288376),(1979,1121502422705283250),(1980,8117414157133011845148),(1981,176480140107884),(1983,846777347407757481),(1984,17614096554156082120668578286408024070),(1985,544971292261195801),(1986,144294678971646624732516993322805295824902),(1987,106115422920873),(1988,842273747780346025),(1989,7859182273494592594073),(1990,4237311749177297954312641969703057930632445958),(1991,572025880273756189),(1992,1012664271464551554390421651462),(1993,11806353092075116109849),(1994,9334894775594569318548),(1998,117108257234972),(1999,842272647731716249),(2000,1062975420369567944),(2001,1711436586065584219),(2002,7859159754946901352605),(2004,34155733495842075348115481),(2005,1139540462862295213),(2006,14093884491596093440083),(2007,136903694672041),(2009,90678180443985650374705164),(2010,7121289990348714778777),(2011,7121289989798958964889),(2012,7859182273494592667801),(2013,869298094323679385),(2014,1711436586065731629),(2015,421963096293697819982762478461981328277508),(2016,1711436585125912605),(2017,1711436585461456925),(2018,11437229051169701388310),(2019,1711436585461579853),(2020,12618036868861838114889),(2021,12064467880474358890500),(2023,1441214007527866385),(2024,1441214009675620369),(2025,3434452247611263752108058764759410025710010372),(2026,1121523315103834265),(2027,102762421292397422382063641),(2028,76473782453557429707505708),(2029,139103053717532),(2030,138546988916828),(2031,1585320401457225760),(2032,1139547605392293916),(2033,1139545959749345463),(2034,1139545959749312570),(2035,76775977105068579482165449),(2036,990910679707459718),(2037,136355280519268),(2038,1261096408027676692),(2039,229263543361661),(2040,16175194341),(2041,9187586551327168585897),(2042,1121514519010926761),(2043,75264709028462819206832230),(2044,84628386424216047893815318),(2045,93546062451159088094922321490890741462446933677228036),(2046,16980582526),(2047,9224480051020600803506),(2048,1121505171081592934),(2049,16845856894),(2050,58160661711664123519741492488445345817),(2051,1026915284315185189),(2052,1139536612960370788),(2053,11806425167262682292249),(2054,1121531562246709432),(2055,419240837358325360212408630762387491831812),(2056,1261025489930362888),(2057,1121522215726776504),(2058,1121521659997356128),(2059,12349530247),(2060,1108004270019068039),(2061,9335178527112722489501),(2062,1148553159004086455),(2063,1950141653927010312),(2066,140202833051760),(2067,208922041360443),(2068,1053968221517553861),(2069,7140240110045289805723028817510416),(2070,128658230165717),(2071,125357748330537),(2072,1387210943368503321),(2073,9335178504020159602842),(2075,121510330073116),(2076,1107988324952621206),(2077,1148553160681996466),(2078,1134960438115999769),(2079,9335119983065339117739),(2080,311989604766084990684457205766),(2082,136901614297112),(2083,1540348728828502083),(2084,1121523315909263513),(2086,9187518999530573209753),(2088,74355727132375419045748880),(2089,9187446923792512253976),(2090,8634107672321068671133),(2091,140204443566176),(2094,9076766461001670779033),(2095,42208120937321059761590064915854639254),(2096,1040432130579177622),(2101,119311441272952),(2104,4686035998008269864989),(2106,954832948380311639),(2108,1441187617906696224),(2112,4686035998007800373277),(2114,126455314186407),(2117,12986944728738600329247),(2118,12618144956902162473030),(2125,76472638611294281497002132),(2132,5152358512554417010003859836731565),(2133,1697908742404325398),(2134,125357748953229),(2143,188022797295623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11438480c90e21 0x9b4166853d01ba 0x15c0008bef0232 0x39bc00640898112) (w 0x4dc09d813c81bb 0x27a402b80010112 0x123a044c9d9135e 0x2b7404441199f5a)) (q (w 0x226000805705d2 0x268209bcb7b148d 0x27f209bc1370b5e 0x4dc5278a430b8e) (w 0xba46414137939a 0x2da409b800100ae 0xa8c02b82e91522 0x3a6c3fd41378112))) (q (q (w 0x15c09b804513d2 0x4f62d787fa8277 0xfc09d868316e5 0xa8c02b81370052) (w 0x40448cd30112 0xd2c6b3400193e2 0x15e0e582b4807f 0x25c2044c26516bd)) (q (w 0x243a09bc355069e 0x35fc4c5413b86aa 0x25e2136c98912fa 0xd544bf42cd86aa) (w 0x194e1aa89848c97 0x31da000c0011e41 0xa9456640818102 0x1c4608f909a8e13)))) (q (q (q (w 0x90a3f0cfcb0761 0xa947ca4243817a 0x600089ae933b 0x2a124d0c16b1f21) (w 0xa9456f49a7816e 0x293e1aa898093c3 0x1592540c33f1e55 0x114c6234acd80fe)) (q (w 0x2b8617c82c095bb 0x2d8a58aca931915 0x211c3454b4d814e 0x2d8e69d858896ab) (w 0x1cd25b4c3271e55 0x18cc3e6882b086e 0x1a4c0464b7b93da 0x14f42b94b7f93d6))) (q (q (w 0x12740af8e348ae7 0x12041d183b71b72 0xab25c1c6771caa 0x1c425cbc8410376) (w 0x2142b24711865a 0x2b760538adc97df 0x7725fdc5412115 0x35fc4f44bff834a)) (q (w 0x2f44794c2b801a 0x1e52623c2c11873 0x36dc4ac47958526 0x31de0dd870498e3) (w 0x1cb43868e671e75 0x321e1aa89509907 0x42a2644c45b1b9d 0x2a745ae4ca58656))))) (q (q (q (q (w 0x44f84cd5954a 0xdc452589d08003 0x2d7a4e8c7b7157a 0x1cb40bf8cef84c6) (w 0x1af2678c1bb0e0a 0x388269dca9314f2 0x359e1a98e531f0a 0x2a9655286031de5)) (q (w 0x3a4a6b9cf811c41 0xd4c6b94dc5817a 0x22647fc88689ae7 0x2f644654dc78046) (w 0x37261c38383139e 0x396a6e6c0011199 0x1d0401e805f1a0a 0x2f641cd87050e3a))) (q (q (w 0x198414b82991fae 0x158c8468ce28737 0x1eec1ce83cb0782 0x5438287010e82) (w 0x198414b829917b2 0x1e6c05988cc8783 0x1c7644d80010d16 0xd540fa839b0781)) (q (w 0x2d2c5e18ff916be 0x20ec3f4817d1842 0x2a0c4238719157a 0x1a2c422880b107a) (w 0x338e27e8dcd0737 0x341603e80131c15 0x372438e8ce31135 0x20f438c8a831b8e)))) (q (q (q (w 0x1c76000868b108e 0x72c670880d1285 0x28341968b8f146e 0x13bc35288a31142) (w 0x3ec03e8ce0901b 0x21044068cdd16be 0x19844c08bd9003a 0x29cc54282b50f36)) (q (w 0x1c645418cb9133e 0x1a2c423883d157a 0x275c4508a1d0166 0x438e88d7141a) (w 0xa6456e471d93d2 0x14f43a1880d81b6 0xcb48544add9c2a 0x6e46814cb98d4a))) (q (q (w 0x2cc0e380370076 0x35fc4704ce38026 0x13f43cd4dcf91be 0x22d452d868b0736) (w 0x373c77680b313d6 0x73c6ad8ce08737 0x1c043e7876d1ca6 0x2eac00e85831082)) (q (w 0x2a0c54982b517b2 0x1424423883d157a 0x198414b829909ee 0x29cc5458ab50d16) (w 0x228451e8a3f0166 0xe6c46b8a0d13ae 0xe6e44d871d0002 0x1b0a38eca711e4d)))))) (q (q (q (q (q (w 0x3ffa3b6c52f0c46 0xa9c64b9033023e 0x1e6e352876d0cf2 0x18ac39b48d792ee) (w 0x325e46b89388e6f 0xe6c1a7899306aa 0x3245f488e49b9f 0x30de33c8be7186e)) (q (w 0xdc6a489ed16a5 0xbac6da890b0bae 0xa9c16982d90622 0x235e46b89310cf2) (w 0xe14004908d01b5 0x2f9c1e080fa8013 0x1fa43a6880b1b8e 0x72c3d687b10f6a))) (q (q (w 0x2f0c6e484fd2016 0x2a0c6068dcf1696 0x5f4059800114e2 0x235a1e0c3551b9a) (w 0x338406487430012 0x2f9c07d82851a2e 0x201c7e8900b1b8e 0xf043d787eb0e96)) (q (w 0x264c35280b30002 0xe6c6e6817d069e 0x261ab835906aa 0x7442087370f9d) (w 0xc445ec85eb0412 0x1984361886d11ee 0x13f4148865b0cbe 0x372467d84ef0a02)))) (q (q (q (w 0x2a0c6068b4b1786 0xf0635280b314e2 0x197e7a885011019 0x239433c82a717d1) (w 0x3243a1865f11d6 0x2f9c68b826919c2 0x201c7288fd11b8e 0x241e087af0e96)) (q (w 0xd3c4c980b30002 0xd541cd8dcd02fa 0x34fc361400986b2 0x30345e184ef0396) (w 0xf0635280b314e2 0xb4c17586e3124d 0x3244bb8679054e 0x339c1e0874b17ce))) (q (q (w 0xf060be80b3192e 0x158239bc5011fc1 0xdc46e38be715ba 0x30343d7874b100e) (w 0x241e087378e6e 0xd3c4c980b30002 0xd541cd8dcd02fa 0x1d3461b400986b2)) (q (w 0x402c0e487b11c16 0x21b447b88eb11ce 0x37242808291052e 0x2a0c6068b4b1786) (w 0x197a1e0c0b314e2 0x345c67088e70e86 0x3f448058dc717ce 0xf043d7874b100e))))) (q (q (q (q (w 0xd641aa817d0166 0xcac196873706ae 0x264c1aa83590012 0x3734059817d069e) (w 0x226c4ec839b0002 0x354c7008e2c8013 0x29dc0bc88531916 0x1a4c0598bc316ce)) (q (w 0xabc27b8d328737 0xa1a1e0ca711e82 0x382c57d8a7709ee 0x17b41e087af1ab6) (w 0x382a143c0b30bf6 0x21643db8abd1ab6 0x6e40e282871756 0xcc07d42878736))) (q (q (w 0x2481e8dcc8cbf 0x1cde7a0874a8013 0x20365498e530781 0x2082004c00913b1) (w 0x3c2a46bc1c7037e 0x29c45498e251c12 0x39445e287af0bda 0x21a56ec269038a)) (q (w 0x176402a86cb0ab6 0x322c71285031ca6 0x1ecc5e2885b1526 0x99c01b87ad0f5e) (w 0x1c9c67080af1ab6 0x1a4c0be8e0f056a 0x21e72d80f880ab 0x1025a9ce531f09)))) (q (q (q (w 0x2444d4be98056 0x1f748154009935e 0x1e4a606c7350896 0x1c74403817b159a) (w 0x2b7a3c9c0b309fe 0x2b364c982a305c2 0x235461bc6850e11 0x274234844d089e)) (q (w 0xa8c16e8ade9a67 0x371e004895895bf 0x3d46e7c011155d 0x33843a180db01f2) (w 0x3cd42e6853d087a 0x2a0c38c85610aca 0xd5c422880b107a 0xd540be868b108e))) (q (q (w 0x1d3c6944dd586b2 0x2a844a0474f9162 0x381e55089389bdb 0xe241c1858513b5) (w 0x17ac2b885849c13 0x385685486c3128a 0x1f74537803b0881 0x34546ea4e198e6a)) (q (w 0x19743974dd582fa 0xfec10a84670cc2 0x29bc70c81f307c6 0x3e45af8e2f1baa) (w 0x1d0c3bf80db17ce 0xd5467080650e5a 0x210c1ab8359069e 0x3cd46a788470e32))))))) (q (q (q (q (q (q (w 0x159468b883d1506 0x211440585610a7a 0x2d7a397c17d0d16 0x202c2b2872f010a) (w 0x27a40be868b108a 0x1cbe6e6817d0e9e 0x7b46e380011a45 0x348c0fc80fa9a47)) (q (w 0x1a2c5af88470e32 0x2d7a691cdcd02fa 0x5f45af4dd594de 0x1a9470a4e199b9a) (w 0x2c7a70ac9371266 0x11947038e150c3a 0x3ec04e80b10146 0x348c6ea8e1900fa))) (q (q (w 0x1c64409880b1a2e 0x1a2c423883d108a 0x5f43a7835706b2 0x190c27884fd1b9a) (w 0xd3c39784ef0dfa 0x32e448244659b8e 0x140423289931296 0x11961a7872f09de)) (q (w 0x17bc397c3cf0881 0x112c028820d045a 0xa94188444b9a9e 0x8b410489930d4a) (w 0xd3c225840107fe 0x1cd43ee85650f12 0x2b407c872b0e46 0x36c5f38e2f0162)))) (q (q (q (w 0x14f41aa8ce10e86 0x211c38c8f350ac2 0x1cb441e8a831a9e 0x202c68b835906ae) (w 0x112e0be868b108a 0x112c13083cf155d 0x36c5f380f90162 0xd641aa8ce10e86)) (q (w 0x3cd4423871906ae 0x159468b883d1506 0x211440585610a7a 0x1952225c17d0d16) (w 0x1bf4629821d049e 0x264c35282a50622 0x175c106822d0bd6 0x36c3a087d31c5e))) (q (q (w 0x1fc03c80fb01f2 0x10c4225843704c6 0xa142b085650a7a 0x202c6a78f351a2e) (w 0x211438c87891506 0xd543458847107a 0x5f43a78359069e 0x37346e389e90442)) (q (w 0x8247d9424f88ca 0x1a9415283110d86 0x2c402882859326 0x1cac39184ef069e) (w 0x376a225c35906ae 0x3ec1428741801e 0xd5c1ac834f0896 0x1c6427e850109de))))) (q (q (q (q (w 0x202c68b88470f12 0x112e0be868b108a 0x3cb258fc68505b1 0x1cc1424cb9869e) (w 0x112c65c809d01f6 0x1c64277834f02fa 0xa1634588470f12 0x1b0c10485eb0461)) (q (w 0x112e35282a50622 0x244415182dd0575 0x2c4028844b026e 0x264a65cc34f013a) (w 0x32e407d87410896 0x98c130872b0e46 0x1e244058d17050a 0x1a2c42388450e32))) (q (q (w 0xd5c1ac834f02fa 0x27a427e850109de 0x371c3a78465049e 0x29fa127cdcd02fa) (w 0x33444bb4285854a 0x371c232c3550897 0x78c3fd424f849e 0x371c758824e9973)) (q (w 0x144c60b424f93b2 0x348e69b82be8a27 0x197a615c24f1855 0x36cc49c465f8162) (w 0x1ae454a8e509b9b 0x381e1708f209bab 0x2c5627f8b15100d 0xd3c6e6cdcd1325)))) (q (q (q (w 0x17d410682309c2b 0xf42198ccb0e82 0x3e405680b11c5e 0x1c7c3a180db17ce) (w 0x3cd41308ce10e5a 0x1f8c7288d291a9e 0x214c3db87190f12 0x1a4c70a86b910b2)) (q (w 0x345c1ac835706aa 0x14f427f817d0aca 0x2146ea40db9c7a 0x381c58a856501b6) (w 0x1a4c004895902fa 0xdb42308c2b09fe 0xdb400088cd0d8a 0x8c78f40db8d8a))) (q (q (w 0x93c06d800c841b 0x36e362836d08c2 0x46c3ab83570629 0x306445e8453112e) (w 0xaf415c809d064a 0x2344434830b054a 0x214c3f188590ebe 0x322c42b880b17f6)) (q (w 0x27467d8eaf09fe 0x3b4c1aa88c515ee 0x331c3f1880b119e 0x322c46a885310ae) (w 0x1b141b680011cde 0x214106424f89fe 0x1d2c2298e5117ce 0x14f45ac89990f5e)))))) (q (q (q (q (q (w 0x345c71e8565013a 0x264c1528b15057a 0xd3c1aa835706b2 0x225e0be84ff0d26) (w 0x317446f424f849e 0xdb43628001162b 0x93e44b824f09fe 0xb8444bc3551189)) (q (w 0x93c1b686c50002 0x1b141b68001162a 0x83407c4b1589fe 0x356c7288f3503ea) (w 0x214c3db87190fc6 0x13fc7378c8b10b2 0x285416e892902fa 0x1ac42308c5d04da))) (q (q (w 0xd5c1aa8e0709fe 0xb744bb426d86b2 0x9b406d4bfb922e 0x244ac8b15049e) (w 0x93e362836d08c2 0x1ec4098822306e1 0x2f9c3a5874d0eb6 0x241c5ab85010192)) (q (w 0x23844c5894d19ba 0x2741938323064a 0x88e15282bd0572 0xb844c583270895) (w 0xd541a789930446 0x264c4f0800c8447 0x70c460426d869e 0x13bc5c790a911b2)))) (q (q (q (w 0x22fc41e8a831a66 0x1a9416e868b057e 0x238446288df064e 0xae6152836d0002) (w 0x1c6407d81f516bd 0x2c560be868b108e 0x2740568aab120d 0x2e3e1528a5b162a)) (q (w 0x2114615c80b1a2d 0x27458a89e89997 0xa945c78327057e 0x4111826d0572) (w 0x36c127835506da 0x9b41aa8bfb0d8a 0x36e1a78993049e 0x371a111c5df0f99))) (q (q (w 0x36c362836d08c2 0x8de11b830e81b7 0xf7206dc0db13b1 0x5e4396424f8962) (w 0x231c19188c084db 0x4dc4f0898a8573 0xc9c52947cd86aa 0x136c229811a94a7)) (q (w 0x136e3418bf888a7 0x204258ac4f70d71 0x3f225c7cfaf1ee6 0x14243e94bf9889e) (w 0x8e4223828e9a67 0x2c041288a6907b6 0x1624334842b008a 0x131c34789cd051a))))) (q (q (q (q (w 0x10ac1d542398dde 0x2c5a128ca6b008a 0x3714475428f8772 0x1a4c7628ab31262) (w 0x2b8c7b98c4487b7 0x36c6fb88cc888f 0x2a545594a698cf2 0x3aac4734b01958a)) (q (w 0x3db26d8c2a71b62 0x356c6724dc79b1a 0x36bc3d882af072e 0x3dc3a5874d14e2) (w 0x278c0598dab0192 0x3abc01d8a13115a 0x371c4b48cff13fe 0x29a433c80db0b72))) (q (q (w 0x2a4c70083c094d3 0x371e2e889fc99cb 0x36c5348a4d19fe 0x16dc48c4a698cf2) (w 0x5e401c8c349bab 0x301e60380f49bef 0x2cc6d7839719c9 0x375270acab50a12)) (q (w 0x29a4493892519fe 0x1fea534c0db0cf2 0x194a6eacf610b72 0x29a46ea4e198b72) (w 0xd544c54a69922e 0xd5c1ac82869bab 0x259c46d828784d2 0x16e44548a1113be)))) (q (q (q (w 0x29a47038e1905da 0x744204a6993ca 0x1f8c5a58b8d1c0f 0x1ae442c8853157a) (w 0x193a5c6c0b309ee 0x16dc3b38e19887e 0x38142f68e0110aa 0x338439a87dd171a)) (q (w 0xd5c1cd862d0d26 0x272c672439b86b2 0xe6c0bc83710f5e 0x142455a439b8166) (w 0x32821cdc39b0bdb 0x2e3605984f7171a 0x2af410982971695 0x213442c85750bc6))) (q (q (w 0x1dec1328e030fa6 0x17b4722826b0e5a 0xe6c1358ce1171a 0x1a4c1a7835706b2) (w 0x29a448b42138c5a 0x24ac2dc8a508737 0x276a1cdc39b14ae 0x412446645758b8a)) (q (w 0x25dc1cd80db208a 0x341c21f45ed86aa 0x318c36480ed0c9e 0x2584364c44f19d2) (w 0x1cd46628fe70fba 0x356c1b885d112b6 0x1fa43db87e30ece 0x213442c885310aa)))))))) (q (q (q (q (q (q (q (w 0xd5c13486750d6e 0x111c170887906b2 0x15642c985c50fe6 0x29e436280db0d26) (w 0x25fa534c5c50fe6 0xec44bc8ccf0d92 0x1cd43e287dd0ba2 0x1f8c3b38d5b06e2)) (q (w 0x214c42a87e90f6e 0x1a4c35b884d10b2 0x21f41ac835704d2 0xd5406d85590b26) (w 0x1714534898314f2 0x2562364c3550cea 0x1b241cd47c585c2 0x2294143439b8bda))) (q (q (w 0x7142a742878aea 0x2d2c5e182970532 0xd5c3db8abd1ab6 0x216476646c986b2) (w 0x171414386c914d3 0x283a143c5ed0736 0x218c2e287671bb2 0xa1c21084271a02)) (q (w 0x279448b869304d2 0x59c6a04287801a 0x108637780da8737 0x301c5594287850e) (w 0x26122f6c16f015a 0x109443046c98b7e 0x277a430c423084e 0x1b9414348638b7e)))) (q (q (q (w 0x2e3c166428781b6 0x194a5c6c5c313fa 0x2e34261851719a6 0x36c3f982f70b5a) (w 0x3ebc7b04b8d850e 0x16c45c7c9ff0986 0x2792603c28701b6 0x3ebc4c24b8d971a)) (q (w 0x36c46d84c706aa 0x3b7c44b4ca1850e 0x36c6508c45098e 0x225a650c5ad050e) (w 0x328444bc30105d6 0xe6c7e74ca1850e 0x6f4667c8411c16 0x33965e18b4b039a))) (q (q (w 0x350645489df12ce 0x25444bc8395173d 0xd646a085171dbe 0x2d2a5cfc35506ae) (w 0x34045cf4d418526 0x216c3db8abd0fc6 0x2eac426885910a6 0x17dc349828701b6)) (q (w 0x33925cfcca10b5a 0xd644a8887d12ea 0x2af4680835506ae 0x213442c885b0f6e) (w 0x33962fb86931756 0x3392136c16704d9 0x32841438b9f05d6 0x32862618fae973f))))) (q (q (q (q (w 0xb440f185ad14a1 0x262c33c82eb054e 0x2e7e5cf828706aa 0x131c3628faf1e39) (w 0x339646c828701b6 0x1b1478e82131dc1 0x283c4ed88a50ab2 0x2e7c524896519ca)) (q (w 0x3abc5c6828701b6 0x293476f8f60971b 0xa1c5c68a45180e 0x1b9406d44218842) (w 0x2e7e17b88c2971b 0x2e7a210cb8d0841 0xd744c94b8d8602 0x301e1938136973f))) (q (q (w 0x33961dd8edb0841 0x1226ecc6771c91 0x32844e44e1b85ee 0x231411c89509c3f) (w 0x11841b68355171a 0x307447542399c3e 0x1a4c17b8cff1d6a 0x4dc4c5895112f2)) (q (w 0x192c2278e1f06aa 0x10846728e1f0472 0x256211cc0db050e 0x12b43478c1d85ee) (w 0xa1c06d82390cee 0x84a11cc0db0dca 0x262c4bd887d12ea 0x328478688ce895b)))) (q (q (q (w 0x339406d82871e42 0x84a44bc287112e 0x280c4f98891138e 0x3ebc1aa84ac8427) (w 0x2e3c2ac82130986 0x339411c828701b6 0x84e06d86e5112e 0xe445d58b9b17b1)) (q (w 0x8e62c4858d0bd6 0x84e06d86ef0425 0xbac786844711b5 0x23141808446895b) (w 0x84c1aa84ad130a 0x1b1406d82870842 0x1b1422387fa895b 0x36c2108213183a))) (q (q (w 0xf1c07b4447850e 0x3b7416980c918c6 0x38543f5874b069e 0x22a44ef8a4d145e) (w 0x3b7c6ec89fd1422 0x36c33c82eb1942 0x12b40598213050e 0x198411c4213888e)) (q (w 0x2eac42c8abd1696 0x84c1aa898718ae 0x3425684470842 0x36c37780db0dca) (w 0x43605e810c8427 0x348a11cc21313d1 0xa1e15188bd0572 0x245c15cc5cf0471)))))) (q (q (q (q (q (w 0x144a210c9e5078f 0x111e34d869d0cb2 0x230a256cd830471 0x1a0c3fd4287850e) (w 0xba480b8b730a27 0xdc43b08071050e 0x1edc06d85590b6a 0x20ec42d8d01108e)) (q (w 0x20f45498ec50d26 0x3e7c4654287854e 0x380c6b78d4912ae 0xbd41ed489784d6) (w 0xa1a1edc8c512a2 0x20ec42d8d01112e 0x38043498d531d8a 0x13dc4c9883d1526))) (q (q (w 0x2202143c68b18ba 0x225e434804b17ba 0x1fa454983db050e 0x12b4345883b107a) (w 0xd541ab83590472 0xb42143c421069e 0x5e45af43db8d06 0x24dc6a48e03095b)) (q (w 0x20f45498e0110ea 0x2fec6d94a118d16 0x7b462e84f71422 0x34041ac835706aa) (w 0x354c762883b10b6 0x1a4c345883d1526 0x1084143823912b2 0x239a143c34f1326)))) (q (q (q (w 0x2aae55b82a51556 0x236a5b9c297199d 0x39a44ef4b8f9766 0x318c2a34b9b9196) (w 0x191404c83b10d96 0x1d1c3df87fd0b9a 0x34045cd87d50fa6 0x1a2c41d87e910b6)) (q (w 0xd5406d8559054e 0x2eac70086931aa6 0x1c4c2da8c8b09ee 0x3c0c4d1454786b2) (w 0x25dc1a785b50a8e 0xd5421082870472 0x380400e83c08843 0x2f0c6768dc908d6))) (q (q (w 0x1c645418a931a02 0x211c41e885b157a 0x1a2c33085091076 0x3ac0598a73156a) (w 0x1a4c23082390842 0x9c440c4287850e 0x2792045c1ff0116 0x3d20ffc00d050e)) (q (w 0x11aa143c16f015a 0x2f0c3308b73003a 0x211c55e87b714e6 0x2cc345883d1506) (w 0x3cec70382ae8783 0x151e277895c8843 0x9ac3a3c17306e1 0x23340498958956b))))) (q (q (q (q (w 0x8e41a78c8d03fe 0x2ece56f88c296e7 0x259a5fdc2e913c1 0xba426d8bfb0b6a) (w 0x268a5d9c2a71766 0xba415184db0b6a 0x2dcc5d988c712a6 0x268e11c834f03fe)) (q (w 0x20ec3308d4311a9 0x1a2c04c8a731666 0x236c66288cf03c6 0x33843a185b50b9a) (w 0x2dc1ac835706aa 0x21a446885cf117e 0x9ac0b98b5e8133 0x151c23640998132))) (q (q (w 0xf941f389371a8e 0x6fc0e3838307be 0x5ce35280b701b2 0x248c23685471215) (w 0x223c64184210392 0xd5c6708173122a 0x198415a86a506b2 0x2af41578299052e)) (q (w 0x173c4384173816e 0x78c55a817283c7 0x2a0c157865b1a02 0x20f442d87b7157a) (w 0x7fc345883b108e 0x108459d4173816e 0x33842da8b9b145e 0x196c680883d1506)))) (q (q (q (w 0x2dc4238abd055e 0x136c345883b10b6 0x225c55a809905d2 0x20ec42387e90f6e) (w 0xa9c0b98bdd0d16 0x8e44d18099069e 0x266790834f1326 0x29c0b9c299055d)) (q (w 0x78e2e78916814f 0xf7e47f8d0911cd 0x2364196842f0b11 0xa9c35288bd171e) (w 0x10be26d87fa8843 0x1704210854785d2 0x7fc36282a70b6a 0x3abc1e380990472))) (q (q (w 0x3d7204cc35512ee 0x10ac7ba43c78776 0x10ae1788c228843 0x18f23a1c32f1691) (w 0x19fc6d5463d8cf6 0x225e33f9038911f 0x2562468c52313b1 0x147c79c48db817a)) (q (w 0x2ad633f901c9347 0x3a025b9c2e520b9 0x1a948194b8f8cd2 0x10e02187449737) (w 0x33123a2c2a71721 0xd043b64027804e 0x2e4617490508edb 0x15c23cdc32d0f35))))))) (q (q (q (q (q (q (w 0x1cc3a045718712 0x1d061968c9680e7 0x1f42128c4c904a1 0x1a1408147d1a02e) (w 0x2ece2798e168207 0x2dea165c4a50595 0x129c78c4427884e 0x111e349844696f7)) (q (w 0x34e25fdc02119c5 0x35446064c1d9a2e 0x2dce3428b72981b 0x40a039c02100e5) (w 0x1a0c1654c238966 0x2d4e12d8b528597 0x239a62bc1c919e1 0x1372646c32d0656))) (q (q (w 0xc244f044dd88a2 0x2663218098992f 0x7fa662d04d1f5d 0xd3c5664ccf8c86) (w 0x1c7e38f803c959b 0x25da5c5c2dd1715 0xa941aa89171efe 0xae666782b9064e)) (q (w 0x3aba667c2dd09b5 0x35141b842b98572 0x25aa671c16f158a 0xae44ac4ce58426) (w 0xf0432d8d008573 0x2af441d885b1696 0x118441e8a831b92 0x1c640598ced01d6)))) (q (q (q (w 0xae404c868b108e 0x26611c835906ae 0x362a11ccfef1079 0x2fa41c742b98186) (w 0x21e0c3290cd6 0x1b141b68deb098e 0x11f2263c8cd1e42 0x19ac35686af2052)) (q (w 0x131e26389e888fb 0x1145ee84db051d 0x2572147c4c505d2 0x180c6bb495d8d4a) (w 0x2fa677d82c097bb 0x84c4af4cf18676 0x348e109889a99ff 0x34e627780c51ca9))) (q (q (w 0x19e425c87c50d1d 0x216469c86b88f8b 0x17dc7bd8ac49a73 0x35160618af69a87) (w 0x351e17086792019 0x23ca6a8cf651801 0x129c6694d538186 0xd3c5bd89929aef)) (q (w 0x274c84089d69b17 0x376622a848e9b57 0x37ae4b48e331205 0x27fc6a18d4511e9) (w 0x354447a4e158dde 0x38544fc90811aa3 0xb8415184c713ee 0x256c1668d231aee))))) (q (q (q (q (w 0x2047284e158b96 0x1fec76f89169c2f 0x243270fce150b62 0x35de2538d771f5e) (w 0x27e429e8e831aa1 0xbac4fb86931a8e 0x387c4ad82a31232 0x351e70a8d231aee)) (q (w 0x3d826a8c2f7190d 0x387e2d68d778dde 0x38b63259081149d 0xa9471ac3251801) (w 0xd5409b88eb1c87 0x321c716ce2d05ee 0x387e70f8e498276 0x12e417b8c450ca5))) (q (q (w 0x399642687508ca7 0x392409d8653190d 0x351c70a8d231c3e 0x4ec6a88c448ca7) (w 0x194c71c83b7094e 0x131c0758e151a8e 0x149474e46539a46 0x35464748d47871e)) (q (w 0x1fca70ac4ef1d39 0x3812329c00d0ca6 0x364133885909f6 0x1bbc4ff4e1f9ea6) (w 0x3c42724c5c50b96 0x2274733c055153a 0xd640e38a0b13a6 0x336c85f4e6b86ae)))) (q (q (q (w 0xd647334cdb9a52 0x4043d78d5b06ae 0x271c44889f91c1a 0x71c72485cb13e6) (w 0x399e3298693098e 0x384c740cd4711fd 0x3a0e25c803b114e 0x1d3442087b114bd)) (q (w 0x2ac07d8c3114bf 0x7146a388ff02de 0x283c4ed88a51d06 0x12e4263803b114e) (w 0x17645d54e8393f6 0x214c746cd951be6 0x1a4c3c88a7710b6 0x10ec5764e938a7a))) (q (q (w 0x7140dc8e0b1c3a 0x140c2798e9300aa 0x3ea4575835906ae 0x5f408085bf0a7a) (w 0x27ec5168e83146e 0x399c45289db141e 0x194c34984c71a46 0x21cc6a388e495db)) (q (w 0x18cc2a186ca9ccf 0x214c5d58e790c02 0x20a43c88a7710b6 0x1a4c67080651c1e) (w 0x249a2a1c35706b2 0x12e43778e839f5e 0x3ebc48c4ea58b86 0x348c25c8ea59d4a)))))) (q (q (q (q (q (w 0x16c45174eb595da 0x3aee48f82eb09b6 0x383429e843b16a1 0x136a5a8c1790d26) (w 0x3b364908a3905d6 0x14f466d8b510a85 0x3aec2d88ecd02fa 0x37f2768c2a70b86)) (q (w 0x282c43088670cc2 0x16c44ef48619a02 0x37f648a82eb09b6 0xd3c4c982a71da2) (w 0x2186263869310c2 0x1c1c01c80a11861 0x3b463e78e051082 0x2af440580811c15))) (q (q (w 0x17c442c8857178a 0x13cc768ced11cf2 0x14f466d8aeb0a06 0x1a4c2d88ecd02fa) (w 0x3b36153835706b2 0x2834432817d1855 0x3b32615c6931a02 0x264c1538ebb1bfa)) (q (w 0x6f42638c2b069e 0x373a430c861039a 0x394407c80f50102 0x5f43d7874b100e) (w 0x21046d187389b9f 0x3b3c73c81cd037a 0x15bc6e78a931c1a 0x136c16989fd0192)))) (q (q (q (w 0xd5c2818993054e 0x14f4575834f06b2 0x27dc4fc82eb02fa 0x24644f989c71122) (w 0x131c33c8eb510c2 0x218657686530d26 0x261a4f9c5c31aed 0x27cc1664da38b86)) (q (w 0x2d442d8854293e7 0x6f47684b518b86 0x140c2798b51039a 0x26040be853d15d6) (w 0xd5c4ba887d12fe 0x30ac349835506b2 0x131c43089f3059a 0x12e47d742cd8ca6))) (q (q (w 0x27ce0408a6e90c3 0x20145a8ce5116a6 0x1fac3f487b71526 0x3241d784930fe2) (w 0x136c1698a431d1e 0x140c2798993054e 0x2bac1a7835906ae 0x218451b817d0a7a)) (q (w 0x2294349867905d6 0x28b44918a0f13b6 0xb3478e89fb098e 0xb3669186c515da) (w 0x21861aa86c516f5 0x290e1a789931c92 0x383a576c4a71d49 0x98c42c870d157a))))) (q (q (q (q (w 0x2bb44304dcf96ba 0xb34521834f1326 0x1bbc6d148619a46 0x1b145bd81369487) (w 0x21844bc8a4306aa 0x218669182cd06aa 0x351c47f80d91a71 0x406434982ab01d6)) (q (w 0x276c452867708b2 0x218426384a7141e 0x194e3298d23059a 0x3e46ad80a10419) (w 0x29dc5e787b11d16 0x290e0be803b0f32 0xd5436286531b15 0x248a329cd23059a))) (q (q (w 0x21844c186531f5e 0x348c16684a706aa 0x241c45b8d46859b 0xb36166800c8ca7) (w 0x30c407d81c514bd 0x7160b780ab1c26 0x383c78580a10e61 0x2af46ad8ce10e63)) (q (w 0x273416648618f6e 0x297e1708db0939b 0x2732576c3b515c5 0xd5449847c58f8a) (w 0x1f163e28f2096f7 0x34e62db85b91231 0x34e669c8dc71249 0x2aea6a3c6ef13ca)))) (q (q (q (w 0x19c423e85678ace 0x1bbc6a38aed08b2 0x12e43628679054e 0xc0c6228d3888fb) (w 0x3ac3e282ab08fa 0x12e4166836d098e 0x11f43778f61139a 0x11f675789cd059a)) (q (w 0x3c823e2c4b91bbd 0x273423e84b91f5e 0x30d401d89c888fb 0x2bb61308abb99ba) (w 0x2d5c6d980c91286 0x351e4b1892105c2 0x216401d901f16ad 0x30ec48f89f712c2))) (q (q (w 0x16fc4b34d8ba102 0x2d5c6d8c95b1b47 0x351a55dcabb0192 0x2aea6c5ccdd1b16) (w 0x23a44728a5f04c2 0x38d252fc4a71b16 0x243255dc2a705c2 0x297c55d895b1b46)) (q (w 0x365457f8dfa94bf 0x2bb257fc6930a7a 0x2d5c4a08aed8192 0x247c4b082e11b66) (w 0x2bfe0928d4715fe 0x36cc5ab8aed11cd 0x2bb647488e505c2 0x2bfc5768abb12b1))))))))) (q (q (q (q (q (q (q (q (w 0x297c2d08629094e 0x297e33c84a7076a 0x248455dc03b0389 0x2162576c8a113f2) (w 0x420461d891f0e76 0x30ac0928dab15da 0x27e42df8a388e77 0x25045508a3095db)) (q (w 0x290c02a81bf15ba 0x1a4c4fb89d3113a 0x2b761ab83590586 0x16fc42c88671d19) (w 0x14f47d4869310c2 0x13cc2818cdb10c6 0x1a4c0be853d15d6 0x2f4c593805490c7))) (q (q (w 0x365467e863111ae 0x218442c88671756 0x13cc43189c713fa 0x14f466d8aeb0a06) (w 0x15ec576817d15ba 0x235e39d8c2b0d26 0x1e3c744839f07a1 0x158c40788090e32)) (q (w 0x2bec3de80390876 0x394c4f9439f8f9e 0x1edc549880b1ca2 0x1b2c433885f10ca) (w 0x2ecc281839f0c62 0x14f432183af15d6 0x247c7a1892502fa 0x21c448a89191242)))) (q (q (q (w 0x30ac349857b11ae 0x40a21cfc35706b2 0x14dc2c384731096 0x322c36585eb09de) (w 0x218442c88671756 0x1a4c45089d711fa 0x6fc6f644739856 0x274c44e8a4300aa)) (q (w 0xd5c1ac82c313ee 0x21843b590468f1f 0x336c6ca886710ca 0x11cc0be878f0a7a) (w 0x18dc3148c2b0d26 0xed43628ae30b42 0x2d42239c679094e 0x13cc3db8a931016))) (q (q (w 0x219c42f88650a06 0x5f429e8d9515d6 0x21c448a8921123e 0x2b8c314864308e6) (w 0xd641ab839f0b42 0xed423086930d8a 0x129c39d8c2b0cf2 0x1abc814447394be)) (q (w 0x2bd42c685e50ce2 0x261433a85a10b12 0x25444bc82a50b7e 0x129c1da8355121e) (w 0x218c4bc473b88e6 0x4ec3258aed06aa 0x11cc61581e70e76 0x131c75784a7076a))))) (q (q (q (q (w 0x79e23e89cd059a 0x11841cf8cd31b61 0x161c78b902888e7 0x168437d86510c6e) (w 0x243231bc2a70cf2 0x18dc2398cd3073e 0x1184362836d076a 0x1ab4357902c873f)) (q (w 0xe7c22c84738ce2 0x25e21cfc679054e 0x18de1aa890f0d92 0x19d42d08ff10df5) (w 0x1b141b683b50c6e 0xa942394637873e 0x38e41db8c450606 0xe7c31b84590cee))) (q (q (w 0x36e21cfc0eb06da 0x19e422c901901c6 0x79c1cf8eae81c7 0x11f44e682cd098e) (w 0x3ebc23d8af683cf 0x1fec23889c8873f 0x2eac400884d0a7a 0x1abc81485870bd6)) (q (w 0xb4c0648cc90d5a 0x20444ec9017054e 0x19e41758e470842 0xe3471c44719e42) (w 0x79c2388eae88e7 0x3416689cd08fa 0x3e41e7856283cf 0x1fc43f48719100a)))) (q (q (q (w 0x5f416980c90926 0x27a2166c3af0a7a 0x29c439841e783ce 0xdc4707839a879f) (w 0x21646e787b7157a 0xd5c1ac8b5d0396 0x11ee06182c088e3 0x11f627b84511331)) (q (w 0x18de30385f50fa9 0x2cc6d783971019 0xa9c16e8c1a872f 0x1b2627986368ca3) (w 0x13b239dc4a31c65 0x18da276c4a11592 0x25da3b5c1bb0e1e 0x247a3c7c355159a))) (q (q (w 0x22406ca2d0b96 0xdb44af884b8dca 0x219610986c510c7 0x219e48685cb12c9) (w 0x56c0478db505b1 0xcb45cd86c30622 0x235e15386a50a5a 0x1b9451b85cb1241)) (q (w 0x384c2e588fe924b 0x17cc2c249858076 0x307406685710796 0x3d47ef856309ea) (w 0x1e5c5e7880b102a 0xad413180350f32 0x23940558f531c26 0x2614491891b122a)))))) (q (q (q (q (q (w 0x14f466d886718ea 0xd5c1ac892502fa 0x1e3c406886511ae 0x13d607582210cf2) (w 0x235c2b8cf5311e9 0x256c4fa8261190a 0x3ac33c84f51232 0x13d6110878f0426)) (q (w 0x13d44c18f6b121d 0x283c0e244f586aa 0x384c0e388a513b6 0x235a2f9c03b038b) (w 0x23ca3cdc6790f36 0x320a2f9c9170be6 0x203c3db8abd1fa2 0x1d042f9480d9bc6))) (q (q (w 0x9a47a945f390ce 0x1e6c37188f513fe 0x27d44fd8979038e 0x13d42f9891912b6) (w 0xd54075878f0426 0xdb4425886689eb 0x3f8c4a845f38d8a 0x212e2968e9c8e83)) (q (w 0x116433b8fe3121d 0x2dac709890290cf 0x219c01d83c70dc6 0x116480c884a878f) (w 0x11641e387409097 0x19dc2f984a71096 0xf1e27a878f06aa 0x27fc42582690ae1)))) (q (q (q (w 0x84c4fa84a70dc6 0x24644ad89fb038e 0x13d433b878f078e 0xbdc56687cc878f) (w 0x84c43144f58d62 0x2b522b8c6c509ea 0xbac15386e309b6 0x325451645f392a2)) (q (w 0x6ec01c89db141e 0x3d4c07d80f50396 0x3c0c4b747418156 0x1d02431c8eb1097) (w 0xdc44e587b10e9a 0xcac274474184ca 0x3c0c169815b0626 0x1b8c35282eb054e))) (q (q (w 0x260429e880c89d3 0x25ec4ba887d12fe 0x19e4274480d9306 0x33740758741101a) (w 0x1d0637286e310c6 0xa9c78182cd1499 0x3aa44c3867905d6 0x1b9437187411462)) (q (w 0x17cc1ab83590d62 0xb361aa83c709ea 0x3ac166879b12ed 0xb361aa83c70ae2) (w 0x1b8c4fe85ad13fd 0xb344fd89791e06 0x3d4a166c3c706aa 0x38fa2b8c2650396))))) (q (q (q (q (w 0x391c17585f3871a 0xb3433b8865094e 0xb3607583c709ea 0x2aea1e3c0ab19cd) (w 0x278c45689031426 0x2b8c7a18d3913fe 0x1e6c37183b50d8a 0x1e3c432895901d6)) (q (w 0xd3c4c98f21059a 0x3f8a3a0c4c703ce 0x38e2406c4590cee 0x20341818c45076e) (w 0x1d043c78865094e 0xd3c4c980eb06da 0x8723a0c4c703ce 0x56c1108319176e))) (q (q (w 0xa9c63c82d309d2 0x1a94075867905d6 0x203423944e992ee 0x1d0427a84e910ca) (w 0xd3c1aa8993059a 0x79e0f384c701d6 0x2eba166c2131445 0x244af44e9838e)) (q (w 0xd544be44f58d8a 0x1e3e04c89e48e83 0x27a2406cefb1891 0x3ac69641e783ce) (w 0xc9410988f890c7 0x84c3a0486599fe 0x4941a38d8d10cf 0x219411081e706da)))) (q (q (q (w 0xc9419188e690cb 0x23a4194892e91af 0x84c49f492591ae 0x33944af49858646) (w 0x33fa432c865130a 0x1d42432c865064e 0x219475749859526 0x29242e2892a90cb)) (q (w 0x1ebc5498ec51333 0x3c724e6c26506e2 0x32843e686c516ba 0x1ebc54989cd05ee) (w 0x1f360f3826506e2 0xb8465085171eb5 0x1bbc3e68355130e 0x328449847cd83ce))) (q (q (w 0x25246a183551216 0x5bc3e68a53128a 0xc8c26381e70dde 0xd5466988ea8f9b) (w 0x79c26183250f9a 0x1f360f38b251d5e 0x131c4868ac51aa1 0x1d4442c87b710f6)) (q (w 0x321a4e6c69312ca 0x79c26189cd1942 0x1bbc4b449cd92da 0x2c940f349cd939a) (w 0x21943e689cd13e7 0x3b7c3a047cd8dca 0x218448e85ad1442 0x281c44c875110b2))))))) (q (q (q (q (q (q (w 0x21963498213139e 0x13ec3d783cf0f9d 0x23e21e7ce01158a 0x17ec49f83cf1a62) (w 0x218442c8bab1d8a 0x273c5038899098e 0x247465087409487 0x1f3410981e71486)) (q (w 0x290e3008e1e8e83 0x289c3a086ef1445 0xca447f47418426 0x3b142fd8945079e) (w 0x283c43088591756 0x297e2ba85c5114a 0xd5c1ac826b1905 0x2af43db816f06e2))) (q (q (w 0x2aee349875110b2 0x239419484711215 0x21c448a89231576 0x131c7578a5f1236) (w 0x1bbc4f287cd1332 0x26660f38741164a 0x11c447583291261 0x25ec43e89751576)) (q (w 0x297e36283551e3a 0x3404507898510bd 0x297c09b4ac98d26 0x266465084c70f9a) (w 0x32846bb47cd83ce 0x343e681e71332 0x1d060f38741164a 0x3d4c47f85ad1201)))) (q (q (q (w 0x1b943a047cd84d2 0x26663778f5a8e83 0x1d041b686430df5 0x235c4c94a5f8d8a) (w 0x286c5ee834f2102 0x84c50f8a1d123a 0x2b363a084c70d26 0x257a56ec213144d)) (q (w 0x12c456e8213159a 0x334c4334acd83ce 0x2467f8acd15db 0x2b363a086c506da) (w 0xc8c3498bdd16f5 0x4ec5278f1b026e 0x2b3425e8cd3098e 0x249257ac1e70e82))) (q (q (w 0x2bfe1a789932102 0x37fc16585b312cd 0x2bfc4b081e70cf2 0x258c263869317ba) (w 0xc0c66349678e82 0x2f7457f896112ce 0x2bd44b2890d12c6 0x79c56680eb0d26)) (q (w 0x259e3a0836d098e 0x259c4b68cd31ba9 0x259e0f38acd097a 0x2eac73c8a4311f9) (w 0x264c4a188590652 0x131c1a7847110c2 0x71c50689d71142 0x23ea521c921146e))))) (q (q (q (q (w 0x22744a081010652 0x387257aca0b13a6 0x16cc4804aff8f5e 0xca42d9894696a3) (w 0x251e3498bdd16a2 0x336c8408e9300a9 0x14f457584f30a06 0x24da5bdc69302fa)) (q (w 0x251a5d9c8f10652 0x42045d98b7b0b26 0xd3c4c98af51856 0x131c3498bdd038e) (w 0x1545939078928f 0x264c1949007128a 0x283c4dc8101069e 0x5f44a388a513b6))) (q (q (w 0x239202ac4c71486 0x264c840890b0652 0x248c48f834f08e2 0x15448d8871122a) (w 0x327a02ac4c71486 0x3c424a3cc3b0156 0x21843d788591ab6 0x2d4419488751c1a)) (q (w 0x2f740e389471766 0x2bd61ab83590d26 0x2bd449e832911ed 0x71c1a78993128e) (w 0x2bd6263869317ba 0x25142778f3119cd 0x264c42c83291916 0x2294263834f10c2)))) (q (q (q (w 0x2bd44dc8a0f13b6 0x2cfa57ac4c702fa 0x1d7c7058e5100ee 0x7340de87b7157a) (w 0x30ec055894710b2 0x242c19488e500ef 0xd641ab84711326 0x246c263817d069e)) (q (w 0x2bd4491891510e2 0x2b344b380551486 0xc0a521c74114be 0x1545218cc70596) (w 0x2b3452f80eb06da 0xaac26381e70e82 0x16cc528405592ce 0x33a257aca491487))) (q (q (w 0x29c4156865b0cc2 0x14f483c87ad0f5e 0x158c7ef8a18964f 0x36401b880f0e6a) (w 0xca448381c5006f 0xd5c57a8b27129a 0xeec51a853d06b2 0x22d44f58a1703ce)) (q (w 0x5f40e3834f1326 0x290a06cca49098e 0x19e46ff80d90596 0x292449583551316) (w 0x2b344b38055147e 0x27cc52f874103ce 0x275c43040559a46 0x340442c89211142)))))) (q (q (q (q (q (w 0x366349884d10b6 0x5060a08bcd068d 0x38b20e2c741149d 0x348c25e8faf0e82) (w 0x4da165c1e700aa 0x11c447589310652 0x30ac66d907112ea 0x3c6c325853d06aa)) (q (w 0xb2c6438a4f02fa 0x12f47d784c70e82 0x2c940f380551a46 0x23aa09bc1e71a46) (w 0x11c4498832900ee 0x25ec0be835906ae 0x260c757897510fa 0x29ac5278c8706aa))) (q (q (w 0x79c25e8faf0cee 0x2e0a03bc4c70e82 0x1dc1d187f70282 0x38e453586fb0766) (w 0x3ebc09b867708b2 0x1b141b68d23097a 0x1543a084c701d6 0x3ebc6ea407783ce)) (q (w 0x15403b8add097a 0x2467f405583ce 0x3ac403bc6c506da 0x50602a8741026f) (w 0x79c0a084bd19a5 0x264c19688fc8597 0x1b8c7af834f1ea6 0x248451b8963038e)))) (q (q (q (w 0x259e02a8741098e 0x259437185c512d1 0x27ce1658055121a 0x28664a083c711f5) (w 0x290e4a483c71205 0xcac19690070f9a 0x1f36263817d1d5e 0x9a47a98b271919)) (q (w 0xcb48038a191486 0x1f34757817d0656 0x15c447247cd898e 0x264c195832d1216) (w 0x1f344918927069e 0xb2c4b389f30dc6 0xb2e02a84c70cf2 0x23aa3e6cc0700a9))) (q (q (w 0xcb41aa8931078e 0x131c757817d0656 0x1f3464381c50276 0x50459280550596) (w 0x12f409b413b83ce 0x4ec02a87411f5e 0xd244c0413783ce 0x71675880548283)) (q (w 0x1d4c532811b0255 0x1c5c4058003009a 0x1f43cc8aaf0e5a 0x2ac7098f53056a) (w 0x23ac0e5835906ae 0x25ec195832d1262 0xd544c98cdb1306 0x5f4325834f0a7a))))) (q (q (q (q (w 0x1dc6438b25149e 0x4ec0f68137038a 0x1d040f383bb098e 0x127c757404d80aa) (w 0xdb43a0821309ea 0x1540268677038a 0x4dc1818e46826f 0xdb40e2821309ea)) (q (w 0x1343a084c701d6 0x3abc19680c4826f 0x84c36084f51caa 0x19dc258813714d6) (w 0xdb43a08055009a 0x1360f384c701d6 0x119202ac3a3008d 0xe3c74e4137809a))) (q (q (w 0x14f457584ef0277 0x29a450f41c582fa 0x1bbc166886510c2 0x281c4e78899123a) (w 0x33fc56e8213098e 0xf3c74042cb826e 0x218442c8bab0bf6 0x171456488a5114e)) (q (w 0xb364f284c70aea 0x248c7418abb1ccd 0xb3448d8871122a 0x1bbc2618137139a) (w 0x2c940f384c70596 0x194a166c1e70596 0x130c26381c71ea6 0x29221e3c26903ce)))) (q (q (q (w 0x4dc4b683c7164a 0x79c16586ef14ae 0x152166c2cd1256 0x145c1dc89990986) (w 0xdb416582cd0606 0x131c09b81e701d6 0x13bc1e08e9c80ab 0x24bc4c9873f15d6)) (q (w 0x5f45ee834f0a7a 0x258443d896312ca 0x39aa165c693098e 0x28ac0808e0d15fe) (w 0x1a4c50589d3113a 0x1d140734101838e 0x106335804101cf 0x2747aa81f91809))) (q (q (w 0x13bc5a8804108fe 0x5f429e894715d6 0xd3c4c98101174a 0x1a4c26380eb0d8a) (w 0x10470a41f9838e 0x14f44c98aeb0083 0x229c0be89b9069e 0xb2c0fc8a37145a)) (q (w 0x12f4263804d01d6 0x1a4c0f3805500ee 0x23920fcc679026e 0x264c8388aeb0082) (w 0x247c0be834f0a7a 0x3ac0fc88731242 0x1dc25e84c7009a 0x4dc34981e700aa)))))))) (q (q (q (q (q (q (w 0x7144b140418cf2 0x12f4263896110f6 0x7e603b81e70d26 0x3d4c04e8d2b11f9) (w 0x5e44a184ef16ce 0x11c4645807104ce 0x283445180d90a86 0x4040e388a113ae)) (q (w 0x13bc446813a81b3 0x14f46158aeb16f6 0x4044c980d902fa 0x71c34984c7069e) (w 0x28b445381c481b3 0x131c0fc80d9146e 0x190c2c98693097a 0x1dc0f380410df6))) (q (q (w 0x1b1402a836d026e 0x1dc5928f21122e 0x1060f3813700aa 0x79c1dd80371c25) (w 0x3201bc4c702fa 0x36344be40418082 0x15610981e706aa 0x3d6c33b85670fed)) (q (w 0x79c377804100aa 0xecc66987c481b3 0x131c075805501b2 0x1560f380410962) (w 0x84c37785b91445 0x21947f38a1e81b3 0x36451086ef1446 0x1b1467f8213123a)))) (q (q (q (w 0x131c02a81e70082 0x11642588a6281b3 0xecc1c580468203 0x12c433b84592032) (w 0x15406c81011332 0x79c02084c701d6 0x1042588aec808f 0x3ac669847303ce)) (q (w 0x79c02084b1098e 0x12c41c680e280ab 0x1b1403b8cc70606 0x1540f38041008e) (w 0x341b684c701d6 0x219a023c6e50083 0x11c026807719a2 0x71c5928a3680ab))) (q (q (w 0x3d7c4b188fd1ea6 0x71c0558b6681b3 0x38e4b08a2d11f6 0x6e43d8874d1e9d) (w 0x2ac7a98ac51396 0x276c507896511fe 0xd5c13480e30b8a 0x240c29e803681c7)) (q (w 0x278c4568a1316d6 0xd640718a3112d2 0x1e6c06c8cdd06ae 0x1b8c075834f1326) (w 0x11c02a81370082 0x15459284c703ce 0xde790891703ce 0x116433b834f1fc9))))) (q (q (q (q (w 0x3c84020803700aa 0x32846688076806f 0x19e41758dff009a 0xd544bb81e7006e) (w 0x19ac664403793d2 0x1a9419386c28083 0x1362e388ce808f 0x246202ac5c712f1)) (q (w 0x17242e389fd1cd2 0x26544bc82a70b5e 0xd3c01b804d0b8e 0x2d72026c7f306aa) (w 0x172448b40778e26 0xdc153828f01b3 0x25dc0ff834f1326 0xa3c51140e386aa))) (q (q (w 0xa9c34485c11ed2 0xd3c071899b12fa 0xdc02688cd06aa 0x36c469404d8fe6) (w 0x38e362836d0002 0x3164235404d809a 0x4de374878e8203 0x13644d80e3009a)) (q (w 0x2eaa071c5c71391 0x2e5c38341c58afe 0x2e40e482b483cf 0x1a2a0ffc1e703f3) (w 0x22243e942138472 0xdc109804c8473 0x2d8c0264213801a 0x29ba147c2130132)))) (q (q (q (w 0x1ab418b42cb80fa 0xc0e3448862859b 0x36a18bc40b00a5 0x16c474f4137826e) (w 0x25c08d43c180fa 0x36a402984f90256 0x1cac39183150eae 0x341c229812c878f)) (q (w 0x197c1e343cf8a16 0x1d5c1e7828720f2 0xdc407d807d062a 0x4dc6c18a1706ae) (w 0x1edc1ac87191a52 0x20f4541816f015a 0xdc34588470ebe 0x541e0839c878f))) (q (q (w 0x294451a8b3b0b76 0xf1c4958ccf1716 0xc543de8757079e 0xd5c03e898b19c2) (w 0x285c064835506b2 0xa1c1b88d2901f6 0x1edc0b780ad1b06 0x2a0c423875f0e32)) (q (w 0x4dc01b868b107a 0xe745ce81b48783 0x39e42ed85dd1a06 0x7cc3de847d1a96) (w 0x338432f8bdf03ea 0x156404c844714de 0x34a41ab835901b6 0x3ec03e8a831a1e)))))) (q (q (q (w 0x211c3db83710e32 0x1a2c41e8a931756 0x6d601b8c5d0a12 0x340da86931a01) (w 0xf0409b883b10b6 0xdc345830b054a 0xf1e2e4803683e7 0xaac4928303006d)) (q (w 0xa941e081f3013a 0x356c48b41f38616 0x174c002839c8607 0xd5401b80cd0542) (w 0xa861ab839b0f7a 0x174c07b80150739 0x33b41cd87bd0542 0x245c1ab8719006e))) (q (q (w 0x34442278b3b1562 0x176c2ec87ff0d96 0x352c18a80651cf2 0x20ec42d855919da) (w 0xd641558a830e32 0x211c3db830306ae 0x20f45498bab0d26 0x317428484f70d16)) (w 0x4dc18581f3001a 0x150c03701b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(4,9371954912322101698613),(5,14942159955973048942596),(6,2064508),(11,1540278906014310419),(19,3763460089245669244944),(27,8523808833),(30,9740205152083120300036),(31,106179065928800743338298495913529268371462),(32,135254091645062),(33,8892303531561723437201),(35,1139540462862295221),(36,900821091886612632),(37,188030850342919),(38,1026937271796375576),(42,900819989153226806),(43,1387164214124453908),(50,14942214005766452543494),(55,869290396399935622),(57,23576857594766550171230217),(59,572025880273788973),(64,1585320401456996369),(67,871594416043372443829702672401),(68,544997681681244192),(69,6789181034780524003462),(70,227057338966066),(71,1067482316921069746),(73,1139513522344337561),(76,69826572361793),(77,562193327265861663952377045139369488449555),(83,169330495365139),(108,11275280485),(109,123153825833025),(110,1134976931596001365),(113,13422764133),(114,631420150498008126055739801686),(115,619034704110857565571369861271),(116,534854781291855219797339046024),(127,16106971209),(128,12544330952411214946324),(129,972895729294319769),(134,65288783476248604570755222),(140,945889557857589538928645038102),(151,5760788691961624654865603942916122),(155,139096744435777),(157,120960776315014),(158,15436030053),(160,1008906378532102203),(161,56826376431345803499569292),(172,7969822189595405746312),(173,117658147291287),(178,4237577169921246848400250581401117624841248774),(182,10330361344806667583505),(185,169328347611155),(192,1582186419313723367543556622385158),(197,1013405584475791494),(198,869290396399902854),(203,1121502422235496621),(218,21104029944759379071422968050030419988),(226,1711437685778587685),(234,1582191373794258791636246970105860),(238,10847144907794660253730),(241,11275280497),(242,69822587350213885338714246),(243,983017480915911197966488092676),(244,126455515512999),(245,100067236438119),(249,3793258780956653956588502444671001),(252,1387155418031431685),(255,983017481616946023962465419270),(262,212949262803023434589264822288),(265,1135023662853267480),(273,277332120255001184419984195630),(276,117661972979867),(283,8744603470484221411469),(284,14499618272979467206663),(288,8707786544080223551645),(289,842274297536028825),(295,9187446936989941137544),(296,75264044941181911750221977),(299,9372054006909886062790),(310,118477608307068424572575750),(313,58337570702943275355152518),(314,869292046204256390),(315,1085464828318040198),(316,1085473624947933318),(320,869292046472691846),(322,103366643851285),(323,10330559522981749661718),(325,11363649242107861958661),(326,1121506819946389657),(327,954832945695694872),(336,31074375933596909212431570367578054676),(340,619044377214654560521313239220),(348,959367887982076061),(357,2271823009066154195719340926509062),(358,8670816494189718904986),(359,9408852907918848647322),(363,101167352037526),(391,103366643761306),(394,14794640053176776130566),(395,9887873682463994781700),(435,193137991081698689172025507846),(448,67),(453,1613958),(454,199),(455,1728646),(459,567611758935757454296227567119338278428678),(461,119686534126683053747281926),(462,11953940561512800755716),(463,9187509990132295311529),(467,524947030216845904905967476884),(468,125358017413317),(469,8412688191692790612104),(472,179227241021511),(474,14362935495),(475,15436677319),(476,15436792007),(478,7140254960792178717257078313394245),(480,448188096106136346940330450969),(483,69825766891561),(489,8449581680390435315910),(493,1040432681274720422),(495,626473225859542488353142571036),(500,14942340130748496445506),(501,1679494),(504,1794182),(505,1925254),(507,128657491853447),(519,990912329042010260),(526,56825859922511189674983568),(528,136903493476536),(531,18445188629502782599727253331441336326),(532,72543814291110806080848008),(533,106115020071065),(534,1144037465621479582),(535,828762948696875110),(543,12396644407632368042000),(544,12396716465226405969936),(547,6896333739189557541592742880313364),(549,136901815607350),(553,10404346509174138716187),(559,119861130461395),(573,959370087072440477),(574,563017029738209300),(588,999917878962077846),(598,544971292261163025),(608,1540282755446358047),(621,1040432681274720425),(622,129661795582611912733138970),(624,9076793500193768792262),(625,995415926790119602),(628,1387164214527172649),(630,41543364890752995782598201984075350168),(637,208915598630941),(648,2150173130585465956269840052797468),(649,16577388646),(674,8892235968219786322073),(675,824256599686324326),(676,12913288357932669026334),(677,12913288357932668993566),(678,12913288357382577635358),(679,1697253593662491852804),(682,1008928926708973726),(683,1080995317913796782),(696,34155880939179279372230681),(697,106390158108042179981795401),(700,14499618279578013556770),(709,1062972670515904608),(724,9408947495606859382950),(753,124826092376219787239112746),(755,986391685037965469),(758,37783433251352851240919062),(761,9076770979996407087256),(777,129207985799341),(784,125908377247917),(791,2576145827663652890332513010057222),(793,13503521126143666995246),(794,13503584176538450182190),(795,123315045777652445849600045),(798,1148547113099509926),(799,7),(800,1144046262788374702),(806,37726371512884956802973384372658518878577282498566),(808,842273747780313245),(815,10330559509787811454981),(817,1896082519909613618),(825,16712130686),(848,1080973873812135988),(852,1148555909394112725),(861,37783433354950489835978772),(863,7969822186296669536391),(868,1010196855010560369844457848877),(892,959367338091946137),(896,14351864145614343290884),(897,14352044320389790793794),(898,14499438098204019703812),(899,14647012050793696116740),(900,1139545959749345461),(901,14794766178158820032578),(902,14610172612439680614406),(903,15089733908562725355524),(904,9335038892430503157908),(905,3121273),(906,3088737),(908,3547417),(910,15384998935372285378580),(911,14647039075689861029892),(912,3350793),(914,3219725),(916,3350797),(917,14351918195407746891782),(918,14462598659850004201478),(919,12396716465226405511177),(920,119997251088368065889640454),(921,129358678485806842428817443),(922,15089787958356128956422),(923,1265580220942295060),(924,1878068121400131634),(925,8302003224201265586333),(926,3219733),(929,869294245496037524),(931,1441187618107924497),(934,3449113),(935,136341589532679),(936,1711436586065731685),(937,3219739),(940,3350811),(941,3416349),(942,1126002723327942810),(943,3547421),(944,1947304454500553425822304321011718),(947,3481969),(948,3514697),(949,170159296017521804134466056760737304461316),(950,1139548158436941981),(951,3252517),(953,3252519),(955,3449129),(956,3547433),(957,3219755),(961,3416365),(963,3481901),(964,3547437),(966,69218973125754597615673497),(969,37782510914142569163333649),(970,4612235504314862706717),(974,3383607),(975,3547447),(976,3383611),(980,3350847),(981,79),(987,3547457),(988,3187039),(990,3252549),(992,3252551),(993,1080973872201523228),(995,3219805),(996,3219821),(997,905329639786094745),(999,14610298737421724516418),(1000,532372554500314458727791304864),(1001,14499618272979467206722),(1002,15053020595190753755202),(1008,252561531298705554139634515972),(1009,3449173),(1010,187475122028636),(1012,3383639),(1014,314466089824205014044938313753),(1015,3252585),(1017,1867876),(1018,462804623993757532755614960456840637448198),(1019,1031445275377049801),(1021,1884262),(1024,1753174),(1029,3514721),(1030,9187325324954447355988),(1032,127006882062505),(1033,3416421),(1034,3481957),(1035,11419197076555677939049360733958707010131013451780),(1036,95668115996806),(1037,990909030103941254),(1039,990909028023566470),(1040,2271899778577775274351287710793772),(1043,311984466314842790047477006342),(1047,527418074038609775691406934152),(1048,1130522268021661844),(1049,4612235511464171552818),(1050,119697676230353639839383581),(1051,135802304028826),(1052,8117526774615312072845),(1055,1697925785170124868),(1056,14647012061241271173124),(1060,1148520721598988442),(1061,8855337975922715492380),(1063,8301994210404001357972),(1064,7121289984300931088537),(1069,3383679),(1070,517249968874847473924858423823256049025030),(1079,8301940138067320078360),(1089,837765198806908986),(1093,1130524467246309524),(1095,1148520721666203798),(1099,1148520721598955670),(1101,1736788),(1126,1245208),(1128,139103053717600),(1131,851283146057285660),(1133,86321931657268),(1145,1277980),(1163,1376296),(1180,1409068),(1196,1474612),(1198,1139536614571597997),(1207,1080990367829164060),(1211,1490998),(1218,1878069772278440037),(1225,1523770),(1230,1139513522411446420),(1232,123616244075262640916799494),(1233,1139536614504374429),(1235,1387155418165714973),(1237,66524010487827),(1239,1572928),(1246,3080440),(1252,1638472),(1253,2398315446752919101445),(1256,589382020818824303714407374620712511971334),(1258,1585389670891225120),(1260,1835104),(1262,12482781239),(1264,139100771778741),(1266,1966192),(1268,2031736),(1270,2292174757820739162940200003551238),(1272,2080894),(1284,954858789118541908),(1288,1918034248363959630788652604228256021856108569),(1317,119997251088368065889673222),(1321,851283146057941036),(1328,131956832239737),(1330,12986944727088997072925),(1331,12617964804669589348377),(1334,8523220017553987543176),(1335,2271823009066154195719340926566406),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1340,1876077),(1341,815249400431583380),(1342,2150158270771006118228631549427716),(1343,103366241173525),(1344,1139513522209923220),(1345,3416405),(1346,169328482099220),(1347,92919873732657),(1348,2629913),(1349,2629753),(1350,544988885588189201),(1351,828759099802067089),(1352,959367887847833753),(1353,3416445),(1354,3121473),(1355,176480005865564),(1356,169328750534676),(1357,3514709),(1358,3121461),(1359,1387164214258737193),(1360,16175112365),(1361,12544848945534340841492),(1362,4612140932570844381229),(1363,1387137825644060713),(1364,12987070831177568092189),(1365,842272646053068828),(1366,959370086871089309),(1367,193140408490553001469529890820),(1368,1860053722890649650),(1369,1711436586065502237),(1370,140201826934967),(1371,102816485318804),(1372,1391629878721429524),(1374,3547445),(1375,1126035161471426738),(1376,1108012515215204521),(1377,9335178530960543547549),(1378,11806425149668885504025),(1379,12987079838376689066016),(1381,3448953),(1383,120960574455942),(1384,103366375415977),(1385,1121531561441165465),(1386,1080990367829360692),(1387,12986944728738130567197),(1388,136903694934200),(1389,116010826244244),(1391,1139513522344337577),(1392,1121499673456222356),(1393,9372067517708566831302),(1394,9076770979996407218326),(1395,228702781046816),(1396,37783101313559911037378585),(1397,4612235510914550038560),(1399,209461327560736),(1400,8302007727800892760212),(1401,15772459181),(1403,136901480063124),(1404,1135036313747824796),(1405,2150158270771006118235229424582662),(1406,122610177507483),(1408,309521886228190317278174355481),(1409,869294245227577480),(1410,136903761535060),(1411,833265447134494760),(1412,977365239832690760),(1413,954832398288945236),(1414,833265447134036008),(1415,37783433354953238614933524),(1416,959370087072440473),(1417,129757741752521),(1418,1711436586065551445),(1419,8892344072204908544136),(1420,106115422945461),(1421,8449581680389965529224),(1422,16980418733),(1423,968374537145335958),(1424,544986138151632964),(1425,7121222428107295891592),(1426,15369674953),(1428,797230050293841964),(1429,1085462629294850184),(1430,7121258459103539544200),(1431,2531629),(1432,12544222866020157857812),(1433,127008023060646),(1434,9408839395470833500310),(1435,9408852906269715611798),(1436,1711436585125978141),(1437,1531271707766587412),(1438,68010047216041584393093256),(1440,1697910392007295008),(1441,1876102),(1442,101166412267655),(1443,563016480385048635),(1444,869298094323605652),(1445,1387155418031472665),(1446,1531274456545533971),(1447,1387138925356941332),(1449,517249968732870609721648218416342255255558),(1450,3539065),(1451,136901480063126),(1452,1878069770600488980),(1453,208915598639163),(1455,66524815949856),(1456,8523368657784919367830),(1458,2398342471100536193044),(1459,2398315446753187594260),(1460,139100771754132),(1462,139104396026052),(1463,5132016670342313305401236894490772),(1464,1535756613347213332),(1465,968380035307593881),(1466,106390084321065884673318929),(1467,210565000568940),(1468,2531449),(1470,6085460710890110692861538700902412),(1471,1860125193092489266),(1472,68010047053911997807755400),(1474,1139516266358014016),(1475,1387141124380196884),(1476,15237393441090730926099),(1478,1121498023382646808),(1479,127005875396777),(1480,9076622340864785719440),(1481,1582191373794443236556237485244420),(1482,208915598639155),(1484,68009493651589786521206920),(1485,1139513522008596634),(1487,12483289143),(1488,1540282755446382614),(1489,139653010940059),(1491,563016480049242132),(1492,169882936098924),(1493,208915733127276),(1494,1744450650320982405170890815881220),(1495,169328750534692),(1496,130857387614409),(1498,1387141124380139545),(1500,1139531116543770772),(1501,936859236700323909),(1502,311984466093463846764452904966),(1503,121506639347867),(1504,1126003273486491802),(1505,1387155418031357977),(1506,37783433354953237272592409),(1507,170427993702407),(1508,1387141124380270633),(1509,1139539910891774092),(1510,132506520682669),(1511,3514649),(1512,544953148775776276),(1514,128655344099495),(1515,16980598910),(1516,12544168821175362166809),(1517,2809977),(1519,10330505466592283009044),(1520,968375087236792473),(1521,102762421346442267177754644),(1522,102762421346442267177951261),(1523,10330613566177009647636),(1524,846777897163399252),(1525,84628386469267435451236372),(1526,1121531560635736217),(1527,12986944727636202749969),(1528,37782068178780597851987990),(1529,12987016787981905764384),(1530,136897654390880),(1531,869298094323679401),(1532,12618036868861838139465),(1533,56493914018809901083312175008081715209),(1534,122610177753243),(1535,10847144907794660253733),(1536,7859159753297432559773),(1537,7859159753297432559769),(1540,9408965512754617917655),(1541,9076766473646993752159),(1542,32154452271064085514196671098464081357266514739206),(1543,309521886043776930732528926745),(1544,11363649243207575085076),(1545,381129212263185203158231723975436505612292),(1546,169328482099236),(1547,1531291499445788692),(1548,12544348973407935283220),(1551,828759099801133065),(1552,10330559516384881221640),(1553,968384433085554841),(1554,116011094679700),(1555,7969952814327913685140),(1556,4612235510914080219156),(1558,1396146124611698710),(1559,1955580069388444942356),(1560,1955580069388444925960),(1561,154485746171936),(1562,2398292919958219440136),(1563,9335020890678189547701),(1564,99516071190556),(1565,1711437685778554909),(1566,1711436584387567645),(1567,614085967448973804700899147924),(1568,544988886930464797),(1569,121506505031821),(1570,136904701575352),(1571,846777897163366428),(1572,1121499673456353428),(1573,628947897159993720095179522198),(1574,140203907670214),(1575,713079154663467799570886598672),(1576,1540284404982276166),(1577,16040427691),(1578,3925312312070483527227606915794411110178955284),(1579,1349327127030779783071730587415475434436050950),(1581,68727665008732),(1582,69827377963100),(1583,1040449724912951465),(1584,66524010659876),(1585,1540278907021344790),(1586,905324691513983129),(1587,68727597793372),(1588,1878069770264944708),(1589,544987237797502998),(1590,118761216090247),(1591,109962438172793),(1592,1121499123163668532),(1593,135255904018567),(1595,973040820109890091590711558148),(1596,9076640358562769789097),(1597,121504558719097),(1598,1531274456680013844),(1599,107765025243200),(1600,544986138285875268),(1604,1139531116745236628),(1605,208915733127260),(1606,1139514622123278364),(1607,8191322758108935512214),(1608,1071983719337214118),(1609,7969885235041178214486),(1610,1764762774112797123438590556241924),(1611,626472620363610523610280951960),(1612,1058449279075934381),(1613,100617260425342),(1614,563016479579480093),(1615,209460522156052),(1617,3137657),(1618,5152358512554417010003859836723373),(1619,52177918776150750376049100243536674834),(1620,7084310916763327463488),(1621,572025880273846364),(1622,68727597793339),(1623,102262701989908),(1624,1148555360443678815),(1625,1387190602537803812),(1626,131956697145385),(1627,7121289989798959063200),(1628,100616656707686),(1629,1148548761762881719),(1630,7464558159130790783812622476771376),(1631,12617996332616766644249),(1632,14021056788618216644628),(1633,93393098625440303915671572),(1634,1121523313090568345),(1635,136903627710648),(1636,137455463710854),(1637,207264452042784),(1638,76472675527300427052908684),(1639,1040432131384688809),(1640,136901815623861),(1642,4686036000204541804589),(1643,12544222866021097381913),(1644,1878051627853185044),(1646,1008892082800304153),(1647,2271892346101135253292025345753104),(1648,14610393306415956623366),(1649,96720412005798554229776409),(1653,1008916275277856809),(1654,153933305774087),(1655,544971292059893777),(1656,828761848849604692),(1657,841866934455938174616395415577),(1658,2398315447853504561184),(1659,1139539913710731452),(1660,106115154485421),(1661,1531277205727518740),(1662,14093884496544566927454),(1664,210015244730447),(1666,3434420939639401350863678538959279347046883334),(1667,1531270608053706772),(1668,9335178527112722612397),(1669,139101173956720),(1670,98961750958101),(1671,186922681524244),(1672,866660789736636187310775582740),(1673,12987016787982040080461),(1674,544997681681211424),(1675,193520556695584),(1676,1261025489930362900),(1677,1126035159055220862),(1678,1139541005369638956),(1679,96724396038608129240539156),(1680,140204712001632),(1682,869298094457921684),(1683,16980123774),(1684,153933775577095),(1687,10330469437794794242065),(1689,973058653721300481107919749186),(1690,14462819353825609121798),(1691,99516339626008),(1693,229263543345244),(1694,12885942331),(1695,139104126632036),(1696,1387155418165714969),(1698,1121513417486016669),(1700,425883413369146834369548369936),(1701,3791507817615253956627998588333557120564887568),(1702,170436516528135),(1703,186923151433795),(1705,117110136283164),(1706,959372835784401053),(1707,17114603632),(1708,1441187618107891729),(1709,1441187617638129681),(1710,554629177676250378731163729936),(1711,594245072691046850945888796688),(1712,628911625031406149845175746576),(1713,16174817376),(1714,12986944728737324965905),(1715,34714232175998011382568290275386300969195655241734),(1716,8782476496976976179004525519249414),(1717,802215371406632653983806726148),(1718,123153691680853),(1719,386269332112014665571836854288),(1720,1711436583582261277),(1721,435579043897361967706576557386363226660870),(1722,17114734688),(1724,563017031751573589),(1725,68725584339012),(1726,208922578231418),(1727,572025880273756245),(1728,170159296078386367733228142054230097788934),(1729,572025880273657885),(1730,309519165554800374005033672729),(1731,7140255034235639892578951104208921),(1732,1121496924677316765),(1735,169882935853115),(1736,4612122914324446879769),(1737,4612235516959112183844),(1738,14093884496544365551703),(1739,7121294495048188510236),(1740,4612172457769041264672),(1741,240188780772717486579109855257),(1742,77078097811945552831226054),(1743,14499438109751106387972),(1744,2150175607069896720337866078683142),(1746,9076622342513851834518),(1747,10330361346456203501573),(1748,3166831055063889927389216783328923367818444804),(1750,7969930299079226622021),(1753,102816686710957),(1754,128654404575399),(1755,1121499123700572329),(1757,75565907375628005150113950),(1758,1135009372893569078),(1759,8412688192243150422164),(1760,10330613546385800347668),(1761,1126035161202991282),(1762,828761848849604761),(1764,1531340431739609141),(1765,1540340480276619286),(1766,101167216934956),(1768,2576170576490284032236265043787782),(1769,990910679707459780),(1771,1540282755446382662),(1772,1540282755714834454),(1773,1582216129874555527191914881269764),(1774,74356907868128918665347224),(1776,194068164771872),(1777,12987016787982039982112),(1778,240189082819574328067079929862),(1779,103375185313607347478388808),(1780,1121531560635834521),(1781,594279228904288676862050598940),(1783,119989097704049228950732823),(1784,9187586552426478887065),(1785,63473212966840620113051787593081520194),(1786,12544222867120810532893),(1787,2693517395127330586641),(1788,1121531561575620792),(1789,12987070831177568067609),(1791,1121531561441304760),(1792,208915598811243),(1793,517249969199395741771411336494911381028870),(1794,2576128490155799620174094574682118),(1795,119988433544700833395154950),(1796,1603406818917769252),(1797,419240837358325359305714266051415610802180),(1799,119997251088368065554096134),(1800,972894631594459229),(1803,106397278479195386750902289),(1804,61151302975540655438302022750599249936),(1805,9187379368149975875736),(1806,1441205211434917905),(1808,435579043897361967706576557386363226685446),(1809,7139886082166854862425599756697687),(1810,980563363679120083354257047618),(1811,4612231007312170688537),(1812,869295894763479206),(1813,973114565064546966433114931204),(1815,118780098020886115820675078),(1816,136904701427878),(1817,8302007727800892956829),(1819,75263565330344543872532632),(1820,9187446939738518765720),(1821,12987070831177568526368),(1822,106390084249006641368277017),(1824,6288240240178592523154040880807956),(1825,959369537316626589),(1826,20771479616322655426023469252228661254),(1827,136903627808952),(1829,8412553061708635938874),(1830,14757962764753532796958),(1831,1582203757426076486034534661431300),(1832,1441205211434975257),(1833,208915598762029),(1834,1121517267924459668),(1835,93698540183135993662423062),(1836,111225861386506745001148464),(1837,1585320401456734217),(1838,1085473625216458918),(1839,127008023036070),(1840,9335178533708785746077),(1841,982954919004746136508650536964),(1842,1855551774141587557),(1846,9408852906269715611846),(1847,572025878663061589),(1848,2555776746237655846213994112163846),(1849,14020912673430744506413),(1850,118211795673241),(1851,1130524467044843668),(1852,208915598762085),(1853,959366238379024541),(1854,114860497212369227316109332),(1855,1720444884026638419),(1858,954846687443263509),(1859,12544348967910376710164),(1860,10330505473189352775685),(1861,84628386370172851560062996),(1863,1035953272043479140),(1864,103915996815404),(1866,1878069769794969629),(1867,16711024704),(1868,136902150701168),(1869,13422764135),(1870,990910679573217414),(1872,136897520074816),(1873,7896071249241727221809),(1875,1121528257067319408),(1877,1121499123834855581),(1878,139100771754138),(1879,12483289153),(1881,9187487458390128197686),(1883,4612172453921891262489),(1884,17114800224),(1886,102816686710932),(1887,75263454514756167123238956),(1888,9408965512753543741611),(1889,16711688318),(1891,17114800240),(1892,1107986675685277831),(1893,1720444885033402462),(1898,1878069771674288173),(1899,12148170810),(1900,103366442524730),(1901,15369568341),(1905,1876135),(1906,6789226075724600008856),(1908,13577312605488510410769),(1909,1117008714118381652),(1910,563003285439946777),(1912,2555821323262962247516906628186118),(1914,208915598770259),(1915,84631744164045148257460246),(1916,84628386433217747979804692),(1917,99516339626068),(1918,139104126631980),(1919,15973802119),(1920,17114816570),(1921,15503646889),(1922,12148170806),(1923,102765631458264589435289668),(1924,102816485318677),(1925,119988322805682997972582406),(1927,10330505466592283009046),(1929,1711436585126076493),(1930,1711436584656314445),(1937,93546062451159088094922321490890741448934485527674884),(1938,117110539198621),(1940,15385147566806989971476),(1941,103366643851412),(1942,103366240927802),(1943,1720444884831944751),(1945,1531339877957410836),(1947,12544200348022960726041),(1951,846779546632364180),(1952,1878069770264682516),(1954,1148554252475301984),(1955,1116961984874414176),(1956,1121496371229884470),(1957,136897654161415),(1958,1013404482615050284),(1963,131956697792553),(1964,7969952822025031753883),(1965,131956832239784),(1969,9150269673679700271125),(1971,1121502422638190758),(1975,72543814273084859612110960),(1976,37782916796572980434305056),(1979,1121502422705283250),(1980,8117414157133011845148),(1983,846777347407757481),(1985,544971292261195801),(1987,106115422920873),(1988,842273747780346025),(1989,7859182273494592594073),(1990,4237311749177297954312641969703057930632445958),(1991,572025880273756189),(1993,11806353092075116109849),(1998,117108257234972),(2000,1062975420369567944),(2001,1711436586065584219),(2002,7859159754946901352605),(2005,1139540462862295213),(2010,7121289990348714778777),(2011,7121289989798958964889),(2012,7859182273494592667801),(2013,869298094323679385),(2014,1711436586065731629),(2015,421963096293697819982762478461981328277508),(2016,1711436585125912605),(2017,1711436585461456925),(2018,11437229051169701388310),(2019,1711436585461579853),(2024,1441214009675620369),(2025,3434452247611263752108058764759410025710010372),(2026,1121523315103834265),(2028,76473782453557429707505708),(2029,139103053717532),(2030,138546988916828),(2031,1585320401457225760),(2036,990910679707459718),(2037,136355280519268),(2038,1261096408027676692),(2041,9187586551327168585897),(2042,1121514519010926761),(2043,75264709028462819206832230),(2045,93546062451159088094922321490890741462446933677228036),(2046,16980582526),(2047,9224480051020600803506),(2048,1121505171081592934),(2049,16845856894),(2050,58160661711664123519741492488445345817),(2052,1139536612960370788),(2053,11806425167262682292249),(2055,419240837358325360212408630762387491831812),(2056,1261025489930362888),(2057,1121522215726776504),(2058,1121521659997356128),(2059,12349530247),(2060,1108004270019068039),(2061,9335178527112722489501),(2066,140202833051760),(2067,208922041360443),(2068,1053968221517553861),(2071,125357748330537),(2072,1387210943368503321),(2075,121510330073116),(2077,1148553160681996466),(2079,9335119983065339117739),(2080,311989604766084990684457205766),(2083,1540348728828502083),(2089,9187446923792512253976),(2090,8634107672321068671133),(2091,140204443566176),(2095,42208120937321059761590064915854639254),(2096,1040432130579177622),(2101,119311441272952),(2104,4686035998008269864989),(2106,954832948380311639),(2108,1441187617906696224),(2114,126455314186407),(2133,1697908742404325398),(2134,125357748953229),(2143,188022797295623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac40d781a903f5 0x182c1f385db0e0e 0x9b43e48779078e 0x6a61b783570736) (w 0x245c0d48ab710e9 0x28c05880f108c6 0x20ec04c82a1013a 0x2a4c5d58693108e)) (q (w 0x3174284868b107a 0xdc09b81f3001a 0x216c00686931a02 0x4dc01b868b1076) (w 0x31746c08baa8353 0x98c495891b122a 0x1edc1b88d2920f2 0x20f454988470e32))) (q (q (w 0xd6409b80370d16 0x4dc00641af86ae 0x352c1928a7e83e7 0x13dc28482a19ade) (w 0x1c640f98c5d1ca6 0x20f45498a83108e 0xa941e080370d16 0x5e41ab83590616)) (q (w 0x285a0d4c1a9035e 0x24c20d7cd010d26 0x25da0f9c8e70ca2 0x6a41aa81f31f12) (w 0x20ec42d8137035e 0xa941e080370d16 0x19444ba41f38616 0x34a41318b531ade)))) (q (q (q (w 0xa82181ce5306e2 0x13dc284830302f2 0x1c643db8c5d1ca6 0x20f45498a83108e) (w 0x6a41ab835906aa 0x20ec42d8137035e 0xa941e080370d16 0x4dc00681f30616)) (q (w 0x6bc68681b48353 0x6a441d885b026e 0x2f0a0dac0370d16 0x2ac44ac81f39c0e) (w 0x1b2c688844f1676 0xc542ed85d90ffe 0x343c6768d4b0736 0x15640da81791a1a))) (q (q (w 0x211c38c8abd01b6 0x216c09b81af1506 0x6a41ab83591076 0x317428484f70d26) (w 0x1a2c41e8a931756 0x2f0c4ab40db806e 0xdc4694822516a6 0x211c38c8abd0f6e)) (q (w 0x20ec42d8137035e 0x1a2c41e8a931756 0xdc62e850909ee 0x21e44ab8e04836b) (w 0x6d40bc8d4b0166 0x13dc28480db1ca6 0x2a0c423871918ba 0x4dc0d7883d1526))))) (q (q (q (q (w 0xdc345883b10b6 0x36e0d4835706b2 0xe6c1b8807d1841 0xa5c00e81f31c16) (w 0x2cc5e18b4b0202 0x1edc45a896d13d6 0x2a0c4238719157a 0x216c09b81af107a)) (q (w 0x4de01b868b1076 0xd641ab81a901b6 0xd5c0d481371b06 0x36e757803706b2) (w 0x2c5209bc09d1555 0x14247e341a98d2e 0x250c36e8948835f 0x101438541b5929e))) (q (q (w 0x1af46348d4f0d2a 0x2a4c0d48a830d72 0xc0e7a588b08543 0x279c4f786d713c5) (w 0x380a1e3cd9f0783 0x6a403e8a6f035e 0x2a4c69480fb1a1e 0x211c41e87191506)) (q (w 0x4dc1e7cb5f0d16 0xc246d981b487cf 0x36c1b680eb0586 0xf9c68a81ed0d12) (w 0x34bc5448d5a8613 0x172455088a488cb 0x20f2238c875115a 0x2ef4184868b16b2)))) (q (q (q (w 0xf9c68a846508e2 0xc2609b830b01b6 0x4dc184815317a1 0x27a46db89388613) (w 0x38040d78d4a87cf 0x2a4c3a681a908e3 0xdc43d787b11506 0x1fca239c46504d2)) (q (w 0x127e73c86951afa 0x195c60b8a9b0e65 0x85457d85090d72 0x7d41e08b93093e) (w 0x1943bf80fb0cbe 0x142466041f58352 0x2a0c687849f15f6 0x7d41e0c74b042b))) (q (q (w 0x245c18582c7058a 0x3d20fac1a907ce 0x7d60d481f50782 0x7d41b882150f5d) (w 0x245c23984650352 0xc2409b80db07ce 0x11f46838afa83eb 0x1edc38c8d1e842b)) (q (w 0xf9c48b81f510b2 0x22b20fac1370612 0x7d445888b90dae 0xc241f3891708e6) (w 0x2ef20fac13701b6 0xc2c23281f50c7e 0xc241f38917026e 0x13dc26e413781b6)))))) (q (q (q (q (q (w 0x201c71d41f58d2e 0x235c22543c196b2 0x4dc1a983e793d2 0x161c3f941378612) (w 0xd445af83e68613 0x36a209bc137048e 0x3ca42028d291b4e 0x20f441f87190ebe)) (q (w 0xf3c3458267108e 0x1434056835316be 0x3ec03e831484cf 0x1e9c150874b1a52) (w 0xf3e28680ad06d6 0xf9e2f6865917e1 0x1e9c1b882a10f5d 0x36c133836b079e))) (q (q (w 0x99e1f381530a1a 0x99c225c24716bd 0x3c2068da884cf 0x1d7c07d813100fa) (w 0x1af460b87e70e32 0x8c28680ad1566 0x101c6d4440d87ce 0x4c4237807d001e)) (q (w 0x1c643af87e301f6 0x2b4206885910a6 0x10361f380230a1a 0x2a0c5498c171565) (w 0x1034232c3710f5e 0x250a206c50d015a 0x454348875d1e9a 0x1d6c549812d1566)))) (q (q (q (w 0x103409b44738a1a 0x36c5ac8472881b 0x91c1b84473815a 0x99c23987af081a) (w 0x357a09bc1370616 0x14246ae8d610dba 0x98c13280db09fe 0x1af42028b5284cf)) (q (w 0x394c133883f1a9e 0x2a0c5498d290352 0x1a2c423883d0e32 0x8e43d1426786a6) (w 0x23f211cc36b177a 0xc9448489030dba 0x27bc36e89e2881b 0x19444c3447393ae))) (q (q (w 0x19444c0447d9206 0x11f623e86dd11fa 0x11f449086dd124d 0x2634328890888fb) (w 0x11f627f847d125a 0x443de83cd0739 0xe0c07c80f50f9e 0x211c41f81530e32)) (q (w 0x181c301868b0472 0x6a4729847d0d7a 0xa1407a42398616 0x23cc5de832502a6) (w 0x8e442c87191a52 0x994131826104ce 0x2d7c09b830b01b6 0x1b5c51942398896))))) (q (q (q (q (w 0xe0e36b89e6850b 0xe0c5a986d71161 0x9947298d611abe 0x15dc331438384c6) (w 0x2c42318e2f078e 0x112e36c89e8878f 0x386c52e447d93b2 0x2abc1dd847d125a)) (q (w 0x3ec03982310026 0x36d41e3820901d6 0x1f5431b85d70d2a 0xa9420684730622) (w 0x142427b84ff0442 0x29721e3c7350e5a 0x10365208a590dde 0xc0c1e344738d56))) (q (q (w 0x1c643c484ff08e6 0x14241c1885910a6 0x99411c80db09ee 0x4dc130824704c6) (w 0x11f420643c786a6 0x11ce0d882c8881b 0x1b3433e82851461 0xa1432a8a58850b)) (q (w 0x1b5c48242858bd6 0x127e19289091206 0xa1441981ab0461 0x38bc6ed8d9f18a6) (w 0x33ec34b84510162 0x10c4401854d07c2 0x159439a872d0a6e 0x202c6948d4f1c76)))) (q (q (q (w 0x215c38c87890fc6 0x824110885910a6 0x114630386bc850b 0xc421c1c1a90706) (w 0x103424f82a5050a 0x24b417b8a5c850b 0x27414286ab0576 0x1cd4401854d19f6)) (q (w 0xa942068d291c76 0x1f8c42c8719093e 0xa1642b880b10a6 0x119c07c80b11c9d) (w 0x113c0698c7d0922 0x1fa438c87e3050a 0xe0c426885910a6 0x8e406d8353078e))) (q (q (w 0x91c131826504b2 0x28f2142c13704c2 0x13fc20643c79d66 0x34a48208e3a8987) (w 0x216442b87191016 0x1c841e6803c898f 0x31a407c8d4f0c6e 0x201c05887191506)) (q (w 0x55471e83c1101e 0x6a435e838302a6 0x36c261840d098e 0x98c13282390616) (w 0xa1409b8261048e 0x26346688a5c84c3 0xf3624f847d050b 0x130e06d82390819))))))) (q (q (q (q (q (q (w 0x13fc71d82a11c99 0x202c06d83530986 0x1ebc54981a90f6a 0x3932261c26106e2) (w 0x13fc71d82a102aa 0x8e406d84c3079a 0x2a4c0d487b51016 0x130e13083710f5e)) (q (w 0xe143e985090541 0x152463187fd0ffe 0xf341a98cbf01a6 0xa8654981a901b6) (w 0x130c1508a7f16b1 0x8e415280db093e 0x2a4c72987ad0fd2 0x4dc13083710f5e))) (q (q (w 0x127e82b89888543 0x130e24f8cd11e8d 0x131e4f38b5712e9 0x17e030805f06d5) (w 0x137628486071b31 0x8bc0398a7f01f5 0x1ce15283110412 0x23f427ac6d91209)) (q (w 0x302227bc3251212 0x13e651e8a330cfa 0x1d341a8835300e5 0x1ebc3c184f70f62) (w 0x1b644f3407386e2 0x1ea402f80508a17 0x142c3ea805f8e52 0xc2c03983c7050a)))) (q (q (q (w 0x824117822b0032 0x1e0c15284f70622 0x27ba039c3710f5e 0xf1e4f389d70db2) (w 0x1f4a039c0db00e5 0x152463187fd070a 0x36c1a98cbf01a6 0x1f5400c805e8a17)) (q (w 0x824263822f0456 0xc2c189831102b6 0x1a44039405f854a 0xa842fe8f710d6e) (w 0x2a4c0d48e5309ba 0x8e413083710f5e 0x114c75b4073826e 0x53c113872d0ea6))) (q (q (w 0x21643af812d0262 0x53e123850d015a 0x53c1c1815307cd 0x143418580db0606) (w 0x4dc123826300e6 0xf9c0a983ce844f 0x36c123822704ce 0x119403981370616)) (q (w 0x89e039850d015a 0x2ef4133814f0705 0x8c1b88263048e 0xf041f387af02aa) (w 0xc2c06d822716b2 0x1cc28680ad026e 0x193c1e4843e80e7 0x386209bc061049a))))) (q (q (q (q (w 0x13e20a7c061049a 0x17a46da4227a0ae 0x8bc00c822a8473 0x21645c487890e0e) (w 0x34cc35e4261909a 0x98613081a91ca6 0x101c16480ed08dd 0x8ac6ed81a50a12)) (q (w 0x1e743c487e3045e 0x17f4426885910a6 0x1f4a133c29d000a 0x99c0d48e53035e) (w 0xc4408a820904c2 0xa9427b83c70626 0x9b4181840d0bfa 0x5e40b383030736))) (q (q (w 0x36c0b7900302fa 0x986039836f06a2 0x74434a85770bc5 0x53c0fa85c30e06) (w 0x1dbc3dc87d90a96 0x14439387230e4a 0x8ac32780190802 0x215c3c48767045e)) (q (w 0x17f4426885910aa 0x1420e8c249049a 0x7d6117822b0032 0x1f8c41681371e0d) (w 0x1c8c0fa87850f06 0x1f4c38186590fb2 0x6a472981af0d6e 0xc4c124811503a2)))) (q (q (q (w 0xc0c27b83c7177a 0x17f4152830b0556 0x33220e8d003079a 0x7c45882678ce6) (w 0x1232150d003054a 0x2cec1e1854901da 0x1f6409b814f1af6 0x14439187250f72)) (q (w 0x8ac32780190802 0x1e243f18767045e 0x216442988550fd2 0x93422785fd109a) (w 0xf0c0a740198492 0x1fa4416848b0c9e 0x7d42a487810f06 0x1c2c39487d70ffe))) (q (q (w 0x92412687d50e06 0x131c19280e68707 0x6bc1c188f112ea 0x2ef400c81a91ca6) (w 0x744243844f0542 0x400c13083cd0bfa 0x5bc18580db01d6 0xdbc0be817902ce)) (q (w 0x1ca43ee401980e6 0x1744200843f03ea 0x1e2411784c30c9e 0x39e42a876710b2) (w 0xb847728239044d 0x53a0e8c49f1e8e 0x7d43c1882d0ba2 0x1f4c3ea87d90e52)))))) (q (q (q (q (q (w 0x39c0d48e53035e 0xc4414281d10bfa 0xa9427b83c70626 0x39e124824d0442) (w 0x26344848eab14b9 0x39c5de414f8d56 0x39e0a7830b0606 0x33459d8d6b01ed)) (q (w 0x1c9c3de87070146 0x101c233405180a2 0x6dc02880a38a12 0x8bc11581c30382) (w 0x214c38c87890fc6 0xe72028c44f10b2 0x7ec2c083bf0382 0x122c07680ef1676))) (q (q (w 0x1fa43bb87e3091e 0x1ef43c087850a92 0x1f4c3e7805f0ffa 0x6a472986bd0a12) (w 0x924125844f00a2 0x131c1858303177a 0xa940a7831302b6 0x3d22028c0eb090e)) (q (w 0x17ac3018feb16ae 0xa94189815b00a2 0x3ac0738487029e 0x242427a8cdc80a3) (w 0x641308051064a 0x5e40b3816f01b6 0x66039836f02fa 0x19f436c88a31991)))) (q (q (q (w 0x27c44f48801054a 0x27a4339867080a3 0xc4c02884870452 0x235c06d817d2006) (w 0xa94039816f0032 0x1544760401988c2 0x17e284845080a3 0xa94188822100a1)) (q (w 0x5f440089d90cfa 0x14606d89f100e6 0x144066c32511e5 0x260a028c07302de) (w 0x17ac30180ed1546 0x1ca42a481f518d6 0x25d43e987d50ffa 0x2a0c4238789089e))) (q (q (w 0x2a4c02f8e530352 0x872073c68b107a 0x8840738c9b07e6 0x5bc06d82a50622) (w 0x39e0be817902ce 0x225c62682dd03d1 0x3241d68903111e 0x7d46358dd70bfa)) (q (w 0x1f543fe87290a92 0x242447888eb0fa6 0x91412480e7064a 0x394c02f850b177a) (w 0x1e24549804b0352 0x20ec423883d0fd2 0x36c02884870d16 0x5e40b3816f0616))))) (q (q (q (q (w 0x64039836f02fa 0x2842028c0db2006 0x6a406d81b5035e 0x39e345883d1526) (w 0x2746a58e011aad 0x39429380590296 0xc4410d89d90352 0x235c189811d0bce)) (q (w 0x2762077c2a52006 0x47407783f901ca 0xc4410d83130bce 0x396152900311ae) (w 0xafc481809d08e1 0x39c0728cdd0dba 0x235c0bc8167054a 0x36c0b0816f02fa))) (q (q (w 0x6a454188470e32 0x396345883d1526 0x121c65f804b1de1 0x1fa454981a901ca) (w 0xd44345883b107a 0x5e40b380db0586 0x14400c807302fa 0x14633f8cc88033)) (q (w 0x400c15289771936 0x36c4f8801901b6 0x15442b584988033 0x1ce0c5802f1002) (w 0x375a072c4e715f9 0x1eac00c40e797b6 0x3be1528cc88033 0x83c1058e2f0429)))) (q (q (q (w 0x28c0fa414f8d32 0x9b4392814f045e 0x1f8c42c878902f2 0x2bbc34c86b710a6) (w 0xd244bb40a38d6e 0xa8c64d8266829f 0x30a4400418b81b6 0x62e0c589e8836b)) (q (w 0x252427f8a971f25 0x33aa0e0c6991476 0x70e0e08d85198e 0x28a0e8c3e71205) (w 0x250c51585fd089e 0x9a450689d71142 0x28e34c81c11b0a 0x644c9818b029d))) (q (q (w 0x380c2568afa8317 0x20f454981a91c02 0x644c941e98d16 0x2a4c0d781e88417) (w 0xd441a9868b107a 0x26944cb899112e2 0x35620f4c0191102 0x6bc107cafb1c06)) (q (w 0x7a210ac1a91c02 0x7a60c586dd029e 0x394c5a98d5915f5 0xd245a38980844f) (w 0x62e0c581e90416 0x7a61518ccf0ff5 0x19fc15180db1a35 0x8a62da81e88417)))))))) (q (q (q (q (q (q (q (w 0x2a4c34c8d6d0d71 0x62a11cc68b107a 0x36c4f8418b8416 0x264a0c5c18b0417) (w 0x27a2122c019029e 0xdb437f42619d8e 0x2f9a150c6b1050b 0x2744ec8b590e96)) (q (w 0x98432182a115ee 0x199416e82d30192 0x62c122844b0cda 0xc0e36b89268543) (w 0x1b5c0e08d8903a1 0x27a45ab80c90606 0xa8412280191326 0x361449441c18896))) (q (q (w 0x70c05141d1947a 0x361458088fd1b12 0x190c0e882e1122e 0x914150844b0382) (w 0xd341a5818b0d22 0x3c0200cc0191326 0xc22051c18b029e 0x3c040c541c18bd6)) (q (w 0x62e6ab80190472 0x62c051822903c5 0x295200cc20b0032 0x2ae2051c6dd0db2) (w 0x214c10a418b81a6 0x25ac6a08a770f62 0x1b644f388b1142a 0x25dc00c835106a6)))) (q (q (q (w 0x11cc39c40a38146 0x83a0e1ce2f1b3e 0x25aa0e8c6970d2a 0x3bb44ec41e38dae) (w 0x11847b781e3041f 0x78e00c80a301d6 0x8564a88eed1301 0x3572114c01912b1)) (q (w 0x6bc0d48e031ab2 0x29dc3d888531c02 0x350450689d71142 0xd440f182291dda) (w 0x64051821506a6 0x2af46a089588147 0x28c00c868b108e 0x6a453e401992ee))) (q (q (w 0x54c0aa8c6a8147 0x8560a68d1883c7 0x18c1cb85d3039d 0x1dc43dd836b073a) (w 0x1c1400587010f46 0x40435b801d0b06 0x2f0c10a8ced1b92 0x2af438c8a831526)) (q (w 0xa642848847107a 0x1a2c32d8295052e 0x3ac2258a73174e 0x6416180db08c2) (w 0x1b32005c2290166 0x83c11440198c76 0x844653400b8016 0x73e0598a7280c7))))) (q (q (q (q (w 0x2e06d800b13e1 0x83e34f86ab1351 0x158a108c00b0019 0x1ffc3eb854d0e5e) (w 0x33ec03e83150e56 0x1c64541880b01f6 0x1a2c423883d108a 0x8a60be80db16be)) (q (w 0x13f41cc8cd91079 0x1d3a114c2290d16 0x1a2a11cc8a102fa 0x28340be8d170e2a) (w 0x1b440064245942a 0x8a469f42998016 0x15342b084ef008e 0x33ec03e83150ffe))) (q (q (w 0x284c45680db01f6 0x211c38c817d16be 0x2114405883d1506 0x28ec52a8a7f0d16) (w 0xd4c75382a5064e 0x25a44c389a506a2 0x409406d829914ae 0x140409642298016)) (q (w 0x326c15280508543 0x25a44d280db054a 0x2c10782290532 0x8a6369821080a3) (w 0x11ac32c865d0c99 0x158c6f18aaf002a 0x33ec07d8d0f0a9a 0x202c53f83150ffe)))) (q (q (q (w 0x20f442287191506 0x1a2c135883b108e 0xd4c11c824516be 0x7b415280db06a2) (w 0xc4410489d912ee 0x27a415283270d9e 0x2c10786cf0452 0x3ac64b80510422)) (q (w 0x8e610886cf06da 0x8e40be88a301dd 0x8a4005820f0cfa 0x190c142420f9002) (w 0x8e2142ccd10473 0x1d3407a80c916ae 0x402c48387b1015a 0x5f41428a53064a))) (q (q (w 0x245a11cc00b147e 0x1b3c7bf89e91a2a 0xa1611c8327054a 0x5f451e85cf1241) (w 0xc9c7bf86cf050a 0x83c11482a50472 0x1464ac899300a2 0x326c5eb867d1991)) (q (w 0x2762107c2a301b6 0x2f5c66442298da6 0xd2410789768473 0x2004108805112b2) (w 0x5e41358b5e80a3 0x326c33f8238841f 0x27a211cc2a301b6 0x9542ab42858d9e)))))) (q (q (q (q (q (w 0x34c63542558bd2 0x269404e8a808533 0xd2406980f51206 0x34844c3817d19ae) (w 0x23b2184c6d1089e 0x34c14380f51e12 0x335c47542878692 0x99467982871302)) (q (w 0x113c2438cdd16be 0x20f454188470e32 0x135c0e142878d16 0x113c3fa85490162) (w 0x2aba1c1c0d31506 0x345407c80b10b9a 0x200c1c1817d17ce 0x318c3968735070a))) (q (q (w 0xd440698245197e 0x78c344800b01b6 0x211c38c879d107a 0x1a2c41d87e90096) (w 0x4944bb820f090e 0x1c645418309050e 0x1b4c3458847107a 0x8444ac8239050a)) (q (w 0xd244c5400b80a2 0x5060a0899e80a3 0x1c6410a8e711841 0x78e4238295048e) (w 0xdc2114c2290421 0x1a2c5398a8b03c6 0x26f20f1c0b301b6 0x2c6a08a71107a)))) (q (q (q (w 0x1a2c66581e28473 0x8e4005874f13d2 0x160c2c541e38452 0x1b4451d81370bd6) (w 0x2f0c1c881f30fb6 0x1d9c5ec8d07177a 0xa4c14a8abd1506 0x211c41e88430cc2)) (q (w 0x2284506868b14e6 0x2c0598a3d13ae 0xdbc0be817902ce 0x1b4c10880db03c6) (w 0xa4c4bb400b8422 0x201c2b040db94e6 0x844367800a83c7 0x6a4701400b8416))) (q (q (w 0xb7443941f3835e 0x3ba105c2a31d92 0x1522077c9930d56 0x31343fd42118ffe) (w 0xa8c16e82bc8453 0x11742a984ec8473 0xa1e1498a72848b 0x3a1a184c0d31001)) (q (w 0x17dc6cc4383815a 0x11742a9849a872f 0xf062268c0a8737 0xf1e293851907ed) (w 0x398a1e6c0130079 0x128c59b41cd839a 0x3240698a331dd6 0x99461943cf944a))))) (q (q (q (q (w 0xf3c4a58f4501ea 0x3e21f3c00b147a 0x1e745e782c9183e 0x22c40f387910f32) (w 0x98c386829313ce 0xfe650a88b104b2 0x1eb4018879d1cad 0xd4c1fc8371186a)) (q (w 0xa4c05080af06a2 0x3ac792896b060e 0xf3c4a58a2506da 0x26241f3800b147a) (w 0x62c54243cf9252 0xf9e005889a8317 0x20321fcd057079d 0x1b6450e440d864a))) (q (q (w 0x165c31a443f8016 0x34c32783510592 0x29f4515882507fa 0x28434b8e550e0e) (w 0x1adc0dd81c9013a 0x1d9c60a8a851c02 0x1ecc3ce8a711526 0xdc427787ad0f5e)) (q (w 0x17f414982651b32 0x275c50688a11286 0x10fc36c8a3f12c6 0x10347a483fd8d8a) (w 0x2482228c6c50016 0xfe422884538db2 0xd244c443cf879e 0xfe436c814087f3)))) (q (q (q (w 0x382a1e7c3cf1326 0x36721fccc150392 0x6ec1fc44518946 0x69c10b43f9982a) (w 0x744205822f0466 0x394c2fe86bd0d6e 0x1ec4429905703a3 0xfe43cb8a770f0e)) (q (w 0xd441b7872d0ef6 0x28344eb817902ce 0xc2c36c89631142 0x250a205c00b081a) (w 0x3d24205845d8db2 0x102e3628bf50d8a 0x102c4c983491e91 0xf3c4f484530d8a))) (q (q (w 0x217454e83f8879f 0x102e1a9835104c6 0x18dc53e85031b31 0x1c1c3878e250d2e) (w 0x394c0dd81c90142 0x29c45498c15150a 0x11960be8e510f5e 0x11c63d78a7107f1)) (q (w 0xc941528aad1239 0x2c1a48993081a 0x11962058464881b 0x281c44c89cf12be) (w 0x22b420544738016 0x39444b489e31426 0x22b4232440ba016 0x12364b489e31426))))))) (q (q (q (q (q (q (w 0x102c2468ed50f5d 0x1b5c7f484ef093f 0x19cc25384592032 0x227423244ad8d8a) (w 0x119650589d312c2 0x123c29b855b1979 0x2a4c3b386b70cb2 0x1ecc2fe82650fd2)) (q (w 0x123424f87ad0f5e 0x1b1433986d70816 0x34c1a489930d56 0x3423984ad08ca) (w 0xf3e1e789e9081a 0x102e7288fd110b9 0x3f4a1e7c3cf1271 0x2af45428c15015e))) (q (q (w 0xd447e8840b10b2 0x140c53e440d86a6 0x79a232c1bd0d2e 0x1f3c239c2af0142) (w 0x13cc32d8695091b 0x2f144e58a710a06 0x123224fc7af1b32 0x1adc35e865b0a06)) (q (w 0x12b634b848d9ca6 0x30521e7c3cf12ed 0xa141e744c38396 0xabc057848c879f) (w 0x196c34b8a711526 0x9948058bc50f5e 0x28463b44c78bfa 0x2a645d7872d015e)))) (q (q (q (w 0x98c12d8abd069a 0x1a6435b8bc510b2 0x13b622c8ab489bb 0x3e42b183c50079) (w 0x1fa438c880b0926 0x13d6426885910ae 0x1c6c27a84ad0d6d 0x325470587010a7e)) (q (w 0xab405780a10376 0x13045de44ad855e 0x1adc42687e91bca 0x130227ac65b0cc2) (w 0x1adc6f28bbd0cb2 0x1e4453b87e910a6 0x98c12d84f5095a 0x127c72844ad82fa))) (q (q (w 0x2baa24fc17d095a 0x383c32d87cf09e6 0x1102256c17d055a 0x124c07c83c5878a) (w 0x2ef43e981530fb2 0x202c2b1856109e6 0x1e443cc87e9179e 0x96c1128da1095a)) (q (w 0x17d4263817d04c6 0x210423942258c0e 0x13cc1a68afa88e7 0x98c12d8da115d6) (w 0x12b630385f50d32 0x134c38587f90a29 0x5f40058de317e6 0x13de77d8af689eb))))) (q (q (q (q (w 0x288c27b84c712bd 0x281c36286d71616 0x13de00589cf1132 0x2c51383cf13d2) (w 0x127e26e849e89f3 0x22b451889e31426 0x16dc4ef44dd94ae 0x16dc5284509938e)) (q (w 0x1424263850b9406 0x1d344058d291a2e 0x137480587b10f6a 0x13e226ec17d15aa) (w 0x27a41e782eb0572 0xed456084dc8a13 0x1b1423e85091fea 0x1b5c33f8dff0586))) (q (q (w 0xf3c4f484f905d6 0x2c27b8a2689bb 0x1ed440584f489ef 0x17fc50b89eb1406) (w 0x27942fe900b0bde 0x13dc6ff812513b2 0xbac33f86d70db2 0x13764f483cf09ba)) (q (w 0x24842638d451219 0x246c36b89270db2 0x2c48e8871122a 0x5f4256822489eb) (w 0x137427a892a844b 0x1b3c49c89e9079e 0x3f1411943cf93d2 0x4a43968d9f0e0a)))) (q (q (q (w 0x3d46fb8035013e 0x1e0c3d6879d186a 0xdc43d8874d0f5e 0xa94338412982de) (w 0x1b6447e44ad8d56 0xd441a9812889bb 0x22847238a2b01a6 0x1b644fc89d7141a)) (q (w 0x1af436286731bfe 0x9941b887af1526 0xbdc21f85fd02de 0x3d2422e816f07fa) (w 0x1b1426e8bf50d8a 0x10842d089008253 0x10e432785b70c52 0xbdc3b38dff11ea))) (q (q (w 0x99480588e90f66 0x23dc47384c70bfa 0x23e448388f110da 0x2a5435e43fd8016) (w 0x251221cc5fd2016 0x2ba42f585f70b12 0x24fc17b8dff1276 0x10fe28384390016)) (q (w 0x1ebc22ec8530815 0x2ac1578f4114ee 0x21d421f892f0526 0x141c21c893d126e) (w 0x10fe28384391262 0xb2404e82910579 0x74c51a80d31df2 0xbdc6ff8e1b1c8e)))))) (q (q (q (q (q (w 0x2c513898b01d6 0x1ec43a687ad0f3a 0x106c31244c7a016 0x1fdc1d18af90b22) (w 0x129c22c8c551406 0x2ac5248ef9146a 0x202c263896d0ae2 0x402c3d887b50e9a)) (q (w 0x10fc513894d1316 0x4a42ac817d07fa 0x27a433982610c86 0x4a61e786c50016) (w 0x30ba130cb691325 0xa14094441b81a6 0xc0e18189288253 0x2a4c35e850708a5))) (q (q (w 0xc0c2fe8ce30f5e 0x4a4472890b1252 0x1b3c4954303879e 0x4a609489290606) (w 0xc0e5ad8a9d1531 0x127c7a0822515cd 0x896055816f0a0e 0x10e221fc4731069)) (q (w 0x2c2c51184398a0e 0x27a43628a270dae 0xf3c00588f9127e 0x23f2229c9e90d9e) (w 0x10e428543fd87fa 0x131e2fb8ae8893f 0x25344a289431276 0x19fc1758df889bb)))) (q (q (q (w 0x28e42d8901489eb 0x1b3c362849f13f2 0x3b1c1fe84dd0db2 0x3c0c36c86cf073e) (w 0x19fc1e784531bfe 0x13764f4812905d6 0x278c509822512d1 0x28c44818949115a)) (q (w 0x1b3c3628a5720ae 0x3a2421f42258dae 0x275c50689630bfa 0x127c6948bf513f2) (w 0x1ec45388a930e9a 0x10fe13283710f5e 0x2ac5f98f41100d 0x250c49d892f0a0e))) (q (q (w 0x8941fe843f129a 0x3c0c6ff84f509ba 0x19fc16186c505d6 0x337436784530252) (w 0x4a61e789e90db2 0x24ac4908439124d 0x1b5c09488e51216 0xf3c4f486cf0db2)) (q (w 0x3be1a480ee8253 0x380a112c7b108b9 0xdc427d8e451f82 0xd4c53b87b110a6) (w 0x30c21e7c0ab150a 0xd2c14a8b650596 0x3d040f142cb869a 0x2a120f1c0ab0a0e))))) (q (q (q (q (w 0x115408b43fd9572 0x6ac0d38ab1061a 0x9ac3968e0b0ea6 0x1edc55e8371055a) (w 0xa5442688590f42 0x97c1358bbc822f 0x27a46388128834f 0xc3617b8cf084d7)) (q (w 0x260a21cc34912a1 0x23ac4c38979098e 0x114e53c8ae8887f 0x23ac4c38979087e) (w 0xc346ff81410692 0x1b6421c82f70dae 0x4a4005826b1326 0x27a41f386c50ce6))) (q (q (w 0x262c077896c84d7 0x9ac3628673116e 0x131c3f940ef93d2 0x344ec88f31392) (w 0x37fc186839f13ca 0x1b6436b895905d6 0x19cc094800b01de 0x3be4f483e70d8a)) (q (w 0x1b1433984a70be5 0xc367228fc084d7 0x228451d83cf11f9 0x2fd44c089d7141a) (w 0x9ac1f3439f99ba 0x25da135c9e901d6 0x5f404e88010316 0x282c4e98224879f)))) (q (q (q (w 0x8c0698a771462 0x8960be83fd150a 0xff6240905508fd 0xff4337845b1ffd) (w 0x2bcc36c89d9079e 0x1aac36286730c42 0x1fcc2e189c88873 0x1b5c21c843f93ca)) (q (w 0x3bc135812913d2 0x19c214443987ce 0xe341c5845d8052 0xe3422e449f8902) (w 0x10e424f838f08bb 0x1b5c36c89d9079e 0xf9c077826b13d2 0xf3e1e789d88873))) (q (q (w 0x1fcc4e485b10451 0x2a8413584bd076a 0x4a44f483e70872 0x147408f81448453) (w 0x19c03583f70346 0xca43108af31686 0x131e2e187f2893f 0xf3c114849f087d)) (q (w 0x3ac21c84b9097a 0xf9c4f4812906da 0x28d2114c26b01de 0x89614982250836) (w 0xf3e36b86c5073d 0x78c6cc853f034d 0x260c4bf85070bee 0x25ec475898b130e))))))))) (q (q (q (q (q (q (q (q (w 0x25ba0d3c22510fa 0x78e66e82250156 0x169c814802d07e1 0x25e2112caf30b1a) (w 0x23ac4c5898708a6 0xed41cf822503c6 0x1af20f1c673164a 0xab4700875108ca)) (q (w 0x10343d78a711526 0x23fc47585f70526 0x23c443688f71206 0x2ac05780a1120e) (w 0x33740f183cf034e 0x4a436286d70db2 0xc2c13589e907ce 0x25dc4ee80ef0452))) (q (q (w 0x57c55f8554834f 0x212410d85571976 0x223c26d84ed02b6 0x3ac35582a718f2) (w 0x1b1433986d90252 0xf9c0d382eb0dae 0x3fd40d3415b93d2 0x1220f1c9e907ce)) (q (w 0x19cc1758dff1dc6 0x380c16542258d8a 0x202c4298d17069a 0x140c2798021011a) (w 0x30c43c8879914ee 0xa545b28a990606 0x28b2010c17d0d32 0x2932114ca2f0b5a)))) (q (q (q (w 0x27fc5228ac10b62 0x37fc0758225076a 0x27a417586d70ce6 0x1d44747426b8d8a) (w 0x45e0be8699022e 0x2364ed808d1cc9 0xb2e45485ad1149 0x345c5078985100d)) (q (w 0x8a41658116873f 0xed41a5834d1582 0x5f41cf8295011a 0x494112826b0d32) (w 0x11f401080a1015e 0x19cc1758dff01d6 0x8844c986c513d2 0x2ac425408d8252))) (q (q (w 0x88423e8021011a 0x37fc4c986d70252 0x1b144f4867305d6 0x69c0ad81e3001a) (w 0x8648b83e701de 0x2a4c42e408d850a 0x2d7c3458263107a 0x1dec0e840ef82fa)) (q (w 0x9b43db87891526 0xd441a98847107a 0x45e1a48b5f0d16 0x1dec1fc8b2f03a1) (w 0xdc4136835302f2 0x123a094c34906a2 0x23dc06983150422 0x3e8c247415b91f6))))) (q (q (q (q (w 0x35bc069869708aa 0x3bd40ad41a791f6 0x394c0d383e10c0e 0x1524247415b90da) (w 0x123a0d3c6590d2e 0x18dc0f1c45509a6 0x1ffc0d386b90d6e 0x34c108c3150e6a)) (q (w 0xd441a98a6e844b 0x8a607c8b5f00fa 0x22044cb8265022d 0x28c208bc9a51322) (w 0x22b44f18a13044a 0xdc4132826306a6 0x1fa43db8a9306a2 0x1a2c41d8847107a))) (q (q (w 0x8940448986844b 0xd44792815a84d7 0x20ec41e87e91526 0x1b141a481170d16) (w 0x5e40b3816f0ab2 0x2a4c6de86b6822f 0x17f4345883d1e4a 0x5bc08b898711d6)) (q (w 0x45e2ac86c504d6 0x96c55e835307f1 0x1a2c5af884704c6 0xe141c3849082b7) (w 0x108c212849284d7 0xa4c5e342118422 0x9ac1a8821110f2 0x20f43ce87e91526)))) (q (q (q (w 0x9b6069868b1076 0xb2e23981c91c1d 0x1c4c094835108e1 0x3a8c50589d312c2) (w 0x59c1b6889d1462 0x59c0bc826d02f2 0x3c944d44129844a 0x26444cb80ee82cf)) (q (w 0x9b62568225933e 0x258c4eb8a0d02b5 0x1a2c42387191a52 0x283445083f885d7) (w 0xe7e0be896313ae 0x8421e7c17919dd 0x275c4508a2b01a6 0x103653389d287c3))) (q (q (w 0x34a40778385070e 0x20ec3f4817d1a2e 0x211440588470e32 0xd441e783e10d16) (w 0x20f4549883b0fd2 0x8a21f0c68b06a6 0x25044a180d302fa 0x1c641f08875127a)) (q (w 0x250a20dc68b108e 0x21d449b893d0816 0x211c3db83e10836 0x102e345883d1526) (w 0x6b40d2804f0461 0x1c1411386370592 0x1cb439a84fb1b3e 0x284c6f58011013e)))))) (q (q (q (q (q (w 0x22407c80f513c6 0x20ec3ce83cf1a52 0x20f454987890e32 0x211c3db835306a2) (w 0x742027c2ab0d16 0x1cb43bd834904ca 0x240c47b88f110da 0xf3c719804f02de)) (q (w 0xd4441e8a930f12 0x1a2c42387b706a6 0x284c0ad8968809f 0x1c64694808913c6) (w 0x25a204fc68b108e 0x22b44f18a1307f2 0x10c41b78cbc82b7 0x1af434884ef0ada))) (q (q (w 0x5840ad85fd0d6e 0xd441a9804f013e 0x210c55e8a930ece 0x1a2c1e78847107a) (w 0x154459a80c90cfa 0x13e36e84a308b2 0x19f424a8019076d 0x19f4694826c8033)) (q (w 0x211c38c804f08b2 0x27e1a4808d0d16 0x5f466e8f250281 0x27e046804f013e) (w 0x1584277881f0ce1 0x1ffc542854d013a 0xf9444689570d56 0x345c0778225062a)))) (q (q (q (w 0x121c36282eb1a52 0x2af41e784590cfa 0x211440588470e32 0x1a2c1a983510692) (w 0xd441a9839f011a 0x1a2c1e78847157a 0x234027809f011a 0xc346a4404f87ce)) (q (w 0x21d40b784fb16be 0x3804107893d126e 0x27e345883d1526 0x2bc05081a50e09) (w 0xa4c5398c150592 0x27c4738e33125e 0x2af41a983510e5a 0x83c41d88470f3a))) (q (q (w 0x24f449b88750d16 0x128c4a48b350192 0x27e22c86dd0aa2 0x2cd425084a50031) (w 0x24cc04086ab0a6e 0x8a41a4885d0192 0x211438c8a931016 0x1a2c5af8847107a)) (q (w 0x1bfc4a1864302fa 0x21d449b893d013e 0x234344836d009e 0x661f384590cfa) (w 0x156436e81170251 0x2341f386c507c2 0x78c6a4404f8032 0x69c35b86b90bf6))))) (q (q (q (q (w 0xd4470083150ffe 0x156436e8949041e 0x21d4362840b06a6 0x20ec3f480d3127a) (w 0x2504345883d1526 0x25dc00c804f011a 0x13e22c873a8033 0x44a04fc14d2021)) (q (w 0x26ea08bc0c10976 0x2ab2094c9130b92 0x3e4c47041418546 0x1af434c8e4a82b7) (w 0x31344f241a78d72 0x6b63f9838d0b82 0x6b409ec13d0fe5 0x40ec3548ffe835b))) (q (q (w 0x147433f82a3035a 0x2bdc4f441ad8a56 0x3b220d6c1ad0186 0xa8c4f48cc905c2) (w 0x6b4335867f03a3 0x25340ad892a83c7 0x1edc54981a7147e 0x4a43458847107a)) (q (w 0x163c30686fe8253 0xae416e82df0252 0x11d47ff81e30d12 0xc9419d81ad0cd6) (w 0x149428e852b0282 0x355415184ef0a5a 0xa8c02041298cfe 0x4a4061881b0cfe)))) (q (q (q (w 0x10615186c51936 0x2d12094c5690d99 0xd244d741418052 0xaf47828ed702b7) (w 0x1afa0d3c0c30856 0x3a408741ad8056 0x43e33d85a681d3 0x78e35286a30245)) (q (w 0x2ef41c287ff2009 0x5540428afb062a 0x345c1ff86590d2a 0x1af435c8dfb0aca) (w 0x202c6948c3d09f6 0x21143f487191526 0x1a2c41d8847107a 0x2a2c62e8e51048e))) (q (q (w 0x9aa112c17d0a0e 0x1a6457d836b01a6 0x1af435c83ff0d2a 0x1fa42a683150f4e) (w 0x159441e8a931076 0x1c6469483150ffe 0x15840aa8d17108e 0x8a6422880b02fa)) (q (w 0x9a135ce531c49 0x35e247848b01ae 0x2e8424580d50fc1 0xfd431340d5889e) (w 0x128c6e9426d87da 0x28a400588e28573 0x2b477c42bd806e 0xbae0bb837085bf))))))) (q (q (q (q (q (q (w 0x52a186cf251179 0xf6a1b5c3310186 0x1a94652439f854e 0xf6e29e8492876f) (w 0x1e4442681c50559 0x2a0c5498cc0838b 0x26c41ca8c7e87c3 0xe44226849b0962)) (q (w 0x26c21f2c9b70cee 0x3cc01883cb049e 0x1d2c05683e50192 0x14dc28685650862) (w 0x26dc0b888071552 0x1a2c4e040318722 0x335c1c1883d0062 0x2b4286846f07c2))) (q (q (w 0x12442fe83c48063 0xc04b805301e6 0x1f643fe811b0a9a 0x1f543e987290eb2) (w 0x1e420086590d2a 0x6a435e86b902a2 0xa840988d711876 0x1f9c3f1875f10a6)) (q (w 0x201c2b28aa90062 0x26b41f087eb0e96 0x5c428680ad1366 0xc633a8de88007) (w 0xb22029c2f91521 0x5c483840f383de 0x54619288ee8263 0x2a0c60c80b10385)))) (q (q (q (w 0x1fc43f5872d0f3e 0x32fc1b2836302f6 0x14f422780d31b36 0x27120f7c4ff0d26) (w 0x2024563424f8012 0x72c59482068543 0xf2e0558ef8878b 0x93e37286cf049d)) (q (w 0xf8617680e1111d 0x4663f4885b0231 0x2ffa1f2c01b1c15 0xfdc09d41f183e2) (w 0xcf619e89388277 0x3f0c57d8e030e8d 0xd4c1f3ce0109f6 0x1dd40f843f986a2))) (q (q (w 0x1ec5578065075e 0x8541258e410026 0x318c15880f701ea 0x1fa455e87190592) (w 0xa4c3ef87e70f3a 0x2ff20f8c0d30166 0x6a43e7440189ce 0x1af202fce5300be)) (q (w 0x1354558440b8afe 0x1adc20485110afa 0x1a6414a8b5b1cf2 0x2d2c41e8a931076) (w 0x106e4238abd052a 0x5ca051c0a70145 0xe8c42741738142 0x10962ed8ab08847))))) (q (q (q (q (w 0x5cc67081cd1c1d 0x3ea21ccabd041e 0x2af438c82b51a0a 0x211c1ac8357052e) (w 0x2ac3458a7316be 0x3b47e2443f82de 0xf961498a8507ca 0x114e35c86c90d6d)) (q (w 0x1324180804502b1 0x11c6013849288cb 0x1092239c0bf1999 0x102441d80a308c6) (w 0xa5441e8a930d72 0x28e4238abd1532 0xa82147c00b051d 0x421477242a18fc6))) (q (q (w 0x1a94756831115be 0x3d2049c2a30126 0x38aa067c0cf02c6 0xec401387bf03ae) (w 0x198422b8fbe82c7 0x3dc01981630922 0x34c0b680cf0ba6 0x58e18d82be819f)) (q (w 0x5b642387190429 0x75e22284b707a5 0xf4e34b84f30d69 0x38040d781a91c41) (w 0x211c3db83f888c7 0x5921fcc83d1526 0x4c807416586a2 0x3ec5af815300fa)))) (q (q (q (w 0xa5c15a817d01ea 0x1cc43864153855e 0x1f4a23eca6f08eb 0x140c279875300c6) (w 0xd24396820d192a 0x38741a6834b16b6 0x2f3c3d8885301f2 0x1e443cc8a770f42)) (q (w 0x30c405080af0d32 0xfa031c29502fa 0xb2c135403f9c3a 0x1164254847e841b) (w 0x206408e8b9a84d7 0x12560be80888597 0x17a24dc2fd198d 0x7415a449f83ce))) (q (q (w 0x39da00ec0b90202 0x33dc4d18d092052 0xcde19b8d088203 0xfa256c4bf0f19) (w 0x2af405382ad069a 0x2d6a26ac2950f6e 0x37845f944db89fe 0xd4c0f9846289bb)) (q (w 0x2eba0f9c7b110a6 0x29c454981731f1a 0xa9c18844638d32 0x6f42878a7c89db) (w 0x305405a80a50816 0x29673c84fb150a 0x2ebc35b81b90145 0x2a4c4238abd0d32)))))) (q (q (q (q (q (w 0x29c24f40a3907a 0x284065809a816b 0x1e943d187070ea6 0x21fc446801f06d2) (w 0xac01689f1112e 0x1ac033806d1106 0x3d9c58f84cc8137 0xac44d800b110e)) (q (w 0x102e15380eb005a 0xb8c24fc5bd10e5 0x22cc34187fb09eb 0x13e643f84f78cf2) (w 0x18c42798e1719bd 0x33f456385631fbe 0x216c3db880b1d96 0x1a2c41d8847108a))) (q (q (w 0x223444a88b70d26 0x14264d7817d0a7a 0x1a0c3fd8adf093d 0xfda285c6791166) (w 0x2b0c73085e7011e 0x10fc45788f3065a 0x13bc1db88770112 0x1a2c422880b158e)) (q (w 0x5f4284850b10f6 0x133c1dd84f9135e 0x223444a801f0816 0x1a0c3fd8665054e) (w 0x220c44b88bb202e 0xb4035806700da 0x19e445989d90056 0x3ac43f8685113e)))) (q (q (q (w 0x102e04e8152876f 0x5f456384ef08fe 0x225400f89af0012 0x211c38c8abd111a) (w 0x276434588451016 0x225c27a88b31176 0x1ac033806d1106 0x1fec333802b005a)) (q (w 0x227c33c88b30d06 0xedc43f90170d0a 0x24285887a8013 0x1ac033806d1106) (w 0x13bc563400990fe 0x3bec4d7847f02fa 0x1a1444f866705b6 0x19c036806b1412))) (q (q (w 0x3d641d2813c89f3 0x326441b85e707ee 0x21ec10689390652 0x37ec50488f309f2) (w 0x2a0c549880b1b0e 0x20f442287e9157a 0x1a4c345883b108e 0x7c1db8009116e)) (q (w 0x199c153888d112a 0x19e445990170d06 0x225c45d89d90a7a 0x1ac033806d1106) (w 0x1a1444f802b005a 0xb94000400990fe 0x220c44b800910d6 0xb4035806700da))))) (q (q (q (q (w 0x2643f90170056 0x1fec43582e9093d 0x405c33c88b30d06 0x23c81f83f6876f) (w 0xcb456183110bce 0x10e4453408f80da 0x12dc58b8b1b115e 0x225400f85bb1126)) (q (w 0x28240178029111a 0x19c036806b0016 0x26bc43d868b108e 0xb7424f44399166) (w 0xb444b88bb0872 0x405c34187fb0056 0xede33c88b3076e 0x19e445984f5202d))) (q (q (w 0x21fc1db86830ff6 0x19c03688830012 0xa3c44d400980d6 0xa9c00482d8876f) (w 0x19c016802b1106 0x2643f806d00d6 0x21ca21ccf0505b1 0x64c051810905d2)) (q (w 0x1a2c479809d0172 0x7c0158c9d14e6 0x21fc014888d112a 0x23ca051c009052a) (w 0x64c1a6834b13a2 0x274423810b02c2 0x7c0158a730d16 0xa54014888d112a)))) (q (q (q (w 0xba416b40b98976 0x282405c849f90e6 0xac6d2887b0146 0x22dc004802d10fe) (w 0x28e033806d00d6 0xd2c57d80950849 0x225400f8a8d007e 0xa541a68a73111a)) (q (w 0x1ae420484f3093e 0x2af45498baf0d6e 0x20ec423883d0f6e 0x1a6405189d90d16) (w 0xac6d2887b0012 0xfe45b802d10fe 0xfc45982ed05ad 0xfe43f802d0056))) (q (q (w 0x229a04ad01710fd 0x13a445789391542 0x7c5388463041a 0x28e34c888d112a) (w 0x394413486d7115d 0xdc4f880a30f5e 0x356c23a40a38d12 0x28c42c87b7157a)) (q (w 0x225400f834b069a 0x35a2051c009111a 0x2e64468895003e 0xbb601b86d913e1) (w 0x233405188a30d12 0x254170802110f6 0xfc46688b710fe 0x28e344803713e2)))))))) (q (q (q (q (q (w 0x1fec170c5bb1125 0x106c45388110846 0xbc44688950ab2 0x1b40358a0910fe) (w 0x245da88f300ce 0x39421a5c847157a 0x2741a589d9150e 0x2e45398baf10e6)) (q (w 0x2c0168029052a 0x1a2c42387b7157a 0x2e600488b3119a 0x28c05c843910f5) (w 0x21fc016802b007e 0xb6c764403f916e 0x229a051c87f1e0a 0x71c2f580b98b12))) (q (q (w 0x2af45498baf0d6e 0x22cc3458847107a 0x21fc17182e710e6 0xac16b80090d32) (w 0x28c43d887f005a 0xfe45b803f110e 0xb6e45785d11125 0xfc4f886cf1165)) (q (w 0x21cc26a8b548697 0x21ac6d282e910f6 0x225400f802b0016 0x2443f802d111a) (w 0x1b442e788ae8837 0x108e1a5803f13e2 0x1c34212c1cd114d 0x14b41a68baf2036)))) (q (q (q (w 0x211c479825f157a 0x24e405580a116be 0x29cc107817d0d16 0x21ec4668295092a) (w 0x108c439820b05d2 0x1b44457841b1412 0x19c4468895003e 0x2443f806d00d6)) (q (w 0xfc4f8869f135e 0x1b4c451420b8696 0xb5c01f89f10416 0xd3c43f802d0056) (w 0x22ca105c009135e 0xb9417388cd039e 0x2414a889b05ae 0xb410580a310f6))) (q (q (w 0x23ca107c87f0056 0x1b9c105425f8322 0x2ac53942d7807e 0x24e408088a68697) (w 0x2af41568bc9038e 0x29cc345809d108e 0x23cc19c852d052a 0xb9443988cd0696)) (q (w 0xb5c459901705c6 0xa5401f887f041e 0x2410580a310f6 0x28e31183f6807f) (w 0x25443f84f7007d 0x25469e88ba812b 0x21fc004803f0cfe 0xfe77f88aa8013))))) (q (w 0x6b204ac11f11e5 0x21ea080c0c105ea 0x274060820b850e 0x19f421684df04d6) (w 0xbc0158ae50932 0x107c00900d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139653010686105),(1,58033051464416525168123929),(4,1105974),(5,5704785945),(6,2064508),(11,1540278906014310419),(12,631425589077569192526583496729),(14,12545173145333883379717),(16,9408974450673028759577),(19,3763460089245669244944),(24,1121523314298626201),(27,8523808833),(30,9740205152083120300036),(31,15973015654),(32,1148535015250239645),(33,8892303531561723437201),(35,1139540462862295221),(36,900821091886612632),(37,188030850342919),(38,1026937271796375576),(39,1013428127954018461),(40,1135007169977524283),(41,1121513417351774361),(42,900819989153226806),(43,1387164214124453908),(47,119697676230340995455664173),(49,28226644299570490448838019947504142408891693596678),(50,14942214005766452543494),(55,869290396399935622),(57,77077322818980635571568726),(59,572025880273788973),(64,1585320401456996369),(67,871594416043372443829702672401),(68,544997681681244192),(69,6789181034780524003462),(70,1148483880039546905),(71,76473782422031686989750407),(73,76473044439678748326289589),(74,120409073868828),(76,69826572361793),(77,2531783664013949745155741236988424397984708972672863903748),(79,153933708468232),(81,9335119983066211524743),(82,63144577091456966753701092542378123270),(83,169330495365139),(90,63144577091452131050422632925630611460),(92,15838797924),(102,103916399665180),(103,255943102419682752242476908404693240058005164801556486),(106,465523227511552005697698957750849952071684),(107,6936836652629852366313405983080464),(108,11275280485),(109,100063678734356),(110,1134976931596001365),(113,13422764133),(114,14966554779),(115,544987237797503046),(116,65289890294415920385392776),(119,170161290001492348734279872337123309985798),(121,93693780387188791245578262),(127,16106971209),(128,7969952806080301179015),(129,972895729294319769),(134,65288783476248604570755222),(135,140203236311206),(139,68009936495060139323367560),(140,124826276857168573565165590),(148,9408965512754617917601),(151,5760788691961624654865603942916122),(152,4686035998008269840409),(155,7464758664006353824777866433658927),(157,8634067138275356352716),(158,15436906617),(160,12349415559),(161,56826376431345803499569292),(167,12214345787),(168,7084401007450525270044),(169,419274401480860405028391380140109166968838),(172,7969822189595405746312),(173,12885385271),(177,869297544567865492),(178,4237577169921246848400250581441650021487583238),(179,9298118379386583351354),(182,207260022415380),(185,169328347652115),(192,1582186419313723367543556622385158),(197,3209981195944173182996),(198,869290396399902854),(203,1121502422235496621),(211,959367887847661721),(212,208915598630997),(214,972878684850651271),(215,1711436585461522509),(218,7895769480577828954132),(224,13154230372),(225,38094768941338576006238120809095064368056495030276),(226,15200689142615601750066),(230,119989614136321549866778630),(231,544982287713189913),(232,1126035159055245432),(234,1582191373794258791636246970105860),(235,8892362091552025682118),(238,10847144907794660253730),(241,139105066533019),(242,69822587350213885338714246),(243,983017480915911197966488092676),(244,100617462030438),(245,100067236438119),(247,21104029974472660835389131592474763270),(248,844301404065503769207437991942),(249,69787005359712308252172270545622458374),(250,6085386449600359341903236829511696),(252,1387155418031431685),(255,983017481616946023962465419270),(261,810722158082187284),(262,517280375533267470870809750645561933111302),(263,67707815860250104451620985),(264,34714477485560977106808585747260612358982594592774),(265,1135023662853267480),(266,153933708468244),(273,277332120255001184419984195630),(274,4612231007312975994905),(275,34714232175996848064678108447668795430939390058502),(276,62642425194488550288142317817876914192),(283,8744603470484221411469),(284,100617462030484),(288,8707786544080223551645),(289,842274297536028825),(290,5172633493307874108342654270357656),(295,9335174014165366341685),(296,75264044941181911750221977),(298,131957436235947),(299,9372054006909886062790),(303,106113677860892),(304,139100368830522),(307,1126036807986757758),(309,990910129816936596),(310,1135037413527871660),(313,58337570702943275355152518),(314,869292046204256390),(315,1085464828318040198),(316,1085473624947933318),(320,869292046472691846),(322,17114833016),(323,66524144902164),(325,11363649242107861958661),(326,1121506819946389657),(327,116556756066369),(332,4464535452037144829977),(336,12581251468755078930464),(340,619044377214654560521313239220),(348,1013430876867567812),(350,1144030863786180673),(357,76471457974645264393306246),(358,8670816494189718904986),(359,9408852907918848647322),(365,131954818211881),(367,84628386433234242399084569),(368,109960223465575),(373,1441205211434975261),(374,136904298135617),(385,563000534916046868),(388,117651435364375),(390,7859155248046590361624),(391,103366643761306),(394,14794640053176776130566),(395,9887873682463994781700),(411,9335178527112722653357),(414,139100905971756),(435,193137991081698689172025507846),(437,66498779261074249501352076),(448,67),(449,12544348967910376710169),(453,1613958),(454,199),(455,1728646),(459,37783101282031964330000416),(461,9408947483511224983702),(462,11953940561512800755716),(463,1040434330609311910),(467,524947030216845904905967476884),(468,125358017413317),(469,8412688191692790612104),(472,179227241021511),(474,14362935495),(475,14228119617),(476,15436792007),(478,7140254960792178717257078313394245),(480,9076766467046702309459),(482,455613016590917505982405189669),(483,1053966022695166087),(485,84628386433217749590450201),(486,9740205152084529643529),(487,544971292059836433),(489,1711436585126076507),(493,12618144956902162350102),(495,626473225859542488353142571036),(496,9408960992109137420441),(498,28320028644225883482121980040034562171674808156166),(499,517282369375238859581071599976497635631110),(500,14942340130748496445506),(501,1679494),(504,1794182),(505,1925254),(507,128657491853447),(508,7646777939741533488358924616966150),(510,70730610029136197289484436),(512,14966800539),(517,419274402048827300795364219801283546259462),(518,103371053152847998973567001),(519,990912329042010260),(526,56825859922511189674983568),(528,136903493476536),(530,982993304945228138749389586438),(531,18445188629502782599727253331441336326),(532,72543814291110806080848008),(533,106115020071065),(534,1144037465621479582),(535,828762948696875110),(543,2576165624729757951333939852550150),(544,12396716465226405969936),(547,6896333739189557541592742880313364),(549,17114603640),(552,9408947486809692741830),(553,1010273924621969205002758537261),(558,1080987070368391303),(559,119861130461395),(562,9187383865151862284436),(568,6936836652629852321263114380296208),(569,626464158657663481803384758412),(573,959370087072440477),(574,3434467220035408273401358179711294466330591238),(582,34714098371528648029330223711369305666582933979140),(588,999917878962077846),(589,1121514518205702313),(598,8449568162993812086937),(608,1540282755446358047),(609,1387164214258737197),(611,15301746761),(621,1711436584387780667),(622,34155733486834876093431840),(624,9076793500193768792262),(625,995415926790119602),(630,1126003273486491818),(637,208915598630941),(649,16577388646),(674,8892235968219786322073),(675,824256599686324326),(676,12913288357932669026334),(679,1697253593662491852804),(682,1008928926708973726),(697,106390158108042179981795401),(700,14499618279578013556770),(724,9408947495606859382950),(755,986391685037965469),(777,129207985799341),(791,2576145827663652890332513010057222),(793,13503521126143666995246),(794,13503584176538450182190),(795,123315045777652445849600045),(798,1148547113099509926),(799,7),(800,1144046262788374702),(815,10330559509787811454981),(825,16712130686),(848,1080973873812135988),(861,37783433354950489835978772),(892,959367338091946137),(897,14352044320389790793794),(898,14499438098204019703812),(899,14647012050793696116740),(900,1139545959749345461),(901,14794766178158820032578),(902,14610172612439680614406),(904,9335038892430503157908),(905,3121273),(908,3547417),(910,15384998935372285378580),(911,14647039075689861029892),(914,3219725),(917,14351918195407746891782),(918,14462598659850004201478),(922,15089787958356128956422),(923,1265580220942295060),(924,1878068121400131634),(926,3219733),(929,869294245496037524),(936,1711436586065731685),(937,3219739),(943,3547421),(944,1947304454500553425822304321011718),(947,3481969),(948,3514697),(949,170159296017521804134466056760737304461316),(950,1139548158436941981),(953,3252519),(956,3547433),(957,3219755),(963,3481901),(964,3547437),(969,37782510914142569163333649),(970,4612235504314862706717),(974,3383607),(980,3350847),(981,79),(987,3547457),(990,3252549),(992,3252551),(993,1080973872201523228),(995,3219805),(996,3219821),(997,905329639786094745),(999,14610298737421724516418),(1000,532372554500314458727791304864),(1001,14499618272979467206722),(1009,3449173),(1010,187475122028636),(1012,3383639),(1014,314466089824205014044938313753),(1015,3252585),(1017,1867876),(1021,1884262),(1024,1753174),(1029,3514721),(1033,3416421),(1034,3481957),(1035,11419197076555677939049360733958707010131013451780),(1036,95668115996806),(1040,2271899778577775274351287710793772),(1043,311984466314842790047477006342),(1047,527418074038609775691406934152),(1048,1130522268021661844),(1049,4612235511464171552818),(1050,119697676230353639839383581),(1051,135802304028826),(1052,8117526774615312072845),(1055,1697925785170124868),(1064,7121289984300931088537),(1069,3383679),(1079,8301940138067320078360),(1089,837765198806908986),(1093,1130524467246309524),(1101,1736788),(1126,1245208),(1128,139103053717600),(1133,86321931657268),(1145,1277980),(1163,1376296),(1180,1409068),(1196,1474612),(1198,1139536614571597997),(1211,1490998),(1225,1523770),(1230,1139513522411446420),(1232,123616244075262640916799494),(1233,1139536614504374429),(1235,1387155418165714973),(1237,66524010487827),(1239,1572928),(1252,1638472),(1258,1585389670891225120),(1260,1835104),(1262,12482781239),(1264,139100771778741),(1266,1966192),(1268,2031736),(1270,2292174757820739162940200003551238),(1272,2080894),(1284,954858789118541908),(1317,119997251088368065889673222),(1328,131956832239737),(1330,12986944727088997072925),(1331,12617964804669589348377),(1334,8523220017553987543176),(1335,2271823009066154195719340926566406),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1341,815249400431583380),(1342,2150158270771006118228631549427716),(1343,103366241173525),(1345,3416405),(1346,169328482099220),(1347,92919873732657),(1351,828759099802067089),(1353,3416445),(1356,169328750534676),(1357,3514709),(1359,1387164214258737193),(1362,4612140932570844381229),(1363,1387137825644060713),(1364,12987070831177568092189),(1366,959370086871089309),(1367,193140408490553001469529890820),(1368,1860053722890649650),(1369,1711436586065502237),(1370,140201826934967),(1371,102816485318804),(1374,3547445),(1377,9335178530960543547549),(1378,11806425149668885504025),(1379,12987079838376689066016),(1381,3448953),(1383,120960574455942),(1384,103366375415977),(1385,1121531561441165465),(1387,12986944728738130567197),(1388,136903694934200),(1389,116010826244244),(1391,1139513522344337577),(1392,1121499673456222356),(1393,9372067517708566831302),(1394,9076770979996407218326),(1400,8302007727800892760212),(1403,136901480063124),(1405,2150158270771006118235229424582662),(1409,869294245227577480),(1410,136903761535060),(1411,833265447134494760),(1412,977365239832690760),(1414,833265447134036008),(1415,37783433354953238614933524),(1416,959370087072440473),(1417,129757741752521),(1420,106115422945461),(1421,8449581680389965529224),(1422,16980418733),(1424,544986138151632964),(1425,7121222428107295891592),(1426,15369674953),(1429,1085462629294850184),(1430,7121258459103539544200),(1432,12544222866020157857812),(1433,127008023060646),(1436,1711436585125978141),(1438,68010047216041584393093256),(1440,1697910392007295008),(1441,1876102),(1444,869298094323605652),(1446,1531274456545533971),(1447,1387138925356941332),(1453,208915598639163),(1455,66524815949856),(1456,8523368657784919367830),(1459,2398315446753187594260),(1462,139104396026052),(1463,5132016670342313305401236894490772),(1464,1535756613347213332),(1465,968380035307593881),(1466,106390084321065884673318929),(1467,210565000568940),(1468,2531449),(1470,6085460710890110692861538700902412),(1471,1860125193092489266),(1472,68010047053911997807755400),(1474,1139516266358014016),(1475,1387141124380196884),(1476,15237393441090730926099),(1478,1121498023382646808),(1479,127005875396777),(1480,9076622340864785719440),(1482,208915598639155),(1484,68009493651589786521206920),(1487,12483289143),(1489,139653010940059),(1491,563016480049242132),(1492,169882936098924),(1493,208915733127276),(1494,1744450650320982405170890815881220),(1495,169328750534692),(1496,130857387614409),(1498,1387141124380139545),(1500,1139531116543770772),(1501,936859236700323909),(1502,311984466093463846764452904966),(1503,121506639347867),(1504,1126003273486491802),(1507,170427993702407),(1509,1139539910891774092),(1510,132506520682669),(1512,544953148775776276),(1514,128655344099495),(1515,16980598910),(1519,10330505466592283009044),(1520,968375087236792473),(1521,102762421346442267177754644),(1522,102762421346442267177951261),(1524,846777897163399252),(1525,84628386469267435451236372),(1526,1121531560635736217),(1527,12986944727636202749969),(1529,12987016787981905764384),(1531,869298094323679401),(1532,12618036868861838139465),(1533,56493914018809901083312175008081715209),(1536,7859159753297432559773),(1537,7859159753297432559769),(1542,32154452271064085514196671098464081357266514739206),(1543,309521886043776930732528926745),(1544,11363649243207575085076),(1545,381129212263185203158231723975436505612292),(1546,169328482099236),(1547,1531291499445788692),(1553,968384433085554841),(1554,116011094679700),(1555,7969952814327913685140),(1556,4612235510914080219156),(1558,1396146124611698710),(1560,1955580069388444925960),(1563,9335020890678189547701),(1564,99516071190556),(1565,1711437685778554909),(1566,1711436584387567645),(1567,614085967448973804700899147924),(1568,544988886930464797),(1569,121506505031821),(1570,136904701575352),(1571,846777897163366428),(1572,1121499673456353428),(1573,628947897159993720095179522198),(1575,713079154663467799570886598672),(1576,1540284404982276166),(1577,16040427691),(1579,1349327127030779783071730587415475434436050950),(1581,68727665008732),(1582,69827377963100),(1583,1040449724912951465),(1584,66524010659876),(1586,905324691513983129),(1587,68727597793372),(1589,544987237797502998),(1590,118761216090247),(1591,109962438172793),(1593,135255904018567),(1596,9076640358562769789097),(1597,121504558719097),(1598,1531274456680013844),(1600,544986138285875268),(1604,1139531116745236628),(1605,208915733127260),(1606,1139514622123278364),(1607,8191322758108935512214),(1608,1071983719337214118),(1609,7969885235041178214486),(1615,209460522156052),(1617,3137657),(1620,7084310916763327463488),(1621,572025880273846364),(1622,68727597793339),(1623,102262701989908),(1624,1148555360443678815),(1625,1387190602537803812),(1626,131956697145385),(1627,7121289989798959063200),(1628,100616656707686),(1631,12617996332616766644249),(1633,93393098625440303915671572),(1634,1121523313090568345),(1635,136903627710648),(1636,137455463710854),(1642,4686036000204541804589),(1647,2271892346101135253292025345753104),(1658,2398315447853504561184),(1659,1139539913710731452),(1660,106115154485421),(1662,14093884496544566927454),(1667,1531270608053706772),(1669,139101173956720),(1673,12987016787982040080461),(1678,1139541005369638956),(1682,869298094457921684),(1683,16980123774),(1690,14462819353825609121798),(1691,99516339626008),(1693,229263543345244),(1696,1387155418165714969),(1702,170436516528135),(1705,117110136283164),(1709,1441187617638129681),(1713,16174817376),(1714,12986944728737324965905),(1715,34714232175998011382568290275386300969195655241734),(1720,1711436583582261277),(1721,435579043897361967706576557386363226660870),(1722,17114734688),(1724,563017031751573589),(1727,572025880273756245),(1735,169882935853115),(1736,4612122914324446879769),(1737,4612235516959112183844),(1738,14093884496544365551703),(1739,7121294495048188510236),(1740,4612172457769041264672),(1747,10330361346456203501573),(1750,7969930299079226622021),(1754,128654404575399),(1757,75565907375628005150113950),(1759,8412688192243150422164),(1760,10330613546385800347668),(1761,1126035161202991282),(1762,828761848849604761),(1765,1540340480276619286),(1766,101167216934956),(1768,2576170576490284032236265043787782),(1771,1540282755446382662),(1772,1540282755714834454),(1774,74356907868128918665347224),(1777,12987016787982039982112),(1778,240189082819574328067079929862),(1779,103375185313607347478388808),(1783,119989097704049228950732823),(1784,9187586552426478887065),(1785,63473212966840620113051787593081520194),(1786,12544222867120810532893),(1791,1121531561441304760),(1792,208915598811243),(1794,2576128490155799620174094574682118),(1796,1603406818917769252),(1800,972894631594459229),(1808,435579043897361967706576557386363226685446),(1809,7139886082166854862425599756697687),(1811,4612231007312170688537),(1812,869295894763479206),(1816,136904701427878),(1819,75263565330344543872532632),(1820,9187446939738518765720),(1821,12987070831177568526368),(1825,959369537316626589),(1827,136903627808952),(1832,1441205211434975257),(1833,208915598762029),(1836,111225861386506745001148464),(1837,1585320401456734217),(1838,1085473625216458918),(1839,127008023036070),(1846,9408852906269715611846),(1847,572025878663061589),(1849,14020912673430744506413),(1850,118211795673241),(1852,208915598762085),(1853,959366238379024541),(1854,114860497212369227316109332),(1855,1720444884026638419),(1858,954846687443263509),(1859,12544348967910376710164),(1860,10330505473189352775685),(1861,84628386370172851560062996),(1864,103915996815404),(1866,1878069769794969629),(1867,16711024704),(1868,136902150701168),(1869,13422764135),(1870,990910679573217414),(1872,136897520074816),(1878,139100771754138),(1884,17114800224),(1886,102816686710932),(1887,75263454514756167123238956),(1889,16711688318),(1893,1720444885033402462),(1899,12148170810),(1900,103366442524730),(1901,15369568341),(1906,6789226075724600008856),(1908,13577312605488510410769),(1910,563003285439946777),(1915,84631744164045148257460246),(1916,84628386433217747979804692),(1917,99516339626068),(1918,139104126631980),(1919,15973802119),(1920,17114816570),(1922,12148170806),(1925,119988322805682997972582406),(1927,10330505466592283009046),(1929,1711436585126076493),(1930,1711436584656314445),(1937,93546062451159088094922321490890741448934485527674884),(1938,117110539198621),(1941,103366643851412),(1942,103366240927802),(1943,1720444884831944751),(1945,1531339877957410836),(1947,12544200348022960726041),(1951,846779546632364180),(1952,1878069770264682516),(1963,131956697792553),(1965,131956832239784),(1969,9150269673679700271125),(1976,37782916796572980434305056),(1979,1121502422705283250),(1980,8117414157133011845148),(1985,544971292261195801),(1987,106115422920873),(1989,7859182273494592594073),(1991,572025880273756189),(1993,11806353092075116109849),(1998,117108257234972),(2000,1062975420369567944),(2002,7859159754946901352605),(2005,1139540462862295213),(2010,7121289990348714778777),(2011,7121289989798958964889),(2012,7859182273494592667801),(2013,869298094323679385),(2014,1711436586065731629),(2024,1441214009675620369),(2026,1121523315103834265),(2028,76473782453557429707505708),(2029,139103053717532),(2030,138546988916828),(2031,1585320401457225760),(2036,990910679707459718),(2038,1261096408027676692),(2041,9187586551327168585897),(2043,75264709028462819206832230),(2045,93546062451159088094922321490890741462446933677228036),(2046,16980582526),(2048,1121505171081592934),(2049,16845856894),(2052,1139536612960370788),(2057,1121522215726776504),(2060,1108004270019068039),(2061,9335178527112722489501),(2067,208922041360443),(2068,1053968221517553861),(2071,125357748330537),(2072,1387210943368503321),(2075,121510330073116),(2083,1540348728828502083),(2089,9187446923792512253976),(2095,42208120937321059761590064915854639254),(2096,1040432130579177622),(2101,119311441272952),(2106,954832948380311639),(2108,1441187617906696224),(2133,1697908742404325398),(2134,125357748953229),(2143,188022797295623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26bc1828a8716bd 0x1a24161802d0322 0x2740858161035a 0xb5e00480290056) (w 0x14fc08d85eb025d 0x2aa461e8507106a 0x24e43aa86d5116e 0xde44398aa71496)) (q (w 0x26ac53282fb06e6 0x7c16b88f30342 0x1ac033888d112a 0xa4c107889f13b2) (w 0x2a4c423875f157a 0x1a2c422880b107a 0x5840d6800910f6 0xa4015809d0216))) (q (q (w 0x2443d829314e6 0x310c5e583f6825f 0x28a107c0670a52 0x28e1078fab0c2a) (w 0x42a107c2870011 0x83c04e81ad06f6 0x4bc00080290056 0x41e443b412f90f6)) (q (w 0x11fc3378e7b050f 0x1a2c42387b710e6 0x220c76b82cc85af 0x4d414383f70692) (w 0xb5c295813f0a3a 0x26bc0d088470f6e 0x21cc17881610d16 0x30408081ad0216)))) (q (q (q (w 0x19c014802b025e 0x4be004806d00d6 0xb3615f83491dad 0x236c00489af0676) (w 0xbd443982870556 0x5840d088db035a 0x1edc155806b00ce 0xa1e4d7868b108e)) (q (w 0x14dc63e8499113d 0x236c4798ad70a02 0x202c143810b013a 0x1a2c41e88451506) (w 0xbc014802b135e 0xaac097889b13b2 0x31f46498560850f 0x20f44228a831016))) (q (q (w 0x1404345802f0056 0x5840c8809d11e6 0xa1c1788111035a 0x226c4ec80290056) (w 0xeac44941ad825e 0xbc01488a70b8e 0x22bc0448876850f 0xa1c368901b0113)) (q (w 0x6444d780010d3e 0x140427f88f3116e 0x4bc44d89d909de 0xf24449428782c2) (w 0x227c640839107aa 0x159429b84310932 0xac0b082870ac2 0x202c4ec802f0052))))) (q (q (q (q (w 0x4bc44d868b108a 0x87c12083f6825f 0x33dc4ae89a30c3e 0x3640df88a71272) (w 0x2a1210fc06d10e6 0x4bc0858241813a 0x21ec3458847157a 0x24014802b035a)) (q (w 0x173c37588ae825f 0x32fc0698bea835b 0x199c36a8c4a850f 0xb5e035802f0056) (w 0x2d3c00981a50a9d 0x92c23f8efb10f6 0x113433084570592 0x282403d855d091e))) (q (q (w 0xa1c07b80f511e6 0x19c0698ef902da 0x1e74004806d00d6 0x1c6455e883b0fd2) (w 0x872143c4ef108e 0x221c41b8319063a 0xfd4332866906aa 0x2410ec35d1106)) (q (w 0xd2e035806700da 0x22ec2168ba30439 0x19c572821d8cfa 0x1264004806d00d6) (w 0x40621a6c02f0056 0x221c45b82d7043a 0xd3444d800b09fe 0x24036806b00ce)))) (q (q (q (w 0xbc015849913b2 0x1b342d38254843b 0x123c29e89f10dbe 0x11fc337844d1b76) (w 0xbc01684ff1412 0x13bc036806b00ce 0x4646f1802685af 0xd941b188af1cb6)) (q (w 0x22ec375853d07b6 0x2416b88b70daa 0x155444f87e913b2 0x28453e434d80d6) (w 0x1ce443d85d70362 0x19bc2268e7b0552 0x121423f89390832 0x13cc34c8a091f7a))) (q (q (w 0x22dc0a484ff0a06 0x1b7c45786d506ee 0xa6c1ae82c913e2 0x441a689930246) (w 0x5840d1819f01f2 0x19c4468895003e 0x20ec3ce82c300da 0x20f454988470e32)) (q (w 0x34c27788451016 0x276444f8287013a 0x2334345821d00d6 0x24e20cfc009025e) (w 0x3ef40a281a3866a 0x22dc61e869911e6 0x27c436f88af0daa 0x48c1a4835d110e)))))) (q (q (q (q (q (w 0x6c6004806b1326 0x18e40a5841907ed 0x1b3449c86ff0652 0xd541a889f11ace) (w 0x23cc50489af090a 0x13fc28184f305ae 0x225400f88b70a0e 0x1a240368067111a)) (q (w 0x6c442387b70fd2 0x2740358555033e 0x87444f80d3050e 0x20ec41e8a9309de) (w 0x2409788cd0d16 0x3ab443d42a993b2 0x1ac47981210156 0xfdc30a805c85af))) (q (q (w 0x52c361834d883e 0x6c415482d7065a 0x20f45498067033e 0x227c143809d09de) (w 0x4bc466868b043a 0x14f4693419f93b2 0x13fc65f8887116e 0x103c0d8c89b0016)) (q (w 0x13bc41d87e9033e 0x87444f8287013a 0x4bc46680090d16 0x14f45eb419f93b2) (w 0x226c27f8cbf116e 0xaa627780091116 0x67c333847f0361 0x227c143809d0552)))) (q (q (q (w 0x1fa44ec84ef043a 0x4bc466868b1076 0xcc4796419f8012 0x1a640e1872c8363) (w 0x223444a801f06b6 0x1e740d880b10012 0x22dc345883d1076 0x27c4059887b0daa)) (q (w 0x22bc5ba800b110e 0x34c422880b0dbe 0x1c6416f88f3089e 0x1b5445b853f108e) (w 0x1fa465f853d13e2 0x20f45418c7d1076 0x2c44380090d16 0x4bc466819f13b2))) (q (q (w 0x4845df840e8363 0x8763a189388387 0x22dc15f8b5b1dad 0x1a2c41e8a930daa) (w 0x30f44794287833e 0xccc1988993116e 0x175c21342a98636 0x1394295859d07ee)) (q (w 0x23cc23f82c91b2a 0x198432c84550626 0x220c76b8171089a 0xd8c563855f091e) (w 0x14f41ae83db06ca 0x7c15482871176 0x1fa43ce89d9111a 0x20f4549883b10b6))))) (q (q (q (q (w 0x67c34588451016 0x4bc466800901a6 0x1b403581b11412 0x167401f428780ce) (w 0x196401fcd950c52 0x1fa429e83db091e 0x34c14982c910b6 0x24345883b0f3a)) (q (w 0xd6e33d8c7285bf 0x389c479851d08fd 0xdce644845b116e 0x14ac45383a50909) (w 0x389c35a88f30bee 0xdcc1fb86d5116e 0xb431e883d1526 0xd6c31d88af005e))) (q (q (w 0x1ac0d88a090d16 0xb7c4f8806700da 0x23340cf828710f6 0x15921b9c9d9025e) (w 0x1a5441389ed02f6 0x14e436a88b716b6 0xdcc32c848f0a7e 0x7c1ad863b115e)) (q (w 0x2a4c3f4888d112a 0x92c422880b107a 0x1e7406982930592 0x27c4004868b1076) (w 0x221c143887b05be 0x276409788cd033e 0xa2e057828a86b7 0x224c04d8b1b114e)))) (q (q (q (w 0x123c1d7853f0a72 0x1fa4017802914ce 0xa4c16481db0496 0x26e00480d30f3a) (w 0x3d407c80110e0d 0x209c1b4817b0f4a 0xdce4468895003e 0xdcc0aa81690ac1)) (q (w 0x22dc5ad809b08ae 0x1fec0ed83cb0daa 0x92c16f89f106b6 0xa1c43d82930592) (w 0x20ec3ce89d9110e 0x2a4c4238719157a 0x1a2c422880b107a 0x233400480d3033e))) (q (q (w 0x1ac0d88a09025e 0x22ba04dc06700da 0x2abc45b8bf30da2 0xb241a881d50452) (w 0x223444a82930142 0x1e741a988451016 0x3e400889f11076 0x211c38c817d01ea)) (q (w 0xb5a143c00901a6 0x8a445b8c89011e 0xd241a888831dae 0x24036806b00ce) (w 0x14e403f828710f6 0x3d407c85610aca 0x282404d817d158e 0x1ac03380d30362))))))) (q (q (q (q (q (q (w 0x211c38c89d900da 0x233434588451016 0x26e0cf8009025e 0x2e8c21684df0289) (w 0x19f4612849c8363 0x2a4c03582a90362 0x5f44438161107a 0x14dc2b0817111e6)) (q (w 0x67c017802b0932 0x233434588451016 0x3cda114c9d9025e 0x2b9424e889b089a) (w 0x220a143c02f0056 0x22ec0d8835d063e 0x8a443d82870cfa 0x5f40b8888711e6))) (q (q (w 0x126429b856102c2 0xbc015809b113e 0x2764036806b00ce 0x2114405883d1506) (w 0x2409788cd0d16 0x2a1443d409b833e 0x27410580088453 0x31f477d88f28417)) (q (w 0xa1e04e80091df2 0x2b946ee8f331135 0x24161802f0056 0xd2c21642d7813a) (w 0xb5c33e88bb1746 0x82c143889f0932 0x2764035802f0056 0x20f454188470e32)))) (q (q (q (w 0x67c09788cd0d16 0x1ab45cf88ba8417 0xfda143c0090d4e 0x220c50486af1062) (w 0x19c29e835d197e 0xa1c004806d00d6 0xac332849d113e 0x22da143c02f0cd6)) (q (w 0xa1c5eb82d78d72 0x67c105809b0d22 0x20ec41e87e91526 0x276409788cd0d16) (w 0x196401f82c88137 0x14f41ed848f0cc2 0x22aa01fc00901a6 0xbc016812f821e))) (q (q (w 0x21e0bd8086833f 0x27c42498599033d 0x27643f4885b007e 0x1e7433080d30592) (w 0x82e004868b1076 0x157444386d505ad 0x1a2c41e8a9302fa 0x75401e428793e2)) (q (w 0xa1c07a80f90022 0x225400f872b0e36 0x1a2c4238719111a 0x43a008c24b0012) (w 0x120a143c02f005a 0x13bc143813d0746 0x5ec07c807f0aca 0xb24105853f0022))))) (q (q (q (q (w 0x1134330865908ae 0xeec06988451016 0x211c38c803f13e2 0x20ec3ce87e910b6) (w 0x4600489d90d16 0x2db44d78019116d 0x2f34149887b1cba 0x21cc45783a30592)) (q (w 0x16f42da813d0b32 0x164c00482c3005a 0x1e7442d803f13e2 0x133c266801114ce) (w 0x34c344809b090e 0x2334345883b0fd2 0x27c40cf89d90012 0x1fa43ce885b007e))) (q (q (w 0x2764466868b1076 0x92c0ec80268023 0x8a201fc0d30592 0x27477c88f31df6) (w 0x121c26684610022 0x2af404d89d90d12 0x233434588470e32 0x35fc41340118012)) (q (w 0x5ec00f824b02fa 0x2a4c26d8169112a 0x349a03fc68b107a 0x67e004813d86ba) (w 0x3dc5a78bfb0799 0xc543b28009189e 0x225400f872b0e36 0xdfc12c8b7c8417)))) (q (q (q (w 0x14009800f10ee 0x21cc01e8b2d05de 0x752002c02d0052 0x2444680050066) (w 0x1943bf872b0e36 0x21ca002c895003e 0x2c44ce81d505de 0x2e2400280f7013a)) (q (w 0x82c43d8ead022a 0x22dc19c819f1106 0xeec252889b00fe 0x1b40358067111a) (w 0x1c6455e883b0136 0x20f454188470f12 0x4444f80090d16 0x23cc0be888702c2))) (q (q (w 0x5ec0b4824b02e2 0x1644a89d9119a 0x3e9415d8401191d 0xac59682ef083a) (w 0x19c017802d0052 0x3e2308efb08b2 0x1a04250810f0361 0x3c43981d91156)) (q (w 0xb40158efb0552 0x584004806b005e 0x5c4479817d110e 0x227c22c846113b2) (w 0x76c72f88aa8067 0x3dc05780a10a9e 0x5a40bd802f005a 0x1344019887b113e)))))) (q (q (q (q (q (w 0x2a4c008824b0136 0xb240028689107a 0x20ec3ce88470e32 0x276446680090d16) (w 0xf40788a84807b 0x14268803310f6 0x1e7404d86890592 0x2a4c4238abd1076)) (q (w 0x44004868b107a 0x2ccc4554005919a 0xf601685b50067 0xb401482890401) (w 0x14076820e80ff 0xb45814005919a 0x16f401940a18052 0x227c0508873005a))) (q (q (w 0x27640be88870022 0xce002887b119a 0x14ac1b58419187d 0x2adc09140ed8186) (w 0x19c1b5814500ba 0x3c607680c300d6 0x6c431e85b30ff5 0xb401586690942)) (q (w 0x229c556806b005e 0x1164033805d0c26 0x50a087c0c3113e 0x3c423b810f1e4a) (w 0x21cc061806b07ee 0x20f454982a9001e 0x3b4008889f0d16 0x5c4479809b09a2)))) (q (q (q (w 0x23344ec817d110e 0xafa007c68902c2 0x14740a284e7191e 0x134422c80c3001e) (w 0x1443d82a90066 0x5f40b8888711e6 0x1a24017802b02c2 0x20f4549809b13b2)) (q (w 0x4444f88cd0d16 0x3e5a48c6e800b 0xbbc252802d0091 0x3c04e8bdf10e6) (w 0x224c00288470e32 0x4444f809b094a 0x1a2c41e8a930552 0x912007c9d9119a))) (q (q (w 0xd244f88f010cfa 0x24161802f06aa 0x1261008c6e8067 0x227c0078033135d) (w 0x58c443400f8022 0x30f411286691106 0x137c47988b70942 0x3c28e84790a36)) (q (w 0x1ac033802f0056 0x20f454989d900da 0x26c22c88cd0d16 0x22ba007c011113e) (w 0x14dc2168de30b52 0xb401586810942 0x11644ec806b005e 0x3b62dd87fa8067))))) (q (q (q (q (w 0x1a2c422880b0066 0x26c2528893000a 0x3e0078011113e 0x19f4019c3551175) (w 0x16dc3fd40f18012 0x378c29b84a10d02 0x1092087c02f0056 0x22bc49c87cf0c32)) (q (w 0x43c24686950a06 0x17ac1e986b70d7a 0x5cc4468895003e 0x3c2c59588728247) (w 0x140c45789390f9e 0x1af4087848d0d2a 0x225400f83d30d6e 0x5cc0168029111a))) (q (q (w 0x5a62e380b88287 0x27c40bdc67d0941 0xac2b08c5d0a6e 0x1a2c422880b005e) (w 0x318409181688363 0x2a4c55e89d9116e 0x1164422880b107a 0x1c64007887b1d12)) (q (w 0x1294449868b108e 0x2334008889f0136 0x19942504123800a 0x378c27785370d86) (w 0x5a6017802b17e6 0x1b44361866520bd 0x756035802f0056 0x2ed425088371105)))) (q (q (q (w 0x158447981210a6e 0x754277851b0a5a 0xbc0158169115e 0x2764036806b00ce) (w 0x21144058847157a 0x224c22c88cd0d16 0x4444f809b094a 0x72c6598bb882d3)) (q (w 0x21dc1fb88a70752 0x1874307861b0c2e 0x48c0b4810f115e 0x202c4238abd13b2) (w 0x14004868b108a 0x26c252889308b2 0x3c43d8011113e 0x48e4ee89ae821f))) (q (q (w 0x5a60048339065a 0x24e419a83290245 0x6c40a186b3041a 0x2ac4798169116e) (w 0x3a240878a73055a 0x1294449800f10f6 0x223444a801f08b2 0x1c6455e809b13b2)) (q (w 0x202c41e8a93108e 0x24466868b108a 0x3e0028011113e 0x241548d4110f5) (w 0x227a087c00b110e 0x4437588af007a 0x221c344809b09a2 0x2334007889b0016)))))))) (q (q (q (q (q (q (q (w 0xa45dd8466807b 0x11ba091ca83005e 0x19a41eb839114fe 0xac091844d0942) (w 0x43c541802f0052 0x211c55e883d1526 0x10c429b84ff0d16 0x22dc27f8e3b0aca)) (q (w 0x227c422880b007a 0x26c26880050022 0x1a2c007889b0d12 0x21ea002c9d9119a) (w 0x3c44d8005039e 0xd8c6094005919a 0x11a4439855d0cbe 0x1c6444688950142))) (q (q (w 0x1a2c423883d1506 0x29fc00588870012 0x2a4c4238abd021e 0xa44466868b107a) (w 0xa4c43d829d0cc2 0x3e4ec8009000a 0x3b201ecf2511e5 0xac22c84a10d02)) (q (w 0x1294449802f0a6e 0x1b4035800f1412 0x4444f809b00ce 0x11ac2528a08801f) (w 0x3dc01a80151126 0x286036806b00ce 0x2c4054803d1411 0xb14043854f0142)))) (q (q (q (w 0x27640078f2f06ca 0x1c6441d885b0136 0x202c41e8a83108e 0x227c466868b108a) (w 0xa74330865b0022 0x220c149887b053e 0x1b400480050536 0x1342007c06b00ce)) (q (w 0xa4404d86891b86 0x1aac008889f0cfa 0xa6c441800f13e2 0x19c0368009000a) (w 0x35e445b403d80d6 0x226c00588871a4e 0x26c4ec803d094a 0x4444f865b119a))) (q (q (w 0xb02002c005001e 0x3e00280c105e2 0x42400783750091 0xb4014802b05e2) (w 0x14060809b097e 0x4240d381a0801f 0x1ac03380290056 0xc8c44140118182)) (q (w 0x19c83c83491272 0xf6004806d00d6 0x126479832513b9 0xbd4439803d02ee) (w 0x211c3db80050022 0x3c4ec89af0d16 0x56c00440118012 0x140608f2d0143))))) (q (q (q (q (w 0x2a1a007c011001e 0x772008c02d0052 0x24400b82c9075e 0x1cf43b980bb000e) (w 0xbac0bf872d0e1a 0x6c1a8801116be 0x7c0f68a73055a 0x224c23080eb112a)) (q (w 0x2af43db8293097e 0x1e744d78353108e 0x26c00284a9113e 0x21ec345883b0fd2) (w 0x1e4ec8009001e 0x224c00385d310e5 0x1e002809b097e 0x223444a801f0ed5))) (q (q (w 0x7c2e988168023 0x1ae434a888d112a 0x26ac28386bd0022 0x6c41e8a9309f6) (w 0x2af414982ad14e6 0x5e004868b108e 0x6e443982fb1c51 0x1af40088939002e)) (q (w 0xb428384fb1356 0x1425f889313b2 0x1c41e8a930136 0x211c55e82ad0036) (w 0x21ec1498a730d16 0x31ba008c009001e 0x644417801785f6 0x29cc04e801111e6)))) (q (q (q (w 0x12fc161806b0052 0x21ec149809b000a 0x460038009001e 0x51402c811f07ed) (w 0x1c441a640918296 0xd740f188831586 0x14b423988bb028a 0x19c05f81910daa)) (q (w 0x2c6004806d00d6 0x146c5dc895d0751 0x264a051c0a307da 0x28e00480a3027a) (w 0x2a9c43982fb0405 0xa409280a310ee 0x26c00284bf005a 0x27400888b7000e))) (q (q (w 0x29cc3458847157a 0x24007887b0526 0x23cc19c80b0801f 0x1c00888b7001e) (w 0x6b44394007800a 0xa4015810905f6 0x3e47980050322 0x2d3c2778203043d)) (q (w 0x3c04e810518fa 0x226c002802d0052 0x1c04d88f30672 0x20f45418847157a) (w 0x2c8a007c0090d16 0x422008c02d0052 0xac43d88db05e2 0x3e82051c1910052)))))) (q (q (q (q (q (w 0x229c29789390c3e 0x21cc06c821f037e 0x26c2598339000e 0x211c55e809d169e) (w 0x2400280a30d16 0xa401581090406 0x2c60028191005a 0x2c205dcc911155)) (q (w 0x1404d84b3002e 0x14051800f113e 0x4e4187400f91e6 0x2844418bcb0436) (w 0x19c28f852f07ee 0x5e1a0806d00d6 0x1c441fb86151f55 0x52c02c80a11106))) (q (q (w 0x1ac0338341002e 0xd4462b401780da 0x21dc05382ad06a6 0xbd443d8293002e) (w 0x226c4468895003e 0x1a2c4238abd000e 0x42400489d9135e 0x5e00280290056)) (q (w 0x5c182833f0599 0x14014802b0212 0x241618689135e 0x3eac09a830e802f) (w 0x1661a086150436 0x47c36182370291 0x1db402c83f70a3e 0x1ac03383491106)))) (q (q (q (w 0x26bc000869f00da 0xd0400280170012 0x29c62b82ac80b3 0x220c4ce887b0526) (w 0x21dc1a4835106a6 0x7c00b810700b2 0x1ac033888d112a 0x226c002809b00da)) (q (w 0x211c55e88f3000e 0x3c4ec89af0d16 0x2af4120400f8012 0x236c004868b108e) (w 0x3e479800f000a 0x20fa00bc9d50941 0x1a2c003889b09fe 0xdbc5f7405993b2))) (q (q (w 0x1a542028e2115f6 0x1646bc81a90d7a 0x2a4c405835106a6 0x211c41e88450f6e) (w 0x225400f89af0d16 0x22dc27f8009111a 0x2764003889b001e 0x44785887280b3)) (q (w 0x1a5420289390f9e 0x6a435e82ad016a 0x7c00e8d79107e 0x2af4149888d112a) (w 0x2a0c5a68a93108e 0x13fc004868b107a 0x28c4ec800f116e 0x226c00288f300b2))))) (q (q (q (q (w 0x140435c400f800e 0x1c44d800f13b2 0x4432c8b208023 0x226c4ec800f0a02) (w 0x58400b4011800e 0xbc415d81090cd2 0x2dc226887b0666 0x2a0c5988467013a)) (q (w 0x1a2c640883d113e 0x214c4048011116e 0xbc014802b1596 0x27640078501000a) (w 0x2b5a008c0071136 0x202c33e84670782 0x20f4422889f1506 0x26bc000868b1902))) (q (q (w 0x14017802b0022 0x226c4ec800f0a02 0x5ec44f4011800e 0xbc015844d089e) (w 0x19f461284a0802f 0x166017802b003b 0xf402c83d70995 0x27408482f510e6)) (q (w 0x14dc218801708d2 0x2a0c4058ad70aca 0x20f4422887b0f6e 0x1a2c6208177108e) (w 0xac4d780010342 0x1ac033802f0052 0x494002809b0d12 0x226c4ec800f0a02)))) (q (q (q (w 0x460088391000e 0x441548fbb0009 0x2764345883d1526 0x30f40cf88b6800b) (w 0x276400780051dae 0x1a2c41e8a930022 0x144d3887a800b 0x243458847157a)) (q (w 0x16003889b001e 0xe0c003c6ed116d 0x14345883d1506 0x2747438006801f) (w 0xa401582f10212 0x3c4358005033a 0x1ef42e0839c801f 0x61437a8763115e))) (q (q (w 0x3dc1df807b002a 0x5b42358d0701ea 0x211c38c836d0ab2 0x1244002883d1506) (w 0x20ec3f4844f01a6 0x22ba008c0090d16 0x21cc2e780158dea 0x14008809d1692)) (q (w 0x3c47980a3119a 0x1a2c155883d1506 0x4655b8938801f 0xa40158d371731) (w 0x11146d6401790d6 0xfe428688af107e 0x7c262801711e6 0xbc014888d112a))))))) (q (q (q (q (q (q (w 0x5e005886b0012 0x26bc002868b1db6 0x229c2d8812e807b 0x224c017802d007a) (w 0x26bc002868b002e 0x84a01ec9f1001e 0xf4358800b08c2 0x27c201ec00f135e)) (q (w 0xf445b80050da6 0x118400789af051e 0x2419389dc801f 0x59453d8872807b) (w 0x1af41ca83931042 0x3b5c34a809d1902 0xfe45598e870a1a 0x223444a801f1ae2))) (q (q (w 0x6a454188470f6e 0x5c449883d1526 0x2c435803d116e 0x14004868b001e) (w 0x5e00780090092 0x264c45b8e9511e5 0xc6c1998331107a 0x3c00b88870d16)) (q (w 0x5e1ae8008801f 0x2a4c6b8813d116d 0xf6004868b107a 0x12bc0ce82f10221) (w 0x58a02cc0290056 0x3b5c2308125018e 0x19c036803d1106 0x3c44f805900d6)))) (q (q (q (w 0x18b405d403d800a 0xbc01686f5115e 0x1b2c314800f113e 0x156444a888d088e) (w 0xf441e8a83000a 0x14dc345883b10b6 0x17a437a864080b3 0x128433585ab1b76)) (q (w 0x224c2dd88ab0d02 0x179c02c84990956 0xb401588831dae 0x1b40358067005e) (w 0x23cc198800f113e 0x5c01e80050d8a 0x1b844f84017910e 0x221c002801700b3))) (q (q (w 0x27c42a8801c802f 0xcc444f802f0056 0x3cac5cf8008803b 0xcc400b809d003a) (w 0x3c443803d11e6 0xedc45d4017800a 0x21ac25784990aa2 0x3c44f80170016)) (q (w 0x14017802b08c2 0x11640789018801f 0x1ac0078a090946 0x5e002806700da) (w 0xd74441831b106d 0x39445d8017110e 0x128c80c84990cfa 0xbc015804f08b2))))) (q (q (q (q (w 0x3c50480050012 0x5e033806d00d6 0x16ac3fd8cfd0029 0x56017802d106e) (w 0x66477d883906d5 0x1ab409083f70a4a 0x1ac504866b09d6 0x1a1a00ec06700da)) (q (w 0x48422d86711dfe 0x18a400a801d1e4a 0x220c76b86cb0636 0xb0c45d835d0d26) (w 0x282400280090d12 0x19c036806b001e 0x1a2c41d885b002e 0x763708004802b))) (q (q (w 0xf60ce82f1022d 0x5600286e10029 0x241ae801d13e1 0x75c72e8c6e803b) (w 0x17f430188af114e 0x3c504802f005a 0x14033806d00d6 0x2742de80ce809f)) (q (w 0x223444a801f156e 0x1c6441d87e90f3a 0xf4466868b108e 0x1b4035800f1412) (w 0x227c004800500ce 0xb45968873002e 0x1adc02789390052 0x220c345883d1526)))) (q (q (q (w 0x1ac033806d003a 0x1ea4401404f91e6 0x554125854906d2 0x196c34984d70592) (w 0x1e742ac801d009e 0x2334069868b1076 0x1ac0078a09007a 0xa4002806700da)) (q (w 0x5400b889f0012 0x3c944414015910e 0x1ac0078a09002a 0x16200ac06700da) (w 0x14443801506ba 0x1444380070012 0x23cc0b78ef6800f 0xc9c352808f002b))) (q (q (w 0x1ac5568a08803b 0x3b5c00a806700da 0x5c44f80d30692 0x2434588470e32) (w 0x84200ac00f000e 0x21dc1a883cf06aa 0x22dc00a832306a6 0xd244418ed7003a)) (q (w 0x1564446801f01a6 0x1ac0078a09000a 0x5c44f806700da 0x211c38c883b0fd2) (w 0x1c345883d1526 0x1ac0e140158012 0x58483c8010802f 0x1edc014802b0216)))))) (q (q (q (q (q (w 0x21cc003868b108e 0x30400284bb0202 0x3c504801510d6 0x2774033806d00d6) (w 0x2e02003c009000e 0x221a007c0290056 0x241a4835d00b2 0x2cf2008c0051326)) (q (w 0x2ac504886b0976 0x19c014802b016e 0x5604e806d00d6 0x2bc200ec4bb001d) (w 0x17410d8dbb0cde 0x1214445841907ee 0x47c0a5806b00ce 0xc7c0cc8525028a))) (q (q (w 0xf604e801511e6 0x224c37a85cd115d 0x221c008803d096e 0x21ec002829314e6) (w 0x1f3a01ec009000e 0x22dc0d48e01035e 0x223444a88af16de 0x24e41d38bcd1136)) (q (w 0x17245538f0b114e 0x21bc08482fb10e6 0x226c6a080a710d6 0x23cc0cc831f007a) (w 0x29cc156809d002a 0xa4446801f0056 0x211c55e8293000a 0x21ec345883d1526)))) (q (q (q (w 0x221c0088009000e 0x12ec05f800e802b 0xc3c2f483f6801f 0x4a4337847f0a42) (w 0xb3c35588370626 0x314c19588b6807b 0x229c18c8129014a 0x11fc814866f0cce)) (q (w 0x2a4c1fb8521090a 0xf416786ab107a 0xa4015810b002e 0x2824055886b0976) (w 0x1ac4238abd134e 0xd544f8806700da 0x1a2c44a801f111a 0x544798a73013a))) (q (q (w 0x24003887b0526 0x222027c0050022 0x17a42f28639047e 0x2d7c12c835513e2) (w 0x282425d810b02c2 0x1a2c4238abd134e 0x274002806d00d6 0x2ac43580290056)) (q (w 0x21ec479829314e6 0x16c0048015000e 0x16e033804f07de 0x11fc10d8523068d) (w 0x4a433486670632 0x5c01e804f00b6 0x21ac35584bb0216 0x27405589f11412))))) (q (q (q (q (w 0x23cc5398355134e 0x1ac03380290056 0x2af4149800500da 0x1c43d868b108e) (w 0x541b680110012 0x224c2df8872802f 0x2bc418384b703fa 0xb0c0168029001e)) (q (w 0x21bc170403d8012 0xf444d804f9a82 0x143448b5f04b2 0x5c092801506da) (w 0x1a2c4238abd013a 0x1c43d829314e6 0x13c002403d8012 0x211c55e8017024a))) (q (q (w 0xa4c539809d0d16 0x13e004800710f6 0xd4c0bc835107c9 0x13c504800f119a) (w 0x225400f82ad007a 0x1b40358067111a 0x20ec3ce8293000a 0x21ec3458847157a)) (q (w 0x5c00a8009000e 0x1242027c667007b 0x233406982c90b32 0xf4226845f001e) (w 0x1fa43ce8293000a 0x1c43d868b1076 0x1fec1fa80170012 0x121c017802d0c7a)))) (q (q (q (w 0x3504257886a801f 0x11442a8889b0932 0x1fec027800f113e 0xbc016802b0c7a) (w 0x1a2c4238abd000a 0xcc004800710f6 0x21ca007c0150012 0x1cc0fe80d301e6)) (q (w 0x2d7c466830704b2 0xa401581610326 0x1a24161806d005a 0x27c414982ad06da) (w 0x211c55e801706aa 0x54002883b0f3a 0x24003887b0d16 0xf619480908067))) (q (q (w 0x2d4435801d1411 0x225400f88b70032 0x1b40358067111a 0xa4c43b8aa70586) (w 0xcc01e86d30012 0xd5404e801b13e2 0x3c1e38a73055a 0x2a4c0088015002e)) (q (w 0x1a2c423883d157a 0x14003887b0526 0xc0410140058012 0x1fc4d7808d10d6) (w 0x22cc016802903da 0x2c4664007800a 0x4644d84c9001f 0x38c200ace311155))))))))) (q (q (q (q (q (q (q (q (w 0x14459802f005a 0xb42df8014802f 0x5600288b3005e 0x1c4d780371175) (w 0x3a5a003c00500fe 0x12f4466889b0016 0x224c2218c6d0992 0x190c0038873002a)) (q (w 0x2e2003c0051166 0xb42d287fb0b5a 0x1b41f78641005e 0x22cc36d8007115e) (w 0x65c49c401b800a 0xce36689f0803b 0xf6201ec00705b5 0x2c50483a1097a))) (q (q (w 0x1ac033802f0052 0x13e00288b300da 0x13c43584c908b9 0x112c00288b3135e) (w 0x26bc01b89f1007a 0x1e00380050036 0x80a01ec2ed1165 0xa400288b305fa)) (q (w 0x16e439804f805a 0xa421484bd0021 0x144598067005e 0xdc04689f08023) (w 0xc040a0405d800a 0x21ac039c0051166 0x6c03dc9af00ba 0x224a003c00710e6)))) (q (q (q (w 0x13241ea401b802a 0x14459802f0052 0x6c0038413082e 0x6e435807310e6) (w 0x16a039c01510e5 0x5e00b87fb0b7e 0x5c4d7801500b9 0xf5c44940158036)) (q (w 0x105c0178029002a 0xee2003c0070826 0x18ec3fd40158b26 0x16e2c98a608037) (w 0x1fea02ec5a10ff5 0x16943fd407f8b46 0x23e33a87fa8113 0x1fea048c6810ff5))) (q (q (w 0xecc3fd409b8cf6 0x28e2cf87fa8143 0x1fea052c1e10ff5 0x7943fd40b196c2) (w 0x2e662287fa816b 0x1fea05dc2570ff5 0x2b8c3fd40cf9762 0x39662f87fa81b3)) (q (w 0x1fea076c5931eb5 0x18f43fd40f19faa 0x40683087fa81e7 0x1fea082cb8f0ff5) (w 0x29b43fd4107998a 0xc601887fa821f 0x95208bc39f0ff5 0x164c049411f8b26))))) (q (q (q (q (w 0x48e00288b28127 0xf6002803d135d 0xf2094c2a51eed 0x4201ec1230de6) (w 0x1401b89f10dae 0x1172097c03d0246 0x7bc4664135807a 0x4d425884c91002)) (q (w 0x1b9c37889f1001a 0x7c09789af0db6 0x48c004888d112a 0x1ac504803d13b2) (w 0x3ca097c06700da 0x12d41cd83f70b72 0x1c017802d0056 0x1401b867313e2))) (q (q (w 0x26bc00588cd0246 0xb60b084dc800f 0x2764014802b0216 0x7ca079c9af007a) (w 0x7c04e84690fc6 0x26bc004888d112a 0x3401e89d909fe 0x1a3401681088013)) (q (w 0x2004227800901e6 0x279427f8269000e 0x233436786d7001a 0x26bc01b800b13e2) (w 0x282409789c9002e 0x1ac03380290056 0x2764091800500da 0x222003c917007a)))) (q (q (q (w 0xdc4f840098c52 0x1b5c00889ae802f 0x272401e89f10db6 0x10a2008c12300e6) (w 0x19c01780290de2 0x48c03989c9097a 0xdc4d7803d000e 0x1ea002c0050022)) (q (w 0x14027800503da 0x196c33086ba800b 0x2a6c4298e7c800f 0x1c159879914ee) (w 0x3f72003c50d016e 0x156474e84ef11a2 0xe3c2518e6d13e2 0x2a12008c005071a))) (q (q (w 0x40dc567401f8156 0xa6002809d0156 0x1eac31f838102a5 0x1c6455e86b10052) (w 0x2c44d868b108e 0x17344e4402b935e 0x276437484b713ca 0xe3c81b8e9d0056)) (q (w 0x1ac44d7800b1136 0x2ad406d402b800a 0xac21f89f1005b 0xe3c3d5863f0702) (w 0x26bc005889b0052 0x32bc00286b112b2 0x26bc005889b0052 0x1b54014c9590d62)))))) (q (q (q (q (q (w 0x19fc0a7402b850a 0xf61a48f04805f 0x1b544d7802f1992 0x144c9869f0056) (w 0x12ec468813a8057 0x16ec4f4404f8ab2 0xf601e80c480cf 0x1ae25c8a7313d1)) (q (w 0x14940618e9d12b2 0xa4404e838f007a 0x23344d7800b1136 0x1ac74e403d800a) (w 0x3b5c4ac80c50a4a 0x26bc005889b007a 0x23341c7829100b2 0xb201ec005013a))) (q (q (w 0x25644c9809d071e 0x2c44d80050186 0x14133402d919a 0x20040698bd080b3) (w 0x332455a867d12ee 0x27a401688f302de 0xe3c4c98f0100b2 0x233401e809d13e2)) (q (w 0xd3c4f8402d800a 0xd247828cc90d3e 0xe3c01487091326 0x1fca02cc00506da) (w 0x12dc2c789c90b8e 0x2b3c04e815313b2 0x17ac62e84ef0276 0xe2c1f883f31756)))) (q (q (q (w 0xfac3d5863f0702 0x1c6455e800b1136 0x1441e8a93108e 0x272401d8a6e80d7) (w 0x1f425b822707ce 0x3ec4ec824701a2 0x8947c184fb01ea 0x27477d88f302de)) (q (w 0x13bc2048e9d159e 0x18fc1c08c5d1756 0x2c44d838f0f56 0x2a4c42387190f6e) (w 0x140358959107a 0x30c63d8ace80d7 0x444ec822511e6 0x1ac400800b1136))) (q (q (w 0x2762008c005001a 0x13bc15c8acf0816 0x2004008895918ba 0x18fc1c0838b00d6) (w 0x2af4005889b0f56 0x1400688470e32 0x41e46d383168023 0x45448b87250256)) (q (w 0x3ab44bb8adf0e5a 0x91c1aa835900fa 0xd3c1b880fb1326 0x27477d88f302de) (w 0x1eac31f84ef159e 0xa43af87190f6e 0x141b6800b1136 0x264c08a8eac80d7))))) (q (q (q (q (w 0x23cc0b7834f025a 0x1d7c005809d1df6 0x264c61b897680db 0x2b1c1a783551002) (w 0x1b456788d102fa 0x202c423838f00d6 0x2c44d8029108a 0x46002836d0022)) (q (w 0x27644798ef91001 0xb477d867d12ee 0xc2c3848ab5013a 0x3ac1c7802b159e) (w 0x14005889b13e2 0x16601780588057 0x3d404b84d90236 0x1d4c7ed875f025a))) (q (q (w 0x91c2b280850e5a 0x27c40aa863f06e2 0x211440585610f6e 0xac468817d09de) (w 0x1c64008836d0052 0x1eac005889b108e 0xa402c82608057 0xac345402986da)) (q (w 0xa64f88029013a 0xb240ec8ab70031 0x26c40080d3172a 0x3476b8cc90cfa) (w 0x226c56784ef1e02 0xe3c55a89770016 0x3fea00cc0051326 0x163c3f986030b92)))) (q (q (q (w 0x2bc34a86970bd6 0x30540b986b90d7a 0x2a4c00c89591e82 0x211c41e879d157a) (w 0x13bc4bb868b1076 0xe041c58acf156a 0x226c1c787ab0c7e 0xa400689f10016)) (q (w 0x3c8a00cc0051326 0xab41458697037a 0x39cc5ca86b90d7a 0x2762015ce7902e6) (w 0x27454c8153005a 0x3ac3d5863f0702 0x211c55e8719159e 0x2c44d868b0022))) (q (q (w 0x264a02cc00509de 0x3774184406b956a 0x1d2c55a80f512ee 0x5f41818f411326) (w 0x314277852513b2 0xe34240813b013a 0xfac1c583f107e6 0x19cc15580eb071e)) (q (w 0x27c4005889b13d2 0x3a2a036c005006e 0x18c6f240738e6e 0x2fcc12e80d308fa) (w 0x3e4c04f80f90ac2 0x1d2c4038d5b1ca2 0x2ac01d817d0f5e 0x70435e406380e6))))))) (q (q (q (q (q (q (w 0x18c5388a930056 0x1eac31f83810716 0x1ac401b89f10042 0x129c40084bd1392) (w 0x226c03684b913b2 0xae00289e90016 0x30c44bb829500d5 0x13bc567809d0316)) (q (w 0x20040be803b0056 0x12f425389d91392 0x27c4010806d0972 0x226c1c789e9006e) (w 0xae00286b10016 0x2d6c00c403b80b2 0x2e9c41e809d1526 0xec015868b0022))) (q (q (w 0x46008868a8057 0x226c56790270031 0x6600280110016 0x24e45ea82b70479) (w 0x17ac31b82d905a6 0x1a641a486b712ee 0xb401787350616 0x85403e80c9007a)) (q (w 0x3d44ec8259048e 0x89427d837101f6 0x27477d88f302de 0x1edc38c8a930032) (w 0xe041f98847107a 0x2c07587ab0c7e 0x444f8802b12b2 0x272200cc68b000a)))) (q (q (q (w 0x12f404e87191d16 0x30f409d8acf10b2 0x1b6447989d90a6a 0xfcc0e880411e02) (w 0x256435883eb07e2 0x19cc005889b0056 0x6401b89f113d2 0xd24016402f800a)) (q (w 0x3a742408efb0a6a 0x1ac41f5838b07e2 0x6401b802b12b2 0xe3c075800b1136) (w 0x4002015c00512ee 0xac25e89c90b7e 0x1ac44f8802103da 0x226c00c89e9006e))) (q (q (w 0x84017838d0016 0x64358803713e2 0x1a2401b8ffc8033 0xa2010c019001a) (w 0x3401089e90022 0x15ec80440118032 0x13c44d804d0132 0xfac1c583f107e6)) (q (w 0x4446686c50002 0x370200cc00506da 0x129424b40218156 0x15040a685608053) (w 0xb60118bac8057 0x319a017c50718cd 0x1440c403b89fe 0x1060028278807b))))) (q (q (q (q (w 0x9ca027c00507e1 0x141f54059800a 0x1ae002838e80c7 0xe2a036c00507e5) (w 0x141404073800a 0x1f60028cc880f7 0x2d2042c00504ed 0x140374097800a)) (q (w 0x2660028e9c80df 0x63204fc00504e9 0x1456740b5800a 0x22e002808a818b) (w 0x3fa2068c0051685 0x1416540db800a 0xeb42ce8088800b 0x42629e813081e7))) (q (q (w 0xdfc189811d013d 0x2c625280b0813f 0x4a2046c1ed0119 0x2c42085c9930636) (w 0x10441ee411585f2 0x2a4c739411b882a 0x48e423883d157a 0x25a094c1050a8d)) (q (w 0xcc460040978336 0x1cc240412b85de 0x4be3398bec825b 0x4c613e82710079) (w 0x26ba09ac4ef0189 0x409cc8cd0022 0x396c79783668003 0x4c10a802d0a7a)))) (q (q (q (w 0xad4542865b052e 0x2ac0b88a7301f6 0x20ec42d8021176a 0x5cc422880b0e32) (w 0x4e3458847157a 0x26ba010c04f2051 0x1ac04c402d802e 0x1b94000409989de)) (q (w 0x38e209dc6cf0dce 0x1ba4000413d8142 0x1bb44ec40018da2 0x50e37989d88283) (w 0x27620a4c4bb13b1 0x15642aa414b888a 0x54e2ac842c829f 0x133a0aac5590df9))) (q (q (w 0x156429841638ab2 0x5a62ac853282cb 0x6820b6c5590a69 0x1564265416f8ab2) (w 0x5e62ac86f682e7 0x20bdc5590df5 0x91c09b40018dd6 0x19a403680ba826f)) (q (w 0x2ee375833317ee 0xa20c2c0730909 0x2f400740298142 0x14f467e400f935e) (w 0x2f600c89ae8143 0x93a0c5c037135d 0x32e403f418d8dce 0x64e7b18a2480ff)))))) (q (q (q (q (q (w 0x2ef20cbc7ab155d 0x1eac38641998f56 0x6763d587ce8337 0x1920cfc7ab0e55) (w 0x1eac39640658f56 0x69e3d587348343 0x1c2a0d6c7ab0fa5 0x1eac38141b18f56)) (q (w 0x6fe3d583e88373 0x34d20e0c7ab15f5 0x1eac71041c38f56 0x7463d58760839f) (w 0x26820c0c7ab0301 0x1eac6e841d58f56 0x7663d58d6683af 0x38120edc7ab1ae5))) (q (q (w 0x1eac31b41dd8f56 0x3be3d580ee83c3 0x17a0f1c7ab19bd 0x1eac0f8405f8f56) (w 0x7be3d5845283cb 0x2eba009c7ab0025 0x9ac07441f196f2 0x24422c802881d3)) (q (w 0x7ce77d80c68053 0x3c4a0feca8f0079 0x29c0ff41e183c2 0xa8c65c82d083ff) (w 0x52e0a583dc8403 0x3b92101c6030d79 0x1952105cbc11f6e 0x40aa40a38146)))) (q (q (q (w 0x196c5b88c1682ab 0x83627f80b3181e 0x83e1718cb9022d 0x22040c53d0101) (w 0x157a004cd9503a6 0x1e42b142118106 0x74c079421380ea 0x86e068896481e7)) (q (w 0x2ec45f8b111239 0x233205dc9af0666 0x12fc089421f8182 0x1bac4b44225808a) (w 0x256c2568964844f 0x8a64af88c3121a 0x264c4f08b191385 0x8a62dd85af0452))) (q (q (w 0x8de1938333131d 0x232211ec0d11245 0x3e2a11fc2ef161a 0x266c463898f046e) (w 0x255211bc9531222 0x1bac4f24227844e 0x9061aa85b5135e 0x9164c786eb1349)) (q (w 0x91e32b859b1b29 0x1fa429e865d0916 0xb14247424b90b6 0xeb4004424f8cc2) (w 0x123c24982c90cb2 0x1e743f4885b049e 0x14f4069868b1076 0x14542b040098482))))) (q (q (q (q (w 0x5d428a42558302 0x18ca12bc55f0ac6 0x14140c0425d8bb2 0x27b4130cfdf0abe) (w 0x26ea133c62b0c5e 0x34742c48cb50dd6 0x158c03a822f04d7 0x2042e785c906aa)) (q (w 0x172413542718a7a 0x9ce117826b8b9e 0x74c1638dcb0111 0x9c403c82728113) (w 0xd546f985e10bb2 0x1b1c2e78487208e 0x1e629e80810482 0x9ac13981b7042d))) (q (q (w 0x208c204877b036f 0x10dc31980750abe 0xd5403c83e31fbe 0x7ec2e7836306ba) (w 0x20412086290112 0x1efa03cc53d1cb6 0xec40d585df0af2 0x6ae3f4848b1562)) (q (w 0x7ec0d5845500f1 0x90431486c70112 0x211c3bc878910b6 0x172441d87e9049e) (w 0x14f472d80810ba6 0x1e634588451016 0x1d42af8409036d 0x1dec0d68fdf086e)))) (q (q (q (w 0xb1c1d881fb0f7e 0x1a7434d848f0916 0x396c03c8d950cb2 0xd741aa853d0102) (w 0x1e2442d824106c6 0x211440588470ef2 0x1a2c41d87e9208e 0x9ca03cc5d3090e)) (q (w 0x8c413541ab83ee 0x157c2b181270356 0xf8c2f082550882 0x19646ca863304ba) (w 0x1f5c4148dd718a2 0x19401380d70f8e 0x174c03c81c3033e 0x1e2440590bf0b9e))) (q (q (w 0x211c42287e910b6 0xd5429e868b1076 0x904358836306ca 0x11c11340798012) (w 0x1e2c1374047846e 0x11a093c081033e 0x13bc1158efd055a 0x1e2455e800906ba)) (q (w 0x113c2f088470bb2 0x93c41e85df0e72 0x42fc31581270d8e 0x202c29e883b0fd2) (w 0xd8c03c868b108a 0x2ea023c35506ca 0x171c1da823d047e 0xab422082270776)))))))) (q (q (w 0x157c041819f0fae 0x1ce422780470ac2 0x1b141f185df0c56 0xd8c1b28355090e) (w 0x20f403c80090482 0x21144058847157a 0x20ec3f4824f217e 0x11e363853d0d16)) (q (w 0x379a041c2110ac1 0x20943e084270876 0x161205dc82b034e 0x95c32e84090806) (w 0xec46eb848b18a2 0x204c41d87e90baa 0x21144058083107a 0x357)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072817),(1,58033051464416525168123929),(2,9334894772295564501136),(3,4612172453919945162781),(4,76469244108608904590975001),(5,5704785945),(6,2064508),(7,864790644794761301),(8,532505),(9,2576165630472155589999828805033990),(10,14362927207),(11,17046634561),(12,16979583041),(13,140203907735654),(14,1121502422235496492),(15,1387138925356883993),(16,128658230124741),(19,3763460089245669244944),(20,999917329072070758),(21,1585336894333091871),(22,17047224440),(23,563016481123344413),(24,1121506820281802854),(25,1126035162746568830),(27,8523808833),(29,563016481123344469),(30,11678236816),(31,51509349584585833890109376881471201296),(32,132504104607902),(33,8892303531561723437201),(35,5131764103067952806313867289747492),(36,851279839737864220),(37,188030850342919),(38,1026937271796375576),(39,219),(40,1135007169977524283),(41,1121513417351774361),(42,900819989153226806),(43,1387164214124453908),(44,7121285486199130292377),(45,131956697145447),(46,135255903748198),(47,14611532742961547198509),(49,205),(50,1823983139865886726),(51,16643842121),(53,211),(54,235),(55,106114550341789),(57,197),(59,572025880273788973),(60,76469244108608904590975017),(61,106114751766686),(62,16779231410),(63,1108016362499154022),(64,12987079838376353210385),(65,1585320401457348625),(66,132503030800542),(67,106395802739669487302393873),(68,103371938686648725061165095),(69,828757450534731934),(70,1148510821765619737),(71,16712130662),(72,16577650790),(73,76471494908671307762016359),(74,120409073868828),(75,7121267469051036377190),(76,14497259613),(77,17114783846),(79,5071080302594495195704261780701341),(80,115457101795693092269727831),(81,72846488431842334396964966),(82,96218610196582),(83,169330495365139),(88,7933059333877948137574),(90,106114550341785),(92,136903694680166),(93,4092652268653505819792604688540729884444704774),(94,16980115583),(98,14765695124),(102,103916399665180),(103,130856313757798),(104,229),(106,465523227511552005697698957750849952071684),(107,6936836652629852366313405983080464),(108,9372067517708432359526),(109,120960776331477),(110,1134976931596001365),(113,13422764133),(114,968384433085554790),(115,544987237797503046),(116,544758907138968248728580948104),(118,131956697530471),(119,20771641845881669661955149949542014982),(120,1121513416546263142),(121,130849333370919),(127,16106971209),(128,824251650810232934),(129,972895729294319769),(130,100617327812710),(131,1121496923871846502),(132,4686035998007800078361),(133,136902151151674),(134,65288783476248604570755222),(135,6752301057431114416230),(138,1121513417821560985),(139,842274297670320230),(140,124826276857168573565165590),(141,995414278663643272),(143,131957435752551),(145,1697925785773842477),(147,479138676390984504369020227017726731993094),(148,100616656592998),(149,7859182269646100570269),(150,118761551708308),(151,1121506819476496510),(152,97318390276254),(154,14295400541),(155,911225422852338113376204398639),(156,1573016),(157,2072825),(158,75263565330339594996220006),(160,16980123744),(161,16711688288),(164,119311307055200),(165,8892303531561588949088),(167,1004422578033639521),(168,7084401007450525270044),(169,1144036915529629793),(170,1144053410217590881),(172,7969822189595405746312),(173,12885385271),(177,9150562459340244189281),(178,9298154428528259072097),(179,9298118379386583351354),(180,8154442781860312612961),(182,9298154428527721807969),(183,7084274890716363227233),(185,9150562459341049888865),(188,1144052860462170209),(189,1144052859924906081),(192,158470228893074475671022075910),(194,120960776315028),(197,12885942392),(198,1139547609149997109),(201,9150539907251877355541),(203,21762362033678585266511876),(204,38083303383393039970074630),(205,1783450743219552262),(206,1783483732595408962),(207,1751925545827958790),(208,1765436344710070278),(209,106115556941868),(211,1841997538375368710),(212,208915598630997),(213,2311272691398849032643434836405683000953899279298580480017),(214,1769972933713297474),(215,1711436585461522509),(216,1806001730732261442),(218,7895769480577828954132),(220,1751958535203815490),(223,1824016129241743426),(224,262470491963644309505084358662),(225,1765480876608716806),(226,15200689142615601750066),(230,119989614136321549866778630),(231,53171270007002193249724695823788670982),(232,237698391407338813264566026246),(234,15089873537195483340806),(235,314473947251642101741538902022),(236,4237577169921632248848063414657918930960883718),(237,53171270007002193249724695823788646406),(238,314468809833462620625152638982),(240,1010273924621856611163716468781),(241,277330608654923735874344075280),(242,103064136238452171058913286),(243,983017480915911197966488092676),(244,100617462030438),(245,100067236438119),(247,123324453689205225219964973),(248,66524413337636),(249,954862637006626900),(250,6085386449600359341903236829511696),(252,1387155418031431685),(254,6789194548328386511001),(255,119997251173943606440730630),(256,9076626847213997596774),(257,1711436584656273453),(261,41542289838854104643231835454518378653),(262,37782916796572979628900377),(263,869297544702009446),(265,1585320401456734221),(266,153933708468244),(269,12080414772),(270,869294245227429932),(271,117110136283160),(273,277332120255001184419984195630),(274,64382716314351885700243604),(276,269534209360604719603322867587681551187992),(284,100617462030484),(288,1139480532834115639),(289,842274297536028825),(290,1139512967822835770),(291,115457101710117002365558855),(293,15237582618668259090519),(295,1540282755446136883),(296,75264044941181911750221977),(299,58493090400116818851368263236968874001),(303,106113677860892),(304,479133691420874845085116504624684601573382),(307,263409273015714166778943459458369821922297458475532294),(310,1135037413527871660),(325,11363649242107861999621),(326,1121506819946389657),(327,116556756066369),(332,4464535452037144829977),(336,12581251468755078930464),(350,1144030863786180673),(390,7859155248046590361624),(391,103366643761306),(411,9335178527112722653357),(414,139100905971756),(448,67),(454,199),(459,37783101282031964330000416),(472,179227241021511),(478,7140254960792178717257078313394245),(482,455613016590917505982405189669),(485,84628386433217749590450201),(493,12618144956902162350102),(495,626473225859542488353142571036),(496,9408960992109137420441),(510,70730610029136197289484436),(518,103371053152847998973567001),(528,136903493476536),(531,18445188629502782599727253331441336326),(533,106115020071065),(535,828762948696875110),(544,12396716465226405969936),(562,9187383865151862284436),(568,6936836652629852321263114380296208),(573,959370087072440477),(589,1121514518205702313),(608,1540282755446358047),(609,1387164214258737197),(611,15301746761),(621,1711436584387780667),(624,9076793500193768792262),(625,995415926790119602),(630,1126003273486491818),(649,16577388646),(674,8892235968219786322073),(675,824256599686324326),(697,106390158108042179981795401),(700,14499618279578013556770),(793,13503521126143666995246),(794,13503584176538450182190),(825,16712130686),(848,1080973873812135988),(892,959367338091946137),(898,14499438098204019703812),(905,3121273),(908,3547417),(910,15384998935372285378580),(911,14647039075689861029892),(914,3219725),(924,1878068121400131634),(936,1711436586065731685),(947,3481969),(948,3514697),(963,3481901),(964,3547437),(969,37782510914142569163333649),(970,4612235504314862706717),(974,3383607),(987,3547457),(992,3252551),(993,1080973872201523228),(995,3219805),(996,3219821),(997,905329639786094745),(1000,532372554500314458727791304864),(1009,3449173),(1010,187475122028636),(1012,3383639),(1014,314466089824205014044938313753),(1015,3252585),(1017,1867876),(1024,1753174),(1029,3514721),(1033,3416421),(1034,3481957),(1049,4612235511464171552818),(1051,135802304028826),(1064,7121289984300931088537),(1069,3383679),(1101,1736788),(1126,1245208),(1145,1277980),(1163,1376296),(1180,1409068),(1196,1474612),(1211,1490998),(1225,1523770),(1235,1387155418165714973),(1239,1572928),(1252,1638472),(1262,12482781239),(1264,139100771778741),(1266,1966192),(1268,2031736),(1272,2080894),(1336,3416373),(1338,208915598770235),(1339,3449141),(1345,3416405),(1346,169328482099220),(1353,3416445),(1356,169328750534676),(1359,1387164214258737193),(1362,4612140932570844381229),(1368,1860053722890649650),(1374,3547445),(1378,11806425149668885504025),(1384,103366375415977),(1385,1121531561441165465),(1387,12986944728738130567197),(1388,136903694934200),(1389,116010826244244),(1392,1121499673456222356),(1403,136901480063124),(1410,136903761535060),(1411,833265447134494760),(1412,977365239832690760),(1414,833265447134036008),(1415,37783433354953238614933524),(1417,129757741752521),(1422,16980418733),(1426,15369674953),(1436,1711436585125978141),(1440,1697910392007295008),(1447,1387138925356941332),(1455,66524815949856),(1459,2398315446753187594260),(1464,1535756613347213332),(1465,968380035307593881),(1467,210565000568940),(1471,1860125193092489266),(1474,1139516266358014016),(1475,1387141124380196884),(1478,1121498023382646808),(1480,9076622340864785719440),(1487,12483289143),(1492,169882936098924),(1493,208915733127276),(1495,169328750534692),(1504,1126003273486491802),(1507,170427993702407),(1520,968375087236792473),(1521,102762421346442267177754644),(1522,102762421346442267177951261),(1524,846777897163399252),(1526,1121531560635736217),(1529,12987016787981905764384),(1532,12618036868861838139465),(1536,7859159753297432559773),(1537,7859159753297432559769),(1542,32154452271064085514196671098464081357266514739206),(1544,11363649243207575085076),(1546,169328482099236),(1553,968384433085554841),(1555,7969952814327913685140),(1556,4612235510914080219156),(1558,1396146124611698710),(1564,99516071190556),(1565,1711437685778554909),(1571,846777897163366428),(1572,1121499673456353428),(1576,1540284404982276166),(1581,68727665008732),(1582,69827377963100),(1584,66524010659876),(1586,905324691513983129),(1589,544987237797502998),(1596,9076640358562769789097),(1598,1531274456680013844),(1600,544986138285875268),(1605,208915733127260),(1606,1139514622123278364),(1615,209460522156052),(1617,3137657),(1620,7084310916763327463488),(1621,572025880273846364),(1622,68727597793339),(1624,1148555360443678815),(1627,7121289989798959063200),(1628,100616656707686),(1631,12617996332616766644249),(1633,93393098625440303915671572),(1635,136903627710648),(1642,4686036000204541804589),(1658,2398315447853504561184),(1659,1139539913710731452),(1660,106115154485421),(1669,139101173956720),(1673,12987016787982040080461),(1682,869298094457921684),(1693,229263543345244),(1702,170436516528135),(1705,117110136283164),(1713,16174817376),(1714,12986944728737324965905),(1722,17114734688),(1727,572025880273756245),(1735,169882935853115),(1736,4612122914324446879769),(1737,4612235516959112183844),(1738,14093884496544365551703),(1739,7121294495048188510236),(1740,4612172457769041264672),(1754,128654404575399),(1759,8412688192243150422164),(1762,828761848849604761),(1766,101167216934956),(1771,1540282755446382662),(1772,1540282755714834454),(1783,119989097704049228950732823),(1784,9187586552426478887065),(1785,63473212966840620113051787593081520194),(1786,12544222867120810532893),(1791,1121531561441304760),(1792,208915598811243),(1796,1603406818917769252),(1800,972894631594459229),(1809,7139886082166854862425599756697687),(1811,4612231007312170688537),(1819,75263565330344543872532632),(1825,959369537316626589),(1827,136903627808952),(1833,208915598762029),(1836,111225861386506745001148464),(1837,1585320401456734217),(1847,572025878663061589),(1850,118211795673241),(1852,208915598762085),(1855,1720444884026638419),(1858,954846687443263509),(1864,103915996815404),(1868,136902150701168),(1869,13422764135),(1872,136897520074816),(1884,17114800224),(1886,102816686710932),(1887,75263454514756167123238956),(1889,16711688318),(1893,1720444885033402462),(1899,12148170810),(1900,103366442524730),(1906,6789226075724600008856),(1908,13577312605488510410769),(1910,563003285439946777),(1916,84628386433217747979804692),(1922,12148170806),(1927,10330505466592283009046),(1930,1711436584656314445),(1943,1720444884831944751),(1951,846779546632364180),(1963,131956697792553),(1976,37782916796572980434305056),(1980,8117414157133011845148),(1985,544971292261195801),(1987,106115422920873),(1991,572025880273756189),(1998,117108257234972),(2010,7121289990348714778777),(2012,7859182273494592667801),(2024,1441214009675620369),(2028,76473782453557429707505708),(2029,139103053717532),(2031,1585320401457225760),(2038,1261096408027676692),(2041,9187586551327168585897),(2043,75264709028462819206832230),(2046,16980582526),(2049,16845856894),(2057,1121522215726776504),(2071,125357748330537),(2072,1387210943368503321),(2083,1540348728828502083),(2089,9187446923792512253976),(2101,119311441272952),(2106,954832948380311639),(2133,1697908742404325398),(2134,125357748953229),(2143,188022797295623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31441e8840304ad 0x1da441d87e91bae 0x211440580831cb6 0x1a946468fd8836f) (w 0x8b4204860883ef 0x2ac42bc81b303ee 0x6ac2e381b70912 0x2ec2b18175048a)) (q (w 0x69c109808309de 0x1f043f787c90f8e 0x18cc41288231056 0x211c3c486b1024e) (w 0x121c82388451016 0x14f441d87e9217e 0x49e10c89388177 0x163528311000a))) (q (q (w 0x19a402ec38d00b9 0x8b464683df000a 0x1a9412088470f12 0xa94156821a800b) (w 0x8243528c8d0622 0x1e2455e80050466 0x191432485c1108e 0x84c038855f09de)) (q (w 0x2ec323856302ea 0x18a404482c9008e 0x1fa412786c70f3a 0xd8c12080791076) (w 0x14f41aa835d06ca 0x264c34588451016 0x3144133400586ba 0x2ec2e68005004e)))) (q (q (q (w 0x1b1c04482c9008e 0xd941ae83550c52 0x1e4004824106c6 0x411c422880b0f3a) (w 0x1fa412790bf090e 0x1629e868b1076 0x9c0eb83c304c1 0x2ee11981f6808f)) (q (w 0x2ea0bac4ef0812 0x5d40dc881d0c12 0x35942e385cd048a 0x20c27782130d62) (w 0x16140ba82448177 0x100c20485051dd2 0xec43df81ad1fbe 0x20410980830176))) (q (q (w 0x1a7434d848b008e 0x146ca86570cb2 0x202c3b39047217e 0x1fa442d87891026) (w 0x211c41e88451086 0x14f4243868b1076 0xd8c1b2835d06aa 0x22fa002c0090482)) (q (w 0x278458688c905de 0x6ec06a40479326 0x230446980bb8392 0x233c46c8b1d164a) (w 0x1bac46e85cd0b82 0x5d685f88c91186 0x2c9449a80bb1369 0x17044d889bb163a))))) (q (q (q (q (w 0xbec0aa40bb8b9a 0x39640d641558d12 0x13c4040843d0f7e 0x344c64080d70762) (w 0xd8c29e844f01ce 0x210c3b388451016 0x1a2c41d87e9208e 0x8444d4081890e)) (q (w 0xe442f586110102 0x1734120858d0b12 0x12fc06a8a1e8043 0x32408881c90376) (w 0x9ec61680b5128a 0x31943e581d3014a 0x844b289fb008a 0x42fc3ce85cd0b82))) (q (q (w 0x11c0ba891702aa 0x411c004807906ba 0x1a2c41d87e9090e 0x14f41aa8241000a) (w 0x8637589e50d8a 0x2e142e38ca90789 0x55401089550176 0x9043628175122e)) (q (w 0x1fa485f8487208e 0x11c29e868b1076 0x2403c8355000a 0xef406b400586ba) (w 0x26041844f08ce 0x10cc0698dd90381 0x20c2af85d90302 0xd5429e8cab0ac2)))) (q (q (q (w 0x263a010c36306ca 0xc6c0a840479b2e 0x174c4934047808e 0x17341aa89bf1f0e) (w 0x1e61ae85cd134a 0x1a2a040c2f11f69 0x20447080d32156 0xa94189811d0082)) (q (w 0x19644e189a9120e 0x14f46ca8ecb0d22 0xd741aa8047000a 0x206144837e8083) (w 0x2ac205ac355135d 0x11fc22685bb0446 0x8427784f30a06 0x211440586c706c6))) (q (q (w 0x93c85f8487208e 0x14f4345883b0fd2 0x141ae80c302ce 0x1e465180410c86) (w 0x121c05a82f102c6 0x247205dc6890776 0x13fc00440d58ba6 0x35465f8bf911c2)) (q (w 0x2a0c40588f30176 0x20ec41e88450fd2 0x14f417882ef0d16 0x2ee05a800506c6) (w 0x10401084ff1135 0x211440580791946 0x1fa485f8487208e 0x10629e868b1076)))))) (q (q (q (q (q (w 0x238406481910219 0x1045138cbf18d6 0x14f4345883b0fd2 0x5cc05d80b5000a) (w 0x11ec1dd84870d12 0x2ec1ae8355008e 0xd7476c404191e6 0xc6c7c789c280f3)) (q (w 0x264c020800506aa 0x5c478740b586ba 0xbbc470892b01a6 0x1c647c789c305e2) (w 0x141aa868b108e 0x2d403c40418082 0x75c39c40418082 0x20c2af824707f6))) (q (q (w 0x1404073800908ce 0x216c1b18365089e 0x2114405883d1506 0x93c85f8487208e) (w 0x14f4345883b0fd2 0xd942ca802680f3 0xbc411440b586c6 0x542de89c311c2)) (q (w 0xf8c1ff84271956 0x2d462882670882 0x104002835d06aa 0x157c03c8487208e) (w 0x67c3eb856102e2 0xd8c422880b0106 0x1a2c41d87e9217e 0x561b2853d12b2)))) (q (q (q (w 0x289c152831b1f71 0x3b2c4e189a911c2 0x14f42b08171002a 0x216c002835d06aa) (w 0x1a2c422880b1076 0x238200ac95900f2 0x2ee04e80c11df2 0x34c2de808708e1)) (q (w 0xbc417788e11256 0xa9418d80bb0576 0x141c4e189a9144e 0x1c644058079002a) (w 0x20ec42388450fd2 0xd741aa853d0d16 0x104002836306ca 0x93c01f401592b2))) (q (q (w 0x1c6440580870926 0x2114069879d0fd2 0x1a2c470883b108e 0x390c09582f11256) (w 0x26a44838a27054a 0x2d4249403f9386 0x1fa429e80d3010e 0x6b42ec86b680f3)) (q (w 0xb242ce83b10f7e 0xec43e0819c8177 0x1ce412380d58bbe 0x140c27980bb0912) (w 0x256402080b50106 0x20f4549879d0d26 0x121c82388451016 0x216c76587e9049e))))) (q (q (q (q (w 0x2d629e868b1076 0xbc4463830d11a5 0x202c7658079135e 0x211c422885b0e32) (w 0x5401f868b1076 0xd9400289590082 0x2ee29e835506ba 0x234c4638e431179)) (q (w 0x266c76b8c0081af 0xa94601410d8486 0x11c08688ed11f2 0x20ec3f483da821b) (w 0x35c069868b016a 0x14f401f80bb021a 0x141b2835d06aa 0xfe00a89590082))) (q (q (w 0x270c483842b11c1 0x5400280e7016a 0xfc14c895906aa 0x1400640158a7a) (w 0x70c01a8704807f 0x115c043807901ee 0xd63f4853d091e 0x34c01a81a51859)) (q (w 0x2dfc04e8b4f119a 0x211c38c8abd000a 0x1e746a688451016 0x14f476582c30526) (w 0xfc345883b10b6 0x58c7084035802a 0x123c1dd8021089a 0x121c34480d300f2)))) (q (q (q (w 0x1c640028b7f0fd2 0x3534422880b108e 0x3e3c16182930f3a 0x216c29e803f1d96) (w 0xd400a868b1076 0x30b407984928043 0x8601088cc806b 0xd2020ce6f007d)) (q (w 0x8402088d301a6 0x14f401f8ecb0c52 0x20ec3ce885b0fd2 0x352010c0150d16) (w 0xd63638ab10496 0x24ac020c2fb0101 0xc7c2da85bd14ae 0x241c0c8835d1352))) (q (q (w 0x20f45418a271bea 0x41d44e180150d16 0x1e6010800506aa 0x36543df869b0359) (w 0xd642d80350762 0x24aa040c64302f1 0x20452b80410ba6 0x1a2427e84f1006a)) (q (w 0x14f40738b7f0d8a 0x24345883b089e 0x241c18f819100f2 0x270c4d48a271bea) (w 0xd741aa853d20ea 0x2a0c3f4800506c6 0x20ec422880b107a 0x8400a82930d16))))))) (q (q (q (q (q (q (w 0x20c0c08560800b 0x1e746a681350013 0xd8c422880b0586 0xfc7c7835506ca) (w 0xa4c345883b01d6 0x8405f853d002a 0xfc7c788f3000a 0x98c12d819a800b)) (q (w 0x2a4c0ff805e802b 0x211c41e8abd0043 0x272407f8128806b 0x1bc4033403f808a) (w 0x1144e48129007e 0x1062d687f2807f 0x1cc2c6828913ca 0xba401f82070252))) (q (q (w 0x17e6b18a54807f 0x27a2033c6e713d1 0x3a6c08040798286 0x2002040c80101c2) (w 0x40a040c0811846 0x206400808120d6 0x2d66fa80b716e1 0x264a05dcee5106d)) (q (w 0x5dc5f940d5970e 0x38625e80b881af 0xb42073c5ad085d 0x94c10540f3820a) (w 0x13b4153837d00de 0x136005804c80df 0x3de06082f50449 0x3fe34b84f318b5)))) (q (q (q (w 0x406273815d029d 0x27a081c06b0905 0x1be171806f054e 0x68204fc2f312b1) (w 0x24a086c16b02fe 0x55c0904093864e 0x2f0403784e306fe 0xcdc13d82e3054e)) (q (w 0x83c02d89e88243 0x233a02dc6eb0dce 0x16ec44889c70026 0x4a6375836d0d42) (w 0x4a468585cd1409 0x33dc0b48b130f86 0x36d41f783f50c22 0x27a4772805b0242))) (q (q (w 0x24c2768bc100de 0x83c35286eb0dce 0xb8c36a803f054e 0x5dc6cc405b8282) (w 0xc7449c406f8a0e 0x48614189388127 0x1302094c4ff0d69 0xd744f8412b8a7e)) (q (w 0x18c0278164826b 0x54608a81388283 0x13e031804f02d9 0x2fa43468073184d) (w 0x13c230833b0186 0x39bc80988d4809f 0x170c46c846105fa 0x235417e8cc7119e))))) (q (q (q (q (w 0x1bc446e40639cde 0x1604235406380c6 0xa4c0f28cc30562 0x3ca061c0b3089e) (w 0x2c50d40f39972 0x7840e7415591aa 0x55e72981ef0d2e 0x2eba027c04f1271)) (q (w 0x17f46c9415d9b1e 0x264c0238f3e82c7 0x59606887f2808f 0x1f7202dc32100b5) (w 0x3445224167834e 0x247473a891e81a3 0x8ec49c41698102 0x36e25480da82d7))) (q (q (w 0x3520b9c14314a9 0x21645188abd16e6 0x3a8474c8c3b1cde 0x5cc05b8a55038e) (w 0x3444df803f124e 0x3a64349879481a3 0x295406889871d42 0x33e449c40d1937e)) (q (w 0x5ce110834281ab 0x24e20bac32f1271 0x9fc49c417f8652 0x64619189388303) (w 0x24e20cec2210689 0x8d449c419f84f6 0x16602c89388343 0x24e203dc07b1271)))) (q (q (q (w 0x1f4449c41a590a2 0x6ae6e28938834f 0x9b2045c08b1271 0x4c449c41b38442) (w 0x6de2a289388263 0x27c40a186890315 0x26bc34480168373 0x70675c81b8802f)) (q (w 0x1420e4c06b1b7d 0xdb40a841cf8d9e 0x5460e789930322 0x73e008821f0189) (w 0xe5a0e9c0111199 0x13c0e741d784d2 0x13e0e081510d62 0x13c151805303a5))) (q (q (w 0x13e344803713e2 0xd747824053935e 0x264c029801d13e2 0xa9400e89ae82a3) (w 0x14a027c04f02a2 0x23ba027c04f0db6 0xcf474889c30006 0x14e0c889dc8007)) (q (w 0x14c0058ae11199 0x2bdc4bb4053935e 0x14e027889b00a6 0x14c17981750581) (w 0x5463738a0280a7 0x37340ad86db0269 0x4d4782801c826b 0x37c434881b4803b)))))) (q (q (q (q (q (w 0x70444d838d00fa 0x19cc029809d009e 0x26bc4bb8689006e 0x3409a8f05003a) (w 0x2c462407d8276 0x26d20adc97312fa 0x2b44466808d0006 0xe02781c10d12)) (q (w 0x75c3d78d3b143d 0x3afc47c8507158a 0x2c0be8a27123a 0x414a046c04f0382) (w 0x215c46a880b01ae 0x13fc34c84db1852 0x238400788bd1b9a 0xc4d7808d11a6))) (q (q (w 0x1b3c36b89e502b6 0x27402781c10db6 0xe03e813500a6 0x26ba046c2a118f9) (w 0x1f400182bd003a 0x31a001c04f0d12 0xbe41798053001e 0x7ca007c04f0006)) (q (w 0x14c001800f05f2 0xfc4384003809e 0x3e434887d110a 0x245a00ec1eb0409) (w 0x2c4fa404f85fa 0x1f942334053919e 0x238446984ff089e 0x23840058a2680fb)))) (q (q (q (w 0x35e040897e818f 0xa5434c84ff1065 0x1a24378802c826b 0x7540ab402d8dae) (w 0x56e1ae897682af 0x25a096c4a50259 0x1a3a02cc059054e 0x246204bc08f05fe)) (q (w 0xb44f441758b86 0xb421080d88323 0xd601a868a81b3 0x1b2a058c4590161) (w 0x19426988290c66 0xd5c645835903ba 0x2a4c41d885b0d26 0x65c07c4065907a))) (q (q (w 0x28634980a0832f 0x6d65d7857f14e9 0x58e14a869902c5 0x198432c8ba9055d) (w 0x73e3398ff28383 0x66a0eac2e31fed 0x68c47941d786a6 0x1b41fe87f28347)) (q (w 0x27ea036c0bf00d6 0x2842b980d901c2 0x213442b885b1016 0x1b447940a193e2) (w 0x27c404c80a11876 0xb44f2406d85fe 0x200403689e48133 0x391c358802d02f6))))) (q (q (q (q (w 0x1ac4016817b05fe 0x16b40478ad280db 0x1ac4016817b05fe 0x226c01689e500da) (w 0x3458280170286 0x1a2401b89af0dce 0x2b644fb401793e2 0x3742e18b0905f2)) (q (w 0x3b4018406d8d12 0x1184016806d04a2 0xdc4d781430af6 0x12d404b40318d12) (w 0x1b60dc802d02f6 0x6e404b802d02f5 0x37d47978008812f 0x2c24025802b0a7a))) (q (q (w 0x1b404b803701d6 0x13fc01889590d12 0x213442d87e90b86 0x215c40588530fc6) (w 0x17dc00b86930252 0x27c40dc8165001a 0x26ba004c1650b5a 0xdc00480178dce)) (q (w 0xb44f289f10d12 0xae58480b88013 0x22018c4ff0d79 0xdc4e0404b8db6) (w 0x25e2e087f280db 0x3ae400440a193ca 0x865388020817f 0x18d42da8eb911bd)))) (q (q (q (w 0x20a40c180611dd2 0x6c40df84ff0eca 0x1af40d781a91672 0x118414789f11c02) (w 0xdc40a6882d0bfa 0x21a446580210f5e 0x3ae40c940d984ca 0x85c31a8a990b6a)) (q (w 0x8cc11781bb0bc2 0x27c40308ee900ea 0x20b42fe8461051e 0x99401087af06e2) (w 0x79c412877d0f12 0x7e44658869014e 0x18606c8859157a 0x11b41178407026d))) (q (q (w 0x143474282490382 0x118403081830336 0xdc40a6882d0bfa 0x1e2413280210f5e) (w 0x1f6c3b188530fc6 0x232c43480a703ce 0x36442c8abd03f2 0x7d421a864e80c3)) (q (w 0x3f440cd8249049a 0x79c393806100de 0x2af43c481f9014e 0xdc40a680d910b2) (w 0x21a401087af105a 0x23842fe82651196 0xb401a88de8043 0x232c470802111ba)))))))) (q (q (q (q (q (q (q (w 0x13444d402190d2 0x13604e8056806b 0x15e50d80d312f9 0x23ca030c0c71385) (w 0x172c52340c78a3a 0x3667ab802d1402 0x3762fe8c9f1755 0x3b646c85c511b9)) (q (w 0x23ca09bc1670881 0x2f94584414d8356 0x2ac40e241659bea 0x35d44f841678d26) (w 0x5fe0bf88f28307 0x21f20c9c5c113c9 0x8e0118025185a 0x964f3802d13c5))) (q (q (w 0x6a646f802d11b9 0x22b20d5ccb113e1 0x75a0d7c8b1005a 0x55c0e841b186a2) (w 0x8cc67a835300ea 0x1e1c149801104ca 0x1ec41a888530f2e 0x36203acc1514ee)) (q (w 0xc4f440d9a05e 0x261f0800882af 0x4a0dcc2dd0401 0x19fc4f840138022) (w 0x26e04d89f08377 0x27c20dfc6d113e1 0x3ae44f8401b8036 0x54e36281528383)))) (q (q (q (w 0x5e20bdc6c502f5 0x4cc47941798d8a 0x47608e88f28267 0x23ca0e2c33111e5) (w 0x654479418f831e 0x4fe09f88f2832b 0x23ca0c4c18911e5 0x5144794187830e)) (q (w 0x51e0a388f2828b 0x5ba0b6c12502d9 0x4940ce416f824a 0x2af454981b4824b) (w 0x19ca0cec847107a 0x2fc0168bed02f6 0x4c405281fc817f 0x54a045c1cb0116))) (q (q (w 0x54e24e80a582be 0x30b208cc1190e91 0x1e74069853d0112 0x18a473f40898fd2) (w 0x34c29e8089091e 0xca044c85b0fd2 0x404189415fa006 0x57c08f83108203)) (q (w 0x51c0d0830e823f 0x2dc5b88be282bf 0x294014417b8396 0x2d0434540a58162) (w 0x6c04d805c836b 0x74601a89ae80bb 0x3200cc0190019 0xa9c2a341d7817a))))) (q (q (q (q (w 0x26a4107898a83bb 0xdfa0f0c2950526 0x2ec63c41e59fda 0x26a205dc2a703be) (w 0x44470405180a2 0x5fc08e831283bf 0x7ae06682c083cf 0x57a0f7c1950079)) (q (w 0x67c65b415f823a 0xc3c099816a83e7 0x62403d803d024e 0x5040a3403d832a) (w 0x1ec08e830f0342 0x47612f81a306fe 0xa9c08f81e7029d 0x52a093c17f2006))) (q (q (w 0x2792099c04500e6 0x3663f980d902ea 0x1fca0a0c5c50fe5 0x17144f241478b92) (w 0x53e3f9814b8322 0x1420b5c7f30b92 0xbd40a64175a006 0x27942e089e8829b)) (q (w 0x25e20c1c1c10306 0x1fca0c8c5c713ba 0x2644f441838306 0x68600888de832b) (w 0x1fa099c1490265 0x3b0c4f4407f8036 0x79e2e2890e8383 0x6a20fbc5c31405)))) (q (q (q (w 0x22fa068c5c501a2 0x16bc02e41a98096 0x33418841f993ca 0x261a066d003054a) (w 0xc4a0fdc989005a 0x5ac48b4095812a 0x27a4146897883fb 0x4be097897883ff)) (q (w 0x2540048127085d 0x5fc801812f054e 0x30a406b40958ce6 0x1194088809d01be) (w 0x13240ff8131030e 0x27a42e18979008a 0x4d42b7810681af 0x1a6406b8081089e))) (q (q (w 0x391c46a40d793d2 0x27423289c681bf 0x6c4542808b039a 0x1e741498c15178e) (w 0x29c3db8fd1109a 0x17dc0188859157a 0x35c4c9408b8602 0x190c180808b012a)) (q (w 0x3c44f4408b93d2 0x256404580959136 0x2040ff408b82ae 0x1f8c04a8df5134e) (w 0x96442c8853157a 0x22c283806f0d7a 0x60c0ab89590bee 0x16b42e189af03fa)))))) (q (q (q (q (q (w 0x17044d781d30fe6 0xa4c63040818fe6 0x2040fc81948117 0x1fa040c00d0fe6) (w 0x40408f407f8376 0x29e09d89e8812b 0x35e3f985c10102 0x2792080c0111189)) (q (w 0x20406b8111837e 0x296c05f88e08103 0x38242e180751406 0x1e5c3ce88150046) (w 0x17e416184c30f22 0x1fcc0e589af0022 0x13240c781128047 0x2741538b91008a))) (q (q (w 0x3dc45b3898b1406 0x13203ac9e90602 0x132442c8113157a 0x262c4bc8031008a) (w 0x13618085c30bf2 0x241538095085d 0x400c03a8161009a 0x72c13285f90c86)) (q (w 0x27a418085c30ce6 0x58c083898a8013 0x72c00489930b5a 0x26bc008802113d2) (w 0x2564011889b0fe6 0x260fe81830102 0x58402682a701cd 0x72c13285f900ea)))) (q (q (q (w 0xc043f985c30ce6 0x26bc008889b0042 0x60c4ac802313d2 0x204004817303fa) (w 0x862d680f08013 0x23142e181cf119d 0x8c4f480090042 0x7f43f989590022)) (q (w 0x311a004c9af0102 0x240fe81ed160e 0x8e00489af0092 0x1c94066820903e9) (w 0x1f408689930732 0xd447e883710692 0x331c3db878902aa 0x170c5c6885900a6))) (q (q (w 0x238446f88690062 0x7f444d800b0046 0x9943f985f90306 0x2415589af0102) (w 0xc608a89e88017 0x6846a980491891 0x26bc0fe800b0046 0x8e44bc400b8012)) (q (w 0x30e405f85c30047 0x7f400589e90fe6 0x6544d781d30012 0x3c1409f8c028013) (w 0x2e07b84bf08fe 0x22a024c0970011 0x48c345404d8396 0x136026895880eb))))) (q (q (q (q (w 0x32e40f881171351 0x16bc026898b05d2 0x1364ac81cb00ea 0x1d627f87130405) (w 0x30e417a81eb0321 0x20400489af009a 0x1f616181fd0fe6 0xd2409f8ed71805)) (q (w 0x11407b84bf01d2 0x1d444d82c300fa 0x26bc0268c3905ea 0x1fcc0c180810012) (w 0x38c004407d83fa 0x2b6c03e800b0fe6 0xbd461c80751136 0x60c0408009009a))) (q (q (w 0x2e00681fd0fe6 0x140c279835103b1 0x29dc55287b110a6 0x130c14988cb10d2) (w 0x1fa03ac9590022 0x1d603a81010b5e 0x233c44889c701dd 0xe1420688ca80fb)) (q (w 0x196c32c8bc703b6 0x2a4c78a8e790d6e 0x20f43ce87e90f6e 0x1a2c07f883b108e) (w 0x1164096407f8c06 0x354c2e3807d00fe 0x180c0f6803b1136 0x14e2e3805280fb)))) (q (q (q (w 0x14c6a985c70045 0x66432c812a8047 0x2a4c43e897f0d6e 0x96c13181e90fd2) (w 0x1a2c5af883b107a 0x33c466817d195a 0x1f401185af0036 0x2c0ef860300ea)) (q (w 0x2402489e5135e 0x2040fe81830fe6 0x22005c0a70013 0x12fc0c24009837e) (w 0x1fcc00481928047 0x2dc5b340098016 0x9944ac81cb02ee 0x1fcc0c18009032a))) (q (q (w 0x844f4400b8102 0x1fcc0ca800b1136 0x2e00888cd03fa 0x444026807503bd) (w 0x1fcc00585c113ca 0x2e04081fd0306 0x86230825113d1 0x7f2024cffd13d1)) (q (w 0x492010c00b0042 0x226c06080311d7a 0x2040fe82f50042 0x86024800b0012) (w 0xc62308f7100c1 0x27a433982f71bfd 0x17e413280311136 0x7f43f98021032a))))))) (q (q (q (q (q (q (w 0x240c181770102 0x280a010c0490016 0x9942fc85c300de 0x1fcc0248021032a) (w 0x8600480810306 0x14456b90030355 0x1a2c01d88451016 0x96c13181368063)) (q (w 0x6c0dc80308077 0x4444f285af0136 0x6cc00e80a28063 0x81403484490086) (w 0x46c042816f02da 0x1be425f815901d2 0x11417a80c101ee 0x2d7c1a9803a803b))) (q (q (w 0x26c0dc898b036a 0x181430188b50b5e 0x7444d85010062 0x4444f283bb02ee) (w 0x204004800b0042 0x763f9818303fa 0x14dc0f481750065 0x1a2c422880b0ac2)) (q (w 0xbe017809b02ee 0x5407c80a90e3d 0x262c1a980d31df2 0x98c423871903d2) (w 0x238451a8f830d16 0x33c0178507116a 0x5dc0f685af0036 0x180c0ef40158776)))) (q (q (q (w 0x2794088801d002a 0x2c004808103fa 0x17040c180210fe6 0x8407180210fe6) (w 0x1fca004c9af0fe6 0x12c4f4400b8b5e 0x6e0208194802b 0x16bc004c1c10011)) (q (w 0x3e1c4c9401d8fe6 0xbec17f89288043 0x7600e805c805f 0x280a018c1631325) (w 0xce0e5817b000e 0xcc05a84b11469 0x1e0e5800703c2 0x7ba019c6eb0325))) (q (q (w 0x2c44b0403b8312 0x282021c0c901a6 0x28d2004c009003a 0x7606480d30162) (w 0x11652d802d14ad 0x280a024c6eb0141 0xbf446f404d8ba2 0x692028c02f117e)) (q (w 0x14e48b825f0346 0x27a202ec04b1251 0xbf4487406185ce 0x31c273814480d3) (w 0x1d61ae800880df 0x2203ec5c71361 0x1bc014407f83ae 0x2ec01d406f814a))))) (q (q (q (q (w 0x221400988cc8077 0x4c4704081935a 0x32009c8b513d6 0x1fe03f80858dd6) (w 0x1fcc0ca80770011 0x2eaa03bc9e500fe 0x6a4494407f8e26 0x2563738a268117)) (q (w 0x2332034c06100d1 0x5a04dc9e90096 0x340048017806e 0x10403b40a393d2) (w 0x25641498cd4814b 0x2312053c0090fe6 0x264c107897d0166 0x12c0b18c1501ba))) (q (q (w 0x22a054c037135e 0x2af4054891d1dda 0x72c3a885ad10b2 0x1fcc01b89af12b2) (w 0x22e03b80090d26 0x2a650d8b771b29 0x7a44bb835d0215 0x22e0458917014a)) (q (w 0x240518037135e 0x50403b40b193d2 0x30540f340b18162 0x38455e82e705fa) (w 0x72c3a885ad10b2 0x34940ad8046816b 0x25640e28d5305e6 0x26bc4f480b1016a)))) (q (q (q (w 0x28c34987f3006e 0x26bc03c80770012 0x2e2023c009006e 0x1e17e86e7000e) (w 0x254003818d1255 0x11c3f985f912b2 0xdc4d780a500ee 0x1fb2003c9e90012)) (q (w 0x331c5138a350a02 0x1c179809b0dce 0x2401b89af008e 0x23451a400793d2) (w 0x1404056817101ca 0x289c49588e11316 0x29402580070dce 0x11c0048037135e))) (q (q (w 0xdc4d7814313d2 0x1fcc2e289e90012 0xdc4d7808b00ee 0x26bc0a189e90012) (w 0x171400489e9006e 0x382003c7f300ee 0x1a4c05280b5013e 0x1fcc4f480070146)) (q (w 0x2401b89af00ee 0x1fcc2e18150800f 0xdc03389ae808f 0x1c3f981f70012) (w 0x83c018407980ee 0xdc4d7891912f2 0x1c05385c312b2 0x25640e580770b5a)))))) (q (q (q (q (q (w 0xc63f9800900f2 0x26bc010c0750041 0xc448b8009006e 0x25e415180e680eb) (w 0xbcc00387f300ea 0x245c4f48037135e 0x170c03b80090062 0x1fcc2e287f300ee)) (q (w 0x1e03b809700ee 0xc64f4813b0019 0x240d18e230055 0x2e2015c007033e) (w 0x1f8c405802b02ca 0x170c094885310ae 0x17dc004869309fe 0x1c0ab89590fe6))) (q (q (w 0x27a404c801b1136 0xc401a89af005e 0xd44d7805d0012 0x331c51a402b8012) (w 0x10404c402f8186 0x4ec079898a8063 0x1fcc01782fd011e 0x4ec4708a27116a)) (q (w 0xd44d782fd0036 0x1c001802b12b2 0x26402389e90012 0x2401a89af13d2) (w 0x854606402f922e 0x1e4c38e874b100e 0x1604587403789fe 0x1a4c03180b3041a)))) (q (q (q (w 0x1063f985f70012 0x2240d1874903c9 0x2402b8a1b0212 0x65a023c2c3000e) (w 0x20141bf808702c2 0x68c1b283630e92 0x42429e8089015e 0x331c02b8a1b008e)) (q (w 0xbf40cf89f50062 0xbc4ac804111a6 0xc0158035135e 0x27a404c8009000e) (w 0x2643f985c30586 0x126c054403193d2 0x17dc00486930c5a 0x3cc02089f50fe6))) (q (q (w 0x25f4263867905fa 0x2644ac80410062 0x26bc00389e90006 0xbc0158009006a) (w 0x2144d7402b922e 0xc6004803513ca 0x1062708153092d 0xc4023cd7f0011)) (q (w 0x8744ac40578056 0x18e6b189e480bb 0x4e202ac0550fe5 0x3f40e4407580c6) (w 0x43c65c810505aa 0x27940c08e9b0a26 0x264004806300da 0x1d417480070292))))) (q (q (q (q (w 0x1c4f282e9036e 0x1f43f9407780ea 0x264004806300da 0x241aa805480f3) (w 0x24031806d00f2 0x1d409980770132 0x70a02ac91713ca 0x25c02a40398072)) (q (w 0x18e05e800880ab 0x1b60a1805513d1 0x2403680550315 0x152036c14700ab) (w 0x50c02f40558282 0x1d6003815680bf 0x156036805500bd 0x2402a806d0315))) (q (q (w 0x17e00481d100ab 0x27a402f8d630141 0x68c0af807a80bf 0x17c0a189ae80db) (w 0x1560048055006a 0x1fcc01585c100ad 0x2c3a02bc46100aa 0x1a4c3f986010732)) (q (w 0x15202fc0550012 0x264a023c9e9008e 0x13fc358815d023a 0xc4ac81c700aa) (w 0xbfc3f98057000e 0x118401a8047135e 0xd406880ed0012 0xb4344800908c2)))) (q (q (q (w 0x1c023800312b2 0x69a03bc7f300ae 0x70c0fd82e7054e 0x6b40f1856502c2) (w 0x3cbc29e853b1462 0x24c403885f006e 0x940d7805f0be2 0x1e4c10689930e3a)) (q (w 0x36442e280b30b96 0xc4ac81c700ee 0x11c344802d135e 0x1fcc34984ff00ae) (w 0x118401a8055000e 0x171401740038012 0x1fcc02a84610006 0x964f4802d13ca))) (q (q (w 0x92017c05b122d 0x11840018031012e 0x262402588c48007 0xc6001889a804b) (w 0x154004800512ed 0x11640488040806b 0x1541c688010952 0x12a440040378012)) (q (w 0xc47ce8037030a 0xd6466809b006a 0x8e7ce8fdb0045 0x3de401190ad0205) (w 0x1c0d1825f1f3a 0x4841bf40239fb6 0x97c172804b02f2 0x1c0d180550012))))))))) (q (q (q (q (q (q (w 0xc201ac035119a 0x16f401a88cd0046 0x1c0294015802a 0x246200ac8cd002a) (w 0x240378e4705fa 0x8e00381a300aa 0x247c4fb82fd1bfd 0x21342e180890046)) (q (w 0x1a4c06284ef0d6a 0x17dc00a80550012 0x1a3a011c08f0fe6 0xd60478479009e) (w 0x68c036804f06fd 0xf40118035000e 0x27a45cf80070346 0x53c0ab89590012))) (q (q (w 0x6c0ca80070062 0x22011c00d12ee 0x15fc630403580fe 0x25dc14987f3006a) (w 0xf662e8008806f 0x256a023c05d122d 0x2746a980f50086 0x17c46f9855d008e)) (q (w 0x13cc28185c7006a 0x216c3498007007a 0x1a2c42387191076 0x25c00480550fe6) (w 0x16bc00a8147006e 0xc400689770fe6 0xec0f940238046 0x2562018c2e30346)))) (q (q (q (w 0x8c01ac00701aa 0x14f4014891e806f 0xa602a80090a6e 0x17c42e38df31232) (w 0x2434987f30bee 0xee02a850309e6 0x3ac00380311325 0x1fcc011819d122e)) (q (w 0x172400a80370d16 0x36200ac00d0fe6 0x38433c802d1fee 0x27a402a802b00c2) (w 0x5400d80150046 0x1fcc00a814a8037 0x19e40ea40158036 0x1fcc01980148037))) (q (q (w 0x561c0801500ce 0x644e140238272 0xd54004402b8012 0xb600a89af12ee) (w 0x2562018c015135d 0x226c01189170df2 0x1fcc2e4802d0006 0xa445c8803a8067)) (q (w 0x1941568c8b00e2 0x20f442d8abd1526 0x17dc004883b108e 0x1fcc2e486010be2) (w 0x77444040378a26 0x1a2c1a7803710e2 0x1fcc2e480090afe 0xc400888cd0b5e))))) (q (q (q (q (w 0xc44d87f30066 0x1fc00a802b005a 0x2f400a80090056 0x2452008c0150012) (w 0x44003814d028e 0x5401180090316 0x2f843f490468057 0x25d434582e91076)) (q (w 0x59c48a82910526 0x8c01589570b92 0xe1c1c489ad0032 0x1fcc00a818b0022) (w 0xf2008c0550012 0x3400880550a0e 0x25dc0108916801b 0x563f985c912b2))) (q (q (w 0xd400a80630019 0xe4501400d935e 0x3ec2d788b5003a 0x22d415881bd0e0a) (w 0x2af4149828b1c4e 0x1c6407a80cb0fe6 0x5c4004868b108e 0x262c00880ab00aa)) (q (w 0x5602a80111c4e 0x4400a8f8f11c1 0x28200ac0550012 0x600680150002) (w 0x2402a8f8f0025 0xbc81840138022 0x1a2c4238abd0022 0x2040a38013119a)))) (q (q (q (w 0x4402a80090002 0x6001889b001a 0x2441c6804101b5 0x15400484590952) (w 0x340028800801b 0x16bc000800900aa 0x122a002c9770fe6 0x9c0cd83db1bde)) (q (w 0x20c00480550a7a 0xa41af836102d2 0x215c48c87e91016 0x141c61d85c7109a) (w 0xfc16180eb0006 0x264c00480550b92 0x1fcc008800700b2 0x1c024892a800f))) (q (q (w 0x3ac3f985c9001e 0x4002803f0586 0xc44d89af0016 0x447c780188003) (w 0x2002c0550012 0x1d4000c0050702 0x1e00089e8800b 0x384467857301bd)) (q (w 0x14402a804b0132 0x1c00080090316 0x2af44058a9f003e 0x141c61d885910ae) (w 0x1fcc004801100aa 0xf2c04487488017 0x24ac17e8e47146a 0x40c5801100aa)))))) (q (q (q (w 0x400b400d8012 0x34470400f8012 0x62c003804b001e 0x144ac80090016) (w 0x4f451a400d8002 0x13460887910112 0x1fcc02288e10156 0x62c025801100aa)) (q (w 0x1c37380090002 0x25640c5800b001a 0x2e00480050002 0x391c4c5810912fd) (w 0x4402a80690dce 0x2624004818b004a 0x2c0fd85c50002 0x462005c0010fe6))) (q (q (w 0x4429e83cb01a6 0x2002006c00900aa 0xe34006806b1c6e 0x62c0258099119a) (w 0x256400380090002 0x226c4bb800b000a 0x6c48b40058006 0x24000818b13d2)) (q (w 0x1fcc4f480990b5a 0x226c002816b0002 0x39858d0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1019 u82 82) u116 116),Z4111,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u37 Z1909 37),Z2770⟩,⟨⟨(R u7 Z342 7),Z3907,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,(R Z2167 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,Z1440,Z2342,Z3317⟩,⟨⟨Z779,Z4043,Z779,Z779⟩,Z1659,(R u52 Z2557 52),Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4135,Z1076,Z1076⟩,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨Z443,Z3925,Z443,Z443⟩,Z1256,Z2222,(R u121 Z3136 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3992,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1530,Z2366,Z3359⟩,⟨⟨Z808,Z4059,Z808,Z808⟩,Z1749,(R (R Z2641 u113 113) u116 116),Z3589⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R Z1127 u82 82),Z4152,(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2034,Z2856⟩,⟨⟨Z482,Z3941,Z482,Z482⟩,(R (R Z1340 u82 82) u122 122),Z2265,(R u128 Z3200 128)⟩,⟨⟨Z697,Z4009,Z697,Z697⟩,Z1546,Z2392,Z3424⟩,⟨⟨Z876,Z4076,Z876,Z876⟩,Z1822,(R u52 Z2658 52),Z3645⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1193,Z2117,(R u57 Z2928 57)⟩,⟨⟨Z529,Z3958,Z529,Z529⟩,Z1424,(R u101 Z2307 101),(R u128 Z3300 128)⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,(R u31 Z1569 31),(R (R Z2458 u44 44) u64 64),Z3469⟩,⟨⟨Z950,Z4094,Z950,Z950⟩,(R u37 Z1875 37),(R u37 Z2716 37),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z4115,Z1023,Z1023⟩,(R u37 Z1913 37),Z2774⟩,⟨⟨(R u71 Z365 71),Z3911,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1226,Z2185,Z3052⟩,⟨⟨Z593,Z3979,Z593,Z593⟩,Z1445,Z2346,Z3322⟩,⟨⟨Z787,Z4047,Z787,Z787⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),Z4139,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z451,Z3929,Z451,Z451⟩,(R (R Z1282 u73 73) u81 81),Z2253,(R u121 Z3143 121)⟩,⟨⟨Z670,Z3996,Z670,Z670⟩,Z1534,Z2372,Z3380⟩,⟨⟨(R u1 Z819 1),Z4063,(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1761 u66 66),(R Z2645 u116 116),Z3612⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3866,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4156,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,Z2056,(R u52 Z2866 52)⟩,⟨⟨Z493,Z3945,Z493,Z493⟩,(R (R Z1365 u28 28) u59 59),Z2269,(R u31 Z3231 31)⟩,⟨⟨Z703,Z4013,Z703,Z703⟩,(R u31 Z1554 31),Z2406,Z3432⟩,⟨⟨Z881,Z4080,Z881,Z881⟩,(R u52 Z1830 52),(R u52 Z2662 52),Z3658⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R Z545 u73 73),Z3962,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1428,(R u101 Z2320 101),(R u128 Z3304 128)⟩,⟨⟨Z765,Z4030,Z765,Z765⟩,(R u31 Z1577 31),(R u128 Z2471 128),Z3485⟩,⟨⟨(R Z966 u81 81),Z4098,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,(R u101 Z1933 101),Z2784⟩,⟨⟨(R u1 Z389 1),Z3915,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,(R (R Z2194 u44 44) u59 59),Z3105⟩,⟨⟨Z597,Z3983,Z597,Z597⟩,(R Z1495 u95 95),Z2351,Z3328⟩,⟨⟨Z796,Z4051,Z796,Z796⟩,Z1712,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3563⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R Z1101 u30 30),Z4143,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2011,Z2817⟩,⟨⟨Z455,Z3933,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),Z2257,Z3158⟩,⟨⟨(R Z678 u30 30),Z4000,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1538,Z2376,Z3386⟩,⟨⟨(R u1 Z827 1),Z4067,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1788,(R u52 Z2650 52),Z3616⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3875,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1161 71),Z4160,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2070 57),(R u128 Z2887 128)⟩,⟨⟨Z500,Z3949,Z500,Z500⟩,(R Z1389 u95 95),Z2275,(R u128 Z3292 128)⟩,⟨⟨(R u7 Z720 7),Z4017,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u31 Z1558 31),Z2414,Z3439⟩,⟨⟨Z888,Z4086,Z888,Z888⟩,(R Z1840 u44 44),(R u52 Z2666 52),Z3666⟩⟩,⟨⟨⟨Z334,Z3899,Z334,Z334⟩,Z1209,Z2144,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,Z1432,Z2330,(R u128 Z3308 128)⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2493 57),Z3495⟩,⟨⟨Z973,Z4102,Z973,Z973⟩,(R u101 Z1898 101),Z2758,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,Z4130,Z1051,Z1051⟩,(R u101 Z1938 101),Z2792⟩,⟨⟨(R u1 Z401 1),Z3921,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1245 57),Z2218,(R u57 Z3112 57)⟩,⟨⟨(R Z623 u5 5),Z3987,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1499 u95 95),Z2359,Z3339⟩,⟨⟨Z800,Z4055,Z800,Z800⟩,Z1729,(R u52 Z2604 52),Z3569⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1117,Z4148,Z1117,Z1117⟩,Z2028,Z2834⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R (R Z1336 u82 82) u122 122),Z2261,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z687,Z4004,Z687,Z687⟩,Z1542,Z2383,Z3401⟩,⟨⟨Z866,Z4072,Z866,Z866⟩,Z1817,(R u52 Z2654 52),Z3620⟩⟩,⟨⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1182,Z4164,Z1182,Z1182⟩,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z514,Z3954,Z514,Z514⟩,(R Z1393 u95 95),(R u37 Z2291 37),(R u128 Z3296 128)⟩,⟨⟨(R u71 Z736 71),Z4021,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u31 Z1563 31),Z2435,Z3449⟩,⟨⟨Z926,Z4090,Z926,Z926⟩,(R Z1868 u116 116),(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3903,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1217,Z2156,(R u121 Z3029 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3971,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1436,Z2336,(R u128 Z3313 128)⟩,⟨⟨Z775,Z4038,Z775,Z775⟩,Z1649,Z2511,Z3515⟩,⟨⟨(R u52 Z989 52),Z4107,(R u52 Z989 52),(R u52 Z989 52)⟩,Z1905,Z2766,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4112,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u37 Z1910 37),Z2771⟩,⟨⟨(R u7 Z343 7),Z3908,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1223,(R Z2168 u122 122),(R u121 Z3040 121)⟩,⟨⟨Z581,Z3976,Z581,Z581⟩,Z1441,Z2343,Z3318⟩,⟨⟨Z780,Z4044,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z4136,Z1088,Z1088⟩,(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨Z444,Z3926,Z444,Z444⟩,(R u121 Z1265 121),Z2250,(R u121 Z3137 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3993,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1531,Z2367,Z3372⟩,⟨⟨Z809,Z4060,Z809,Z809⟩,Z1752,(R (R Z2642 u113 113) u116 116),Z3608⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨(R Z1128 u82 82),Z4153,(R Z1128 u82 82),(R Z1128 u82 82)⟩,Z2049,Z2859⟩,⟨⟨Z485,Z3942,Z485,Z485⟩,Z1341,Z2266,(R Z3209 u122 122)⟩,⟨⟨Z699,Z4010,Z699,Z699⟩,Z1548,Z2394,Z3425⟩,⟨⟨Z877,Z4077,Z877,Z877⟩,(R u52 Z1824 52),(R u52 Z2659 52),Z3647⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1196,Z2124,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,Z1425,(R u101 Z2310 101),(R u128 Z3301 128)⟩,⟨⟨Z759,Z4027,Z759,Z759⟩,(R u31 Z1571 31),(R (R Z2460 u44 44) u64 64),Z3471⟩,⟨⟨Z952,Z4095,Z952,Z952⟩,(R u37 Z1876 37),Z2722,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1028,Z4116,Z1028,Z1028⟩,(R u37 Z1914 37),Z2776⟩,⟨⟨(R u71 Z366 71),Z3912,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z594,Z3980,Z594,Z594⟩,Z1447,Z2347,Z3324⟩,⟨⟨Z788,Z4048,Z788,Z788⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),Z4140,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 (R u71 Z1997 71) 101),Z2808⟩,⟨⟨Z452,Z3930,Z452,Z452⟩,Z1288,Z2254,(R u121 Z3144 121)⟩,⟨⟨(R Z673 u30 30),Z3997,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1535,Z2373,Z3382⟩,⟨⟨(R u1 Z821 1),Z4064,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1763 u66 66),(R Z2646 u113 113),Z3613⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4157,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,Z2061,Z2869⟩,⟨⟨Z496,Z3946,Z496,Z496⟩,Z1375,Z2270,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z704,Z4014,Z704,Z704⟩,(R u31 Z1555 31),Z2407,Z3433⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,Z1831,(R u52 Z2663 52),Z3661⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3896,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,Z1429,(R u101 Z2322 101),(R u128 Z3305 128)⟩,⟨⟨Z768,Z4031,Z768,Z768⟩,(R u31 Z1579 31),(R u128 Z2480 128),Z3486⟩,⟨⟨(R Z969 u81 81),Z4099,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u101 Z1890 101),Z2753,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u5 5),Z4124,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1934 101),Z2786⟩,⟨⟨(R u1 Z395 1),Z3916,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z598,Z3984,Z598,Z598⟩,(R Z1496 u95 95),Z2353,Z3331⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1723,Z2594,Z3564⟩⟩,⟨⟨⟨Z155,Z3833,Z155,Z155⟩,⟨(R Z1102 u30 30),Z4144,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2022,Z2829⟩,⟨⟨Z456,Z3934,Z456,Z456⟩,(R (R Z1313 u30 30) u58 58),Z2258,Z3166⟩,⟨⟨Z680,Z4001,Z680,Z680⟩,Z1539,Z2377,Z3388⟩,⟨⟨(R u1 Z830 1),Z4068,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1799,(R u52 Z2651 52),Z3617⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3876,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1167 71),Z4161,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2074 57),(R u128 Z2900 128)⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R Z1390 u95 95),(R u37 Z2278 37),(R u128 Z3293 128)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4018,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u31 Z1559 31),Z2420,Z3443⟩,⟨⟨Z917,Z4087,Z917,Z917⟩,(R Z1865 u116 116),(R u52 Z2667 52),Z3668⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3900,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,Z2145,(R u121 Z3026 121)⟩,⟨⟨(R Z568 u44 44),Z3967,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1433,Z2332,(R u128 Z3309 128)⟩,⟨⟨Z772,Z4035,Z772,Z772⟩,Z1644,(R u57 Z2497 57),Z3501⟩,⟨⟨Z976,Z4103,Z976,Z976⟩,(R u101 Z1899 101),Z2760,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,Z4132,Z1058,Z1058⟩,(R u101 Z1939 101),Z2793⟩,⟨⟨Z410,Z3922,Z410,Z410⟩,(R u57 Z1248 57),Z2219,(R u57 Z3116 57)⟩,⟨⟨(R Z625 u5 5),Z3988,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1527,Z2361,Z3351⟩,⟨⟨Z801,Z4056,Z801,Z801⟩,Z1732,Z2606,Z3570⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨(R Z1123 u82 82),Z4149,(R Z1123 u82 82),(R Z1123 u82 82)⟩,Z2029,Z2837⟩,⟨⟨Z462,Z3938,Z462,Z462⟩,(R Z1337 u122 122),Z2262,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z690,Z4005,Z690,Z690⟩,Z1543,Z2385,Z3412⟩,⟨⟨Z869,Z4073,Z869,Z869⟩,Z1818,(R u52 Z2655 52),Z3632⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3880,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1184,Z4165,Z1184,Z1184⟩,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z519,Z3955,Z519,Z519⟩,Z1421,(R u37 Z2294 37),(R u128 Z3297 128)⟩,⟨⟨(R u71 Z742 71),Z4022,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 Z1564 31),Z2437,Z3452⟩,⟨⟨Z932,Z4091,Z932,Z932⟩,(R Z1869 u116 116),(R u37 Z2706 37),Z3691⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3904,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,Z2158,(R u121 Z3036 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3972,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1437,Z2339,(R u128 Z3314 128)⟩,⟨⟨Z776,Z4039,Z776,Z776⟩,(R u128 Z1651 128),Z2541,Z3519⟩,⟨⟨(R Z991 u28 28),Z4108,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1906 37),Z2767,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1021 u116 116),Z4113,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u37 Z1911 37),Z2772⟩,⟨⟨(R u7 Z344 7),Z3909,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,(R Z2169 u122 122),(R u121 Z3041 121)⟩,⟨⟨Z588,Z3977,Z588,Z588⟩,Z1442,Z2344,Z3319⟩,⟨⟨Z782,Z4045,Z782,Z782⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,Z4137,Z1089,Z1089⟩,(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨Z446,Z3927,Z446,Z446⟩,(R u121 Z1268 121),Z2251,(R u121 Z3138 121)⟩,⟨⟨Z652,Z3994,Z652,Z652⟩,Z1532,Z2368,Z3373⟩,⟨⟨(R u1 Z814 1),Z4061,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1755,(R (R Z2643 u113 113) u116 116),Z3609⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1129,Z4154,Z1129,Z1129⟩,Z2054,(R u52 Z2860 52)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3943,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u31 Z1353 31),Z2267,Z3211⟩,⟨⟨Z701,Z4011,Z701,Z701⟩,Z1550,Z2401,Z3427⟩,⟨⟨Z878,Z4078,Z878,Z878⟩,Z1825,(R u52 Z2660 52),Z3651⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3885,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1197,Z2135,(R u121 Z2935 121)⟩,⟨⟨(R Z540 u73 73),Z3960,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1426,(R u101 Z2311 101),(R u128 Z3302 128)⟩,⟨⟨Z761,Z4028,Z761,Z761⟩,(R u31 Z1572 31),(R (R Z2461 u44 44) u64 64),Z3472⟩,⟨⟨Z961,Z4096,Z961,Z961⟩,(R u37 Z1882 37),(R u101 Z2729 101),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3763,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1030,Z4118,Z1030,Z1030⟩,(R u37 Z1915 37),Z2780⟩,⟨⟨(R u71 Z367 71),Z3913,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,(R Z2192 u44 44),(R u128 Z3097 128)⟩,⟨⟨Z595,Z3981,Z595,Z595⟩,(R Z1472 u30 30),Z2348,Z3325⟩,⟨⟨Z790,Z4049,Z790,Z790⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1099,Z4141,Z1099,Z1099⟩,(R u101 (R u71 Z1999 71) 101),Z2811⟩,⟨⟨Z453,Z3931,Z453,Z453⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2255,(R u121 Z3149 121)⟩,⟨⟨(R Z675 u30 30),Z3998,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1536,Z2374,Z3384⟩,⟨⟨(R u1 Z823 1),Z4065,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,(R u52 Z2648 52),Z3614⟩⟩,⟨⟨⟨Z264,Z3873,Z264,Z264⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4158,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,Z2064,Z2875⟩,⟨⟨Z497,Z3947,Z497,Z497⟩,Z1387,Z2272,(R Z3263 u95 95)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4015,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u31 Z1556 31),Z2408,Z3434⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,(R u52 Z1834 52),(R u52 Z2664 52),Z3663⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3897,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1205,(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,Z1430,Z2325,(R u128 Z3306 128)⟩,⟨⟨Z769,Z4032,Z769,Z769⟩,Z1606,Z2483,Z3488⟩,⟨⟨Z970,Z4100,Z970,Z970⟩,(R u101 Z1891 101),Z2755,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1047 u5 5),Z4126,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1936 101),Z2788⟩,⟨⟨(R u1 Z396 1),Z3919,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1242 57),Z2201,(R u57 Z3110 57)⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,(R Z1497 u95 95),Z2354,Z3333⟩,⟨⟨Z798,Z4053,Z798,Z798⟩,Z1726,(R u52 Z2600 52),Z3566⟩⟩,⟨⟨⟨Z156,Z3835,Z156,Z156⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,Z2025,Z2832⟩,⟨⟨Z457,Z3935,Z457,Z457⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2259,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z682,Z4002,Z682,Z682⟩,Z1540,Z2379,Z3390⟩,⟨⟨Z833,Z4070,Z833,Z833⟩,Z1813,(R u52 Z2652 52),Z3618⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3877,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u71 Z1171 71),Z4162,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2076 57),(R Z2908 u116 116)⟩,⟨⟨Z509,Z3952,Z509,Z509⟩,Z1391,(R u37 Z2281 37),(R u128 Z3294 128)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4019,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u31 Z1560 31),Z2430,Z3445⟩,⟨⟨Z919,Z4088,Z919,Z919⟩,Z1866,(R u52 Z2670 52),Z3670⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3901,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1213,Z2148,(R u121 Z3027 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3968,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1434,Z2333,(R u128 Z3310 128)⟩,⟨⟨Z773,Z4036,Z773,Z773⟩,Z1646,(R u57 Z2499 57),Z3505⟩,⟨⟨Z982,Z4105,Z982,Z982⟩,(R u101 Z1901 101),Z2762,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1072 u69 69) u81 81),Z4133,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1940 101),Z2794⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,(R u57 Z1250 57),Z2220,(R u57 Z3117 57)⟩,⟨⟨Z628,Z3990,Z628,Z628⟩,Z1528,Z2362,Z3352⟩,⟨⟨Z803,Z4057,Z803,Z803⟩,Z1735,Z2613,Z3572⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨(R Z1124 u82 82),Z4150,(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2031,Z2843⟩,⟨⟨Z478,Z3939,Z478,Z478⟩,(R (R Z1338 u82 82) u122 122),Z2263,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z691,Z4006,Z691,Z691⟩,Z1544,Z2388,Z3413⟩,⟨⟨Z873,Z4074,Z873,Z873⟩,Z1819,(R u52 Z2656 52),Z3635⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3881,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1187,Z4166,Z1187,Z1187⟩,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z525,Z3956,Z525,Z525⟩,Z1422,Z2299,(R u128 Z3298 128)⟩,⟨⟨(R u71 Z746 71),Z4023,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u31 Z1566 31),Z2439,Z3456⟩,⟨⟨Z940,Z4092,Z940,Z940⟩,(R Z1870 u116 116),(R u37 Z2710 37),Z3696⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3905,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,(R Z2164 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,Z1438,Z2340,(R u128 Z3315 128)⟩,⟨⟨Z777,Z4041,Z777,Z777⟩,(R u128 Z1652 128),Z2548,Z3521⟩,⟨⟨(R Z1017 u82 82),Z4109,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u37 Z1907 37),Z2768,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1022 u82 82) u116 116),Z4114,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u37 Z1912 37),Z2773⟩,⟨⟨Z360,Z3910,Z360,Z360⟩,Z1225,Z2170,Z3050⟩,⟨⟨Z591,Z3978,Z591,Z591⟩,Z1443,Z2345,Z3321⟩,⟨⟨Z785,Z4046,Z785,Z785⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,Z4138,Z1092,Z1092⟩,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R u121 Z1274 121),Z2252,(R u121 Z3142 121)⟩,⟨⟨Z667,Z3995,Z667,Z667⟩,Z1533,Z2370,Z3375⟩,⟨⟨(R u1 Z817 1),Z4062,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1760 u66 66),(R (R Z2644 u113 113) u116 116),Z3610⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3864,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4155,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,Z2055,(R u52 Z2865 52)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3944,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u31 Z1358 31),Z2268,(R u31 Z3226 31)⟩,⟨⟨Z702,Z4012,Z702,Z702⟩,Z1552,Z2404,Z3430⟩,⟨⟨Z879,Z4079,Z879,Z879⟩,(R u52 Z1828 52),(R u52 Z2661 52),Z3654⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3886,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R Z541 u73 73),Z3961,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1427,(R u101 Z2317 101),(R u128 Z3303 128)⟩,⟨⟨Z764,Z4029,Z764,Z764⟩,(R u31 Z1574 31),(R u128 Z2464 128),Z3483⟩,⟨⟨(R Z964 u81 81),Z4097,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 Z1883 37),(R u101 Z2736 101),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,(R u101 Z1932 101),Z2781⟩,⟨⟨Z386,Z3914,Z386,Z386⟩,Z1232,(R (R Z2193 u44 44) u59 59),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z596,Z3982,Z596,Z596⟩,(R Z1494 u95 95),Z2349,Z3327⟩,⟨⟨Z795,Z4050,Z795,Z795⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3560⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),Z4142,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u101 (R u71 Z2000 71) 101),Z2815⟩,⟨⟨Z454,Z3932,Z454,Z454⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2256,(R u121 Z3150 121)⟩,⟨⟨(R Z676 u30 30),Z3999,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1537,Z2375,Z3385⟩,⟨⟨(R u1 Z825 1),Z4066,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1773,(R u52 Z2649 52),Z3615⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u71 Z1158 71),Z4159,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨Z499,Z3948,Z499,Z499⟩,(R Z1388 u95 95),Z2274,(R u128 Z3291 128)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4016,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u31 Z1557 31),Z2411,Z3437⟩,⟨⟨Z887,Z4085,Z887,Z887⟩,(R u52 Z1837 52),(R u52 Z2665 52),Z3665⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3898,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1207,(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z551,Z3965,Z551,Z551⟩,Z1431,Z2329,(R u128 Z3307 128)⟩,⟨⟨Z770,Z4033,Z770,Z770⟩,(R u31 Z1614 31),(R u57 Z2490 57),Z3491⟩,⟨⟨Z971,Z4101,Z971,Z971⟩,(R u101 Z1892 101),Z2757,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u5 5),Z4128,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1937 101),Z2790⟩,⟨⟨(R u1 Z398 1),Z3920,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2217,(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),Z3986,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1498,Z2356,Z3337⟩,⟨⟨Z799,Z4054,Z799,Z799⟩,Z1727,(R u52 Z2601 52),Z3568⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,⟨Z1112,Z4147,Z1112,Z1112⟩,Z2026,Z2833⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,Z1326,Z2260,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z685,Z4003,Z685,Z685⟩,Z1541,Z2382,Z3395⟩,⟨⟨Z865,Z4071,Z865,Z865⟩,Z1814,(R u52 Z2653 52),Z3619⟩⟩,⟨⟨⟨Z287,Z3878,Z287,Z287⟩,⟨(R u71 Z1174 71),Z4163,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,(R Z1392 u95 95),(R u37 Z2290 37),(R u128 Z3295 128)⟩,⟨⟨(R u71 Z733 71),Z4020,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u31 Z1562 31),Z2432,Z3446⟩,⟨⟨Z922,Z4089,Z922,Z922⟩,(R Z1867 u116 116),Z2700,Z3689⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3902,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1215,Z2154,(R u121 Z3028 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3969,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1435,Z2335,(R u128 Z3311 128)⟩,⟨⟨Z774,Z4037,Z774,Z774⟩,(R u128 Z1648 128),(R u57 Z2506 57),Z3510⟩,⟨⟨(R u52 Z983 52),Z4106,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u101 (R Z1904 u69 69) 101),Z2764,Z3743⟩⟩⟩,⟨⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R (R Z1075 u69 69) u81 81),Z4134,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u101 Z1941 101),Z2797⟩,⟨⟨Z441,Z3924,Z441,Z441⟩,(R u57 Z1251 57),Z2221,(R u121 Z3132 121)⟩,⟨⟨Z635,Z3991,Z635,Z635⟩,Z1529,Z2365,Z3353⟩,⟨⟨Z806,Z4058,Z806,Z806⟩,Z1737,Z2639,Z3579⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R Z1125 u82 82),Z4151,(R Z1125 u82 82),(R Z1125 u82 82)⟩,Z2033,Z2855⟩,⟨⟨Z479,Z3940,Z479,Z479⟩,(R (R Z1339 u82 82) u122 122),Z2264,(R u128 Z3198 128)⟩,⟨⟨Z694,Z4008,Z694,Z694⟩,Z1545,Z2389,Z3415⟩,⟨⟨Z875,Z4075,Z875,Z875⟩,(R u52 Z1821 52),(R u52 Z2657 52),Z3644⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,Z4167,Z1191,Z1191⟩,(R Z2112 u73 73),(R u57 Z2927 57)⟩,⟨⟨Z526,Z3957,Z526,Z526⟩,Z1423,(R u101 Z2304 101),(R u128 Z3299 128)⟩,⟨⟨(R u71 Z749 71),Z4025,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 Z1568 31),(R (R Z2456 u44 44) u64 64),Z3458⟩,⟨⟨Z948,Z4093,Z948,Z948⟩,(R u37 Z1874 37),(R u37 Z2712 37),Z3707⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3906,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,(R Z2166 u122 122),(R u121 Z3038 121)⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,Z1439,Z2341,(R u128 Z3316 128)⟩,⟨⟨Z778,Z4042,Z778,Z778⟩,(R Z1653 u95 95),(R u52 Z2554 52),Z3524⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4110,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u37 Z1908 37),Z2769,Z3754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
