import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2397415 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (lf 8338730055520019054755) (lf 15503909063) (lf 16175145189)) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (lf 128104447402149) (lf 14698569875) (lf 13577312605488510992464)) (node (lf 30238650343447) (lf 1974449) (lf 53332555816989) (lf 1711436586065559612)) (node (lf 85837127663781805736230924) (lf 31339638497305) (lf 1859683) (lf 3359011))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (lf 11342749829) (lf 1794253) (lf 15772442795)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 12550758563) (lf 972894631594852500) (lf 974899)) (node (lf 118209782210711) (lf 12282405043) (lf 121510733455517) (lf 3162371)) (node (lf 6375596059) (lf 33539064504349) (lf 59930162520133) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 13758931085) (lf 15906726117)) (node (node (lf 15944596496389) (lf 1753174) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 53332287348821) (lf 1859763)) (node (lf 84628054252200188107194376) (lf 11363464594523139899412) (lf 1826911) (lf 3227913)) (node (lf 1318945) (lf 12819325111) (lf 1062975421309026468) (lf 3244349))) (node (node (node (lf 10537246853) (lf 3539313) (lf 10537246853) (lf 10537246853)) (lf 26940786663461) (lf 15101206673) (lf 62129856897071)) (node (lf 86321931657349) (lf 16040583343) (lf 6241869851) (lf 8389615723)) (node (lf 10404368998033204142098) (lf 93696104703966975552176150) (lf 53332690051153) (lf 3408153)) (node (lf 10805813393) (lf 55531042021381) (lf 8781695141208057757862) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 13356277897) (lf 1925227)) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (lf 1044928033423917192) (lf 46734814781461) (lf 132507192107217)) (node (lf 47832447049751) (lf 132503030800529) (lf 53332555767837) (lf 16980590828)) (node (lf 86322065875085) (lf 94905178124558541550665754) (lf 7181492323) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1679437) (lf 68727060930667)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 52232775721031) (lf 811091)) (node (lf 963870386419851410) (lf 12550856883) (lf 123709890928797) (lf 3252619)) (node (lf 86441664369572614550798358) (lf 1423171021246464028) (lf 59930430971941) (lf 3522869))) (node (node (node (lf 10268778629) (lf 3506539) (lf 10268778629) (lf 10268778629)) (lf 100616656707747) (lf 8707854109071898083468) (lf 16175177957)) (node (node (lf 46730922074117) (lf 1966192) (lf 46730922074117) (lf 46730922074117)) (lf 7449468971) (lf 123709622509781) (lf 974951)) (node (lf 88520954912905) (lf 12148162708) (lf 6510338079) (lf 3162383)) (node (lf 18143888220177) (lf 12819292319) (lf 61029808365639) (lf 3277119))) (node (node (node (lf 148437157003280) (lf 3506547) (lf 148437157003280) (lf 148437157003280)) (lf 57728185999399) (lf 1728595) (lf 13503521126143666995246)) (node (lf 117108257235077) (lf 62125695639569) (lf 14832853203) (lf 1007707)) (node (lf 102814874558611) (lf 100617327796375) (lf 53332287299617) (lf 3162395)) (node (lf 15100813457) (lf 15369609413) (lf 1908841) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (lf 55528894275589) (lf 14027366537) (lf 7449960491)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 32438747488291) (lf 12544200349672429731860) (lf 1085498367919587504)) (node (lf 100615582834835) (lf 3959857203) (lf 68725718556749) (lf 8255299679)) (node (lf 990879889489084556) (lf 105015911211163) (lf 15772459235) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 6241755205) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 1474612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906201741) (lf 103367511432038939215052822) (lf 2056439)) (node (lf 31337759301653) (lf 12550824083) (lf 139103053717709) (lf 3326211)) (node (lf 14966595743) (lf 34638576148527) (lf 13134568226422340206628) (lf 3473719))) (node (node (node (lf 11342585993) (lf 3211631) (lf 11342585993) (lf 11342585993)) (lf 127005875314855) (lf 62128917192721) (lf 139104127590605)) (node (lf 46732801187861) (lf 11879702695) (lf 14564384921) (lf 7986798647)) (node (lf 972861642219094152) (lf 1499191) (lf 123710025195679) (lf 3293455)) (node (lf 10625473221738958618640) (lf 12752126112) (lf 108203214782563847118569510) (lf 3195205))) (node (node (node (lf 11678236816) (lf 3187075) (lf 11678236816) (lf 11678236816)) (lf 89462576903014139050622984) (lf 6107619411) (lf 131957436268774)) (node (lf 117110136348821) (lf 1450159) (lf 16846151899) (lf 16980599003)) (node (lf 120409073868947) (lf 1107989974220161190) (lf 12986944728738332016672) (lf 3375389)) (node (lf 2885984291) (lf 125908377247941) (lf 62129454227497) (lf 3195219)))) (node (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 1044953874094915720) (lf 16846266603)) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 1342130966965370923) (lf 119311307530437) (lf 1085497268139327664)) (node (lf 118209782161559) (lf 3691405347) (lf 123709890978005) (lf 1720442135784439870)) (node (lf 2214846487) (lf 1126004372998078634) (lf 15772442787) (lf 3178801))) (node (node (node (lf 22541666230281) (lf 3424615) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613411) (lf 14832771277) (lf 132507057873125)) (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 129754184630412) (lf 9076770979996205891734) (lf 2056419)) (node (lf 84626873552489231146975240) (lf 93089501971846011145191444) (lf 9298167940976811344076) (lf 3514795)) (node (lf 12819095703) (lf 4228341791) (lf 130307497435301) (lf 3391803))) (node (node (node (lf 1207006482650996740) (lf 3408241) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 819750800968704162) (lf 14027432081) (lf 1957999)) (node (lf 117108257235091) (lf 12819226795) (lf 15101272217) (lf 16577650871)) (node (lf 32437673631771) (lf 65425170161703) (lf 123160269340830) (lf 3490067)) (node (lf 123705863954585) (lf 12752126112) (lf 127008828350631) (lf 3227975))) (node (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (lf 89464347826477860678582280) (lf 14698586323) (lf 62129856946257)) (node (lf 7822230218758660702340) (lf 1450153) (lf 9224371956933029675162) (lf 2072701)) (node (lf 18143888236565) (lf 9076653868811560468630) (lf 1013431976714764448) (lf 3359007)) (node (lf 11208532131) (lf 1026937276964839556) (lf 128108608659625) (lf 3424597))))) (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (lf 1351717) (lf 15436792007) (lf 15638241449)) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (lf 792726454291169416) (lf 981902380739747986) (lf 13577312605488510992432)) (node (lf 47830836387863) (lf 16174686353) (lf 68725718605909) (lf 14020088513050138345532)) (node (lf 88521223397525) (lf 1531963) (lf 6913040483) (lf 3391779))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (lf 15369314469) (lf 1925325) (lf 9224444023324234498218)) (node (node (lf 10403094675) (lf 1277980) (lf 10403094675) (lf 10403094675)) (lf 15771984035) (lf 990909030104334484) (lf 1007715)) (node (lf 819742003801809042) (lf 12550840499) (lf 139103053766813) (lf 3187075)) (node (lf 4228112407) (lf 68723570860085) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 15906611405) (lf 16980484331)) (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 48934106603545) (lf 1728691)) (node (lf 88520954929301) (lf 11363464596172608667668) (lf 6510338139) (lf 3326217)) (node (lf 18144022470681) (lf 12819325103) (lf 1062977070777794724) (lf 3277117))) (node (node (node (lf 13758603405) (lf 3359091) (lf 13758603405) (lf 13758603405)) (lf 31338833174565) (lf 16174948497) (lf 7584210991)) (node (lf 99516339658901) (lf 8781505959783715651750) (lf 6376087579) (lf 8389615707)) (node (lf 10404369013426501156891) (lf 93696104730989123407757334) (lf 53332690051105) (lf 3424537)) (node (lf 15100813469) (lf 1459212463857246212) (lf 9076843046387410583718) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 14564335815) (lf 7449976939)) (node (node (lf 11879456905) (lf 3473791) (lf 11879456905) (lf 11879456905)) (lf 1044931881915957384) (lf 48933972254741) (lf 132507192107185)) (node (lf 10256632915856673923090) (lf 16174686353) (lf 68725987057741) (lf 16980590812)) (node (lf 121506572230797) (lf 94905178115550791936065562) (lf 6913024035) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (lf 12148056197) (lf 5436448837) (lf 68726792478821)) (node (node (lf 12013723795) (lf 1376296) (lf 12013723795) (lf 12013723795)) (lf 11879669925) (lf 103367511432038939215151174) (lf 811059)) (node (lf 1253401) (lf 12282388643) (lf 139103322218701) (lf 3260675)) (node (lf 10805829787) (lf 1423205656064114740) (lf 57731139018789) (lf 3359031))) (node (node (node (lf 11342520453) (lf 3195245) (lf 11342520453) (lf 11342520453)) (lf 127004935774371) (lf 1712209) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 2064508) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 14564384981) (lf 974935)) (node (lf 720660063086346376) (lf 99517749035156) (lf 6376087639) (lf 3211535)) (node (lf 53328528777241) (lf 105015911309487) (lf 108203214782563847118798918) (lf 3350935))) (node (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (lf 57727112241161) (lf 5839167571) (lf 132507192090855)) (node (lf 117110136316053) (lf 1369121227842846736) (lf 16846135515) (lf 1007675)) (node (lf 120407060603027) (lf 105015642742935) (lf 12986944728738600517712) (lf 3244315)) (node (lf 8264866511433774596240) (lf 15369674949) (lf 62129454243941) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 11342749859) (lf 1044953874766020804) (lf 109412288176133265261609002)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831894059) (lf 12544182333624451366932) (lf 8892402629997261095088)) (node (lf 118207768879251) (lf 3557187619) (lf 68725718556701) (lf 8255299647)) (node (lf 990878240020267148) (lf 102816351084699) (lf 15369789603) (lf 3244331))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 8412526037914533249156) (lf 7315628109) (lf 68726792429645)) (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (lf 15906152589) (lf 9076798002144061571270) (lf 2023651)) (node (lf 31338296188951) (lf 1482805) (lf 121510330736797) (lf 3350935)) (node (lf 10671579287) (lf 34638576148511) (lf 13134550210374361710628) (lf 3506487))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 127005338427555) (lf 1513271052884082704) (lf 16980484325)) (node (lf 46732801122309) (lf 12819243183) (lf 15101272277) (lf 7986667575)) (node (lf 972865490711134344) (lf 34638441930775) (lf 123710025162911) (lf 3326223)) (node (lf 10625756950164884652048) (lf 1556656) (lf 128108608643239) (lf 3227973))) (node (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 89464347826477860678582308) (lf 5839151123) (lf 131957436268718)) (node (lf 117110136283269) (lf 11879702697) (lf 14967070875) (lf 16980598971)) (node (lf 981871590655615122) (lf 1107989974220161174) (lf 12986944727638820388896) (lf 3440925)) (node (lf 2886000675) (lf 117111747289221) (lf 1621357445551800420) (lf 3277139)))) (node (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 15369281699) (lf 1044953874766020744) (lf 15906726059)) (node (node (lf 1812127763) (lf 1245208) (lf 1812127763) (lf 1812127763)) (lf 11745452195) (lf 121510330671253) (lf 1007735)) (node (lf 100615985488019) (lf 3691405331) (lf 139103322218715) (lf 1720442135247568958)) (node (lf 4228128799) (lf 1126004372998078618) (lf 1053968771944571042) (lf 3211569))) (node (node (node (lf 1188963496839159812) (lf 3457383) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 30239724216359) (lf 15906513101) (lf 139104396091627)) (node (node (lf 29139004465171) (lf 131953878499386) (lf 29139004465171) (lf 29139004465171)) (lf 129753781928076) (lf 9076798002144061472918) (lf 2056403)) (node (lf 84628054252200188107210772) (lf 11363464596172608782372) (lf 8265136760400524181660) (lf 3547567)) (node (lf 14966579351) (lf 4228309039) (lf 1062977070778040516) (lf 3440955))) (node (node (node (lf 86321394720901) (lf 3441009) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487970) (lf 132506252353741) (lf 62129856929895)) (node (lf 99516339626131) (lf 16040452267) (lf 1008925627905638552) (lf 135805122822326)) (node (lf 32437539397651) (lf 93694038668630720082395158) (lf 122610177982622) (lf 3211543)) (node (lf 15100813471) (lf 1441952) (lf 131407143297191) (lf 3260743))) (node (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (lf 89464347826477860678565896) (lf 14295916691) (lf 62129856946225)) (node (lf 7822230220957683957892) (lf 11879653521) (lf 1810525) (lf 68726792364093)) (node (lf 15944730714125) (lf 31339772813353) (lf 1013431976714698912) (lf 3522847)) (node (lf 11476967587) (lf 1630279) (lf 16175145191) (lf 3473749))))) (node (node (node (node (node (lf 141839281831940) (lf 3424599) (lf 141839281831940) (lf 141839281831940)) (lf 29139809902627) (lf 14027382981) (lf 16175145129)) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915957412) (lf 1744981) (lf 13577312605488242360368)) (node (lf 47832447000599) (lf 11879653521) (lf 53332555767885) (lf 1711436585126035516)) (node (lf 88521223397517) (lf 34638710399019) (lf 7181475939) (lf 3506467))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 1925339) (lf 1941613)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 15772115115) (lf 990910679573102740) (lf 1007699)) (node (lf 963857191877664914) (lf 12148170915) (lf 123709890928845) (lf 3195139)) (node (lf 6375596055) (lf 68723570860061) (lf 55531981545509) (lf 3473717))) (node (node (node (lf 9731907717) (lf 3359083) (lf 9731907717) (lf 9731907717)) (lf 10847144907794660253730) (lf 14832738445) (lf 139104396091621)) (node (node (lf 46731190542357) (lf 1867876) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 53332287348761) (lf 1126035161941164210)) (node (lf 88520954929289) (lf 99517816152213) (lf 6510338135) (lf 3178765)) (node (lf 53328528793629) (lf 12819325087) (lf 1892455) (lf 3326269))) (node (node (node (lf 918820095555379332) (lf 3391859) (lf 918820095555379332) (lf 918820095555379332)) (lf 22542605918217) (lf 132506252353681) (lf 7449960551)) (node (lf 117108525703317) (lf 1450033) (lf 104576584825608357357961242) (lf 8389615675)) (node (lf 10404369013426501148690) (lf 93696104730988573316399126) (lf 53332555800657) (lf 3490073)) (node (lf 10805780625) (lf 1459221259950268420) (lf 9076870068535266164902) (lf 3260747)))) (node (node (node (node (lf 10872832132) (lf 3359067) (lf 10872832132) (lf 10872832132)) (lf 55528894308389) (lf 15638143175) (lf 7315742763)) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (lf 1044931881915941000) (lf 51132995510293) (lf 132507057660081)) (node (lf 10256777031044749778962) (lf 1466419) (lf 53332555702301) (lf 139105000063196)) (node (lf 720662262378037388) (lf 94905178124557991190806554) (lf 13060772241828668530722) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (lf 15369412773) (lf 6241787981) (lf 68727060930661)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (lf 11879669901) (lf 103367511432038939215151126) (lf 679987)) (node (lf 18143619768341) (lf 12282388627) (lf 123709890863261) (lf 3285391)) (node (lf 10805829783) (lf 1423205656064114716) (lf 59930162274341) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 62128917192781) (lf 16980517101)) (node (lf 29139004465157) (lf 7449468967) (lf 119311441764505) (lf 974903)) (node (lf 7969714099905612644488) (lf 99517749035156) (lf 12913153249393756520478) (lf 3244303)) (node (lf 53328528777233) (lf 105015911309471) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 31339370061861) (lf 6107603027) (lf 132507192058031)) (node (lf 99516339626117) (lf 1369155862660497448) (lf 14832853147) (lf 8255135803)) (node (lf 120409073885339) (lf 135802505322647) (lf 12986944728738600517664) (lf 3277083)) (node (lf 1335331) (lf 14295801989) (lf 57731273498665) (lf 3244369)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 972891882010476680) (lf 16040960235)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 1342104577880973346) (lf 12544200348022960848916) (lf 1085498367919390896)) (node (lf 100615985504407) (lf 3557187603) (lf 68725718491165) (lf 1720442135784570974)) (node (lf 990879889489035404) (lf 138001260044443) (lf 15772475619) (lf 3309867))) (node (node (node (lf 22541129293829) (lf 3359079) (lf 22541129293829) (lf 22541129293829)) (lf 1368103) (lf 7315496973) (lf 13429734148749317144652)) (node (node (lf 15944596496403) (lf 1490998) (lf 15944596496403) (lf 15944596496403)) (lf 96768433094796) (lf 8191327264458147414166) (lf 2023635)) (node (lf 31338296188949) (lf 33538930286629) (lf 139103053717661) (lf 3449251)) (node (lf 12819095707) (lf 4228341815) (lf 13134568224772871192612) (lf 3522871))) (node (node (node (lf 756688309946753156) (lf 3342703) (lf 756688309946753156) (lf 756688309946753156)) (lf 127005875298467) (lf 15101206733) (lf 15906676941)) (node (lf 86321931657363) (lf 16040468655) (lf 123709622493337) (lf 16577781975)) (node (lf 972865490711117960) (lf 30239992635415) (lf 122610245099679) (lf 3490065)) (node (lf 10805829789) (lf 1556640) (lf 135805726957799) (lf 3162439))) (node (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (lf 89464347790445215167578120) (lf 12470404365078758055954) (lf 131407344877742)) (node (lf 6641530511650192507012) (lf 132503030849705) (lf 14698569883) (lf 16846250171)) (node (lf 981886983952621714) (lf 1107986125593821334) (lf 1013431976714764496) (lf 3490077)) (node (lf 6644097059) (lf 125907840311429) (lf 132506789404901) (lf 3375445)))) (node (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 1044953874766004360) (lf 16846282987)) (node (node (lf 5570256915) (lf 100066027552796) (lf 5570256915) (lf 5570256915)) (lf 12550791339) (lf 990910679573217476) (lf 974947)) (node (lf 118208171532435) (lf 3959840803) (lf 123709890977949) (lf 1720439936224313406)) (node (lf 6375612447) (lf 1126004372998013082) (lf 1876069) (lf 3309873))) (node (node (node (lf 1188972292932182020) (lf 3506535) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56628003282983) (lf 14832738501) (lf 16175177963)) (node (node (lf 46731190509587) (lf 1523770) (lf 46731190509587) (lf 46731190509587)) (lf 129754184581260) (lf 9076798001593970114710) (lf 2056371)) (node (lf 84628054252196339615170568) (lf 11363464596172608782356) (lf 9298167940976811278492) (lf 3178761)) (node (lf 14966841503) (lf 4228309023) (lf 1062977070778040484) (lf 3522875))) (node (node (node (lf 9731940485) (lf 3457393) (lf 9731940485) (lf 9731940485)) (lf 1035927981531652258) (lf 132505178579089) (lf 7584211051)) (node (lf 117108525670547) (lf 12819226791) (lf 1794139) (lf 2056315)) (node (lf 50031738724379) (lf 93696104730989123407855654) (lf 1843297) (lf 3277079)) (node (lf 88521223381137) (lf 1613893) (lf 9076870068535266394310) (lf 3342663))) (node (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (lf 97318121824421) (lf 14698602707) (lf 62129856913489)) (node (lf 1237015) (lf 16174686377) (lf 53332555817045) (lf 1711436586065690716)) (node (lf 85837127537679366701088780) (lf 31339772813337) (lf 1013431976446263456) (lf 3178785)) (node (lf 12013838499) (lf 21878194247) (lf 132506789404841) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 14564253893) (lf 1080992019110461608)) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (lf 8560081976655523119240) (lf 51132995624981) (lf 13577312604388730732592)) (node (lf 47832446984211) (lf 16174686377) (lf 68725987057749) (lf 139105000063196)) (node (lf 121506840682651) (lf 94905178124558541550665770) (lf 6778806307) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 15705260236) (lf 62129722712165)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 1761367) (lf 1007667)) (node (lf 963870386419859607) (lf 12148170899) (lf 139103322218709) (lf 3227907)) (node (lf 6375858207) (lf 68723570810909) (lf 59930430971973) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3457387) (lf 92919001325701) (lf 92919001325701)) (lf 10847144912193109418018) (lf 15906480269) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 1884262) (lf 29138736029701) (lf 29138736029701)) (lf 3154468903) (lf 53332287332377) (lf 2023543)) (node (lf 119307817394327) (lf 12148162724) (lf 53332690001951) (lf 3326221)) (node (lf 53328528793625) (lf 12819292335) (lf 61029942616135) (lf 3244351))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 57727112241189) (lf 1080987069898653840) (lf 7449927727)) (node (lf 99516071190661) (lf 62125695688745) (lf 14967087323) (lf 1007723)) (node (lf 102815008792731) (lf 105015642841239) (lf 53332555735073) (lf 3522841)) (node (lf 15100813465) (lf 14295867589) (lf 9076870067985174806694) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 14564253833) (lf 7449960547)) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 12544200349672429731908) (lf 1085498367919587536)) (node (lf 10256777044239291965458) (lf 3691421747) (lf 68725987057693) (lf 16980476124)) (node (lf 990879889489084564) (lf 105015911276699) (lf 15504023779) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (lf 15369281669) (lf 5436448781) (lf 62129722662989)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 15906201765) (lf 103367511405016791359471638) (lf 13651140118577370775602)) (node (lf 13745439023113) (lf 12550824099) (lf 139103322218653) (lf 3293443)) (node (lf 12819112095) (lf 1564735) (lf 13134568226422340206660) (lf 3424567))) (node (node (node (lf 10268844169) (lf 3162479) (lf 10268844169) (lf 10268844169)) (lf 127005338443943) (lf 53331750395921) (lf 16175177933)) (node (lf 46731190509573) (lf 7449600047) (lf 15101272279) (lf 7986798679)) (node (lf 972865490711134356) (lf 12148048020) (lf 123710025195735) (lf 3260687)) (node (lf 53328528744465) (lf 860289795624386718) (lf 108203214755541699262988326) (lf 3178821))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 57727112224777) (lf 5704933395) (lf 131407411994799)) (node (lf 117108525670533) (lf 1369155862660497424) (lf 14967070931) (lf 16980599019)) (node (lf 102815008776339) (lf 855784546461073558) (lf 12986944728738600452128) (lf 3326235)) (node (lf 2617548835) (lf 15369543813) (lf 62129454243881) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 1044949476048404616) (lf 15906726115)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 1342130966160039970) (lf 12544200349672429617172) (lf 1085498367650955440)) (node (lf 118208171548823) (lf 3959873587) (lf 105180088500219139439820828) (lf 1720442135784570942)) (node (lf 1302559) (lf 855786745484361882) (lf 15504007331) (lf 3326251))) (node (node (node (lf 22541666164741) (lf 3408231) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 14027432133) (lf 13429788193594314408012)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 129754184630436) (lf 9076798002144061571222) (lf 2023603)) (node (lf 48929945329673) (lf 33538661720085) (lf 139103053652125) (lf 3482023)) (node (lf 14966579355) (lf 4228341807) (lf 13134568226422339960868) (lf 3359035))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 16174948557) (lf 16980484301)) (node (lf 99516071190675) (lf 11745452199) (lf 14564368537) (lf 16577781943)) (node (lf 1269787) (lf 34638307581975) (lf 123160269373598) (lf 3358995)) (node (lf 10805829785) (lf 12752126112) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (lf 89464347826474012186542088) (lf 14430150867) (lf 1974385)) (node (lf 7822122132367603810436) (lf 16174686383) (lf 16846119067) (lf 16846119099)) (node (lf 1286173) (lf 1107989974220062870) (lf 8302034753247350751392) (lf 3522845)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 15638257893) (lf 3391829)))) (node (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (lf 12148088997) (lf 181426532859980) (lf 16040943787)) (node (node (lf 82814444134824463330082835) (lf 116558702215196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15772016811) (lf 990910679573217428) (lf 974931)) (node (lf 118209782145171) (lf 3959840787) (lf 139103053766869) (lf 14093861976347205419070)) (node (lf 2080595991) (lf 1126002723126591642) (lf 57731139264581) (lf 3375413))) (node (node (node (lf 1188972293469052932) (lf 3539303) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 56628540153895) (lf 15906480325) (lf 139104127639781)) (node (node (lf 46732801122323) (lf 1736788) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 1777753) (lf 1859795)) (node (lf 84628054252200188107210760) (lf 11363446580124630417428) (lf 9298154428528259072156) (lf 3211529)) (node (lf 8191210140627843104918) (lf 11732412989545260630046) (lf 1044961022799544484) (lf 3195197))) (node (node (node (lf 10537279629) (lf 3482023) (lf 10537279629) (lf 10537279629)) (lf 1384489) (lf 16175079633) (lf 7584211047)) (node (lf 117110136283283) (lf 16040452263) (lf 6376104027) (lf 1024123)) (node (lf 50031738740763) (lf 93696104730989123407855638) (lf 53332690051161) (lf 3375385)) (node (lf 10805813401) (lf 55531042086981) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (lf 92919941079177) (lf 14430134419) (lf 62129722695761)) (node (lf 30238247673875) (lf 1450129) (lf 68725987057755) (lf 1711436586065690684)) (node (lf 85837127663781805736280084) (lf 31339772715033) (lf 1013430876934635680) (lf 3326241)) (node (lf 11476983971) (lf 21878325319) (lf 15638257833) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p2397415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63a543c30900a20a2a542c31107460d02541c6df0e311c86438872100091f4e43687d292cf014c145474190da1d02402c56d12ce2012540c2f907a529fe19e8a7d9222124253dc6e514f3143c38047e98fd2107a53bc33d122a04e253ac4c7019629d2489c32306991e8626380cb0a0e050448987a094eb050448a833c94e718943864a71861e0d82537c4770996127a536c51f09f125d61ba837305ba25d2207c4b7081e12f2535c36f04fe0d2a534ca5b13961c024c5c3a31315299e1a58a658d861282531c6a70d561c0c530c82f0b61297e029841894bb16242c588da94b7141c2484a598d4a124252bc10101fe239a52ac20d11e70c3c19f47f7874623ca3d0c7a10fee294e19f8a518d5a12424b8c54109791e364b8878c949f1c0c526c9cb0921292e124893a94930414369835e948f07844bd4a4587a2290e17f82f100e11e66175879900d129060e5857293071bf4417c983105d1d9e31686fe8ec721bc3b1473b8e761d9a3a5c74b00d10ce6188820d07020ce451fc915028128f62c185ca947703ac1a44a39875e0f6251bc0f106911cde39b878c946b089c1a34a33845a0d32518c5f50b7928be08f83748fc71f8c20f4a2d92261fda515c563027505d60548174945316cc3548492944f04641b94a2583be0652511c5f90b7928860658492943f072c0a04a1d828a0a0a50dc6050d31204612483708fcb2044396c41f0e5a1f9250cc0630579285e11d83b106b9285635d83e709961272509c2d703fe0aa20bac1b302e91d96410876494230fbc2df47358f461e9439a873710f620bc38186a30b61283e08c8374941b163c36a84010bee178a505c6d1047e0d724d5c6e5076a1b344d586fe941316c435186fe940f17b411f8272940b0e641cb86f7036605ca501c9ad0e1210f44d749f98a3e27e2400c8851001280619483c1073527fe3a788530f9127f6114828893f7023403849f988f2128a4fbc58f07d617dc2df49f584520fdc2df49f38c761a3a4f8c66b0b2a17724f7c54f08fa12ca4f6c11500e127ae47a89d893d311e424e4883910622143cf49e791d221d217ac2f500e1279631c85910b75278e07484a093c301241f684188fbf0c2c17b80708e471c8c3ef841e93bf197c2a2871a93bb160c2d849db90e61c924ecc6df0dfd275e18883a3068223d437f49d590de21ea4d6c70f0e1618ec32589ac93a711ac256471d846a094446385830d92173238dc71d0d361c6a4e8c6eb070d273e35086a70e31238e471833a939b22c410688c4939721ec3fcc86f0ff126de17c89b693931b341da835e938f1a9c38043cd8eea01c40b383cd07351dd614e8774938b0b7414549c387d616ea4e0c65f0d0126fe36c8372937b100425e49bb8b2616f24dcc7e1083d1dd61e583988e731ce43ba49b784260a0a4dac2a1073d25ee1e1897a9367151438c49b187360e7c4ccc1af133126be37789ad8de2109a4d5c719125a21d24d4c28b03f20a324a0c5070ae520d64a08834934f0f041b949a5849a01c24d1c9110925268615082b6933f1b0c1d7839a933b24441a0499b86620cbc006499985b201c24cbc58f0b75265611689938ca616f24c8c219068d1f6e42987da931f100436a84b8931b11ec250498b8dca1c024c4c6b30b79261e1b989858d620e6a4c1c85f10f9260617c821f051925fe1f585be92fb0ad415b844700c925ee1e2807092e709344b983c712f31adc1bb497784920cac1b742d385a625d60d7807092e70f1c1b749718e6e1e923bbc73b0eed25be179807092db2164415c879105525ae10a834692d311e424f44378836106421b83f892cf1cd440e49518d7e164c4a884a092cb11ac2494963874e144c38149618802178a4afc3a1030124d649a87f692bb0c9c06b834892b70be410f828292b3194c384495789ae03640a8479190e61e424aac323068d136626c88c292a7135c45f495181b20032416c86f1059253e26888c0929b180c113828892970c1c34b4949925a20624a3c3270691251636085be928723a43c44941910a215a49fc3b50e311eae3d588850ebd24f6034841f0e9621cc3f0493b86e20dd40dc812489331afc24c85be9273149c24f481f9042207a49bc56d10ef21dc49ac879103524ce23b84b8926323bc42c492f864e037c1a4483990de20e23dac73b0f6924b64428882925720e44378888925320d42e64927836602a409149258a8a15b2491c5410e29248644487af90de1eba48fc4ad123b222448dc86f10091ea639d87a8923311dc2594917827a24563d0891390f21d82431c6af0e02218c442887492231ff43d3490f81b211ec24f490d8a261c02485c8630d5d1cf6034803d0e9221c439e490981e20d32483c4fb0df9241602f82bc8ea71f74399c0690e661d4a481c50f0ad9240602f809291ff07fc12e48fd87ba124a47dc649045a16f247cc20d067523de1888703067a23d646b887a8ffb1ce43fe48f386220cf2478c2bd057207ec15448ef90f221da476c82911d7221441a48e9910a1eaa473c00500d21c94439874a8e530014393c7290e4d23962d888e38f4a238642f882e91bf0c3c19e48dd90f21fda46dc005083e1c9c43687e291b3109429f48d78e6a1e8a46ac6e50dfd234e43c87a08f331d24438879891a3087c1a3439187220ae2467c2430cc21732286c44d0a1a15ca466c3eb0939) (q (ReplayFast.packedGroup 6 0x7413d4b7996ea20825bbc44d0a0a15aa5bac4910862124a5b9c7250f0d2dc6236890a96431b542fb8b2096df194c3864b4d8dd62da45a6813a96db11b427e854309c92dae235846f13b6043a5a6c6eb034a2d325b4c19b033a1c623bec77d03a52d9e375854916992d9637583b716c7198c38b4b6196a616dc1ef882096bf1f9c4444b5d84560d3a5adc62f0fc52d661e487de96af0ebc38b4b558cbe1b2438a4b538c4e16142d84b5188da13f42484b4f8cba189c3414b4d87721c62547c3e9151d2d2e1f485f70b752d2636588c0944316cc41988310f521ff419f86ad14412d1e3918744968b0f6c1ea83c914852cd659a84b896870fec32c85dc96831f6418983fd067e172c59fc7f30f492cf62c185ed0b612cee22987230fd52ce6328863f084d2cde400875e92db25b43414b358242155c2594b33898e0314284849096631bac4d94b2f8016002407b4b2d8dd62c6a595c3ef0b752ca61908346964f17742f18b2585be19ca591c3dd0b652c86200858f141a177416f867304b218540fc85bc963f1c5448e84aa963b13f428287e893671b2c4d94b1b8d92197c38b4b1994da232a58bc72f0fb20ffa58ac6d1047e17b458a4a2b820a11ac263879f0f4e20043b287fd14552c562c185ce9457205c51584909627219c19f4b118a86152449e4b0f8072073c0a04b0d9182231c11a8a0c96170dfc0a0813b0072295a584c03704ed027e23780ff013d2c1e37786f10ca2109a582c46f09212c0e366823b0cc60d74580c9210e2d2bfe07680db00192bf6065833c95f70c9c06d834895f303fc09d4af7889a24f257ac3fb09692bae3088005800a1e5414b4ac9876a1b3418b837f139226e41ae4a6d8e161c3c37786f113af195c21349b9847608dc52b4985827a1eac4e444af8f66202425748858d9a0d7243cc1b3015204a2439c05f056921c635d849e90db0f0443783d105e2290c08a886c90df0be41e8486d86520dbc1b986b10dae0e64150825a90a30a84428842690d70cc4564842690d30c3c424833d10cf234c3d644f98dee13e2432c16d0dee2802189c313062a1ca221fc43f15aa0ae422084a2887f110c21f84a290bf0bc417f885290bb1adc4c2485392f601c40b38396909f0cbc1cf484b8d86128a424c30f06bd1796187835c8bc3178435985e4908f05c400648458052019241dc2b9104f18f421348258dca275a40bc6d315d51f2e3788a6c8e631f2c39847c58f961f123cbc7cb0f2d1dfe3e5877e8edf1f2c3b747478f961d1a3a1c7cb0e85107e40b841e80d3205c0344005902e0012395c8530e551dee436877a8fb321b43ec475990e61d62410c87313711c964398724901f21cc42547d190e61f423dfc8730f7d1d2643887488fab21c4427476990e21da23e6c8710fa906a63e681a88f1f1f343c747e790de1f9a3c2c8790f091de643c87788eab21e43aa47b990f21ee23a6c8210e990216410808490132084404478190be1e02406c85f10b91fce42f883a8f0722143c144e5910a13923abc8850ead1d464428750813f221404f46af90d21aba3f8c86b0d5d1f9e43386ae8f0b219435746139092184a3c1c8450c251e0642386128b1b209c2c6477b904a1632272c80d09c91de640784e488eb1fcc23a47598fe211d220fc7e7083d07de3c281f68eaf1e040fb47558f0607da0d4c77b03511d463bc81a8813f1d5c04f474d8eb2027a042c755010901a63a880688e931d24034472f8e9a01a2002c72f00091cae39580048e631cc400243cd86520f32575c4c315d5261e1948986919f1b444674a878c0a2a1a536c47914d9278626b89e08eeb0ca43ba49c9862e27224a6c05312992646192899091ff0b5c47f4af38cbe2bc62c185cc95df29643804aed8daa10042ee4aeb88d604142564ae98802297a3a7c74f00d1276e00289db0eb512ee28984ba95cf0c54189820b0e512b9638b868305ce1c5434181a705d227fe4ff83be95c7093c17148b9820a22e2392c72500092b8602182828f7b21ec37f47b78f9a1ef2169c8850f6d023604682d295bf164c1004add823e0dca56dc6ab067d242e442890a92030a841cc48518dea0e623b5c04f12011c9e0b080050e4e1daa3f0c41f0cd21f84439885095b315042594ad78db204841b94a5194a20cf256ac443088a0ae2569c22105052b465268700959f014c0aa4acd8d7e1aec3114acb86522b2637a82a507312b1e21c84430d292b1632485c295872aac247477d8efa01a20e8c06903a21df63a488710ef92b06036806b079d12ee1d380d113a912d625a86b509752afe36f8700957b1b5420084ba95771c8c3e749ff93fe01a23a7c8530e9d0e7637e82030c4a0af21cbc39d0d7a0e5a55cc30f14152ade2768ab5031a01844cd4ab589d613b41cd490188c62402559c05f03192ac60e083d692532214494453f82ee14fa557c63d0d291e3619f878d04e52ab61d7839895571aa424485b2955318942e14aa788d612424d2c37306e204544d24aa5849a0dc23d1c6df0f452a8e34b8699088618542134aa1805603ea54fc3af0cb21c5a54ec4e909ce12ca54dc43d0872104a491c65912452a661e483c700e12a5e182896e952b04640a948d988462362549c6a5091d2a4623584ae951f18042dd49fd809627f24eac33d0f471e8c4ea8700951b084c15082b495170a841004a8982d2) (ReplayFast.packedGroup 6 0x132449c4cd1865609541ba4ccf829e007c0a943f980460fe2666c51317b5332e003800b0465332606880c3112d331e287893694f31b7c53c4a2f865a28ba631c323073525e6631856a86df25e41b74cc58d4a1c520d5c1ab13f5330e325863b084d33061f68a6684cb09941b04cbf94b21bf265ec20d062a02dc19f4cbb8dc218ac37f4cb98d5216ba65bc5ad171e11b42494cb58a02150c2b64bbb8b0a2eea659c65f0b990dde18282f3153201c408a837692af04444ab493382321b642668932981b1b5c60647218e421f3c1f14cb1822a054a657c155035a0542656c2c505821732655c0bb067932a61048728994f17d44cb4ca5841a16da5e0c5f517810aa615e82b50c7a0aa264ec1e11939328e335859515d932861838284993f19ac2ca85de993b07540384c9b8b1e28345f68aec993301ec03e8686981310046044c9780fa01e42b84c958d461c0a649c82f13b1245e2618105061e032c48b8afc99230ebc1e94c8f847608dc473426584ca04f2091c1bb0245312e1bf8c4a991b300c3a54c8b89ce2a8a4a4c719129215b2644c62b040e236a643c0b901921c92642cc0306c12c0636685e30bba08d432c8b010bc9320e4968bf699031ad42504c7f8e021bfc21984ff0fc531b632f8c6c98fb031c18949dd8c5a08344ee4c6983c2075454c8c6898f71a8c37e4a7d819629f4440887b0f521fe45284a7d8196271c3808afd0d4a29f263cc5f1041a09ca63bc2950f0531d631486e10dfd31ce1f585c298e3198c32e893c95cf0d0c573833c94d311ac2838a6898df11ac0658a5a926f24dc3804289803e00ac144461b8442018415e82b50c360aa2481c1cb120531b658d892b0ba1042e04b810a947b17ac364865f14792bce2f58af2987f0dfc61f44b197ee24742584c6b86561b5c12a837898d3290c1e94c67897212cc0dd80a10245319621e83f8989f1ecc3d788091112313a49ac9350ad9247e1b88375075e03f448f871a98c724d42474c5d8dce3172630c6630e35317e23584aa96b7189c5ad4c5d8dd224f262dc0e30691316628f849e98af1ba438a49e387da278a57bc45115ed315608284c514921ab42564c538d5216d2628c6990d1e0b5433a4b3d841a2cf2627c4ad0d4a26ca626c3fb0961312e356869f173520d641a868498930c3c47c4835906a172a5e8c6a517ed25be6248bd1153207544b783d29893078418283da988f1bbc38447ab86c21eac09e4c458a12310e23584910956310646e8802987f032c5158a549347032c4d14c3d92161e7a61dc3f70056170a61cc325043a0d1a61bc4ad166e04ea61ac593043a25fa619c1cb0275280e322870914061ae42dd4c3192422c6a617c21b185b08bc0064c2b8d86127a614c6ef0d89309e26b84a0984b1f9c43d4c2386c20d7439581a30eba0432526c4c7061e032c1be8a5b12220cf2486c0c50a2629344864c2188ae112260fc211067d24061978900983b0cc40b4839a97cf29245f3881685eb0c2417a4c1b843e2552510c32106e1269e19489a693470e041068a210d561aa44d1833e98330ff460bc7d90fc528861068a208ea717342e5823d0ea60ff260ac6a91665304e0d6812282531fcc3d840ab815604a2608c03701820502607c6a70e2d303654c837106e6095c4f64c0b88e211cc46d4c098db204644994c0786563016196800c98070c6418d87248fa30f8c3e8873e98030fac2df8bff8d7e1282402c4c7100a205a5fec9d917f724c434147638ec620725fcc30107ad2fde36585450e292fd6316820d0dfe23d419d4b438d96200449684ab16861c525f9c37f17a52f260628513179224325e7c3a3179e2fc647a898a97df0c041ed4bed85be0962516ca2d02792fae1168ac497d316bc354848e8c1b0e2404d8387071218340b0876f0fd12f9e40487b2928b08b44a28bb497cb047c23f898e92cb130c4b24be381b60d325f0c4c70a0e2f2437e4bdf86420d2a5eec327064a00325edc4c3154d25062638451039e25025ecc60f12152f5e0ac81c302fd2f5620085dd0bc62cd416f84250ce504b6283846b0d96151452d84ad025a15b25e9c3b5062e2cc44908a4897a32a641ea4bcf87022e225e6c4c714b52f2e18b83b51416248459643b387660ec43974bc990f61fe424b4bc790f61fe42474bc588be133c2bf4bc381b606525e0c58f11f52efe015800c977b06640d2856c863b0c742c38784863f0c7c2378784921b1b941d2890c942f0c5c50b4b91862e04045c84bbb8fc6161c3944b6390422e1c5b1893c977317ec5dbc6d70b2e09542ef4bb5845a0d1a482c90507a12ece41588dd07c2083c5144bb1862e2eb25d7c3b50e2d2eb61da838c8f3b1e7417746358c6a213620f884c975711b424747e58cba1c5a28bc7e50a2d2ea60cf8388974f14445d2c6310df92e8e193800c96f72dec1f24b858b0e2e125d0c58f0bee16f25cfc47d0d8926f636a89bc973b196c2e54905920a2a625acc3db16b20f525cdc35d13720d7a5ccc5930b8100c60308030972f09ec0f78278972b091c13c4b9380c611225c8c3b306bd2d865a98b610c5e20825c7c62f0c4e16b43f4873108de02e42494b8d8a821c62383c6450e0d2e2e01c81c902812e261888afc970f0ef41dd874a970b081c2d84b83839a15ca5c0c4fd0ad92dfe1908348885b10b4215849696fb207c2b84b7b806e))) (q (ReplayFast.packedGroup 6 0x348c08f800d04521c72099cd1b1162021c45e8d31115602a4462855d0cee230436584c50a8a12c446384030cbe0da4401881b110e2d5468886dd0d4a232c25681330ada13ec5b743698c0623041e0812b11ba257c4ef8217045200341b4893b0d66292c69984db19ea104a525c229042e003449d86b30c060f044e18cf5082e09fc1b781b310b90da61828051082e023c1ec40879162346c69888ab015223142ae86770dd60da404384b1118e100c5aa888711ba088c4af49fd81ba228a4efc3dd07d6277c45f495f8c062304095840d12be27f4525893b001927f6359897f0b7e22fc1ee89df8196259249dca991276093408d495f8c060fbc6828cf50b8524ee4fe8c0506e1021e4588d1b1a6222ac05488c50db22584043824d0492088c38ec6d90c06103408d8d25001a1b04508440d860a33521b4c8b11a3634c445580a9118a088c69888ab1a3622c405488c519a615144608961010e09342a0871d1a4a1b043618d2b06d212dc203840d0b7d1c7669888ab1a3622c405488c5060a0144301828c810f231c188871d0656204410b8593075e2a641008b2d060a0a3c44782830f6e021c4e883a31196194c15e471d945e0034114893b15320dbc090871d00e124ee1828ae08e3b0bcc1e383d28b3703bc006410387820ca41b840a9825634a425888c70cbe17ac17c80a91182040c38e8a4b0b360dd41b7832d15320034310c05115a5166e38e84b1118e197c2f5812b0d9234e441480a91182131417c85830aba06cc2cd86bd06e2345449d891f1532156445f80510506080c67485b311960f743e586ef1a6a341a2cdc12b0962231c32f85eb0d9234e441480a903661c7446087710b06280445e86eb06222fdc443878508d204ac0d988c7140222f452582f90b3a0f4c54c836700a21b14141859b0406185c3108ce90572232c02b805f0e1a228c27d81cb0186257a38ec2f907a61ac425888c70cbe17ac09586c91a7220a405488c1098a0be440c8583075e2a641e089df00a222f444482830dd60c4410187e719c633a42358625119622fc38684fb0a6a15b40e588a28207131409586c90cbe17ac69c8857103208d438e8bd1107204cc08188890ada15c438a8d110e3613ec36e86e70dd2232c57b82c314e61a0a054c8c70d92167436c8cfb04921c7441c88890e2a1c6c36e86eb075e22f41948a01134e2b2c67b8ad70152166c5cf81729a7323ac496871d0e2a1c6c36e86eb075e22f41b7832914020dc436c81b2896309442ff8961118213142588d3795320144182828a89631b2c36b836f06e203f436083290bc6177c45e83fb0cb21bac25849618bfe1b5c12889609a53151466988c11a7634dc67d4961880225842f1830505e634a269bc5451182334c2a0859d046a094412488c70d92197c2f58cd9106e23ac41588ef10ae338c340868304060cd42b082e50e0a232c69e800d009634e414686430cae109c2cd86f108fa34dc1b486c49a6f34dc25e4d3d823e11fc68b840f096e10341464d3b8a8a230466985490a861504312862f0c4e30643f482f912c2231c51e883919f609341248d39111200343648d3a9a73012c69c4d3b823e046c4d38073117a2d943994d39849a0be4110828d057a01740388d2502421b0c6958d37881a12da67dc2f9145e33ec006804b15a533ee4088cfb136d258612885ff1a6e258260cc5450a8630624fec60313f934de36086b304a217fc67e4d358a62109a699c6030b7534c61c088b09a5f1bbc31f87089a5b20e44448b2c91fb160435488fd0b7d32de1048cb69a571b0c1b484bc9a531b046924d2787ba18945f04d2595322b5c0384d23865209341e583709a43127424f802d0142003268fc5370e1d347636184b280870c14021828c9a3722c41be88b48513002400f8289005a0a342df82d10b1e09723c0c7811115292e0058a4a9a3323bc3814d1788fe047c25e4cbb82d2064a63fccbb18fd34561ba81b906e1344e0de84bc9a231b7c38a4d0f8d32337434b4a4f88d6144c0628a4e9a1b120c3624be98e0621ec3fc882d17d1016e02d818c97c70c9c5f148778396143c2b988770e09342e14280210515292e1958a4a9a130884146481186562042683c47b0142128a098c4c50261341602583ef082d340e02f81909a030f7467fc44b0066105a0d9c0a9036533f61b8828b19f7014454c4cf786520f041b8824d05f233da498c62d0a0e1a0c49886fc924710045768923096533e60258229051933d621d84668cf3130428385450dbe21ec40e88890dfa15ac33c8bf682631b2c098496b864a25aa098c545026133ce1da8b30826b1bcc631413188d604c409a813319e6296a098c4c50a0e15b440c881b100223744e9813117b5247e23586cf0a8a33d432f8235123d324e3168c9319d133de64e83d099eb197c3658cd917a220e407e888906e60ebc4ef4cf39882274a678c3d105c63272677c49f01be0032676c8191002274a675c3c107a533a63168ce299cf1b345c3874b19cb152438c4ce38b0617ac2d84cdf8c5a1b7c66f4ce18d922bca08dc32d0235337e37e8cdb8d92336a08dca99023601c266ec6150ce9336e32f887511d633625e8c5450cbe336441e8839101222245e884ac99b3160c2f585cc8237046c1b94cd780a60a3266ac0510519334e36c8545118106ce0d9812492731f8c149872e8993) (q (ReplayFast.packedGroup 6 0x2f1645f8bc51186131c34f86a101960e0419f87a70ffa34f427d839d163130a62f885b0978b0e745e288ca93df231446088c71ace100426785f704aa27bc5f2800d16720fbc4cb4bc594da14ac28d842708771bbc25843cd840627343298ba0873b032c36688b50d92231c1c083330d3e1a6c3508bc507460e9c45e88a307822194565842708760e741e688c3179a1ffc3fc87a910f60cfc37e89cd0c4a2c4a1e6c06303c614b40c8816714850e7636688b508760f045658865084e018c065869f0d361a841e688c3179a1ffc3fc87a910f60e7419f43cd87822b2c432842700c60b8c0f1852d032a0644051800d0056007c1e6443b87822b2c432842700c60b8c27d85071186078c0ca81910146059c006802b003e290c1e6c2b5057a0e5421d809307992f1634f80cb0d420e0457e87a70ffa2f3446188d710f61be436588c10d3612ec4ec8abf114613ec0f18c29178a355a614cc290d420e0457e88d710f6276431286cd116a1b2c46086c9118e16746b38be50bee095400683ef045e170a614c69f01961a841c08afd0f4e1ff45e688c30d96133c46044c9899200b45f2840107ce00344f784270656165c6144b35918e230445a80a9117e10046b08919166a13c427386c5093a127c0168c069ad31bcc3864d67918e230450688c49acb0fac2524bd5918e230445a80a9117e132c6b08bd49ac722fc4518535119535862cb86bf0802132c4c78919166a139c5e84a35864228d2627c545189d2e0e2288b829abf1f141d64d5d8e621f726adc1df10dd354e05b80c70e613506314891e94fb141c53e47058c621c1269fc6310a2a1c12579c23f15e534c60ef83d09a1b35041a14c31986225b2678c6a516a9326e10e8231144f11ec00649cb93961bf23abc5870ead07fe0ff82588e831b64513403b80761d043974ab9847e0d6a442c317110929160788b7e941308341bd827692db0dec55c4943812e0d82338c31b01fe0d82171c2e30ce122660d1813a90a325b4671467190a2108c1508c9b10be0ae4327867111320a8464d885f056a07e467849319286281a452c85f056921460048d3f0542214442f889992f607841ed43638be2083c1f08d4686b70d8c350835a912f1e9446b88e110f62822449c4011a1921ce12a8370909f0dec45a42e385c60a8442f83da85c7002469f82a110be291c64d82b5043220ec6a9884f10e6356c0f181df193a0f0c171890110a2196436e84291192230c15a82030572189444b88a9114a224c0438a52912f0ad410182b90c4a357444c88970be2141c49886fd10ea21ec496882d16a62914698869d0e2935764588381117e294e0658507098e1bf4440887b0f521fe45294915922a04ea6adc0091a7e356c42288ca9ab70a8464d885f05712b66475892d147a2d541fd8ad89ab31bd43394d558de61c226a6c0bf0e49276e065889a8217034c05f89db0215326e0048d3f00c635344284a478496326a522c2b9056a189410185b0909f0a844278901001234fc42886bb148a217c21f4a4585420e5c0b381831489213e6a68a47109e06d46aa44498a6611226abc8c5119218b44654d5594860f6a6a9c21b1a920aea6a8c6df1365213e15080091a7e06444278533084d35263208d489a9f0c3c5244d4d80be25ea41dc2b90c9e20ea6a5c2191211352632a84269a8f18b42db487383f207fc129887310a5351638484430e1522161da8884938f234c47789c70679350e19183489a6b147c69a4d41819a0c4a69fc16d0dee266c4da4cb78196307c65b833e9a7b032c2484d3b81922eca69cc0b9160934c617482e71621091e3928787048d34ae1e1839692db197c4b64d298a0e2f3a690c507092d345e38c82cf0e2934560e78039027d341e46e88ef197d341646e8a52909f1bd44274cfb8c7216f267cc6e5150a23d43814cf78432003267ac6f702da0e6a65ec63b0e111d7619283488e9f1d3c3ae810e994f18cc28587049947082c102872899370cbc2cb821315152cfe2f68b3e991b1ed44194b3f8b061b4411f8621167e173a637c16d0325316e152863d0cd6188a53fc50901a211ac2608a7e89f305b427c4c5597fe16ea624c04d02952d8e35b8c5a923f1b345b147eb8982247a3a4c37b1891027e05c809e899311dc264442b8a0e1b7c3808875125a2fdc260880108d61b2c2a284ab10f61fe4247887f103e26cc16789d3034615b42b580810e5e1f641ff842b0e921fac32f845292471b54491426586fe09925eac6d917a92e6e1bf8b9a825b13040964c058da6315258fc6cb163d277e1be89de97a31afc6904a69898229a24eec5ef13b9186e004861a966b1b6459a4851865e21425cfc381197929ee1d28a7a922f0df448b4b9d8bee326a52ac4c718dd18861bd8a54813f0c6c04f42fb85f618825b6c60319f128c62c78a3096971ba45b64b138b1e2d2a547c647151d28be36c8a2e95c31b6468b4ad79a6222aa569c5fb1945275e3228ca6908b190c4eb444188822112539c46d08de1cc43ee87e907fa2e72525c039006e32324efc30f01962c4c1b047f194921ed43f8495f80f21cf249dc4e70ab51c76152839e8963190c3844369820a1314619413387d61282054c8bf08ee230202ec05d000e00bc01082ab055e0e6c0498449030e05ca043cd1b1a6222ac45880a9118a021c45e83c1065204cc36c881106e6) (ReplayFast.packedGroup 6 0x32705c5110c661bf2507c6d9141d38263268d5495fb0c3c57e4e078c4a27625cbc22b12252e565cb8b949c0b23d41a14dd19ba21bd4213427d849a09f4701c6970d3218ec33a42f58c0a0bd466a824d0509335630282f519aa01c2408c6d91022166a65cccb90929380608b8152809b01340aa4dff8a061c025fec65f17f92ea65d488aa99ef08ac67b49bb843a26ea6fecaff114523c647888a29bf724744e74df794661b0447d4ad5819237da563c47f023e12da478c2e315fd111656a8445158e0b6c4784b3795222cdc09e417d80b205f26f9c2db0ce9372e06584c70a0e341440d81cf1b961e824ffc93d13fe37cc5a84d738e662c443f78d728e870b2c2e6407d898e15cc0a0807d085a114c01e87430fdd37e6379870a9bef00dc0a04df588de242a6f9c7ff0f5223ca6f8c643054a0ada6f7c3df092d37b6282844d0ae537ae2c885bc9bd3195c3864d0591a634126f3c7250e7e00f2309c7650c250c4e189833a88671ba42a18718886310c421985b695530f741018aa881cf039c118834e99370fac4fb8c9b094137960748950926324c45054de38426092c1434de1864e035c1a54c5988f231626efc0d307c2377448884969bbb034c60f4ddb869e0d241938ba882e70e640b9839e9bb32bdc33487e110aa113c3994dd787de170a6eacc7118ba1c5a582c81f11122ddc38d87190dd231c20dac0bf160905ce0da817296bb039c5ae4dd38dd6221449087189ba30cc40b4871d084d2bc611f8af09b9f08fc44242c585820b14607cc0f06b9268610c89a0883310dc01784189b87083c6e14dcd84560d32018c0490061372e03e85728c8b100436a85f70b1e2c845f686449a3b1adc68e4dc99b4a0d224cac5f70b1e26526e3c3dd0b0216ea6e2c0d111bd35766ae83fe9b5305b46d44bed8bc617740fc8bec9b5f194c6aa407f80fe36ba6e1c3e10b6537060b48c1d0d7602c26dfc231043a0032018c3ef045e00c26dec4c1117d33c667884ac9b77014c6dcc3eb0c0610626dbc0e90019239635386a311c936d63fe888c9a1b118c20d448389ea120a655cd0d062a32aa6d9c3eb0c02104a6d8c1ed052d36be04185709703150c5c04c4581a231125c6c4690d4a2e3425e4dad8cca2c426cec5131b3936ae0688a7f0d4e29a2528c8d311ba2942559c169156601c2322c6450c0216f26d4c523031d2a9e28480d1154d34366518d0c98bf151462f4d0d9a1a0cea6d3c2070e51334636b8cd09b4b035c073800c9b47345c3f087149b431b7c66344f988f213e26cfc1690319367606886df09761ab456843798dae095c1e5837897530854112800c8c1b2ea43064bbf92d60d245df83469afb165c6be4d9b804200bc20b4d8f81be03cc006439d8c8217020a3c1470d92231a0a3c39d11361b2c46084d10d8e0e7444d86cd116a1b2c4608119028e363c0a9804f1531051e0f28a99028e363a6ccc30b0d310dde12883770515365e1d388a294c3298437f414783ca075c0a3807104ae0dba6cac3a3117921ce60388730019364e1fb8d91845e17026c7c37306de301c12b8ccf1b1b07940eb80709b1704644d34d89809e05526c3c64f104d36163238639084d360e29b88a2806303840184d81845235fe10b800c9327088c4c9476b81c2035400641dd860607743b540918d1e02443484d7d84aa178a020c04102a935ee027807097f72fec37f4d7981ca228a5e3cbc7157d166e6038add0019037606e859a8a6f148c29b84268d9f230436788c69a1709446858c069aef127c20384a2871b0e3414782b49aeb142c37e4d7388a615aa1f8c3f1084d35c61f886550b8535be54784269adb0c2c2318aa29ad70fb40064d618e16351428f8426912f225c19d4cbb87da1292264c507099131a66348b4497ab02cc1ee8bd498b7163c11185be97eb07e412c4bd589f61292091c123096527be23b89ee978b163c59ac64913852396472833a93ab018c15a8ad5005606521fac655045e0fd42e14961956a109a1cec6cd116a1b24463839d11561b2c4b088c08d371274016849e8993272c5e6439d8d960e7446084cb0d36132446486cb073a230436488c70d8e1a8656985fb0802246454d84e7084d1a6e363839d0d92231c36588c10d9a22d424280a9099223242658ad317ca100448c849f093a00b41f38c07001a109c2cb84f189e21b12264c9d5118a0ccc4e686cb073a121405486cd116a0e0434e869b0d4217c42648bc50c5a2fd405980c30b620e8c451882d117a219443d83c105c61bf456584fb084e018c65d800d07e6128a264c6cb073a1b3436486c71196121405488b51182231c2658b350a4e132424e47a38f460cea50ac5950dea316a4ebc3a317e9275650a84fb13aa22f44eb83a30d92231c1ce83810d42262c44087a90676080c4fb4a158d960e7424280a9118227be26588cc93af1b2c460839d090a1b3436486c71196275c29384cb1669275e36688b50d961b24463839d0b3a1b1c4eb88c9142a27bc46149d793ae1c1c1f889ae942b157436488c70bee19dc364839d090a1b2c36686c717a9275636488c70b1e1b2c1ce848501521b3445a88c107021a6c35086c706521b1437986f50dee232c2138a1509f614cc45183a7018627525e2c69d0d4208342f8862d11ca0cfa1e6c911067d0e7645f839d11961b244638333079a2f1269ec4fb1631)))) (q (q (ReplayFast.packedGroup 6 0x17862f088c68bbf177c46345e38bc6231a2eec5dd118d17562ea88c68bb3176446345d38ba6231a2cac595118d163e2c788c68807171420146758b8a19d2303c5c50c0d17d62fa88c68db7171436d46398c721a3a6e2c3a11b8939de3948e76873b08b42c8839c983f031c60f4e79839e15ca73bc7c107512c8e1018b22860b2bac1ea830512f539d60298119152a25cc6c64e738de621b43ba8d8c81330cec37580989ce31144343c2e90d0d38ce43f88311c6539be3fe8a589cdb1cbc736893c9b77135c6dd4e6d99122d4a735cc890fc51c5663887150d052a562688a948307060c71e4e6987b60f54733c2ff12f5261e1e089869ccb0c441d1833a9cc724445424e579cc6078464e897b1cad398e1ea83db1cc30c2c4bd4e0d83be07744bd8bf89c0b0e9c7024dff9c1a063a63ecc7d06853376231806d0c0a1a5c66e8dfe9cbf327471e829d030a0ae21c5c3110715397630089c29bb31b8c27f86fc981f0eec607493f8dd624fa42ac66910aa150c2a48dd90fc2142c2b981cf0e65396e4748a170e5e1ca40ad809e9cb304040e1813a9caf0bdc1e94e558a122902729c3db07aa0f2454b4e498ff2392270dc3af0e8137de0308e1a9aff38f40c84d4f9a922e6251fc1cb147d34663008df69447073c01c8573010609ea4afc5fb0cd61a4218ac0b706290b2e2c78a22802b0414065830f028e1fd43ff88e90f521cec6a78361067e04f409d88990596099400a895e99e3051c18886eb121532a61148042822711fc08984b8982726b465486ef1a692bae1ed83d303ca25ea0f7cd51074e221c4778a7881330edc00c89d107121c5c30881f10132001204bc3b700320ed44e4888513a21c5c04b81ef15d5050e0a180a1182527d6487860313ea35fa530cd190f59225e3658801125a33c2330c89711ca1aac530423d8cc208f42e84e5185d209e25d7c6eb175d393e28986fd10fe03143fe84969c9b030c1b44e4b84060be41464e3b8c02280a687c46b1c761d8446e8b328117022c03684631a1d392640e89249c33386471d4e4781460e6a402c3dd17c11a7628386cd0dbe15142358dfb020a201440b83bd0776073c40588030e961ed446e8bcd01921a726d0c1cb1b41387637a8e1c8f7f1efc1d44e4585d20b9c49e4e438dc218ac37e4aef91ba23bc5774e418dea1b1271fc6d508ee1b141928de487730b8c031805f00c225ec006899b19ea21aa0d0c3b90712068438c4e3d993a34ae14e8d2a94fb131c53e4e3b818a0da2153c2a70731224e005859711250ede1db838705921c5a71cc341105a311e3558c288c7718ec6234e37861e12ea38ac7150e360b0c62e4e3581be244a4dfc321137d38866df89f69bd718046864c6f8a4231ba6b0c6411bd52b761968adc922b245446f44b1896235821f8c3f11c4132f64c588f50fed32a665e8d6099130844654448d8a0a13f42468c8892e311a44b84193832602240c74c7b98f616c2719c6fd0d4630a270cc76111ba33360628ccc9bff118c50d4435830210d43814483916222ac4518321090537be2828dee980715045f346478dca191a094ca0b02522c520b5c16b03251176284817e860711741818e189133066c44c469d990e300c34e87849b9b032c57e84c3020a24524dfc11f137d03b60768dcc8d3b1a740fa836098a7314c24a47058a221c126bec6e31bfd32265dd85b2987b0b3438b435d86ba2eec2d98c890b5d1c7637a871c9757036c6be4647862230f43fb435f87d2191a1aec5031755090e1ae835f0486090452b4925898a2492350c6a1118d38c6191892f19ee0d1a6ebc9bb1b7e375c0064dfb820a13146fd4b7d88962df26fdc5451bf538be24e8e2d87ce109a715c6bf0b2e3792702ca7901863812714c6df0ecd37ee6278a491bf63012712c3211c49389e016834e947f030c51f83428c8f191c2e14e25925e2efa711c329159633d42134e218c8e16ea70fc6f70d89387637b83f09c3703bc0ca4e198c9e1a626f2c69b19dd33ee2c88cfa9b6f03646db490f87d6180c4bf8de518010fde1fb890f001932ee0748cba87ef0fdc07484a49c2f163c2fa8a310b76352c017c02f001938563a4886712d9010607480409c1b14cc2908dd08e9f17b42c185b3105e1c020cfc6330b5d026e0cf809b0e9d120e57d8bbe815f02bc241419983322da4353835e9a9b1dac7064c0f925a23a4331823b181d273e49688e90342067c4e7835e99730f7c3178cb894e711ac539405d8842017213ec28104f91b5e0698d4c86ef1b5c1bb46a189961a826e0c6cd1b8131160a38c4495e31b445784aa789822a9a62fc4c118bd2ba62ff8ae89ba70c8c5da4d8b8db2362a539c69f14e52d060a38b4080bb01ac02e47f18da61fc213ec25104f931b63648c6c90a317ac4284b8d8d3e2e326d0c3a71b411a8636a86a096070eec5814dc1876a374a6cec3a71b3936ae1d38daa988b1304622459b8db2166a439c6d710e50a26114828890d3051c4344af18bda2bc262fc6cb18bd35f61988dc095d313445744af38d922bca4efc14713bd33e61d18cf898b7135c4f14c09899630222fcc5f918b52f162fa8bc4989307946244849828e21222f2c1470bc92b1e36c8ac686f30ca41bc4d4b8dae35f216bc3251a9507fe16b81fe9c271aa424a4e118dae231a707c0bf062b0c5419e4121824201c2706c19500c2) (q (ReplayFast.packedGroup 6 0x1e9c01c80370f5a1d844438739151e2b2409d845d11922d9404d49db93b622fa512cebb1d8a34cc75c82030dde1bcc6d0884f117a22d46e787ad11a623cc74180b31146018c29b8a249b433aec5838eab1d8a1b24699825f1d721c3c35886bd1d8e03f408c88bf118211ac2608545095a200c46e8aa71b413aee75d88b09d8f0dd41b983c71d853b165838b13135d3b0e0fc825a9d83116c2bf4d33915626bc58386b907d234ca75fca9906e53af60f48a989d7708b475cc6f10d722ce44d783e90b8122e6442836111722252387cb07135e14c438740f582ee03d26d0cd1f1145173e6d08b5889ef1aac1aa85ce89e315442bb44ef89de13c227ac4f509ee1b1275bc1db00e1104e20084cf082537861138de09d6b13442a980711af6118420d4eb388be134c2a7840115a638b42094eb189ce13bc24e4c9b89a6326a757c5f70b1e270a756c4011cfd3aae295870e9d53117c34c4ea78aea15fc0d881e91d4301c43ef866d0d2d2cfe26c81e70afd1a762f68b3e84871b44121413182621a7200ac37d002938ce3168e32876f1bac1db41a18dd606824ebc6e513ad24561be89148333066c0cc4c0f8d9a303a1f8c42107e1191e0a386469bf71b4c6fd49cf8d9a273a627c6cb189d243e26b890e9c9b0df4726423d8bde08f26e6c37d1b9932ee3028ea0822713440894baf8d9a2eba49fc6cd127d2bf61be8afc89f3148427c48c380da36322aec4d71975136e2ae84da83d715740f5453d8aba14f229dc55d0a7514e62ae853888cf157423345578aba155a2acc55d0ab115f62be88c28aef15dc461457b8af6230a2bcc579118515d62ba88c28aff15fc46141e983d2230a0ecc1d91185076e0ed88c28a9f153c461451d8a3a230a28dc51b1185146628c88c283cf079c46144cf899e230a232c4651185118623088c288bf117c46145538aa6230a2a8c5511185116e22d88c28a4b1494461452d8a5a230a295c52b1185115622a88c28a5314a4461452f8a5e230a26ac4d51185149e29388c283c7078c46144d389a6230a4f9c66b13e518fe31f89c28ca319445894ea58daa10042f14ea384460b2a750c30712cd0fce1f982329d3f17745938615132d39ae42d868099cb226467246359cd618d274ec40b080a128274dc3eb09ae25425cbc0f3172d217e617885f056d3a6631685f1041a1982189cae71946034c1894dc79cd2075464e8a4307860f4a531c0cb08d625946e38cf08e6b298c39a4a1d9b1a093450e897298cf1b542008c669bff05a46ff409786220e8c3728147131632f43d1887511d20b4c49680968327064c4d8818e9d2f181466b4e95854a190415d41039c22040a749c60112fd085610a824b0bfa3282748c6590bcd36ee3018a10809b07940264c4983ca3032535c32112e631246c68a9914d6052a1bbc5ff00a60dda487c3eb121e36ec10b82290806003423b80d9094130062c9800c89330fac600849909453a3e2c786c49d1b217c52182ad02ce35fa745c3a311a91cd639a83409d130dfc6e74e219cae22f24e5c5131396333264dce2101be326a6d0cda11d0f075c3ef41138802044a742c4cb131d06ae3798ceb078228041ea82f30355269635a86c31b1a07941e389a493eb135c4fa41c9828204f40e48a5696e7165c7424245910a272412280ff16e53a16708832b0d893a0e18883a106753a064bd839a9b432d641e983c71b19333e08a836e953f0e841a04a7984aa2edc54f8370940f00ac07a49fb874e29e2407c3d505a206b44fd41a3901e18da01dc23f06f60c3c0a3836112da068c5038a09058601ec01d4b3f847e160c1bd830f028e032c4ef88f3167e1e3408281010f3e1e941fe88eb0e6e1f746568a0900721cca61ece6915d6075c521417380160a84171817293ab15146d048b388ee1b5436244498662003221ccc3d0bc90e4e6038119199d0e461bd88de80bb10e4221806102ce061c52189d5057a0e4414e83950726017403843f387e6112244ec8b305c622725b4c54916d215b273fc4cb096530ce0618c329cfb055c1d781349cf7030c6f9c3a711bd048e09184b899bb150438f45c58b8a33724afc5c51be5022e2e2808a918f257c46342cb8596231a71fce3f118d224e44988c69c4338844634e2b9c56231a4f8c9f1118d380e2e28e029c2f385c4634c9b9936231a6f1cde3118d2fb65f688c6932b265446346458c8a231a604cc09118d0de61bc88c699a3334446346cf8b8a1b3a685cd0b118d21ce43988c68bf317e44634d4b9a96231a574cae9118d0dde1bb88c6957b2af44634bc5978a231a50aca15118d26f64de88c6948f291c46349239246231a5e0cbc1118d31462e28c5096032c044634aed95da231a593cb27118d265e4cb88c698d731ac4634b9d973a231a569cad3118d327e64f88c6946328c44634b439686231a606cc0d118d2f965f288c696272c4c4634ba19742231a5dccbb9118d2ede5db88c696432c844634ae395c6231a4fbc9f7118d283650688c6931f263c463425384a6231a12bc257118d093e12788c68bb7176c463424b8496231a12ac255118d100620088c68cdb19b446345d78bae231a335c66b118d19be33788c68b2f165c463425184a2231a36ac6d5118d17f62fe88c68bff17fc46345f78bee231a2fdc5fb118d23fe2e288fe84b7171412d425d8b8a09722f3c5e7118d) (ReplayFast.packedGroup 6 0x6ae1848a98812b2a043268b4515320224047827c803b00740d588bc803b22c418888c91136032c0a38249049a08d432f86eb06ce0ebc1b784c7010e14d40068811012a23042358bf7111e221c3d488dd0f0a0cfc5a88b7512ca007452e453587062db44628ce1107e186c3d488a307422e221b3c89b049209341b3436f8c223adc1ec43679162032c29a88c516da180c006836702361acc4c943679162032c29a88c50c06088c20642fb934a09443f5889b11560d9c45882fb117e276c1e983af078222f41b78535118a180c69b453591921bac4588311028e160c2f58ecf098e021c596888f110e222c3d488dd0f0a1fcc6ee833f1bde082453942fb86ce22ac4d282510fd6226c17d8535150118460f483d88a6b2a647678a87071b22c41e088bd06221bac54c83af11961214464808713da223c3d487b70c220e844518d6303c2017c0ca853501ba055c109838c8c230c441c481570a6a228c061833c8a6b14d40f08d0285f70d9c45888ab134a09441e983af15320f0450e82fb03d21184269857e85f70bec2878a0485f70bec0398610943b0f0454c82fb00e60ebc27d861109f61b7c1e088bd15320ebc0a385250a32109c4c58875125a27b438b88c90cb211945574611917a0e8c18886df028e262c43a82d3125a06841c38b31076e1c5c30888c100d228bc3ca8db10019281663488a293ab13144ea49ed875e2cb21b7ca8715310d9e45583671c4a22fa1b3c8ab16522ea451788c104a21b243f5889b09860d9c3588afb11462dfc05080a306de28041d788bd0dd63b3c66981cb0a1225221b3c8ab16522ea451788c1044e2314128832114420dd41b38ece934b0be4455499d97522ca24c3cd8f17bd094612888aa92ef165431142518bfe0be470882511a1633f24b9caa701a226723f5c0e511550dde1b783731d8638421b6c0471a110dae1e48cce83f7079c26a815481cb07ec0ef836b01ca3b421b5c1fb143a22fc1b582130ed50dae0fd81df06ee28744c38d81118a39d4460805312e622ec08a8a971a620d9e54c836706d60db454387eb119107ee12f8a1d130e2ea44588d81118a0ddc2c18e751182080c45181fb117a25dc45f846b01a22a7c678879e92ef2874242897704263b6a4bbca1d130e3b444d28c5b042600320fdc987143a07ec017800d12ee00ac26b89ed1902348a4bbca1d130e0f04451825f1752014c550897712e725cc6c6814a92ef39d446088bf08d6097c50e8987175222c41bb86cf01fa25dc6de8545154e3104256497780a6079c26c8cb083f70ca41e08a1d130e07ec5028976930f39d44608053143a080c5358957022222c445f89731b1a394c0a580b301aa028c4518aa70ffe1ea454f898711792a7e1888a9e9ca7014c26c8152943b394c1798a1c996332c41ec4da59b4a3b6c3b588b11b2e10aa658ccb1152d27b66c6804d13da053a76dcdb7117d2bbe2898aee9db3301c60644998c06126276bc52511993b563d48e649ad711ec6b54ed38b2e092c7524e8d89a6357e22f857e9947357c3f44bd988be2b3e583857a9177136456748a199461cba44ac45f0d1d11ce4508e8d1175041e239810709591c4e04081d10ad9183e49686e717b22fda2e4c92d0b920ffc5fb87d70dce20822e4c713121617243074891912a224417180dc8c1f183c60bcc1707fd0bce1798d8c9c8f063c01281909b7702947234229845236ea040c0810ad9313611a8357189a1782334c58f0b79182e30586688b9324b440085450d5212ac35185c917ed3b4602984d702a90206040856a9d9f394c75981db152e0f4a03cc13b00f204f2709c3bb0e2d070e11b81c9137202d409f81c3191d05be1988e8102de01c2067c0cf07c2384c6e14ecd8e522eec1038319046e1d52765ce43170a1bf435185af1b860f7c46d4187830e38f2764c99b1d01294e26385070196294c35383cd14b139be1c084c70a0e032c106862d1c6639bc5294b09841e2c22538c14714e1394601c8e50993f08d464f4d258c0625fa552c6d915322a946924ec78c0a117c20e4ec5952a046475dc8c312e929ae06b811114d500d6174803504f5039e4ae80e700193ae64bd83988b8b146c29584268aa7076c2a9857c86130c242e24eb580e6090a507c235141d3ace54c81e91ca5286e1168ba093330bf450d4089857a0adc04489989d5b1b542008a9c9d43133c2ba4e7f996a2cea71fc1db03d201c2383c45d0e0d38ae3da89c891ef1b9447b4dcd8c0a3aa26d0c051050d34ce1d3850f0f4512d673483d303d225ea0c9c6f702da064a0ecc1d909b204645068401096a095c75a44f18232079c0a983930827013c54c874083b317ec26c845f15a61b542008413141a2e7420d83e904a6109c6bd8a9d03b213c268fc4f30aad0fe622f85fb099e100458384130afe106c54d83f8960f07a40ed8ea0957711e428c88cc94ff11dc36a84011cfe17ec7594a3f945623ca512c1bb0ab51f6e3ed88148c7319ac31c491783d20c2c1eb47d18daa11dc75643e395760f8a01ec7d10079227e7158e3e8023004421780588763051c188833d0f3e23a45c88a2b1492373448b83b100f301e43be470f86fe2f2a22ec9af1d8a34cc3878b071d72080c37986b91d563aec5128d1f08ba332444880cb113d117636488bd117e226c45183110702131c1d085091d06072c51f8a7f1a0a))) (q (ReplayFast.packedGroup 6 0x5b40c88e4700be3b222a8c30109690fd658386990af615443ef4107820e17a432483011d510ee60f188a2820f035c00d823f0b1e099c13485e9046e23ec2c785e9046a22c41878d331146041c1fa8e6511e622f405983b918dd0fd626e86cd0f3e24b427c83f5117913e646b887b0f3e0b4c474830f0dbe0ed41d1898b1d162724285860c87eb13e40b68541150634441d7865910ba177a083c8b10cee13742ce8235117e359c2f98dbd10861b5c1fa40d78b3a232c00d826704d208fc11b82351ace035c2bb89951b7a22fc26e81068aef232c22e824c820f22c408383f5016602fc06980d10e4a228c3eb81df1b520ffc45e8c5f123a33ca1fac30f08d61b34479879f0f4e200430787fd18be2dd460b4107917e226c4ed8a3e81af232c22e84251a6a2dba00dcbfb01ae1674366823f046e08d445f85770a0e0fd44648d670a8a19e42358dbd0ff2246c248848f18be041c00d8d5c87eb08fc13480d7117e15dc2f48d850cfa04c4215889b10be22c46d583a3114622f40ef8a1505c6109c3b583f500c606340b4800c90bf26ec4ae8997005e19a233ec23f161915de2f488cb0aee280c464457791962ce42f4823f132e0f7422e859d01ae08d46b38dbd117e11ac2a286cd0e1a13ec4bc848f0cfa11342e487f481af167413382690bd208fc11b823517f622fc6b3846b01ae109c2bb88b110be34bc465485f884e18242ce86df1c6e228c6a48483117a0a946e8885e89071b7c18786cd012e3994288850309061e7a2bbcd491435035e253858f08aa0fa432888cb0dbe2e4c45889970b7e189422384431b7e2f0c45189cb1136079c26c80d70aee28940a74bc383c62f0a5c9ce37114614b46a48b9297f708fc6a48eae97e308b42df4483883e120a5efce65177f23d47454b37818a2cda073cc3901cd2e966df834e97032fc4732497f8b1e22fc4a9897f08f204cc10d8eda96bf130c59b49a98b2e003249ac935154d25663d48b88900f160c5af8b548e2b032c2a2846b0d96131c6fd8105102e0c3c00a8a2b077a30dc403891b067e124c5ba8cb716a2073c40688890b561c5238dc45d12b11a9e4d4825c8337151c0cd85708b931514496880117ee297438d86a70d4a17242554b438a162e924e8c317076a27422c5cd1701021d2a11cc58b047232ca490c6eb076a373c490871e965b163c74f4afb964e18542ee4abb8a0e1bf2557c6cd077a2e1c6478c8495530d5c7288b0914ad15e6444887b0d9a0ed454186fd0a8213ec2bc4aa58d861aec23e847f0732240400682a507ea109a550c725170d2a1e28388dd105623bc69c8dd91d9525ce45888a3117e22f446083a112e529ae2c183df14e52906520857294bb150c62b4a4189be15c251ac4fd091d2876247846f0e8711b446d438d859e1d0a10bc217071927b61998ad7113527ae19989e99a36226a4dfc01d116926965a888da854f1bd419782a6860b0d3c1a4832719ed0bce17983048bcf1b542598d1d0d7e1aec2f381ff073126761278966901f071c1de880e932713640f38154930f143c520496f88ee319c20083670daa2a74537494398222c2a48cc47718ce31641b3490587da03cc25043678daa0d9a476c58f13ee270c101862513d60cea408c4d31575203e08089cf0a9206a2371c0eb1da106de0db8d1e8dc3390c37e86330fd1067e37086e30fc50066354846f033e0d72009c013003209da3f5c31b12851e6618c8e7681071a0c04186808e170c6c6fa461b88ba1c2a308c45d1d1d136e1ea84db07a514d640783d2835b06b403844db83b61f7a1b3c47709960d9a041c0830f310946316825089071634485443787d611dc4f784a109f602cc65e442d9ad6129220ec2550b2e17ec75243d98bfe3b4a1c6c5931a490c26708830886df150c3748b811a2e02045b481d086cf10044c7828112310c262ca8e4085f7141c3cf87f510ea23cc6908aa9197d0bd611f89dd11da3382140c1bb0aad09fe5878763128109465cf85f1105630a42db8b850e421aac60f424d8a361c2a124c6e10cb62fea112c51f13d1025623584c10a8a2d0a021c8ab125e25ac5d48d8f069d00764558ecf003a22ac17d82510fd6010c2018a35165209fc14082251c4a136c21b4043803a0ccc45582fb049a08d44d282510fd6226c18488bd0dd6010c4658483146a2ca44ce81cb118a0a0471289bf117e0ebc284889b117e131c08f847f0db21b244a48541096e2b8420583fb1c0623242f58c6c80870c2445e801d1156094436482fb049208d43f5889b043e0c84552806b130e025445f8507157e21d44968043102227b417a88c8808702542838abf10fe207c43d87f910ea24b447582d3098e1bac0398043069e17a40598dfd15a2240c72a86ad0d5210b41db8dad0b990c2600e832111560f044df8bbe812b0e946fe834e803b22ac12889a5012a0072043c41d0996100a00ec8ab0fd609444d282fb003a22fc12682351136021c767838d1501021e67588c91162226c45e83a306ce228c061836f10ea22043d487f7010e38fc184436f919209f446286df117e1bfc31282230c0631ca1b3c8c911620e8c13e88c50dbe327418488750dfe189411189048613232449689ed07b109f666d8e28803b093444d801d012a09f471f8eb307a109f646488cb1162131c0438d9d035725bc451409583560f4a00ec0950039) (q (ReplayFast.packedGroup 6 0x20bc614497390da0ca462442518702083412847bf8f7e2e1a217c64d0e121bbc21789ae92a3086c6a74935876a3852493c3011cbe1a645fc846312f524961d38a7c9223396c5b548cd95820f5a463c0cb0a260e9c24b891115f90ec6065837d076112f60c0807708a60edc25e419f98fe329c0cf48b38c922b142dd8c55005625422dac63307be144464a85b48d4f1a9c7308aea8d4f0f547438aea802717b4009428b8d4e0a2a34ec20d0d39166673288bc893716641518622805b126c0168c64817b11bc05e8490914b0dfc70c486f9c922f6a434c3e114d521760e78b868b6f2d4c2db8a290b6618bc246858714391d8e1f080c914510da60e589250ec60da2425c0f304563302413c22b0432289a3f5c75d0fd60d32216c42d093d1fae1158a268fcb086401744f794162ae407e8af509ed1e8628388dd10562b0c690479d8de60e623b9cd15191e1d4e557835a8ddb0ebc75a897a8d2f030c1be88688d2334b4670460f8a12151449a42f385e62baa002c20904220012023c2b50bca29c41d780fd1ab621bc0f2897d008e00940a8428380a60a0a166c2cd059e17922c4c6d5022610042ff83d913c20032105c6e70fc90816187820b040a0cea0a9c15301420552257c1e717dd082e187833b11be082c257457788be180434c45738d7e316c74d4013847e2bc4106883f0f521ed43c78621002600ea280c0eb1b7e299a271c1d11bd901a6034879c897b1ccc3f744af8fd6308a222c401164d07ae0f583d6885f195c180844513590f16474892d110a1c5c11a8e9081a7034c5d94325862e242a154c45f0bf62c1a118c2310bee2842134c8ef11ba0f7c5498e0a84cf134c46641f1874201a449e87950a020574376817f0ee21dcc16988d707160d0c0f882968023072c3b28739103e05040c0817f0ada15cc03a8011085e138c5a3423d8d621adc35988b31181070e301822319ad06be2f7865f08a211342a285490ea616245888c190479061e70888c1152a0464089804919a200320c1c2e3030e078464e8e3d03060a740b48185114a00bc42584a30d763ae20d4c92d11d215241de8bbd139e06640d4413f990e1f5a08ec45f09b22c1c076c97909ce15f206bcd0d00e100a66a188bc803719f44ca400f88d61b7c2a284c1163d001e135826704d217a411f8235003623142f888c90602001c458830f001e226c01488cb01ae117c0f384d912f2322c2be40d7861e34cc4518995011f383445e4029860226b432680d71826231c34886990a6e19b422b84631b1a109c03883d709d2139c1e281b9137a25ca007c8b1060204ac5f7800f119626b432683d3118e1a640d7853708be023c0f5400f860232445f781c1001e23041878a490f5a1ebc46988891cca354425a88bc801f3a9424188bf0f420fe2003c01b118a17c4464830104d609a42f4823f046a0d4412f813f117a003c4ae889b000e230436a8ea5080211fc24185e1117e0fe432c866d098e00a41eb83cf023a344a014c6eb076a1b340e08c9d114603144c2814101fa1d7c25e892d19b9001e00388bd0dd60ed418b83010d9a0d440958a490f5e222401485e10cb21c7c2a0854508be2c1c2be83d70af6134c5608c6500aa105a014ca490f5e222418086cd07f606dc45f8c1301be11ec4658e9d1aee354434c85250a32209a007c23f0bd209a4135801b118a17c4464813f117a0ed418b83010d9a08dc11d823519ee03b436086b7064a2f7475285e30bbe003c5ae88c107f619b444d82a9020a29240db8061004a00a43d988bf1146299c3b284bf09a634540e140ed99ee22f41da80ed0607264400641b788d6041452484c3095d03b645e8317060200245ae889b01da230420085e1069a19b401282a881db29243d98765001e0024076834d114602cc6c781c9098622fa09fc301046a30f4191889b027e33dc0db8303172e22fc2bb88c1026238244654577864633dc18184010bc20d34512802d003e1a2420b4303801a26a454541b7942a0c0422f8b070d32193432788cb084e15dc45181b7117e146474641b7890a06da09fcc3d11360c8c50a8301027e117c34c864d0c9e232c21386f702e215dc1cf88a3055e38d445f81b787f2144c062860f118104fe61e889b06021b3411a835106060f5c0db81c1118215142628105027e1d7c4748801125a12b460286a510b90c0e61e889b0646285418086cd075e25ec23183030d321a5c213864d0cb21bdc0b888cb073e1b7c15787171c6a244c44788bf016623c439d84c7143d06de752847f0d72318c49381b71379289667b89a1057a0094006405d8602018c50c805d1996036c6cf405d8602286403182e3001a00bc0158c2100ba06324f9c2e301ba37dc6ff800c932b399404b84ff09f125e622f8b3e923b1b7c0e58545098a331a42fc0b301e22d7c45f485d8d9a15142628bf70cb2313233cc66b084d183e08284c3145a2f6a241c5970d7e132c74286a117a1041e60988be81af117c0f384d913e617142bf401b84ce09a411f8237046a167400d80d7020e359c464858f0bd2183c45e8483045a16fc1f78bdd1769120e18b859d11620e8c73288ed11ae22fc43d846b18ea120a307c6df0c1e19e436bcdc7114519e636f8679116219f61878d328cf3286c1168c3d0c4a27dc44d89cb117d183e40888bf0aee228c71b8dd3116115de37b81e30a3a) (ReplayFast.packedGroup 6 0x370433e8345811e228a0eec30103ba230c45183d1075e07ba091c05d08f2135c0918905033724bc00641238bd205ac02e80d7118203044658da5178a151423c84d711622734091800d0336230c6c4419b9db222d442780071b8219f445e88a313361bdc4d8412388f2316a078c1bd07ad035e26b84010fa2120c57685550cda35ec06b405d82d601742f4825f033611e4078840109961f442418aed1d4a1554336807108c6106c022812300162f9412c41238802048c20e800c81e3066c26e825f0182232c0b5889b178a231433b86df169223042a280f111622b5c4e6818313aa18ac31988a31b4614844478599104d066e1a2889b02d60304465805d0bd2097c1b38b4911820c041b48819103624b447783010dbe2fdc32c869308ae109c3048545178a231433b819b08e2368c3198d7486d313142a2890311460da4213866b142a27c434988bd081610142258bf30ad622d427d8bb701ba12921b4c3e70b29066e180819b098a15145e284ad095604141fd88b513e2352c213842908ae1a4c32c85c91032240c4518a4500c60fcc50c419b898a151436f88011236206444487191a2e2fdc32c86930896115c2b8856b0336109c0e784ff0a16182449e434582d6361c31280c1119605ac44d8bc5030603c606088cb02d6226c71888bd01e20dfc16bc92f116a08f667b8b2881e311e444d80f10d42148446088a3074a2472078c89b01e2228c1d2891d1182132c4b7841d1bc903c60788a4514de22d45e988c08307097c4588ad7139a38144518521104e21945ef88bc82d7030446588c90be223141f589f71d5e080c312816b0d76352437b84eb117a128c11680b3104905ae46485f1118a17a402e8eaf0182097c0b58d48814b07f406e80a482d727dc2c783eb119612144bf847917e2226c362822f11622b5c186899b1b2a23b2060cc13119217c446286531d5d02960528345140d01762f486b31c2222d40038a13118a17c44648a6500ba304c465405d919205ac11e85451c2222d436386b10d6a1adc12f82d70182228c1b4889b17e622f450a818300ba109a1b4c8b502562d8c04788b1109e3702060c6df016a226c62d80c110ea24b46798d5117ee22f41d7865902e60e64048800d053a05ba060c9fb147622c205ac50f0a8a13141bf810506d237ec48180c1016a0ef440c882311d21cec3b942d7918a1b7c2a288b509ba0b5c4518ac30c5618cc6d18887111a23bc40f89fb116228ec44d84c512050b5e0bb8521146e209a0b5ce11116a08f435886b50d6e18946c38ac31146148441382d71212363c67b82b302d5209e45188b5116227344278995104e060c45e4ac38dbe143c37e8875125a33cc6a888bd075e24041cd884718b62e5c44d89d511612996154845f1d1a14641808aa294273abc50988111a91284e7578a130ca6232a509ceaf13ee384411e822d0a8a080c45a88b1109e19f46a482b31b82228c45e852102da35fa359c6b30bd217b42f788c5166a23222ccc8650f5216624f9c6411b25209e33e88a3132a27cc45e4825904a22c2222c6d508891f961808d3103ba2a620ecc45f0552100426781d9083615fc02a8ead1ad9047622f86390b1e2a3c08e84268a47148c45146238fca209c25045958a66018c61043c58652387a115c521114503a61158305003e00944ad82f914260ad2020c6b50d7e1bac1e2402381d201040aa8c0d004629921c3c3ef1b210496005812518d50a5e1c38389052e05745614465874e0e8c71088a2861708341d7824d11961654335830b12f622f47328b110f3e0a3c2fd88e90c4617943588c9e86171194185869496230e8c5888e6495eb030c44d424d95ea1bc412648af8a9e3a821c7c0c5018622ba1b8c381071d06b61b8837304ae06b2588c79f05a62742586c3071b992bd631d8af4960f22d44278dce95eb330c7558426871f007468d405b86620cbc00681df01c20f544bd838f00b522b60a386cd11591dbe07888a282c31b7c18b83b5175a10cc0b0876f0dc12bae4bd839695d311dc265813295c70fac40889508d17100417b868b15da17842cb825889271aa42cf84928e7b01ac230873c9587107c3ca4a8b80a6259c6f1824f1516003243cc4131d890c4e5b4871283731e7c43a8312815721e41cf8397037202aa009c37b00252b0617c83da9277069c041473d8afe24ec2be420590ea220447487a90409072672c82c10392326439e4ab9839e32640a04ab7802e2822559c007040927d61f78ae881b30fac4fa80d908f6309a549c2e3114528fe36a8a3e951736340a945298a52228a3d0c8ef06251cd61d3851301a21cd200cc82b11ba141c3d0848f041e0062544c4d30552357a4d8c169183a26c41cf80b1053a06e455948d59c1210ba166c8bd041a3a0a161c3a511a90b06166868305820b0c2f2438b852e0e2a4c6cb9905420cbc70e8eb905fe0ada280c3eb09ae03ac4c6850094d7289c613419f9912067a518c6491461299e23b8e8483870be40e14a3f87b2044c00643139c1e35f43828c7506261f8a516c66d053a2b8a220c441057928a60f3886c909b1f143f44637909a18da512cb451b1a0f1c17883d2943f234c41588ef067e32945ea86fc943b0a9415c49e193360e6a4d4c3a3011f023c44d4985866205a438e818d00be018c4bd8ab7084d20be171876b151235323b3c62d0ece))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd433440799642230202ec00f116a001c045858f0b3a00842f4825f0cee17cc42087cd07fe017403c88c11ace253c2008aed15a60b7c5fa835f084e11f44c781171af637ac0384079825622fc08e8079178222c203ccc5f10161ed42a288b5109e3114442834480bb022c2ce86770be621043e683ff1086003c45a86cd000e008445f85e911360dfc02e88c1098604145488e3b1016200c465873b0f6a2374098836106b6333418c83bd0776321c03c405d916a226c1bf858f04be1b542008b9d0c8a2fb4005800903da232c0ec8c870dbe01744588dd71a4e16fa02ec89b01ae2494091402f977e1fda007c08b004217a404a800f016209bc7088669132e01740178d4b176e044433984250c3a224a058c0950bd2022c2c780b1176e00341f7822f0b7d02c62f4808b0b1e38440078afb012a09bc2ed86150ce60b6c05885bf185a04461e3806f00da002476c812481630fbc60385b9015b2b7c006400f812a17a4045826f1c22163c2ce80210cee17cc42087cd0faa0ffc00785dd1a96385c344800d1b362842007c58f151e230445f80b1015a13a43248669132e00bc2028bb907ea1c1c32c800f119502c66c284270cd2265c3358bb9005d02b670888bf0162044435e80ac822338442c78110816319dc708858f016204460c986c4812b17a4045826f1182384401088bf0b1e167419681bf07f6025433b85f310821f5408884810d8a02c405641118b1e2a3c7088d85084e19ac17d8091023502c662f891b1112200c47786dd08ba232c00785071aa20b3c30586fc815b163c547845f0c72109c27784eb159d0256196800b0bd2022c13788c11c22008445f858f119202b424084f5078a1b1445e845d09d6232c04a80b10222226c60681e709b2013c0a94111816611ac12f84c3121a228c6fe81e311622b5c1d186470fee06e43d387fd032223f41598a6281630cb423580b10222226c261890d1146078c0c740ad811602b46a48b12815b23240df800b0bd2022c13788c11c22008445f858f084e0bec056845d0dea186446588bd0cd2265c04a820307ba101c2048e3f07ce054c45f889b06d2130c5e48dfd11610f9e4c9836916fe22c21b4c8bf1136276c7318964815b17a4045858f084e0bec38d80ac85f7384412b866f0bbd02b6045858f0bd209bc0568d49132d02b670888c100420cb436280af07ba02b20dfc32d0bd2022c13788c11c22008445f858f0bba178c12b82fb165a2c9c1ee84250c3a1b14057871b015b02b42ad806b023502b670888c9004222fc46580951c7e0cb436280ad06d2118454c81bf00e10da6708832d0d8a029c4648021117e11ac46580951c7e0da21bbc18f11450da62be857b097e13ec5e38b7f1402365445842fb8bd2163c2ee86590b3a19dc54789f10be6109c420848109de1f3436283ff08ba13ac465800f17b109be708858f08022bb46a5826f001a301c23f8ae10d8a13bc30e8d6f088909be2c78aed08020fbc59689970b7e1a246cd40958a0e1b7c2f484c10a8a025440c88750ad619fc55d41bd861e001c1c080cb020a130c4ef826f0f55022e2f788c90c92022c2f485ef119203744dd81bd1bfa34620dec17706022fac11684408337133c2a7857c82d72d6475e84da81bb118c6cc408b8bde23242f4808b02d61adc45885ef119217a412f80dd0336117c0f384d912f215f42738d85154626243ef82f70aa606f40dd83770db5066e09586df0bde232401088bf0d92141c0ee842b0e02230443a88810db20bea0b5c8b1004217bc46488bf0d9217a404586f90dbe0374095816b0a0e066c45e81dd08561c0446088751102362c17dc8e90f5222d44278ab283bb04ac4d48d968337141c1d1898b085621d446088e9160e21e40c9c64900b905ae364845f03ce13644bc857d0a82139c6c28d6d1546314434787df05ee236432c861f0aa606f40dd8853080622f420d804902d622d4427892082d7301c1b940dd916200842f788c9117e17a444d89db01ba23040b584c30dbe1b24283854514aa310c3fa85c7190505ae18086490aed0376458825f13da226c06b88bd02d622d406e830f098e249417d86490602228c4748e5f1472282a0b5c3c101ba2494324830111462b2c711845700c61a4c4af82b881bb133c22f85530fbe192434c40d784be27b444d86df07462e2446b887b1a52133c22f85530fbe1a643128d850e06153c27d85748117280c465405d8d822cac6034055913627b42638c32804317a402e85ed0bde231446480d707d6021c1f5825f0116008402a84d7116500861f580211589021e043841681af01742f688c50bd20fac2f788c917d60fac4f28457084e117c12f88b101ae232c3248ac51cba080c10d822f0d823a6c44d89ed02d638141d188a3117a148406e819282d722c423c83eb15ae38144518521094602cc06e83430b26235c4e1887b1c0d035e28f870680bb01742f48a6502d5023e0f384d31812008c603873d1819017602e808f116203065ae89910335023e06088cb02d62f1446280d71b0e0c041b388c10a8a017426b86df0bd2023c4518d9713f621d4440892d0f522fdc3a48659116a02443498c0d08ae1b0c603853d0d35023e09587e5116a213c04780071b81048e54988bc81af05ac02e8bc50bd2030406b81231322273445880091182151409588cb03ba3b6445a884f000e) (q (ReplayFast.packedGroup 6 0xcac53c41af8d9206ba168c6c9100d0b3e1ac8c4c858b0eec16242498c52092215fc6c912410ace260860e84d3144413441b78da606da157c3a311ed0aa62618a4e802b130c00a426f8622275a0ccc6cd033109ae1be8e7a824b1424092425994fe0fe212ac21b131908e6364823884630e9c34b420588da28d201ec017007907fe180847283fb131c72a41eb877a273a090c6f50241040e10f810282e70cbc0b941e38b1e08c20ebc3290611074e26c84f0811b17d431c4089811a02220dfc5910c7d06f65138cee835b16444f941a38c020d7a0cec33306e1044e36a8112832b1b6456e40d98ae603620c9c1470409063e46987a082c3145421a413f8a6237a209ec321144214d41b9412d85de068c3cd412797520d3a04cc92d05a60c441d1814701321fda092c0c503960602076c4d908be079c07640a583fa121476d80a48247129c029894f19ae2a5c0eb8e0082430a944bb411d9022134c1f5860113ca109c1f886bf1dad046e61286fe822f22c445a8d1b11bd040e17c82b481cf2a9c4a740dd893e30ac3f540b188f2135428c849e815b33d445140a3991e09ca04ac1951145016e42788aa806330e46e4402196ba003e4ae83028017003c44d80311146002c46285f1119217b401088bf012a1a9c45e83a500b61004460842b00df0aa45f7405b801623142f888c917de002c46285ed0be22324007889b0bd2363417b83d30cda0b742f04031801e226c0ef800b118a17c45f788c8801f002c46285f11192003c72b8030801f097c2f48021001623142f685f11192003c018805b116a0dfc037409b8b4e34843ff87f90e7620745c58e7f130d022e0e584c7018a393c68383dd0ec2206c0a08cff130d01be45188b511620c8c09588bf0aa2343c46086d50802026c037897b0786118c12c8ea50d720d1c1a48d9b001a028c1cf82af01b901be2a8808b00da01bc17b81ea8137165c5978bed069d022e19182591d4a1ae41a38349005636ec006405b916222fc708816b0782269c081805b04ae095404588a30396031443788c1080204842cd8463008a366c713841681170e0c57f80288063003c458800b118a17c446485ed004222fc45e803100b6022c45a8321012a026c45180ad17f20ebc05888c11aa2221c44688dd1012207c09640b1883a2bfc5bf40ad9c2232740f083c70359026e26386eb14f624345e481cb074a031443a88810d5a1a7c2d383df126e0b4c496877710ee152425e409591aa232a045c021117e002c46285f1119200c402d84c7117a17b4003837f110a1eb43d987af11ba23bc40f888900f2022a02dc5090a0e016c451408b892e169c65f842f119501e647788dd0f720ed418b86cd098e1bac06280c90172228c03c8785090e016c5418b67175e390c0b082c910a9016e02d88ca80f31aa42c385850b3e1cc458e848e806322f4375800b118a17c446485ed004222fc15483f9169223042358b59116a001c18b83b506fe06dc3f8803100bb0ffc2c3813e8063130c235812b11721fc43d688dd0925003e095825f001623142f888c90bda008445f814713da276c106800f055209341fc88cb118211ac0de88b5006222f4323859f06d100c61e08bf8801f002c46285f1119217a401088bf001e232c704825f0016231401088bf0256276c263820d13da051c45e86eb06220cfc3cf87a70ffa124c485846b0062230202dc63b00b900c601088bf098e002c462820d0256276c12f89ed028e17c446485ed0bd2129c569800f119600c41a8805b117a1bac188833f0f3e1e9c3b287390ffa2c3c249890b00ba228c2848c3303960e846ef814102fe2f5c488826b01360a443ab405d8a6e26b202dc6f306520f046fc8d4512c100c612f800b118a17c4464802113b627b42f685e9116a001c310879f11d222142f288bd075e355434583d2801f2314106812b04be27b4694892514a622f44518625124d002e01085e9011622fc00788b5000e1b3402e80311136016c0de88b104be22d444d837f00b602542c7823117ba041445f84c3001636fc006834d01662cbc0bb80ad07f60ffc2ee85e10fba1ac40ff877f00f21ecc3b28809027a04ec40b8039033a15140e94079910a01e41ad40ad820a130c1bf86cd1522217c4058039006e1ed433887528017226c45a810509860dfc366858f04be002c05682590bbe178435883fb1522202c3da888506c20d6c45e83af077a0eec60e80e6815b163c1188bdd113622d408284c3094e0dfc036806f024e02c416e82d9015902c615f88b5020a130c1bf86cd04be02c40ff85e107f62a4440587b5110a0d841ad88bd077a2eac073ca4b166e228a058c06d0b1e08c45ee810509860dfc05682d1016102b636685df0bc21ac41fd8eb9152222f440587b5110902562c78231012a01b416f82db05aa02b4058c22d17c625f2056cbdd1b7e02b204ac6730c2a286a03ccaad1179016e2c7859d1182359c57682df012900c602e88c9001e22d40038021117e022c12f807901ce22c442780b1114600c4328805b0a5e186a02dc6cd098215146e088bd00b6045c1d7897b0bca313c03987b30f5e0424582411799ea1e74088c2a5084d02c642788b50162035c6d788bc8063077c46488cb0062044445e82e3105e1dac4c2800c822322141d188e90371035e44288671b8902c646586df1c6d0256339861504be) (ReplayFast.packedGroup 6 0xa2c22880e505f212fc01088b1118a080c25e8283046a23fc67082b7056a20fc475862500ae1ed43bb8857008e270419a8569030111461f9828b0cbe008445889bf0a762a7c4418bae889b23142c1865f19c62144414882d11d624b442d8a3d195a29744e083fd089a11442b843d3851623142f485eb11560be41b68a8a8517232445588cb003a0c0430283f900a60a2c1e9459783ce1b8a2cacc590d3603d22c5c0d1068112e6059815503ca303425c8ed88afb235c71c4417882e2302261c4c308d623145248be7036e1fc43d6854b07fe161446e8b790fad056646285830cbe0c5c37586cd05a623ac4968325071228f438f846d02b20ff43ed854c8af3100436680410aef131c0e58509018a1d7c3fa88190282125c68081fc873f2bb41cf8b251d4912060ef848084cb24b45a58e7d086508ee0338ce6824f22ac4b58126838f131c4d183e1028e0c3c310878d0f3e1e9c3d2823b046e23a43b287fd11c209940e38b0a8acb01242b245758ad622f22b8c7d70fba208439986e70a922d5220cc4011136129c4a7812300a610621f3c55b11950c96375832482c71004020c92d11d20ed449f89c900820f9a04fc72d11b61db40b1809e824f37f44a381268ad70f6c1e981e112f513c64d684f10dde360a279c42b030d12ae1b384f30fa10f1e11a836a81db13540f384ab01da19e41e34567926a23122acc3b90ab115960278ed8820f041c464455b849a23222acc5291d19155645f88c10152132c63345478ede151a279c22b09e60dda2a3c34f125e33da0c2c185072d14f6077800c89b723bc4158c7a85e30bfc52182f102ce05bc26d818c8427084c6db453b987a22f2132cb0f1bde2d4449e8a5704ca2d4a29bc43b01d322ac10f88d112aa03a45ee45358bfe335a299c13b01fe295c3948ab908a229045ad4531847e160c18785f1041a18843c6879f0f4a23ac4708af10cf630a2297c46907cd14b61d0820d028e0dec2f28a17000e08dc13085b111ca0f7c2c282968a4722d434e889a8a43142406885ed0c421e7c3d387a511d21ff439b88e1019e00ea1f9c2f907e5147626385eb0b0623cc3d387a514561ff44708def16a22d4c3b1851596821f8a1d9c0530bfe254c7688caf152e1072121c3170766090a27bc509018a02f44d244f5916226fc4f489db11e513c638489ad0a46330a145c9c5051513be198836889d3038406a800c89c72ef42a389d289b7018400644bd84be26fa25cc6c318b5024e0388d7b012512be4348496802b230445888b5002a22fa256cc03118112ae2928ec0882308342f8862d0e69090629483b909aa07ee6bc82410afe10440fd449f940a22da249c62d07463a6474588a912b22202247c0211135120e22f84831b99121e2fd85de805b00b44bc448385c215d21e3c45f0bf60f1c1708ea6890335e4768439b831a0e6c030899a84ff131c13f4473838e15244a4434382ce0d0a238c3af153201cc2718dd4873f185c30a8aec865f0cbc1cf43538cae0d4a158c16d07e206444bd82b1072d0056065801517b5118e5a28ebd07a905d60ef809502960634291817484f323ac47484cb05be1f42097c2c504f2323c097875284f3323c0348278858b2c3c52d8ac90f7e312a034c2c500d1037626980dc88bb290c03881e107ad1166184806301291116740816700e11106223806487ab0f4c1ea82f11c7d009e15c82b7004e019221ac1e70af901160228459012510be4fa8a3e883b26746c6441781fa299a205c4cb113e3ab41b340dd8ede14a406e42e182d613ec31282e1081622ac2a8806f049a12bc180841711961b7c44d88b5117a3a241d28a6085c3107417084da883b38fc5f7441787720f6a205c60508be252a016c4d900a622ec0168ec68813097c00e43cf80da01ac1e78916880f0fb42138417003e27e2202c4cb12310fe61fc86f10c9a1c221fcc5fb0c76109c22b864b06021a621fac16d14010fce0ef83da837706cc3e581bb0ab10fc602f819087cf150407e89bc878f17ec44a434383220ab41cb433d81de289a130c20d11c63292124c14706860cf457386ab0fc631d4124865b10ea098449442eb845625a2120cd790a52129201ec62d0dfe1bf45a18dd91d1617ac2c1868108a215942b382410ebe20a467485af066e00f40a042418bd61a0c2c1814711d223ac1608cd905d609043cd879118ee20821e1c65f10ea21f4475892d101a233c5aa893b16350e7e150817302da0e7a167c92d1002051c0828545098a0b3c256865919890b3e40088e9020a15146fd82cf14e10e0e44b875e85030a0425c437192ca15321b4c1690e3902be36280af07350d7e02480e102a90d6643a88810f5202621a9c06305790d3660789428393030c0e4417782ee14ea1a4c1770a7903de0bb80f681f705dc07d406582ee01920c6c18d114506460c888a2868f14bc45143458a5a228a195c51d114507560ea88a280bf017c451406180c2228a070c0e1114503be07788a283c3078445141df83be228a06ac0d51145036e06d88a281c7038c451406380c6228a184c533114505b60b688a283130624451418b8316228a0b3c167114506160c288a282d305a44514303841a287a17dcb690b150bde1a98aa885df1b942bc403b841a00ea171c6a914e5064e1bd819284a339bc12842df8da213da16dc37d0e2906a636681a885ab))) (q (ReplayFast.packedGroup 6 0x118c0a0802d03f2226c45a81b3117a085445888c9060200cc22f83cf0a3214941708695004e187c2134215876a0e942b3823101fa041453388c0836706cc0fcc8c5028200b42f8862d044222c424788b5042a0dfc45e8317074a0ed416189ab10ea1504474827903f1085610a822182820e9c0d842159c6222c2104cb7f1322363a0fcca491181073e32f8829105a24b442d8ae48393227400641b38aa223220d8c8c5005a050412f89ed1d3105ce37a8172833b0d841ad831b155d001654f815b0009050e438832f028500b601688aa81ab1aec37b8e2e805b00b40ce8053118a079c2408597117622c40a08db7074e03544db823504f9067601688c5113626fc00e80431162346c0a0862d02ee14a41dc819d117a3a2c1da8358833b0be407b8109028505de46283a704d623d471441418282232a0a1c09506ee01840b4800c8283149c536410993fa14f207bc32f151a1bdc37a80f180c6109a074c29d06f20f2c0d98396805b00b4455403389a6212c2ac83011d1a06f471f81e904320a6c15a82b70c9e0192016c8c90066079c016403391920bf41f389bf003a226c02188b11a360c3c22f855909a618145868483074e030c1708d8715123a342a781c11182100c082841b006629da072ca9d013f0a04259407d8dce1bac651404791560be406586df008e231445f89bf003a226c28386cd0262131c460807d0c5a042455d86d510ea21fc200892d103e2da404f88b1060a02cc1ed8c910992050c5c6409f917e226c3168abb10fe207c4a084c70a0e21ec3fc8d3910fa2034416887511d2276c18789eb1bde2d4407282c11cd901f645f80471136032c4df813111820be446480e90daa17f403e88b1060a087c10a8ca1130237f4127801f01ee11fc0508cd5081e06c4078407d808e226c4df88bf0196276c0ce807d019622fc28388c5008e226c26389bf061e377c04b86df0976276c19986cd003a2f84690862b0c661fd43ff87a9101e13d410485a316e2027a03ec507118a131c1878ddf0d9a1b7c0a082090b5a169455d8d0710ea220443d87ad0ec2206c443870b101e1fe403e8c890e4a073c3978b870871050626386cd0a0e1b7c4628a531a0a18ac2d087ad110e07241dd843881d3232430280e9118a160c45f80471136131c4df86cd01961b7c4ed819d061e0504333866503922f8469086330fea05dc485870b08da18d20e4c507118a131c1878ddf0d9a1b7c1ef8177041216b455d887512161c2c3a14177898e141c36f8dcb1a0a1d8440d888719ca35ca0a0c8c50dbe0c3c0728583098e04c4366817717c2348431586330fea0504496870b14ba18d20bbc8c50dbe0c3c0728507098e377c2c181310d9a0f7c0a082090b5a2aec683887510f61d8440d88870e161fe403e87170e4a21720a0c507098e377c2c1833f14a62d043d3862b0fc61ff45a840e5898e03945f08d210b520f32072c5ab0b4e294a065c8ab119603942ff80cb01d322c4182896b11a2260400f8ba2819717fc1fc88c9117e011c44d84c7137e23141be80cb061e0b6c460840101d214242bc85771bbe05dc10481411bde072432e84f68283072c1be87ff0ff21cec40e8c3302822e0c07f8de683931b344968a5d118a08241be830f098e14246ef80cb166637bc05e8a59171e1aa427b8c890e2e1e0c3c983bb052905de28481cb01960df426388f31a0a1e9c3b0881b0ffa30cc2b6852f166503a64df8047113622fc1fc88c9118a0b6c46083d90bfe03a445e86f302ee0884006816906620da47408d8303c20fc20bbc6f305f20d4c146840d1be2109c025897b02da2782074c9bf008e226c45f88c505b6230420086d5061e032c1be8333098e1b3400e86eb076a0104580875f0f3e1fd442b858109ea37bc5a88cb7041203a46ee8177127e082c2b18af911b505de37586cd111e221c3da87b7063e2e44122872711b60a4c5d840e9918a082406584c71bde1bac6ef8473036a125c64485ab11b62ae432e820b12721e02072c8cb01ca232432f8047113626fc45f82f9118a07e40e488b101d2108c21286ef0c8605dc38641c98a1203140e585eb098e0df4187851d1bbe08240e441f98cbe226c263801d137e231409388b113d2032c187851d042208240fc8574851701c414e8396839314241458b33092e2d445c78869107e23ac39d87b510ae0722145c5eb0b061fd43ff87fb0ff223ac39d880d103a233c29941f98cbe23142f585830d9a1bac5d781f9110e222c28287850fe60b8a0fcc65f118a17ac2c186cd0dd62ebc443888b11ba1e143f984ae81cb19344cc8457135e1c22023c8ab008e22fc07282f9004222c42ff836d147e0fcc64881ef118103964df80e5021323142c186df0c5a17ac1e18aba81cb014c01088b1137e0c3c28382f9119232ec0ee86051d2e07e42158abf06da392c006894f1102054c3d4858b03bd035612589b6808f22ac01088b1117e039417c828b008e051c09580530bfe0db44b384191bc610744df823511820034187854507a20ebc19a80fd0212052c06a82b3154e31140e687f5162e24b46304335989e0d92072c3f30a12008445880d105f20a2c02388c5137e1144101821104120a0c11a8ce1106e20f441c88dd103e222452c80bd17062a8458d4047917e04ac26088ab008e17fc20c88c0808f008445883f301a2142425f83f307a6) (q (ReplayFast.packedGroup 6 0x1ed4078c8dd1a760b12028c0a3118a0144319862b008e0dfc01281310d9a131c28386df16d203c446e88ef1a7634e45e68b510dc21ab441087e311b61f143eb8ecd07520ff41c28291175e04a43f040f186fe1b3401287ad0ec22c3c6b98a1707760ea4219884c81470144023837f0d9a009426386df118a032405c80a31032208c40d881f11d224b439d878f101e237400c812f0b4216b424480391a2a1abc1aa8276814702e40648051008e0dfc3668025098e141c36f88c50112223c44388890f6a1e3c00c85a10b5a122451187e715921e62044c0b901921b3401284c7008e141c36f88c516d202242c382070632016c3c2882b1555022605c80c9118a18cc3158025098e141c36f8c8711b6150c17d405b8f161eb41bf86cd004a288c03480a280a3011c1bf86cd004a131c28386df118a2a1c55d87ad0ec21e2c40d888710f62da43fc8d3900ae0324028812f089e39e202bc0250dbe2aec43d87f9008e0dfc26388c517c20f841624051808e231401286df157621ec4168b85098e141c3fc8d39150e221c366881b16d221d43c587610f5a0dfc064835d025e1cac2448a230f86169419283a8805b00b4023c485008e0092016c021116200b41d383a303be39a445e402d804222c44e680250a0e1b7c462842b0e0223044a788810f521d2445a8d8b023222f454280b301a2077c0a74025804a00b445f40258272016c02886df01e226fc455801d05f227a40448305043e02cc0a081430a2622f41d2870310ea2204169877713a20a3c08182b700ae111c012818100ca0704466414181e2016c028801d024e27a2078c05b113601441bf814080b701440f3802111622d14560805a80a3014407881e71cd103c60ac80f1140a22d2078c15900a2008445e8177139a22c418886eb03ce23141da815d11960e8c7328b110ace1e7c3d288d7051e23a416988e110f627242da8e2911920c041eb819b0e061894306830b05721374078419b918a22f402880211162057446583a302ee273473288d710f638a446484fb12f105760ae815980a2008445e81771162079c46282cd0f3e1e9447482d311c205645a288b482b305dc028802111620c4446283b502b214b446581b10ab505de02881e702ed056646280d11b8a144c3cf82af05a618ac31980ea81db1b7c462862d0dfa220443d87a9105a311c19f405d8686290a028c14100a20ee4734805c812b02541bb806300c205a40b6842702e6003202ec89b00a20ee445e83b5062e017407682e11b0e117c2bd819b095901760d9825f113604e401688c51192017424988b081db22f40d988c50602117c0768699107e17ec3da8dce80bb06cc44d81390dbe1be44648d57179601744608159037a21d4483405d862e0ed4462846b098606dc02e87f0837b04e446481b3118a17c437c8d57062e0ed4366889b00a20ee40ac84cf1052215c2bf82ef06c6112c3d78687173506ce02883b902ef2b04455416b89de00320aec34714d9050e4558143183622c20a1c89b11561b7c0bb826b1192235c43d89630c4a2c32028c051096a399c1ea4051918a22f402881390a26050c45880d108220b34157889b0f3e1e9c3d286250c5618cc3fe88e1199a231410688c911820c0412c845f0b0617b434a8dc319e219642368514828722f409c83a50a260144375848f02860aa438188c110ea05040acc8e9091e1b347448162828722f409c86f900a22314312862b0c66355c180816b079e22d40a187bb107203b20a1c48f074a05ac45a81430fea33344608513018a1dc45eb8317076a0c0437589d107120a3c0ae80270e5a116c40a86950a9a096432c82be82870c5c1da86cd0dd623a41698a17110a08dc14b414188c622d209cc8cb01af10ec2e28a6c80a3231406b851300a222c406887f7055e1e7c315863305a603ac4df4051874a144c37588ab043e26fc17c80890e0621d447482d3110a274411a828f12b6040c15b804b00a21102044c6250111035e462889b018a04e41d08b890f3e1e9c3d288e905a61ff44708143119609344648a6d09f62f6c0ac80d713a20b1c0f981b10282091410883e118a506c6462862f0c4e03aa0accb451582229a075c31107421bac1da80d713a20b1c075414383b638fc0f48a4311962c6428d852b02862114013414385b20f520a0c3b502b104e64588537119503ce70882570cda121a077c6f30ee903b622f86950d32196457885fa81bb2e2c6078e591279022610f82f9150202241ed408385f214d201ac8c50b06197c4678082806706f4079842c805b00cc26a81e7005a14a40fd402d8066079c26a802d0282037446485cf006600b426a81e7028203744648035139a22c409588c5116a03543cf87a511d21cdc47080ed0b0617b411f803b156e16ca075c1f3052d037636f803511620e9c0a389cd118a324c3168e290ece3a6443a887b0d56161c42782d3125a15f44368023019a02ec45e8ed90e522d940d080730e5d03561d38748806b03ac4ae8623069d00ce0198559119200cc06e88b1077214a4269814103620e8c45e8143016603bc44889fd006a0f0456580d5065e042201ac02d0702231431685f1041a051c36f848503920c3c310830316061e9c3d288d70ec21e2c44388e110f62d4c6a38c29170a1bf435484310a2e138426f8a83077a0bdc3a68721006a00dc3be81388067) (ReplayFast.packedGroup 6 0xdec0ef8147139a034c0da85b7005a22344458809103e1fcc023818709c600ea023c8c50be2160c11c88690f0900ee46e86eb028e2314012846b0a8a274c18e810b092100b624788b1004a121400380cb0052232c44d8019109e39cc45e86eb0b9e23241bd81df028e2d945b3802d1182253c0c383931c362c6a016c8dd0dd6051c462802508d6151418e84910e26042c67640298052221c00388cb1136121424788b1004a032c00c884f1ce622f437585cf1192077c0168dbd0abe2d540c3402d804a00a428284fd000e232c44d8485091e22c40658019109e39cc45e8147110e2d9c2e788c916ca216440d878b106e23142f881df139a11c41e882e514862d3c1b5893d046a338413a81870a8a325a014c007090a123c458802501960064014884e8033226c24281df004a001c065848f139a22c446588c5003222d473985cf117a232418885f1005a13f4282803b11a620ac6ee833f017e123201dc147004a1e2c4438b6516ce00ec1e883af153201cc6ea403b918a0b9452183c718f100b60128485000e032c462889b1196006445a85cf119217c424788b11ce622f418886eb028e273401488d310560cfc0598aab0f0a160c2b2817500c2017c76c4029913612142e788c903be00944628837005212fc6de835f1182061c6038a0f19c100a600388cb113639cc45e848f1162051c012888716ce173c4648b651036077c1b7871308e21514460894f07261d0200cc89b090a077c24788b1028e009400380cb139a232c462830f0032232418089ad07f2360c2c185ed047e0f5c30483af126225b43d687b110561cdc3f98b3d0b66282465683df00f604b200cc48f11620c3c44d848503be009400380cb139a232c46285f1005213ec01688bd17960064469882b0c4202fc6ee848c80331eb44438019127d00b6379832f09d20252014c025090a001c065848f116223142f8830f139a232c0148dbd118200b4469882b1bba188419d80bf1556122c65285b30c5e1a8c2c38bbb0e521c942a187790f821d6c1d6893f02be223c0868e2a805b226c0ef88c50f5a20dc4438af30226006449f88bd0de60cbc274800d012a0bc40308d830c862872014c48f11620c3c4628ddf004a121400380cb0be22734465802906761e7c3d387a511d224b4607881f0e6e00ec00c856d03321c4a014c48f11620c3c4628ddf004a121400380cb0be2051c4e6802911ba20ac68281b50b6e2aac1ef802d0dd201f2016c007118a009458187850b0e2eec39485430f821de41d6893f02be223440f87128053123c458830f118a377c0128485000e032c2f8814711961eb43c5881b110e00ec1b7801916ee15b4040807d03322c0c0e84019891e22c444d80250a821514460894f0daa100455e84b31a3a03f435d847d1392212442288bd075e35a41cc82a51b05001e01680250a0e1b7c462889b098e001c0628103005219dc00c870115de220443d881b0eee1fe40fe8125092e01dc22987ef0e8e0f8402c4019803200b444d8025000e031428381cb10de23041d383a5116222f41e08195047900a6016889b004a001c0628507118a072c43788c100321b6408184c7008e1b7c37c88c91aae39bc2f884c9150e22c434f846d1036221c5b48b83027a31c45ab4019805a226c0128007018a141c0e5886f1182011c45a837f005219dc028805700b60e9400c4057918a011c01280c50206072c26385070dbe17a42f68401011618ac04d4051918a011c01280c50206131c283888f110e223439d88dd11de207c5c58b511c862cec0fe40198d9a03140818025098e011c28386df118a014446e88ef1a76006454380bd16662d4472186e1177616b435688db0f2e08dc3aa82990592384a028c8c5008e00941bf86cd018a040c0e584c70f5a1d843c5881b1716396409d8ad503fa01a407f89b908a609cc6d387ec8053009436f86f91aae015c55d4007940a009428386df00a21c0444087a910ea23a4023802d113622d41bf8afd1162015c02d80070051016e33b80250a0e1b7c4628701110221d4263887f103e011c1bf81a90d9a21ec3fc8d390e7624b447488ef00f22b4458784970d5a0f845cd805b07762abc1038a5680f319dc01285070dbe231438088810f522bf44588875098e21fc40f804706fe06a4366887b0ff234e449688ef01660324044805b17d2080c2d2848902360c341a54057804a220443a802d1136131c43f881f008e0dfc28381a90d9a231443d87f91a7221f4406882d11d21be44648d570be2303c1b18e71170a323c52b819c80a32814012802d1136131c0238507118a22d41bf80570cee1194028800700f203c405c4079804a00b444d84c7116a011c1bf805708ca19dc02880a3118a17b400385070dbe02e43d687b311ba23bc40f807881730c04442857480af011c016889b06fe1b3401284c70a0e1b7c37c88c51192355c73785f1150e2aec3d687611036221c43a887b00ae2da44a08c0f105a032405c872f170a1ca2081c0250dbe231431983df17c103c63d688dd1a0e169c24b4029910a00a447888bc8147011c00380250a0e1b7c462888f110e1ed446e88ef04d22214051407984d201e4051cabb1c860ea42d387c3040a1cb2014c88500510146023837f004a131c46280a30206014440c8823103623a439d80f08207011c1bf8025098e231444788870e76)))) (q (q (ReplayFast.packedGroup 6 0x368c441805880c3001c46285f1117e009446481831b0e109c716806318410166106838118fa23e2020c007117e00942a085450fa2230201ec01d0077232c45a8025118a0064014803b008622c41be8041007a23244558059060203dc084805503aa0784023807112f6361c14e816d072d0156180809500ae18f415282b900be062c575403d8cbe23142f5862d0b060df401286df000e0f0c71486fd007a215c430885911d624b439d882b19c22c6c5aa8ce906ae157c2b183370275010600c80290076010c458837d004a231402a88c91156010402cc8bd076a0e8c00d809709fe13e404c831510ea067a020c301142a291c084804100af025422c822b084d0156014803b118a18b400c804311620df401288ab00aa22f41da80971d1613fc43a84f90131015617c856a8077232c014803b0a8e22c2023c1d503c2290c4bd8071053a061415c403b918a083400c8381004a22d400d86d71179000e001809d07150066502804511360064014848f119622d401d80251162077c6bc8459118a097c1bd82f5139a209c464801b04560c0445e84271b0e0a940b982b7107601841194019940a0064022ca6d0876360a020c1d503c201c44bd8a2c8033006444d803b87e622aa016c05f12f5006600c889b03be001c01288bf1af212ac46040199196009445a848f11620dec462820d003622f42538019097e226c0ef8029005a35e4184822b084e1bd40b982a505e202ac1eb814d009e25ea00cc0251196231424788b1041a0dec00d88bd003200a401683090456232450a8426803300942a28018805b00944138029800e22fa00cc8c50be2123c458830f06f61b7c3168b0311361b7c24788b1061e0dec4568007004a23144a988bf104e0c0c27d881b110e0c4a008c7870e9600e41748b94800f001c465802900220064012803b03960314284886f1182121400388cb0196097c01688b116522dfc67b8219014e0284517819505ba096c1e489bd0aae139c536402d804a231400c803b090a001c06585f103960314284886f1182004436c8351098e04ac12f820d0702341441b8761103601540fe8cb50ada03f40d28541035e26f4200846900ae2ccc5b087ff0eb61ea45cf810e8023001c4658011005323544644011807600644628025090a001c06588b506fe1b340e580c50a1221bc46084c700520044375831717962c0c20080410ebe00b410389428023009424280070196006401d850903960314462886f1182011c45886cd098e232c45e80450022081c02d8a5900b1016e1bf87f50ffe1cec1a64059918a081c107837f018a00940e58509098e02f46f7849109ee2e3c5dd87290d5a19743c98b03052a184c4a1404786fe2314012882911d62bcc36a840100ad004602c80471b6a004202cc8c50be22d4c1bf80c5004a142426386a314b230a43fa87ff0c5e1cec06e4057898e20cc418873b0ffa207c09d84910ada03f44b84047918a17c41bf80c5004a131c5b080110fea1ffc607873b161e339a008c8c50be22d4c1bf80c5004a14242638007019e02f46f7849109ee2eec396841f0d5a08dc3e1879516060eac14c801103ed01160128b5104ca1fd201dc0250032131c0958485000e232c065825f118a00ec02888b1139a2b5c4ed8045117a0c4419f87a70f4a1ff447080471bde2d4446489ad07f2360c59e86090c6d011e00c8025090a001c065825f0076014456b88b11a7a011a028cb2916fe08646fe4047804a121400380cb118a17c401d8019098e04ac4658147041a276c4d18d0507be1d844438b0f008a22f41888b4d16ca0cfc3d387a50ffa23845a88b531279011637980ef065e280419483c107ea05a40b3844515960034521805f03c20114213403b800e232c01d84f1119100ee01488b1132237f4182402d8d9a009426386eb076a11cc1bf8317160623142f887890fea20644148a231a721d8c3a58c8f16c2150c6e04029804a121400380cb118a17c400c88b506fe1b34263812b041a276c2918c3f061e071c4d1862111820b9c17483df07c21e7c3d387a5080223a43b288e100822e6c5a9889913fd006644d8a25091e22c400c80d1004a142424280070196273446588c5116a213c290862107f21e7c3d387a51192303c39c87fd103e238440685f1019e2d4c65c80290dd21c8c3a2802d00ce07140f5817c805b1ba446285f1004a31747228af7039a1a14388856e8053001c465848f1162009424280cb109e006446280d1116a18843cf82d30f4e1ff429083f9119217c428487a511c232e44e68b5301d622f43798aa71182100436a889b01ce203440f8c0f125a051c0148b61047623142f8825f004a247c7228af700e60734342897b0ade19642a085e6805324b401284dd0a8611b42728433013e055c4cf4019913612140ef848f1162051c01280070196273446588c50032213c73985cf117a232437583110be200a44158b53007600b427e8505163a2d843eb8051111a222c40487f300ae160c02385b280af226c012818707fe317a028c8c50be21bac44d81df091e22c40a3802516ca2d9c3998e4515ee01cc54c83d11486045402885830cbe2d5460c883480a3077c2b28ed901c2052a01dc1df097e36f41af88c1180e104c54a402d891e22c40128485000e032c46280291056237444d88cb0032213c2e788c90be239cc45e83110dd6) (q (ReplayFast.packedGroup 6 0x25cc45e831107421bac00e820d028e00944fd8875110221f4169892d0f5220341db8b670682033405d80270be21d9c31685871ce2239a013c0050026226c46488c5041222c400e820d000625cc45e83a1062200944fd88810f520d040598875125a1bac7088147000e254c2b285fb12ae055416a800d1b1a0fb45ff80f2802700144628209116200741068003000e009409583811c0a232c0838013118213142a28037006a009c4224037800a007446285f1004a082445883810006030c0e5820d028e0b3445e879f0f4e1e941d0831106720b4c496881f11c200e41db8b670a1a2d4c0f8403586520f043798d69159604fc4b04027825600940018209116200741c088c5041a004c2f880c30396001c26e86f10a3e06ec3868625004e0b3445e87a70f4a0e841888339103e238413080370a1a2d4c1f140278de2147c386862508f22dcc2128421004a38444628209116200741068329078a28041ba8581108e17642e98c29080e00665be8830802738441048003004a11dc53383670802132c072811f0b29001600388bf116a231401d80191162000c0038025000a0dec106867d1196041c298865f0186004a002c035113600ec0028007020e197c00c88b111560be418788c50b0622b4001895300a60bcc45e86eb07420ed45d78691111e221c11a87b710561e1414189b713a211a41018db7051e338c026843f0c4a009a01ac03b000a001c083865f003222c4456803d118200fc01a88bc807f000c45880c307422ebc4418116807b009400184c50a8a39340828382806b22c41be80250006072c4628007020e17ac32f88ab05f2129c01e879f0f4a23ac496880d147a29741fe87d916b600d42a483bd020207ac3a8403d899611dc37980031162030c1be812b118a001c08385eb061e160c60f88f3040637c469a8d6914de127434d862501ea0f746dd85af191a1bb2002c0191162000c46588c5004a27ec44087a904d6226c43a892d05a621fc187850f115a1b7c01d8583074e218c455800705e622f41da83b713a22cc45d78b1b071210cc332815b0eb211d4002873f0f36339c39680cd02f205ec01f82ed089e021201dc8b5003222c401e837b00060094462803b059a22f43cf86eb076a23a449688491366105a01dc019116200ec46586f3096100f6455803d1136001c1d98213010500f600c88b1004a22ac001837d007a2304726875f0bfe0b3a01ec01911620094095803b080a232a01dc8c5000600944fd8875110224b43d480d504d6226c4558c3d117a33cc2c488c08033001c2478043116a0dfc00c803b1196041c5e58e31117900ee247804306fe000c012803b117a373c4f38a7a8077000c012850f118a010c11f8cdf11920c0424780b51182001c05486df0bda160c265803b105221d437e86251342363c4898b23094100ee00180250a1e2314021823f19be2324180848f016a230400380a90df217b4366837f11d223ac3388b1507fa1f5c01d81ed13421c94312820f1612136c3c5403b91d623a42658323118a010c2f6848f06fe000c01280331b1e128421e834909ce2ad41d782de803322d4247804306fe009400c88cb007623045f98dfb117a0ebc5cb86f3064604d43ce813f1202211c088403b804a008420240198d9a123c021837f004a000c05a88c1003222f453d816310e900662478043004a000c05a8019118100a646284770db2133408c8933096e0fec2a08a3d12562d5200cc02508161bdc1b34003808a000a008c1631181000e01d800306a2127a001c03b0032231436f803d002200a4104800311620e041068b81008218b44c189dc808322f403380288007231401e80110bda1b2436f803b06a2006410488b10702000c31689dd04de073a001c8c5007a00ec10488b1041a00641c080110bda000c33083a3117a082401288c90306361c03040038076082445880250a1613fc27d88c5007a00442f686c90b061b7c00c86250c561bec00188bd03fe0f0402383d0800723143f180590f4a1cdc3d3881f0f3e24b4169841f0f2a1cb41068381000e00945b38311076e33c449e800308ea00e42a2827b098a01fa008c007117e010401e80250dbe231401d8351003208244588147070208345c080690c5a17c471980ed0dfa136c40f80b7018e21ec3c58859110e20b45728b850cc61c94123801104ee04dc5b44069917a019e104802500c2189446481831b0d01861e08acb008e232402b830102120a841cb81890571010601480250a1600f401d8019118a0824458804100c2223c44387a904a1018646280410c5a00f401d8209116208340a38061004a019c32e8b531a2220b42b08e6a80cf00ec4628209116200f400c8381004a0104137862d0a1613fc39687c9117a0f0410488b1028e009436f83510256060c1b388c101d215146a88d17077e065c22e4041918a00f401d82091162083400c838100c2009428584ff0dbe019c33083a3117a01a42c285b1105224b410488b1028e0104688865907822b2c10480251192060c5dc8d87084e0424023845880d323141068381028e1fa40208da3111e221c3d4882b170a16c46a98ada80cf01040334061804a142c27f84fb007600f436f8019000e23142f888bf041222c40a38381041a0104464806700c2182450a8da3117a3b544474067828e009428584ff0dbe231431586fb0fc6) (ReplayFast.packedGroup 6 0x11e4788d42802b22c400a88b51196009c455837b000e22fc2838174805b025401680bf0a72018c15d82bd031a0e5415082f0805b1bdc0b6839b005a063200ac8b51162232c01388ab06f6001c45f86df1c6e141c44d8d29002a22f406c80d3019a2bb40648129065e094c0a68d58804f001c45f88cb0a0e036412f85ff00fa306c01e8027024e01ec45e80470c4a0f7437283a511361c0c26380c510f61fe4690407d9162001c45f88cb0dbe01f44f483f301a20e9c5348171118101f645a88b111961b7c00388bf1c6e141c09a86250dfa21ec1f987f91136276c2638d2107ba045201dc03b0099006e00d801280af17fc02ac8d112d6376c193809d0019011e03f80f30496044c0064027807a0372011c16d056207840ea897b0515006e06c80d3073d004e36a80d901a610045f680d4800f001c00d803709ae034c07080ed044a109a003c01b0026023c46580130036302446086cb0dbe001c708802310ea24b406980cf0aca0b540a289570019008e4fd8a048037006c70880230036001c44d88cb004e041c08180be804f0d444df800b0702051c70880d9020e189405f803f004e232445e83a31d1621d4440887d125a1ea44068b6516ce399418a8e711141008e01b8107019e211423c89f9014a042a00dc1370025006602c807d084d004e4658047000e004c45a801b0046001c26a88c9061e09041d38019040604a43d184fb015100661d3830f0dbe015c4558b03003202cc6db8df303da1e7c46b82d310f6276463a8d3f0c4a053c45e83b5052d006626a80d9016202fc02a813300b238b40b584fb012e22f40b98449003105ae06c80a9185621c415182010bae126a02bc0d90bfe0be402a82850162092c6db401b916a011c0038023000e033c101867d003635e40ef8129028a22f40b5805682eb025c29d415785e20ada02ac07b017238b2009c047000e22d400980550047213c01188aa80ab001c0a682030cfa35e40ef867d0036015445e40479196001c4f588b5061e033c1018129028a289c02383a71a661e8c27d811e808f04a40a28a270212011a014c01b005222f2023c037020e128c11580be8053011c7344007800e22c401480d302ad000e600800282e310bc00141638346000a018c0310005057e76b800282bb06b4001415b83b2000a0acc3870005055e61a8002829f0954001414d9462000a0a5cae9000505265718002828b08bc00141438446000a0a0c1c3000504fe2b98002827b28cc001413b985e000a09cc22d000504de38d8002826b3a8c00141339b26000a097cd71000504b66e980028253086c0014121873a000a08fc267000504765da8002823704cc00141158bf2000a089c1e3000504466c08002821f2a94001410d842e000a085c6110005041e7578002820b10dc00141039022000a07fcd2500050236046800281fb126400140f39bc2000a078ca1b000503be74a800281db06fc00140eb8452000a074c90f0005039e72e800281cb3a4c00140e18ca2000a06ec2cb000503662c7800281ab2e8400140d38bee000a067c9f7000503365ce80028197359400140c9941a000a063c9510005030e5898002817f352400140bd9952000a05dcb99000502e66b08002816f375c00140ab99f6000a054c3f70005029e6dc8002814736cc00140a193de000a04fcb6d00050276144800281372514001408b9876000a044ca8f000500160028b7a810b00143bd4083800a1632040cac5000501fe4a6800280fb1904001407b8b7e000a03cc21d000501de300800280e70fbc0014071800a0f92034c6550005019e2dd800280c316f400140598b82000a026c5c3000501162c9800280871644001404191f6000a01fc649000500f6113800280770fa4001403787d6000a01ac603000500a66c78b7e804f11e41e24007800622c4003850111350096001895d1749008e06c80028033000c2c78d9304aa048470e8a270baa1b12003c8cb000e22c42a380191936000a00cc8b50256121405a8555000622d405a8ae91181004e08e8002800f000c45888ab044e27da002c59d0007001c45f8013000a008c46580030032226a001c007020e197c01288c5003a17b410488b1041a000c73988bd0dd60e841888029118215145fb82d1111e221c44587a910561fcc1a08b3d16a608e4066862f181500660098005003a097c01188cb041222c46098607004a001c0838003118a072c1c080271182100c2628545006e0f043798a011596240409f8d35084e1c340b8800d0c4a101c00c8b3c804f0094462801d0bda0824458820d028e000c25384770db2132c2268625006a22f416686eb15b21e7a011c00500260824458801d0046226c012800313f621fc40f88810f522314106850f0dbe0e9c3a783dd10ea160c01388c1080615140f783af007621b445e8a9f19e202cc2348c268077001c4a98025038215bc2258415009205240a28c0719020dca013c8c5041222c400e820d000611dc6c58c27117a02cc54f4023918a0834001802507023812009c0050026226c01388cb041222c4462800312e622f418883a1003a083400389530aca008c44787a909720d02011c00712a600ec422856512ae009460488c112e622f43758bf7166219641d788730aba008c62d8d351b1a0a7c566403b8de211e462c8b731b6d009e00282091162231400180131136))) (q (q (ReplayFast.packedGroup 6 0x22ac6c78bdd19ee039405d88c908860d2427684eb0e1e26d445e400b807a03fa004c0070016002445883a713da226c53e88be80131024004400b800e052c0598009001e22c44f68351137e002c44d84cb014200544648105117a0ca41e08ab5069210a4000850f074e271c443814713f6197c4408a5d0f52092200ac03700ee02041018e04801f0004265814b014200dc01a800f01ea022c025809f017a110c043830708cd003e0ca8ac707923ac42ab40098002001c28789e9001222c41d38cc9113622d445f81cb149a045c18784c7118e294453a86a508de11b43d388d7122a1eb400b873910f60404092816102fe01c403a87cf0fa61da412181648013001c0a580b313d222c44fd88810f5237cc45a4007800e003c0048007119622c40a080251156232450280010dbe0ee445a884f001a30c445e83af002a0d141958427017e21ac37a82a7054a04ec2748156802b023401180be800f0024003889b024e014445a837f008e009445e88c9001b2f2c00040078012232c458889b002a009445f89db119200340138007117a001600083810fee235c43d87a70ffa0e8c18885ef028e1b7c5e781b9031e140c28882d3125a1e2c0d08b5518ea39143f188210fa6204c0028370800f0f0400340279162226c45a8001047e0c3c2f7838107721b7c618870f075e22f41e882e5148600c43c68167068a0cac1018397084e0ab4077400d8002009446488ab137e00741be800d0cbe22f45d788830fed009603b8026802b00dc26985290292129419e849c801300240078014803722ac02980351182253c0a981110245005645888cb0012050400a8a05115622fc45a884f0036000446588c903be2f2c36f8c31117a0ebc1eb8a4302ce0e5c15082ab09d200b200dc0010a0e08fc09586df03ba10ac0c9870080331b6408c8a9509a2013c1c98ebe802b077c01b84d71af204fc08d845905d611ec09d8018801300240288127116a226c03c801511920004023870f1179005601f8077016d002600a86d7001206ac45588cb1136019c458401593d21b5c00488cb113622c445e83a314f9003601a82f90286005407b80b9084e1bdc0b68d2b000200d412e8da1050e05bc025800c8013002445f4015828600d4034803a8013151c004801b1196226c4588ad70052042401b801509f60c2411580bf084e010c0ae800d00b200941b48203170222f2017c3c11595006e46589e9116222d400d8029808a00dc09480c700b211e411586250046128c45e80b3005d006e01b8109002a0c2411580bf084e010c02c82030051005625186bf08f2289c099815d00d2109a004c10d006a050c09780b9084e08ac08480fc80030004004801186420472000c1370001001e1dc8011159602fc213834500c6064402e801b01290006000801501a603640378009180e13640038565181a079c0aa815300da01ac17f846101f6017c04940158002232c06988b101b201bc00388bf001225cc76c88bd03ca0e8c2794001919600e435d804101a6009c02b88c9117a22c4004801d04be27b400389db0fee235c43d87a70ffa1e7c49683a30dca0c44020889b01a6051c45f89d90c5218c400a8d7d0fc6107c46087d308d6259448580710002020a01cc8cb008222c4004801d04be27b400389db01a6384406c8027119201bc60386c508d2013445e86471162002400e825f13da001c4ed87f711ae21ec3d287370f3e24b416983a30622226c0a388bf13b206846be870518ea0edc31287e31c8a24f406a80850072080c0fa827080df01cc0a2807a808322c402086bb1136002400e8007117e015c033cd291179015e0048e1101b20f140eb80bf0186109a020c0d9001222c400380d313b6007412f89ed117e141c020889b098e3844362846914b61ffc3d487f7117a01361e080d91c221b140698007021e02ba020cc07065201cc45e80670c4a0aba012c32d0276016200dc2bd005605a407c401380e60514026401186520f0405640098026035c004400f81c60092004c0110012044c0074009916a010445e83b5062e015c455889b06fe001c45f800900fe19dc037801b1182152c5f3400981a622d402088bd076a0c5c02b88ab11360dfc4658007117e004c26e806f1192002422f88c117ce29242a087ad159e2374666832a80df22d402088bd076a0c5c02b88ab11360dfc46586df0d9a001c45f86770036230452481b70f5a1ebc1ff88ef11121f5c5d3820b1041010600880571136011c46586df000e22fc0208677003623044e5862501e10106069801101b20104464405780ae004646586df000e22fc45a88b1061e0044455837b011222f41d183b500de06e425d809711d20b4c04c850300f901be009806f1191023604a803109d20a8409482b68113004c45888b511560dec00388bf061e1b7c25d83b91cd101fe464801301b2117c0468089084d01f628889c911ae18343de4011802202fc09a4011919622d4458830f0dbe1b3400388bf0026050444d89e909760cac03e88bd07462e241d880110f3d01f645a88b1061e001c45f814113d212ec011813480f30c9c06d813c8013034c066800902b500c617f897b00b9009e22f8301007e1a6200ac0d9099e248a009c137002a009c465811317ba004c018889a8027034c36f88b5000e22fc06c81311182033400980790eba189403d80b31009) (ReplayFast.packedGroup 5 0x2c0048402801b00dc081813f029202fc6db815914d5002e00184d9000e25e422f8077153610d4273853e800b001444d80110272002c0068b2911560dfc45a400d82722ca445a800b1156003400a400b82722ca401a8054801301dc22f84cf0aa61f7c34c82e1115e361a002c0010016000c00386c90dbe003c008889b116222fc1c783a7157e21d444088eb125a1ea458d8b55001209ac0d385ef0702001425d8cab0d561f1c1c683be8023000c01288c8801f002c0038513117d002e001800b020600dc00785250021003e00184d300160524019400b8002002c20180030026097c08180070dbe005c27d8525116227b457a800e802f134c0818037023e032c23d80f5003e105422a815d084d004e00080030016100c00386df002613ec45883a70e0222ac44087a909a60434053804b144e046c05980088027134c08f80cb0d7e11ec07a80eb1155002e00184d3020600dc003847702be002c008c121084d002e36f814b0166028427d800b04be22c44f6800f874e1c0465e88810f520e4421388bd005e22d2005c0a109f6052c45883a701662afc44087a90013226c00e81168007232c00080090806000c00388c1004222c41d3800b085622fa005c4d7027e000445883a70a1e1b7c55f854503de21d443f83af125a207c5aa88c901ce028c225868d156215ba004c8cb0006008400080070006002c45f850f09a222c41d380d1001e22ac00488b50032362c36c811903ca22f44ba86c1180e01cc02481510056016403d86250bd201dc1578cf9119209b45fe400980020e9c253812b0011003e0038003001622fc45880d1074e097c01a8123137e080c187834111ae21ec4fd400b8002134409580e9018211dc45588b113c6002c00c86d90232301c75d400b80020e9c25388b5001308fc0c989fa8007232c0048003000e002c007889b117e22ac46088a5002222d2007c00b0012000c00388c1113622ac05a82d68017000400480030d9e001c12f8035007a306c005889b117e23044df88bd199a11ac18b83a50dca1fd448582a90b021894030400b807a043400586c11b1e0d2a004c8cb0006001c44d88b113aa2302001c8cb001200440048003001e226c45a88ab002622fa00ac12d1179004e0038015119204e4009401580020314263823f06fe1b440e5827f0bde197c00a82390b9a016c60a40158dbe0314263850f107e20dc41c873b11ba23bc68388891cb22d445a18d408027000403b80ab0602058c01f8013057a019403686750121003e0018009000e00d460d889b117e22f42638bc907ba026a001c0010012001c01b84770142052c265890501be000c005889b116a)) (q (ReplayFast.packedGroup 2 0x1401080010006001426c80070d921b7c45883a7001a22fc28980d10012197c55f8875110221ec475892d0f521fe45aa800b001e100c460846b092a2b441ee84a9002222ac2f785cb0ba21aac1318340802300d452f400f83ce129c0e9884f0035002e0688513197a38dc45e8a291169002600080031192) (ReplayFast.packedGroup 0 0x1371196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2397415 : (runProg 6 (evenMask 217) (s2397415,get4 s2397415 0) p2397415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h32 h58 h60 h63 h64 h92 h94 h100 h122 h124 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u86 := (R (R (R Z4014 u22 22) u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2397415 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,Z859,(R u100 Z1799 100),(R u100 Z2685 100)⟩,⟨⟨(R u7 Z343 7),Z3879,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1000,(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨Z499,(R u96 (R u86 Z1223 86) 96),Z2333,(R (R Z3181 u58 58) u64 64)⟩,⟨Z678,Z1408,Z2488,Z3477⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u86 Z902 86),(R u101 Z1891 101),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z415 65),Z3976,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u86 Z1054 86),(R Z2167 u122 122),(R u57 Z2922 57)⟩,⟨Z538,(R u121 Z1265 121),Z2362,Z3317⟩,⟨(R u7 Z720 7),Z1506,Z2547,Z3564⟩⟩,⟨⟨⟨Z178,Z3793,Z178,Z178⟩,Z932,(R u101 Z1938 101),(R u86 Z2786 86)⟩,⟨⟨Z451,(R (R Z4144 u60 60) u124 124),Z451,Z451⟩,(R u7 Z1135 7),Z2224,(R u121 Z2943 121)⟩,⟨Z572,(R Z1313 u58 58),Z2382,Z3353⟩,⟨Z758,(R u96 Z1580 96),(R Z2592 u122 122),Z3601⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3832,(R u86 Z290 86),(R u86 Z290 86)⟩,Z971,(R u100 Z2055 100),Z2813⟩,⟨Z477,(R u71 Z1175 71),(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨(R Z621 u5 5),Z1365,Z2437,Z3433⟩,⟨(R u96 Z798 96),Z1732,Z2643,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u100 Z1848 100),Z2700⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1020 u92 92),Z2126,Z2888⟩,⟨Z512,Z1227,Z2342,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z683,Z1470,(R u57 Z2499 57),Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1905,Z2755⟩,⟨⟨(R u65 Z424 65),Z3990,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),Z2175,(R u57 Z2926 57)⟩,⟨(R Z545 u67 67),(R u121 Z1274 121),Z2368,Z3322⟩,⟨Z728,(R (R Z1521 u22 22) u32 32),Z2554,Z3570⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3808,(R u100 Z182 100),(R u100 Z182 100)⟩,Z945,Z1957,(R u86 Z2792 86)⟩,⟨⟨Z455,(R (R Z4162 u60 60) u124 124),Z455,Z455⟩,(R u7 Z1145 7),Z2250,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z583,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 Z2392 63),Z3382⟩,⟨Z769,(R u96 Z1585 96),Z2606,Z3610⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3840,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z979,Z2064,(R Z2829 u39 39)⟩,⟨Z481,Z1201,(R u101 Z2307 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z631,Z1381,Z2453,Z3441⟩,⟨(R u96 Z804 96),(R u100 Z1750 100),Z2647,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,Z884,(R u100 Z1857 100),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1034,(R Z2140 u58 58),(R Z2907 u128 128)⟩,⟨Z522,(R u57 Z1242 57),Z2346,(R u63 Z3225 63)⟩,⟨(R Z702 u94 94),Z1487,(R u121 Z2519 121),Z3519⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,Z910,(R u37 Z1910 37),Z2767⟩,⟨⟨Z436,(R (R Z4031 u60 60) u124 124),Z436,Z436⟩,(R u86 Z1112 86),Z2195,(R u121 Z2935 121)⟩,⟨Z549,(R u121 Z1280 121),Z2372,Z3327⟩,⟨(R u71 Z740 71),Z1564,(R Z2563 u58 58),Z3577⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3820,(R u100 Z186 100),(R u100 Z186 100)⟩,Z952,Z2031,Z2796⟩,⟨Z459,(R u71 Z1161 71),(R u100 Z2258 100),(R u57 Z3014 57)⟩,⟨(R Z596 u92 92),Z1341,Z2412,Z3388⟩,⟨(R Z779 u32 32),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2619,Z3633⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3866,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z991,(R u57 Z2076 57),(R (R Z2853 u103 103) u127 127)⟩,⟨Z485,(R u96 (R u86 Z1210 86) 96),(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨Z644,(R Z1389 u92 92),(R Z2460 u64 64),Z3451⟩,⟨(R u1 Z817 1),Z1755,Z2660,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u86 Z895 86),(R u100 Z1868 100),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z392 1),Z3954,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1047 u5 5) u22 22),Z2145,(R Z2911 u128 128)⟩,⟨Z529,(R u57 Z1250 57),Z2356,(R (R u63 Z3234 63) u64 64)⟩,⟨(R u7 Z710 7),(R Z1495 u94 94),(R u121 Z2532 121),Z3545⟩⟩,⟨⟨⟨Z158,Z3787,Z158,Z158⟩,Z921,(R u101 Z1933 101),Z2780⟩,⟨⟨Z444,Z4057,Z444,Z444⟩,(R (R u86 Z1126 86) u94 94),Z2220,(R u121 Z2939 121)⟩,⟨Z567,Z1309,Z2376,Z3337⟩,⟨(R u71 Z748 71),(R u63 Z1569 63),Z2586,Z3591⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3827,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z964 u67 67),(R u100 Z2050 100),Z2806⟩,⟨Z470,(R u71 Z1169 71),(R u100 Z2267 100),(R u121 Z3041 121)⟩,⟨Z602,Z1359,(R (R Z2433 u103 103) u127 127),Z3408⟩,⟨Z791,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2636,Z3645⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,Z995,(R u121 Z2096 121),Z2862⟩,⟨Z490,(R u96 (R u86 Z1219 86) 96),Z2325,Z3158⟩,⟨Z653,Z1393,(R Z2484 u128 128),Z3460⟩,⟨(R u65 Z840 65),(R Z1763 u97 97),Z2677,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1017 u92 92),(R Z2112 u97 97),(R Z2881 u64 64)⟩,⟨Z500,(R u86 Z1224 86),Z2335,(R Z3183 u58 58)⟩,⟨Z679,Z1447,(R u57 Z2490 57),Z3479⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u86 Z903 86),(R u101 Z1892 101),Z2748⟩,⟨⟨(R u65 Z418 65),(R (R Z3977 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u86 Z1056 86),(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨(R Z540 u67 67),(R u121 Z1268 121),Z2365,Z3318⟩,⟨(R u7 Z722 7),Z1507,Z2548,Z3566⟩⟩,⟨⟨⟨Z179,Z3794,Z179,Z179⟩,Z935,(R u101 Z1939 101),(R u86 Z2788 86)⟩,⟨⟨Z452,(R (R Z4150 u60 60) u124 124),Z452,Z452⟩,(R u7 Z1137 7),Z2227,(R u121 Z2944 121)⟩,⟨Z573,(R Z1314 u58 58),(R u63 Z2385 63),Z3359⟩,⟨Z759,(R u96 Z1581 96),(R Z2593 u122 122),Z3602⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3833,(R u86 Z293 86),(R u86 Z293 86)⟩,Z972,(R u100 Z2056 100),(R u63 Z2815 63)⟩,⟨Z478,Z1177,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨(R Z623 u5 5),Z1366,Z2439,Z3434⟩,⟨(R u96 Z800 96),(R (R Z1734 u33 33) u36 36),Z2644,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,Z878,(R u100 Z1849 100),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z366 71),Z3884,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1021 u92 92),Z2132,Z2889⟩,⟨(R Z514 u3 3),(R u96 Z1228 96),Z2343,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z687,Z1472,(R u57 Z2503 57),Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u86 Z907 86),(R u37 Z1906 37),Z2758⟩,⟨⟨(R u65 Z427 65),(R (R Z3996 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u86 Z1103 86),Z2191,(R u57 Z2927 57)⟩,⟨Z546,(R u121 Z1276 121),Z2369,Z3323⟩,⟨(R u71 Z733 71),(R (R Z1522 u22 22) u32 32),Z2557,Z3572⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3811,(R u100 Z183 100),(R u100 Z183 100)⟩,Z947,Z2011,Z2793⟩,⟨⟨Z456,(R (R Z4165 u60 60) u124 124),Z456,Z456⟩,(R u7 Z1146 7),(R u100 Z2251 100),(R u63 (R u57 Z3011 57) 63)⟩,⟨(R Z593 u92 92),(R (R Z1338 u92 92) u122 122),(R u63 Z2394 63),Z3384⟩,⟨Z771,Z1590,Z2615,Z3613⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3841,(R u71 Z320 71),(R u71 Z320 71)⟩,Z980,(R u57 Z2067 57),Z2833⟩,⟨Z482,(R (R Z1203 u22 22) u32 32),(R u101 Z2310 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z632,Z1384,(R Z2456 u64 64),Z3445⟩,⟨Z806,(R u100 Z1752 100),Z2648,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u86 Z891 86),(R u100 Z1865 100),Z2722⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,Z1038,(R Z2141 u58 58),Z2908⟩,⟨Z523,(R u57 Z1244 57),Z2348,(R u63 Z3226 63)⟩,⟨(R Z703 u94 94),Z1490,(R u121 Z2523 121),Z3521⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z914,(R u37 Z1913 37),Z2770⟩,⟨⟨Z440,Z4034,Z440,Z440⟩,(R u86 Z1121 86),Z2217,(R u121 Z2936 121)⟩,⟨Z552,Z1288,Z2373,Z3328⟩,⟨(R u71 Z742 71),Z1565,(R Z2565 u58 58),Z3578⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3823,(R u100 Z187 100),(R u100 Z187 100)⟩,Z956,(R (R Z2034 u36 36) u39 39),(R u86 Z2797 86)⟩,⟨Z460,(R u71 Z1163 71),(R u100 Z2260 100),(R u57 Z3015 57)⟩,⟨(R Z597 u92 92),Z1347,Z2415,Z3390⟩,⟨(R Z782 u32 32),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z2624,Z3635⟩⟩,⟨⟨⟨Z334,Z3868,Z334,Z334⟩,Z992,(R u57 Z2080 57),(R (R Z2856 u103 103) u127 127)⟩,⟨Z486,(R u96 Z1213 96),(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨(R Z647 u69 69),(R Z1390 u92 92),(R Z2461 u64 64),Z3454⟩,⟨(R u1 Z823 1),Z1756,(R (R Z2668 u36 36) u60 60),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u86 Z897 86),(R u100 Z1869 100),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),(R (R Z3957 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u86 Z1050 86),Z2161,(R u57 Z2919 57)⟩,⟨Z531,(R u57 Z1251 57),Z2358,(R (R u63 Z3235 63) u64 64)⟩,⟨(R u7 Z713 7),(R Z1496 u94 94),(R Z2537 u97 97),Z3546⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3789,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z922,(R u101 Z1934 101),Z2781⟩,⟨⟨Z446,Z4061,Z446,Z446⟩,(R (R u86 Z1127 86) u94 94),Z2221,(R u121 Z2940 121)⟩,⟨Z569,(R Z1310 u58 58),Z2377,Z3339⟩,⟨(R u71 Z749 71),(R u63 Z1571 63),(R Z2588 u122 122),Z3593⟩⟩,⟨⟨⟨Z284,Z3828,Z284,Z284⟩,(R Z966 u67 67),Z2051,Z2807⟩,⟨Z472,(R u71 Z1171 71),(R Z2272 u124 124),(R (R Z3050 u124 124) u127 127)⟩,⟨Z605,Z1362,(R (R Z2434 u103 103) u127 127),Z3424⟩,⟨(R u96 Z794 96),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z2639,Z3647⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,Z996,(R u121 Z2100 121),Z2863⟩,⟨Z491,(R u86 Z1220 86),Z2329,Z3178⟩,⟨Z657,Z1396,(R Z2485 u128 128),Z3467⟩,⟨(R u65 Z843 65),Z1765,(R u100 Z2679 100),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3719,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z866,(R u100 Z1845 100),(R u100 Z2692 100)⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,(R Z1018 u92 92),Z2117,(R Z2884 u64 64)⟩,⟨Z503,(R u96 Z1225 96),Z2340,(R (R Z3184 u58 58) u64 64)⟩,⟨Z680,Z1449,(R u57 Z2493 57),Z3485⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,(R u101 Z1901 101),Z2753⟩,⟨⟨(R u65 Z421 65),Z3981,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u86 Z1058 86),(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨(R Z541 u67 67),(R u121 Z1270 121),Z2366,Z3319⟩,⟨(R u7 Z723 7),Z1510,Z2551,Z3568⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3801,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z940 u3 3),(R u101 Z1940 101),Z2790⟩,⟨⟨Z453,(R (R Z4155 u60 60) u124 124),Z453,Z453⟩,(R u7 Z1139 7),Z2230,(R (R u121 Z2945 121) u122 122)⟩,⟨Z577,Z1322,(R u63 Z2388 63),Z3372⟩,⟨Z762,(R u96 Z1582 96),Z2594,Z3604⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3835,(R Z295 u69 69),(R Z295 u69 69)⟩,Z973,Z2057,(R u63 Z2817 63)⟩,⟨Z479,Z1182,Z2299,(R u57 Z3112 57)⟩,⟨(R Z625 u5 5),Z1367,Z2446,Z3437⟩,⟨(R u96 Z801 96),(R (R Z1735 u33 33) u36 36),Z2645,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3733,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z879,(R u100 Z1852 100),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1022 u92 92),Z2135,Z2901⟩,⟨(R Z515 u3 3),Z1235,Z2344,(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z699 u94 94),Z1473,(R Z2511 u33 33),Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u86 Z908 86),(R u37 Z1907 37),Z2764⟩,⟨⟨(R u65 Z428 65),Z4017,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u86 Z1105 86),Z2193,(R u57 Z2928 57)⟩,⟨Z547,(R u121 Z1277 121),Z2370,Z3324⟩,⟨(R u71 Z736 71),(R (R Z1524 u22 22) u32 32),Z2560,Z3574⟩⟩,⟨⟨⟨Z184,Z3816,Z184,Z184⟩,Z948,Z2025,(R u86 Z2794 86)⟩,⟨Z457,(R u7 Z1148 7),Z2253,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z594,(R (R Z1339 u94 94) u122 122),(R Z2404 u39 39),Z3385⟩,⟨Z773,Z1591,Z2616,Z3620⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,Z981,(R u57 Z2070 57),Z2839⟩,⟨Z483,(R (R Z1204 u22 22) u32 32),(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨Z635,Z1386,(R Z2458 u64 64),Z3446⟩,⟨Z811,(R u100 Z1753 100),Z2651,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,(R u100 Z1866 100),(R u101 Z2729 101)⟩,⟨⟨Z387,Z3944,Z387,Z387⟩,(R (R Z1044 u5 5) u22 22),(R Z2142 u58 58),(R Z2909 u128 128)⟩,⟨Z525,(R u57 Z1245 57),Z2349,(R (R u63 Z3232 63) u64 64)⟩,⟨(R Z704 u94 94),Z1493,(R u121 Z2525 121),Z3524⟩⟩,⟨⟨⟨Z153,Z3784,Z153,Z153⟩,Z917,(R u37 Z1915 37),(R Z2776 u22 22)⟩,⟨⟨Z441,(R (R Z4047 u60 60) u124 124),Z441,Z441⟩,(R (R u86 Z1123 86) u94 94),Z2218,(R u121 Z2937 121)⟩,⟨Z558,Z1299,Z2374,Z3333⟩,⟨(R u71 Z745 71),(R u63 Z1566 63),(R Z2566 u58 58),Z3579⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3825,(R Z188 u67 67),(R Z188 u67 67)⟩,Z958,(R u100 Z2048 100),(R u86 Z2798 86)⟩,⟨Z467,(R u71 Z1165 71),Z2262,(R u121 Z3039 121)⟩,⟨(R Z598 u92 92),Z1355,Z2421,Z3397⟩,⟨(R u96 Z787 96),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z2625,Z3642⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,Z993,(R Z2086 u33 33),(R (R Z2858 u103 103) u127 127)⟩,⟨Z487,Z1215,(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨(R Z651 u69 69),(R Z1391 u92 92),(R Z2482 u128 128),Z3456⟩,⟨(R u1 Z827 1),Z1757,Z2674,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,(R u100 Z1870 100),(R u101 Z2740 101)⟩,⟨⟨(R u1 Z405 1),Z3963,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u86 Z1051 86),(R Z2164 u122 122),(R u57 Z2920 57)⟩,⟨Z532,(R u57 Z1253 57),Z2359,(R (R u63 Z3236 63) u64 64)⟩,⟨(R u7 Z714 7),(R Z1497 u94 94),Z2541,Z3550⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3791,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z924,(R u101 Z1936 101),(R u86 Z2783 86)⟩,⟨⟨Z447,(R (R Z4062 u60 60) u124 124),Z447,Z447⟩,(R (R u86 Z1128 86) u94 94),Z2222,(R u121 Z2941 121)⟩,⟨Z570,(R Z1311 u58 58),Z2379,Z3351⟩,⟨(R u71 Z751 71),(R u63 Z1572 63),(R Z2589 u122 122),Z3596⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3829,(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z969 u67 67),Z2053,(R u63 Z2808 63)⟩,⟨Z473,(R u71 Z1172 71),Z2276,Z3105⟩,⟨Z609,Z1363,Z2435,Z3427⟩,⟨Z795,Z1712,Z2641,Z3651⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3877,(R u7 Z341 7),(R u7 Z341 7)⟩,Z997,(R u121 Z2102 121),Z2865⟩,⟨Z493,(R u86 Z1221 86),Z2330,(R (R Z3179 u58 58) u64 64)⟩,⟨Z674,Z1397,(R Z2486 u128 128),Z3469⟩,⟨(R u65 Z845 65),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2680,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,(R u100 Z1846 100),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1019,Z2124,(R Z2885 u64 64)⟩,⟨Z509,(R u96 Z1226 96),Z2341,(R (R Z3205 u122 122) u128 128)⟩,⟨Z682,Z1469,(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2754⟩,⟨⟨(R u65 Z422 65),Z3982,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,Z2170,(R u57 Z2925 57)⟩,⟨(R Z544 u67 67),(R u121 Z1271 121),Z2367,Z3321⟩,⟨(R u7 Z725 7),Z1519,Z2553,Z3569⟩⟩,⟨⟨⟨Z181,Z3806,Z181,Z181⟩,(R Z943 u3 3),(R u101 Z1941 101),Z2791⟩,⟨⟨Z454,(R (R Z4159 u60 60) u124 124),Z454,Z454⟩,(R u7 Z1141 7),Z2236,Z2999⟩,⟨Z579,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2389,Z3380⟩,⟨Z765,(R u96 Z1584 96),Z2600,Z3609⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,Z974,(R Z2061 u103 103),(R u63 Z2824 63)⟩,⟨Z480,Z1189,(R u101 Z2304 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z628,Z1379,Z2450,Z3439⟩,⟨(R u96 Z803 96),(R u100 Z1749 100),Z2646,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,Z880,(R u100 Z1853 100),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,(R Z2138 u58 58),(R Z2906 u128 128)⟩,⟨(R Z519 u3 3),(R u57 Z1239 57),Z2345,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R Z701 u94 94),Z1485,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z909 86),(R u37 Z1909 37),Z2765⟩,⟨⟨(R u65 Z431 65),Z4025,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u86 Z1109 86),Z2194,(R (R u57 Z2929 57) u58 58)⟩,⟨Z548,(R u121 Z1279 121),Z2371,Z3325⟩,⟨(R u71 Z739 71),Z1553,(R Z2562 u58 58),Z3575⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3818,(R u100 Z185 100),(R u100 Z185 100)⟩,Z950,Z2026,(R u86 Z2795 86)⟩,⟨Z458,(R u7 Z1149 7),(R u100 Z2254 100),(R u57 Z3013 57)⟩,⟨(R Z595 u92 92),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2409,Z3386⟩,⟨Z776,(R Z1605 u127 127),Z2618,Z3632⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z986,(R u57 Z2074 57),Z2845⟩,⟨Z484,(R (R Z1206 u22 22) u32 32),(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨Z637,(R Z1388 u92 92),(R Z2459 u64 64),Z3449⟩,⟨(R u1 Z814 1),(R u100 Z1754 100),Z2654,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R u100 Z1867 100),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1046 u5 5) u22 22),(R Z2143 u58 58),(R Z2910 u128 128)⟩,⟨Z526,(R u57 Z1248 57),Z2351,(R (R u63 Z3233 63) u64 64)⟩,⟨Z705,(R Z1494 u94 94),(R u121 Z2529 121),Z3525⟩⟩,⟨⟨⟨Z155,Z3786,Z155,Z155⟩,Z919,(R u101 Z1932 101),(R Z2777 u22 22)⟩,⟨⟨Z443,Z4048,Z443,Z443⟩,(R (R u86 Z1124 86) u94 94),Z2219,(R u121 Z2938 121)⟩,⟨Z561,Z1305,Z2375,Z3335⟩,⟨(R u71 Z746 71),(R u63 Z1568 63),(R Z2567 u58 58),Z3589⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,Z961,(R u100 Z2049 100),(R u86 Z2799 86)⟩,⟨Z469,(R u71 Z1167 71),(R u100 Z2264 100),(R u121 Z3040 121)⟩,⟨Z599,Z1358,(R (R Z2432 u103 103) u127 127),Z3401⟩,⟨(R u96 Z790 96),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2627,Z3644⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3874,(R u7 Z338 7),(R u7 Z338 7)⟩,Z994,(R u121 Z2093 121),Z2859⟩,⟨Z488,(R u96 Z1217 96),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨Z652,(R Z1392 u92 92),Z2483,Z3458⟩,⟨Z833,Z1758,(R u100 Z2676 100),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u86 Z901 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2742 101)⟩,⟨⟨Z410,Z3971,Z410,Z410⟩,(R u86 Z1053 86),(R Z2166 u122 122),(R u57 Z2921 57)⟩,⟨Z535,(R u57 Z1254 57),Z2361,(R u63 Z3237 63)⟩,⟨(R u7 Z716 7),(R Z1498 u94 94),Z2544,Z3563⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3792,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,Z926,(R u101 Z1937 101),Z2784⟩,⟨⟨Z450,(R (R Z4137 u60 60) u124 124),Z450,Z450⟩,Z1129,Z2223,(R u121 Z2942 121)⟩,⟨Z571,(R Z1312 u58 58),Z2380,Z3352⟩,⟨Z754,(R Z1574 u32 32),(R Z2591 u122 122),Z3599⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3830,(R u86 Z287 86),(R u86 Z287 86)⟩,Z970,(R u100 Z2054 100),(R u63 Z2811 63)⟩,⟨Z476,(R u71 Z1174 71),(R u37 Z2278 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z615,Z1364,Z2436,Z3432⟩,⟨(R u96 Z796 96),Z1729,Z2642,Z3661⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,Z999,(R u121 Z2106 121),Z2871⟩,⟨Z496,(R u96 (R u86 Z1222 86) 96),Z2332,(R (R Z3180 u58 58) u64 64)⟩,⟨Z675,Z1402,(R Z2487 u128 128),Z3475⟩,⟨(R u65 Z849 65),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u100 Z2683 100),Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2397415 ok2397415)
