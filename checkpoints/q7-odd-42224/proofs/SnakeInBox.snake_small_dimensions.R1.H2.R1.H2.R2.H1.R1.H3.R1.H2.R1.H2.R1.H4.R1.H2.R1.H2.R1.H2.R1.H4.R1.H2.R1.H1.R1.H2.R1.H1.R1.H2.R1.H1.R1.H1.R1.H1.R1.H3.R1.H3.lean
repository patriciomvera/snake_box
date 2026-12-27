import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 134154915848388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10537353356) (lf 68726792429613) (lf 10537353356) (lf 10537353356)) (node (lf 11745452199) (lf 140754468897004) (lf 11745452199) (lf 11745452199)) (node (lf 140750441922736) (lf 13892943916) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 10268778629) (lf 6376104027) (lf 10268778629) (lf 10268778629)) (node (lf 123708011454623) (lf 140203907735727) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460881) (lf 141304358772929) (lf 12953460881) (lf 12953460881)) (node (lf 8486430125394151096454) (lf 1572931) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 10805715081) (lf 9371950412022486253726) (lf 10805715081) (lf 10805715081)) (node (lf 11611185315) (lf 2007251) (lf 11611185315) (lf 11611185315)) (node (lf 1107989974220062870) (lf 1491079) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 13758931085) (lf 17047249022) (lf 13758931085) (lf 13758931085))) (node (node (lf 7895918115861830975622) (lf 59380406452260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15772000427) (lf 2056315) (lf 15772000427) (lf 15772000427)) (node (lf 106115691372703) (lf 15302066276) (lf 106115691372703) (lf 106115691372703)) (node (lf 6107603027) (lf 125358687682646) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1204359) (lf 51682885550102) (lf 1204359) (lf 1204359)) (node (lf 12819112095) (lf 139104396091621) (lf 12819112095) (lf 12819112095)) (node (lf 16040583343) (lf 69827176415294) (lf 16040583343) (lf 16040583343)) (node (lf 140750441808032) (lf 139649520484396) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 86321394720901) (lf 53332555767885) (lf 86321394720901) (lf 86321394720901)) (node (lf 106113677893777) (lf 17248952559) (lf 106113677893777) (lf 106113677893777)) (node (lf 1499315) (lf 141303419248833) (lf 1499315) (lf 1499315)) (node (lf 7969930299079227113608) (lf 14228652116) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 10403111059) (lf 1153045214564909264) (lf 10403111059) (lf 10403111059)) (node (lf 1368103) (lf 2023603) (lf 1368103) (lf 1368103)) (node (lf 104465551409306) (lf 1695879) (lf 104465551409306) (lf 104465551409306)) (node (lf 1712335) (lf 14362992726) (lf 1712335) (lf 1712335))) (node (node (lf 118757994471574) (lf 9076870067985174806694) (lf 118757994471574) (lf 118757994471574)) (node (lf 1053937981860438178) (lf 16980599003) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12819292335) (lf 17046896766) (lf 12819292335) (lf 12819292335)) (node (lf 14430134419) (lf 16107962464) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1597603) (lf 9076798001593970114710) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 139104127590605) (lf 14966579355) (lf 14966579355)) (node (lf 12953460911) (lf 9445881521099197104318) (lf 12953460911) (lf 12953460911)) (node (lf 1728707) (lf 1695926) (lf 1728707) (lf 1728707))) (node (node (lf 112710479093893) (lf 123710025195735) (lf 112710479093893) (lf 112710479093893)) (node (lf 123705863905425) (lf 9445818464107209818288) (lf 123705863905425) (lf 123705863905425)) (node (lf 1466515) (lf 3293455) (lf 1466515) (lf 1466515)) (node (lf 1794253) (lf 15436611686) (lf 1794253) (lf 1794253))) (node (node (lf 1237015) (lf 6913040483) (lf 1237015) (lf 1237015)) (node (lf 1368229) (lf 1728691) (lf 1368229) (lf 1368229)) (node (lf 137450900242586) (lf 1966215) (lf 137450900242586) (lf 137450900242586)) (node (lf 123709085556937) (lf 15436734566) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 10671595675) (lf 1974473) (lf 10671595675) (lf 10671595675)) (node (lf 792728653582860428) (lf 2056427) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 17114325151) (lf 1597596) (lf 17114325151) (lf 17114325151)) (node (lf 51132995510293) (lf 16108011622) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 13221798021) (lf 123709622493337) (lf 13221798021) (lf 13221798021)) (node (lf 106113677910173) (lf 13503584176538449985582) (lf 106113677910173) (lf 106113677910173)) (node (lf 11879686289) (lf 141304359002337) (lf 11879686289) (lf 11879686289)) (node (lf 8412634141899923931268) (lf 15436529766) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 9961593105864873607174) (lf 140202833862815) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12013838499) (lf 67076786634802) (lf 12013838499) (lf 12013838499)) (node (lf 855784546461073558) (lf 3309935) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794243) (lf 14228676692) (lf 1794243) (lf 1794243))) (node (node (lf 118209782161559) (lf 15772442787) (lf 118209782161559) (lf 118209782161559)) (node (lf 1351817) (lf 17114783959) (lf 1351817) (lf 1351817)) (node (lf 12953575599) (lf 1573016) (lf 12953575599) (lf 12953575599)) (node (lf 132506252353681) (lf 17047347326) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 14698127515) (lf 16040943787) (lf 14698127515) (lf 14698127515)) (node (lf 7449468967) (lf 68727664771132) (lf 7449468967) (lf 7449468967)) (node (lf 141300197744817) (lf 15436316774) (lf 141300197744817) (lf 141300197744817)) (lf 1098997070630109380)))) (node (node (node (node (lf 1106053) (lf 51682885648454) (lf 1106053) (lf 1106053)) (node (lf 10738704524) (lf 59930162339885) (lf 10738704524) (lf 10738704524)) (node (lf 12819226795) (lf 2089087) (lf 12819226795) (lf 12819226795)) (node (lf 140750441922720) (lf 117659287601196) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 110511187370117) (lf 14967070875) (lf 110511187370117) (lf 110511187370117)) (node (lf 88521223381137) (lf 9372026984762366017742) (lf 88521223381137) (lf 88521223381137)) (node (lf 16174817457) (lf 141304224686305) (lf 16174817457) (lf 16174817457)) (node (lf 8486466157489704943750) (lf 1597632) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 11879587985) (lf 1843297) (lf 11879587985) (lf 11879587985)) (node (lf 15369281699) (lf 2007219) (lf 15369281699) (lf 15369281699)) (node (lf 12819194011) (lf 1572871) (lf 12819194011) (lf 12819194011)) (node (lf 15906480269) (lf 116561655005256) (lf 15906480269) (lf 15906480269))) (node (node (lf 88520954929289) (lf 1892455) (lf 88520954929289) (lf 88520954929289)) (node (lf 11745452195) (lf 8523849851) (lf 11745452195) (lf 11745452195)) (node (lf 140200686117047) (lf 15436284006) (lf 140200686117047) (lf 140200686117047)) (node (lf 5704933395) (lf 138552827412566) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 1335431) (lf 8191327264458147414166) (lf 1335431) (lf 1335431)) (node (lf 14966595743) (lf 139104396091597) (lf 14966595743) (lf 14966595743)) (node (lf 8781505959783715651750) (lf 9445881521099734106334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 811075) (lf 1573046) (lf 811075) (lf 811075))) (node (node (lf 95118293082253) (lf 68725987057749) (lf 95118293082253) (lf 95118293082253)) (node (lf 123705863938193) (lf 17248952557) (lf 123705863938193) (lf 123705863938193)) (node (lf 12282388643) (lf 1157564759124345056) (lf 12282388643) (lf 12282388643)) (node (lf 12175328519692063703106) (lf 14362869846) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 945853788618670227) (lf 1153045214564909216) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282290339) (lf 2056403) (lf 12282290339) (lf 12282290339)) (node (lf 137451705614506) (lf 14228185172) (lf 137451705614506) (lf 137451705614506)) (node (lf 1695943) (lf 15034081376) (lf 1695943) (lf 1695943))) (node (node (lf 118757524684936) (lf 1974503) (lf 118757524684936) (lf 118757524684936)) (node (lf 1417261) (lf 2072827) (lf 1417261) (lf 1417261)) (node (lf 12819292319) (lf 11544002604) (lf 12819292319) (lf 12819292319)) (node (lf 14698569875) (lf 138553498501216) (lf 14698569875) (lf 14698569875)))) (node (node (node (lf 873787397950718084) (lf 119311441764505) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966841503) (lf 9298226494919463764140) (lf 14966841503) (lf 14966841503)) (node (lf 16174686383) (lf 9445881518900173848766) (lf 16174686383) (lf 16174686383)) (node (lf 55531042054213) (lf 14228570196) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 112711552966797) (lf 140202833862875) (lf 112711552966797) (lf 112711552966797)) (node (lf 123708011454617) (lf 1007715) (lf 123708011454617) (lf 123708011454617)) (node (lf 499763) (lf 3244363) (lf 499763) (lf 499763)) (node (lf 1925325) (lf 1966272) (lf 1925325) (lf 1925325))) (node (node (lf 87421443301523) (lf 7181475939) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450151) (lf 16980549861) (lf 1450151) (lf 1450151)) (node (lf 8389107757) (lf 17046757502) (lf 8389107757) (lf 8389107757)) (node (lf 132506252353741) (lf 1966159) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 120407194837147) (lf 131956832239816) (lf 120407194837147) (lf 120407194837147)) (node (lf 1062946280693907620) (lf 2056411) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 140200551833775) (lf 1695900) (lf 140200551833775) (lf 140200551833775)) (node (lf 50583239802948) (lf 17047617662) (lf 50583239802948) (lf 50583239802948)))) (node (node (node (lf 1237127) (lf 119311307448473) (lf 1237127) (lf 1237127)) (node (lf 123705863954589) (lf 140203907735787) (lf 123705863954589) (lf 123705863954589)) (node (lf 16174686381) (lf 141304359002305) (lf 16174686381) (lf 16174686381)) (node (lf 8412670172895966150788) (lf 1966262) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 1433745) (lf 140202699612375) (lf 1433745) (lf 1433745)) (node (lf 8338730055520019054755) (lf 2023669) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1107989974220161190) (lf 3252619) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 14362894422) (lf 1925315) (lf 1925315))) (node (node (lf 118209782145171) (lf 59380406698052) (lf 118209782145171) (lf 118209782145171)) (node (lf 96768164659336) (lf 17114783927) (lf 96768164659336) (lf 96768164659336)) (node (lf 12953575583) (lf 1597592) (lf 12953575583) (lf 12953575583)) (node (lf 8855446076609906966672) (lf 117661971955796) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 981871590655615122) (lf 9224444023324234498218) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7449600047) (lf 1153060609606975724) (lf 7449600047) (lf 7449600047)) (node (lf 141300197744801) (lf 1966236) (lf 141300197744801) (lf 141300197744801)) (lf 118761551708356)))) (node (node (node (node (lf 1335429) (lf 51682885648406) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 139104396091627) (lf 6375596055) (lf 6375596055)) (node (lf 16040452267) (lf 69827176546398) (lf 16040452267) (lf 16040452267)) (node (lf 1153027620231053472) (lf 123156845821996) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 10268844169) (lf 1126021967331868826) (lf 10268844169) (lf 10268844169)) (node (lf 106113677893785) (lf 16175194349) (lf 106113677893785) (lf 106113677893785)) (node (lf 16174686353) (lf 141304224686273) (lf 16174686353) (lf 16174686353)) (node (lf 43985364631620) (lf 13423345736) (lf 43985364631620) (lf 43985364631620))) (node (node (lf 14027071633) (lf 53332622934048) (lf 14027071633) (lf 14027071633)) (node (lf 11611185285) (lf 2056439) (lf 11611185285) (lf 11611185285)) (node (lf 16845889691) (lf 1572999) (lf 16845889691) (lf 16845889691)) (node (lf 647239) (lf 139651399532616) (lf 647239) (lf 647239))) (node (node (lf 119307817394327) (lf 60480052543558) (lf 119307817394327) (lf 119307817394327)) (node (lf 15772016811) (lf 17114833147) (lf 15772016811) (lf 15772016811)) (node (lf 140200686117039) (lf 1966232) (lf 140200686117039) (lf 140200686117039)) (node (lf 14430150867) (lf 125359358771296) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1335443) (lf 9076770979996205891734) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 139104396091565) (lf 10671579287) (lf 10671579287)) (node (lf 11879702701) (lf 9445881521099734106302) (lf 11879702701) (lf 11879702701)) (node (lf 1614019) (lf 1597622) (lf 1614019) (lf 1614019))) (node (node (lf 112710479126669) (lf 1826911) (lf 112710479126669) (lf 112710479126669)) (node (lf 123708011454621) (lf 16175177937) (lf 123708011454621) (lf 123708011454621)) (node (lf 12282388627) (lf 3227907) (lf 12282388627) (lf 12282388627)) (node (lf 1695949) (lf 15033958496) (lf 1695949) (lf 1695949))) (node (node (lf 5704425491) (lf 1153045214564843680) (lf 5704425491) (lf 5704425491)) (node (lf 12282355879) (lf 2056371) (lf 12282355879) (lf 12282355879)) (node (lf 137451705614490) (lf 14362402902) (lf 137451705614490) (lf 137451705614490)) (node (lf 1827023) (lf 15301640271) (lf 1827023) (lf 1827023))) (node (node (lf 972865490711134344) (lf 1892553) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 130303739125901) (lf 17114816747) (lf 130303739125901) (lf 130303739125901)) (node (lf 17114325175) (lf 1491100) (lf 17114325175) (lf 17114325175)) (node (lf 1744981) (lf 16107995236) (lf 1744981) (lf 1744981)))) (node (node (node (lf 11074117765) (lf 123709622509721) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 1957999) (lf 1318945) (lf 1318945)) (node (lf 132504104607919) (lf 9408965512754617893054) (lf 132504104607919) (lf 132504104607919)) (node (lf 117111747322053) (lf 15033876576) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 918828891648401540) (lf 123710025195679) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 123708011454609) (lf 1007699) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015642742935) (lf 3318163) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794255) (lf 16913006716) (lf 1794255) (lf 1794255))) (node (node (lf 100615582834835) (lf 6778806307) (lf 100615582834835) (lf 100615582834835)) (node (lf 1368201) (lf 16980549845) (lf 1368201) (lf 1368201)) (node (lf 1564735) (lf 1278104) (lf 1564735) (lf 1564735)) (node (lf 132506252353737) (lf 1966287) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 10537361555) (lf 7449976939) (lf 10537361555) (lf 10537361555)) (node (lf 1062946280693907596) (lf 68727664902236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 140200551833759) (lf 14362574934) (lf 140200551833759) (lf 140200551833759)) (node (lf 46734747664404) (lf 139654889193596) (lf 46734747664404) (lf 46734747664404)))) (node (node (node (lf 1368199) (lf 123709622395033) (lf 1368199) (lf 1368199)) (node (lf 106113677910169) (lf 132507192090799) (lf 106113677910169) (lf 106113677910169)) (node (lf 106114751766673) (lf 141304358904033) (lf 106114751766673) (lf 106114751766673)) (node (lf 56630687899719) (lf 16912924796) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 927837191354318982) (lf 8265145767599913156766) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351717) (lf 2056437) (lf 1351717) (lf 1351717)) (node (lf 1107989974220161174) (lf 1245319) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925339) (lf 15302418532) (lf 1925339) (lf 1925339))) (node (node (lf 118209782210711) (lf 59380406698020) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745468587) (lf 16577781943) (lf 11745468587) (lf 11745468587)) (node (lf 17114341567) (lf 1695896) (lf 17114341567) (lf 17114341567)) (node (lf 1728595) (lf 16107864148) (lf 1728595) (lf 1728595))) (node (node (lf 10738704538) (lf 1941613) (lf 10738704538) (lf 10738704538)) (node (lf 11879702699) (lf 140754468946164) (lf 11879702699) (lf 11879702699)) (node (lf 141300197630113) (lf 12215222316) (lf 141300197630113) (lf 141300197630113)) (lf 134154915848402)))) (node (node (node (node (lf 1597573) (lf 47834259308566) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 132507057873069) (lf 10805829787) (lf 10805829787)) (node (lf 12819226791) (lf 69827176546366) (lf 12819226791) (lf 12819226791)) (node (lf 1153027620231053472) (lf 16107536428) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 13490135177) (lf 53332555817045) (lf 13490135177) (lf 13490135177)) (node (lf 123705863938201) (lf 132507192107217) (lf 123705863938201) (lf 123705863938201)) (node (lf 132504104607889) (lf 141304224555201) (lf 132504104607889) (lf 132504104607889)) (node (lf 40136872591368) (lf 1695936) (lf 40136872591368) (lf 40136872591368))) (node (node (lf 7674638256168252833928) (lf 123709622460577) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15369281669) (lf 2023635) (lf 15369281669) (lf 15369281669)) (node (lf 12013887643) (lf 1597575) (lf 12013887643) (lf 12013887643)) (node (lf 909391) (lf 14228774996) (lf 909391) (lf 909391))) (node (node (lf 87971199107208) (lf 56631426072614) (lf 87971199107208) (lf 87971199107208)) (node (lf 15771984035) (lf 16980599019) (lf 15771984035) (lf 15771984035)) (node (lf 140200686117023) (lf 16912679036) (lf 140200686117023) (lf 140200686117023)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 1597587) (lf 9076798002144061472918) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 132507057627309) (lf 12819095707) (lf 12819095707)) (node (lf 106114751783085) (lf 9445881521099733975230) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630403) (lf 13423263816) (lf 1630403) (lf 1630403))) (node (node (lf 95118293049477) (lf 69825498701911) (lf 95118293049477) (lf 95118293049477)) (node (lf 106113677861009) (lf 132507057660081) (lf 106113677861009) (lf 106113677861009)) (node (lf 1466531) (lf 3252619) (lf 1466531) (lf 1466531)) (node (lf 1679555) (lf 15302393956) (lf 1679555) (lf 1679555))) (node (node (lf 5704425477) (lf 1153045214162190496) (lf 5704425477) (lf 5704425477)) (node (lf 15503646887) (lf 1859763) (lf 15503646887) (lf 15503646887)) (node (lf 137451705548954) (lf 15301927012) (lf 137451705548954) (lf 137451705548954)) (node (lf 1958095) (lf 15302516836) (lf 1958095) (lf 1958095))) (node (node (lf 118757994471560) (lf 1974501) (lf 118757994471560) (lf 118757994471560)) (node (lf 130303739076749) (lf 2089211) (lf 130303739076749) (lf 130303739076749)) (node (lf 17114325167) (lf 1573020) (lf 17114325167) (lf 17114325167)) (node (lf 46734814781461) (lf 139653278580836) (lf 46734814781461) (lf 46734814781461)))) (node (node (node (lf 13221601413) (lf 119311441666201) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631641) (lf 13503516619794991923246) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953460909) (lf 141304359002353) (lf 12953460909) (lf 12953460909)) (node (lf 117111478853765) (lf 15302312036) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 918828892453707908) (lf 140202833862871) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11476967587) (lf 811091) (lf 11476967587) (lf 11476967587)) (node (lf 135802505322647) (lf 3244399) (lf 135802505322647) (lf 135802505322647)) (node (lf 1925327) (lf 17047224446) (lf 1925327) (lf 1925327))) (node (node (lf 100615985504407) (lf 15772459235) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450149) (lf 17114783975) (lf 1450149) (lf 1450149)) (node (lf 12953575607) (lf 1491096) (lf 12953575607) (lf 12953575607)) (node (lf 123709085524113) (lf 16913129596) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 120407060603027) (lf 7449960547) (lf 120407060603027) (lf 120407060603027)) (node (lf 1062946280693858444) (lf 68727664902204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9371810785588483047582) (lf 15033663584) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 50583239688212))) (node (node (node (lf 1630343) (lf 977398781112287384) (lf 1630343) (lf 1630343)) (node (lf 123705863954585) (lf 140203907735783) (lf 123705863954585) (lf 123705863954585)) (node (lf 132504104607917) (lf 141304358904001) (lf 132504104607917) (lf 132504104607917)) (node (lf 7896134315035445444742) (lf 17047142526) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 5435957257) (lf 9371954918371161129118) (lf 5435957257) (lf 5435957257)) (node (lf 6778363941) (lf 2007267) (lf 6778363941) (lf 6778363941)) (node (lf 1107986125593821334) (lf 1278087) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1053962173398220994) (lf 1966275) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 6715326495144419672198) (lf 55531914428452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11611234467) (lf 16577650871) (lf 11611234467) (lf 11611234467)) (node (lf 106115691372719) (lf 15033630816) (lf 106115691372719) (lf 106115691372719)) (node (lf 5839167571) (lf 139652204838996) (lf 5839167571) (lf 5839167571))) (node (node (lf 87971467575436) (lf 59930565189677) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819243183) (lf 140754468946156) (lf 12819243183) (lf 12819243183)) (node (lf 106115624206496) (lf 12886310956) (lf 106115624206496) (lf 106115624206496)) (lf 134154714497220)))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (ReplayFast.packedGroup 6 0xe601c833881cf04940a580e706950d46178835081d303a4017828f050e10a41de40e981d20e740a9837c805302a4014808281d30c94002819f05fe0bac192828b050a0ef403c82fd058603a40a6442b850a0ef2214c0790101109e16a82fa83d704bc0f54089803602221a6c13106990cce18f833282570b6c095425385be094a1b9c2df06e5067e19283ba803f007c0cf41a3803e068a0d0c01f03410566128819304bd03a60a8815901d110460ab81290275012616f8048871b0e34208845082d304a4066816902750e360c08183022208fa1b9c1e900b6084208ec2510239007604982108037006c00e813e825703340b9813a80c304ac21a404980920182199c16505420c32030c08d00c10c06095818e84a704b4199414186e60e3209cc1410271021e04383008177040c08380ba8357094c0d543ff80aa0ffa1fec05905be084c1fe442184fa0bfa11fc0a9013200f2106c0a50311053e0ce820880bb053c106823f05a2024c02e4419833a0992208c0a90891049609880750299044e092811288130b4416181fc880704ac096818c85f308ac17c41f583c607d2176c29b05da0c2a0d5c1ab04aa00021f9c163084d0ee6169828905f50c4e18983b887db0e8c14583b286270a2414883d506250ee61f683cf0516004400383b886330c6418b83e8864f0c9c19283e887830c6c1db831707650c6e18d83f2877f06240c18161021d0e8e1d383a2871b001c1c643bd87220044003800f06950eee14682fe8773003c19843a38022003c0038348871b00440078334848b08b41224371805603c20f5c0df03d600421adc131025e06e21a9c2c908210d460978150869f0b0c16881fe869b0b0c168812f031a07fa086c31f0219004e1a88012867b0cf41ad434b86820e321a4c34507450d1e1a583b8867f0d341b84335867e0cd2198c34f0661083e1a9820e833f072c0cf41bf869206fa0c7c01f031d068e0e581a28343072c0d041bf868e06fa008c011037d001e00381be801f003c0df4013877e004a1adc35b00250e361c6801287470e8c00943718776004a19ac37100250cc61de8012841f0f0400941b98372004a0c7c18f002506460c88012835f06bc009418d831a004a01cc335066200e2086c10d041d0e3e0948428821b047c086419f831e067a170c12908410a660e38298852f071c14b42a3839a10aa0edc1c903b5018600d806080bf006c02f4199831a066213cc1cf054509060e68240847b073411e41a3831e068a0d0c18f034104160828278834f07340d3420b80360e3a076c163063e061a029c0ed00a605fc0ab836c821b0c7c22940ed80a604341ab817f06ba03b4228410d80a604341c8811982ae05fa086c05302fe014c21f815a8087010c20440f782320432029c40300a60d62076c02b0105014e029838b06de04a41a283a70746029c0518097045610a401e82e105e60bc406e81bf0066082a029c3b307160d141d383a306de014c0b4816b08b1014e076844300a503b61478287037e01e4076814880a703dc015805283d70bc40a5405381ee03cc219802f01ba037c0708419007a004c0df807100a607ac025445b823200f222cc43f0079115e0ab818080bb0b7c02e813c88ab0a8415842f58252006c00e8138841f083c22941ef83de07ca107c2ef02ba045418f827700e205240a682c9025e09e4186420b85ea03d20a7c20b058e083a0a4c14f059a052217ac27d05e9066e0c6819a88a705740c241ef856e07bc12f441b827a04ec02b841a860f0a54183445182c2057c01e440582421012227c067026a036a0bac17302ea00f2226c05900d90c4e1df81be852709bc1494047804a011a188c313058a0c42225c2710749081e0ef8206889304840c443e584de0f92223c2e305f109e613c80e8888b030406f80f088870304062801300ea01f2220c2e3061110fe01580a3010510f616282bb05160bea11fc20d041e079c11f4201858e07e2044c13f027a041c04441fb83f60b04100425b8326096a08ec19d04cd043e08e810f007910ee128826487e70c941f9433380b604fa0d5c3330355096e128825a8873097c15b81f483ef064c0fb443780b204f2031c06301b510d6065813a886700cc07b443180b204fa12ec25d05660bda217c12902ae0532216c0af0242061a215c08b0603010c01e4113822600f213bc127022a00f2136c25104b9067e0d1826d033d09d613a827704b5069e0488223047d06960ef8204807f069c01f81a4814f029405383ac85ff0bfc15e8300885310a401e807102d60532214c0dd02d2052a076c0ed00fd109e16d813c87f305bc1fc442581be0542209c12900e205ac209415b82b2056a211c22f06110436086803c82db05b409e4421819a05a409c441f85aa0bf220ec16502ce00f220dc0cd00791066098812f0025105e17282fa882b0b8c14082f6882704f4208c2c50299103e20583a4881b032c095813e82b7056c01e4407819a101c0af814185920502205c2710765102607f8089811200f2203c15f02711016088803c870f0e1c201c11702360eca1c3c37f02460e1a1dcc3b90025100613883dc87ff086c03543fd83ca08321c7c08d0092017a197c38f05b605b4187432d83b20932000c001065e0cb21fdc251017e097219dc00103560cb419d833287f305c401e43f7828603d20ddc1bb0025) (q (ReplayFast.packedGroup 6 0xc2093c1830312049c0ba417987d60c9c1d6413982f202ec090c0570271037e0bf814d00e202ea064c0570079010e010804f0191007e0908046801b003406f8043003d054605f82608007000c0a8418f8006063a032c00300c90236001808c821b000c0864031800600c200dc0030035003e001800e8033000c00c409d80060272043c003010d06d600181b4835b000c0d641c18006100a089c003022505de0018176821f000c08741bf80060d320dcc003037106ee00181ba835f000c0d740538006014a0bac00302e9056e001815a82a7000c0a94149800605220a2c0030289050e00181428357000c15141418006050201ec003007902ee00180ba819f0a840b283108197033c06541a785ae032a0d2c2dd0195068e131827883430a7c065419984c6068a0cbc26304e5065613181a0820f09ac065400b822e0612004c2d9020d000e1a0800b000600240ca81570691065617a8340831f009c02c818f080e02720c8c1570252052a032c09d00ca101a046c07d02fe023405d418f842e1132065c3f10732063c1b1403182460c7c07682db085a027401880ca831f0de41d88123031b055c077418b83ca084c0fe416d862e105a0aac111030105460c4818302c202ea086c189030202bc0a0401185760802007c197032a0722003c1bf0022001c007818d032207e2026c19308720134027810d034d006e058809d003500e60e380390531053e14083fa821b08a411381f1021904fe13581a0820f079c11d8106821b032412f41078422082c11240198032063207bc28b085503961f1805906cd01d6169807481970b6c12b40c9831606aa044c2e503b901ae16d816c802f070400b405d85be10c202dc02500dd012e0ef80f68047006c1ac4021809a07d200dc01b0715007e0a58151011e01ea00bc0170331006e00d83b6803b05641f7401b875a006c00e8023003d00761d8801d075608bc010840e803b006c00e4023819e0b7402c802304a6103411f818e808308bc010c19d01ca0082011c05900b9007616f805900ba007403581a10046073200ec2df00b201ac03480410111006e1db83ad03d60074116822f07560b7c02c821703420844168801b06dd00760f583b1003a014402c83ab00960ea410d814f0749012e0d283aa803b00741b7402184060ad415b83090192099a00ec34500420b8400e816b0079007601084130039008601280a300cd007617a81cf0271006e02c82df003604f409f805b0096032c0838067004200940c8801d0079007e1d5822f019e0b7400f82b5021a081200fc22f019e0b74211830502aa0a5409d82cf003d069e0c981ef03ed016e03280a30111012e0f4805b0096069c1b94269800e0044134409d815e027401e4269801e0cf212cc007001e004419842578036056c0a2423f804201aa06ac0d500d9007e00f826884130f9c13583e883d709ac1d941dd862e0bf20e7c0cd0079073609683008397001c0078011067d07260078011031905b6094816c8387065c0fd41b787660a141f640c98192055409c40bb81761012021c0bb0085021e05d8086836b02ec1c6405d817601720d6c0bb047d044e05d811282ef02ec1df40078176001a007c0bb001d043e05d810e802302ec0084175817611420adc0bb02e9054e05d83f8829302ec20e41458176106a044c0bb0111050e05d8276828302ec0ad403d817600f2099c3b502a60dfa08fc38b005300a41b6410d80a204a409f410985be04a421b40f7833a080a024c13b009204e2077c0a502fd03a611781a481cb014410440bb81ca0f540e481cf074e09bc1358123079e0f441588251063e0ca419283d907960f5c0e5839106ba03a4223822b078e0ff405d83c881d30b8c0e581cd026602ec15c83c903ba0b7c02c821081770b8c2118155017605fa072c3d501d20e44155811b01c903a61c083d501d206dc0d6829281d30f5413583d1036a06dc18980e784fa0fea072c457074d02ee0da81b7035a02940a0404381be002c00280e5008607ac0a4803300e2002c07b844480ff0bac20f4043801602ec073804301fe01fc047845a8177037c005800501ca04bc019802b0022056c1fc825906a20bc4047838f02ee02ec08480ef04f5039e06f800b000a039409780c1088a0dc4019801104b20d4405d808f0079039603c82f306b61092014c029073501d617582fc80630b341994029805202941ab402d82a61052014c029023e067c1ce802d0682014c1c98083006600bc03e834d01cd00b6014811f06820e440ad802b00fe0fdc03c828f050e0ef2014c029073e0e441a0810c805300c4041802d00fa00a41ce8325024a03a2014c03101ca00c41be807d010600b41ca82e300520d040a982f907260d3403a80e780f20ef417880e680eb055403c8143028a01d41de40e5824e0ca41968185045a0554220407585c6105417b839704fa095c183827a806b048c0bf4031806a020c0e180e5073a00c40e0807d06fa0d041c8810d02b601c403a839f04ee00f41a582e3030a04bc071832902960e5415e82cb03fe0e4c0a982f881cb0c9417f403581060d041c88035067209dc072815b0309039603e80e501d301e41de40e5863e0e7c192839d05c60ca41ca8391068200f40418017053a056c17880e502960b3c1a7827b072603a417c433980e201f2092c28505fd03ee18480fb0609) (ReplayFast.packedGroup 6 0x64c1a183a1017e00840ac81510872097c13f8283009e010c1598255004e0884000830501f6069a04fc10700cd01be1b4839f00060eda034c0a7007d009604f806f00d2009406440ab815a00fa052c319084d00fe01f836e813b08140b18203043d00561698291082d003600680148017002c00a409b81d604ca049c10f0029014e0298014812303ac082402b80560052046c0e1002900be01780148113045c00a408781ea0052019c03300290216079801480ff0a1c00a407b851a005203ac0c5002901b608d801480d70b6410a406786ca0ecc001839a80cb037400a406381e20052002c005071501861b78085074901760ba818080b70d940e382ff06b2067c00a807506c202fc0e64059850a0a6c20b82bf057609ec176830d020607d401e811303b9015e15d808880ab067421d405187760052025c177002901260ad830e808f03fc1864037806e02740b28154807f0d54001836c806f060c0b381888033021c19282eb00320dea018c1c700fd009e0f981e303c2086200fc09b0155003e16a800e803300640ab812901bd007611180910419006e0f380b3031100561be837f02ae0dac00a82cd058a04ec1bf813d011a0dfc06681ad06d500561b5837f0252064400a80df00330644094817d035a040402540158302060c07e81ac80270c7c06780a102c5003e16582e705d2003c0ff401180920d4a003c1f102c5001600382df00b204240b58169007a00940358004800f000c1d540058036019a001c057000601640314003800a00540368055000601bc0528007018e0cd2003c01500de0294003801f00da01440658003017a00441388031003a0dd2008c01500b6051403780a5000601b402a80050032007c0658199002600440cb81a903b606c403d812902f1001600f80150196066400980110176001c0f68003000a02dc05c80c3004e09c406d805b02be04ac08581a30366066c0ed81a8804f000c06180b7002a004c00880bb0196065c01382a900de02740bd810a804f000c06180cb024e065a00ec02700820072013c0e90789007e00a80b300dd00560328013002202ec08c401381a2000a008c1610241001e065800301a2004c0c782710332005400f821b07fe009c0d4800700b605d40ed81af00220182003c0cb031e066410d81a907fe075c0e881750022018409d81bb03720b0c003402787fe000c00c81c1016e009c057814502ea052a00fc401002500560e183dc8027000c06880d70196024c00980b1003e031c00a819700c600c402c83df07b6010405980ef00de05d401f8046803f000c06880d701960d1c05c80c1018601740cb83db00620f7c02080b301de079c0ba81b503b200dc00f40b1819604b402a825307e60f6c1ef8041016a0f72009c0b101aa034c06c820f0062004a06cc0cb00060304061819700620362069c0d50162032c0ca83fd0126000c069833f0182030c1c1819707c200b41f18325036a0dd2069c0d30082032a06ac09300c6034c0658003018e065c01880c501aa03661f78389024e0c6c0a783f481ab032c00180c7032e03140ca83fd00820f841c1802d021a0392069c0b303ca01ba049c093078502c602a80628127000c06b809305760b1c03181fd026e01940bf409380060344208406d880e01b2031c407013a019a02bc0d9000500de04980368007015c00180f900c5015e06980cd0162015c05d809d026a05fa058c0b101a6033404e80d481b7027402d80c900d1034e09c806301b600940ba817e816302c4032817f02ea009422740b181a604e204fc0b1013e00f20c3c2bb023b054c187411182c6082c0ea821e812706c40e981630126090207cc1110139009e013821b00dd03be0f380b3030d02d609180b503ce060205ac1e70169032e06581a4810b075405381f90409012e0ab842f01de012201fc1e7039100e60ce82510326012c103811d04ca00fc04280f904ea00e2114c25b020d02ae055803c844f05040a540b582ea02d4001416782ce02ea050c0a1016a00f210ec2eb077107260ec81f7039107760ec82b0834f0cdc14b418d834e0772021c18d008508660c6833a842f074c1024145858a0b340a2420983b20522022c20b008a082210ac1eb061501360c6804c803f02bc00f40cf863e033a00dc03b0035070e10d81c280470c94011421384860caa0edc24303b50836121823c82c709340b1420b8496058a104c24902c508161278162816302c40b140b5816a058a04dc09b02c5027e04f8162814302840b142038462058a059c0b302c5080610a816283f308740b141f7848e058a0ecc1d902c5075e0eb816283ab07540b141f58472058a0f8c23502c507be119816283d708dc0b141d383a6058a0e8c1d102c507a618e8162815702ac0b141e78652058a0f2c21902c5071e1918162838b0c840b140ad815a058a011c3170646008a086c325024604320c6c3d3020e063412883cd04de0f4a0c6c1c5038e09920b1c35f072a0eb41bb818d02c6045c1d64063813a03340318406834b0694208405b815e016a0b1c209070a0fa40b1814f07c9077e199803c83bb068418541cf85f6073613e826d020d021e175845702ae10bc0c18111010d05160ba814480db0274036416382c60eb20bcc1410299058e0bc835f02c60fa2093c123024e06040af809c839305d40c34163824608341bb403182c6))) (q (ReplayFast.packedGroup 5 0x541d48081004a0084009828104520eca012c08100b60e2c1ac803103ca009420480cd008d005600a806680b70ea402bc35900d20e1c02940078092019402d800680ab009c02780788027004c1d7401783ca005a01bc0ab00fa0504005401d804e015402b8037003900ce019800680bb05e4030803c8097012c038806f01260172031c06f0079011e023813a8093009c024806280cb009c027806480c701840a6405b805600f201fc24500b500be017807500da018c0a3803e80cb01940a54011825203340088168802f07ec00b80068027004c1b04081876600041da407d8056001a03cc04300ad00fe040803e80ef01f401f4073812e00fa038c099007d00ae015803e805f00bc01f406f815200fa035c0a3007d00ce019803e80c301c401f405f8606084a02dc31500dd0166187806e80af0c340374055862201ba028c1c500dd013e0b7806e809305c4037404782e601ba022c15d00dd010e150806e80770c7c0374039862e01ba01bc2d900dd00c616d806e804f0bbc037401b85ca01ba006c12f001900560f4806e8027000c1cb40098246006a003c083007d000601f8013038e0004056800703aa058c111807c800f071c00982e900020bf416082bb015a0bfc0038031013a0764157807d030a088c039807702ea044402f813f0421001e00080b30002004c0e382ff0312050c15780068003005401883a90012071c10e8001075d007e03c803e802b071c02840138026071c0924013803e041c18980e700f500260048015002607d40f7814300b602cc07680f6802700240e380130412011a00ac009002a071c01b401580120b9405281c7007200540508271004d00e600481d902920b940e3816d008e0aec0fa81de804f004c10281eb043d005608a845480130b940e3800900760294021801503a6011401381eb034209c41d783a506060d0c1d480390755010e02480430745011601d800905ca071c02240498076002417281c703de0116022818702d900ee01d807b017e041c13e826d00770a2c144800900860b940e3825903de011402b811c801300240f781b7003f071c17f400980860b940e3818d003e074c0ec81d5077200ec0048201065e011c02b830b052a0a9c150816d007a0b0404782250396015412c404785ca0c3c18882bb054e105a01dc2db009100260e382e5003e07dc004829500d600ea004c1c705ca007c1dc818d03aa06540e98043075e0e8c1d28251083200241d5403b82220ab4052401f85ca007c0e3830f06220aec1528416803f071c0a9803b02c6007c01f404385ca071c02c4027838e0a2c1588217087a011c0d5402180c20eca000c06f081e) (q (ReplayFast.packedGroup 4 0xe2c000c029003200a400380010012000c025805f02ae00340058010801b02240de807f05e202340068085010e01d4015833d0262089a008c03300ee007c1344009802a00441d4801300120f72008c0170022000402b401780220202006c2f1001900560338271002e004e1ac801180ce079c0008036801f0104225400b80220072000c001000e00b40094001813e004c0008067017e002c08f81570022007401a400b80260ed413680230841000604f80670002000e001811e8003001c00980bf076a0004011800b07520b540c583ab071609b413e804105f6003c1d2400b802602fc0ac844a800f001c00a808900ce011401d801b00160b240378020803b01c40314015800e0054033812300760114013801b030a0b241a9806f0296007402e80e30121006e01d8027008a01540c280590116018a003c015004a001c00983b3017e006c01c802f07520b540e7402f817e0d0c026844a804b0ed400980070502026c05f825c800f001c033807b07820bfa003c01506b200941d48067000e00bc0df4025876a0e1c029806700d601cc01e804300e601ac01e8095076a08ac0138025009e0b2401f4007800e00960358020802b019c0188015024601440124031808a0052012c0ab030900860248065007900561ac840b002a005e0348016802b) (ReplayFast.packedGroup 0 0x19c13780010766001c0048003020e0d6400780048007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 5 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2169 u74 74) u110 110),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z2771,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u71 Z1167 71),(R (R Z3210 u94 94) u110 110),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1654 u92 92) u94 94),Z4007,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨(R u84 Z181 84),(R u37 Z2278 37),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z794,Z2841,Z794,Z794⟩,⟨(R u84 Z1225 84),Z3300,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1814,(R Z4065 u32 32),Z1814,Z1814⟩⟩,⟨⟨(R u71 Z365 71),Z2434,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z891 84),(R u121 Z2933 121),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1392 u92 92),(R Z3906 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u101 Z1938 101),Z4102,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z541,(R (R (R Z2567 u52 52) u58 58) u178 178),Z541,Z541⟩,⟨(R u93 Z1058 93),Z3105,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1585,(R Z3954 u12 12),Z1585,Z1585⟩,⟨(R u57 Z2070 57),Z4141,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z2790,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1658 u92 92) u94 94),Z4016,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨Z284,Z2340,Z284,Z284⟩,⟨Z798,(R u116 Z2890 116),Z798,Z798⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3310,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z1866,(R Z4070 u32 32),Z1866,Z1866⟩⟩,⟨⟨(R u65 Z424 65),(R Z2482 u110 110),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z917,(R u121 Z2938 121),Z917,Z917⟩,⟨(R (R u93 Z1494 93) u94 94),Z3920,(R (R u93 Z1494 93) u94 94),(R (R u93 Z1494 93) u94 94)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4117,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z2646,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R Z1072 u69 69),(R u121 Z3137 121),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u93 Z1590 93),(R Z3959 u12 12),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2106 121),(R Z4149 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2222,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),Z2796,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1213 84),Z3261,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4040 u27 27),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z291,Z2409,Z291,Z291⟩,⟨Z802,Z2909,Z802,Z802⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3388,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u101 Z1891 101),(R Z4074 u32 32),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z493,(R u57 Z2490 57),Z493,Z493⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u121 Z2944 121),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R u93 Z1498 93) u94 94),(R Z3932 u56 56),(R (R u93 Z1498 93) u94 94),(R (R u93 Z1498 93) u94 94)⟩,⟨Z2048,Z4123,Z2048,Z2048⟩⟩,⟨⟨(R u93 Z628 93),(R u116 (R u84 Z2692 84) 116),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1123 u94 94),(R u121 (R u93 Z3149 93) 121),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u93 Z1595 93),(R Z3967 u14 14),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2135,(R Z4158 u56 56),Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2262,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z787,(R Z2830 u56 56),Z787,Z787⟩,⟨(R u84 Z1220 84),Z3293,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1761,(R Z4045 u27 27),Z1761,Z1761⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2418,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z845 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1388 u92 92),Z3824,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u101 Z1898 101),Z4086,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z529,(R u121 Z2532 121),Z529,Z529⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u121 Z3037 121),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u93 Z1581 93),(R (R Z3945 u12 12) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2057,Z4131,Z2057,Z2057⟩⟩,⟨⟨(R u93 Z635 93),(R u101 Z2742 101),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u7 Z1148 7),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1641,(R Z3975 u14 14),Z1641,Z1641⟩,(R Z2164 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z2772,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u71 Z1169 71),Z3211,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1655 u92 92) u94 94),Z4009,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z182,(R u101 Z2317 101),Z182,Z182⟩,⟨Z795,Z2853,Z795,Z795⟩,⟨(R u84 Z1226 84),Z3304,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1817,(R Z4066 u32 32),Z1817,Z1817⟩⟩,⟨⟨(R u71 Z368 71),Z2435,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z894 84),(R u121 Z2934 121),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u93 Z1487 93),(R Z3909 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u101 Z1941 101),Z4105,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z577,Z2594,Z577,Z577⟩,⟨(R u93 Z1060 93),(R u57 Z3106 57),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1586,(R Z3955 u12 12),Z1586,Z1586⟩,⟨(R u57 Z2074 57),Z4145,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2218,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z740 71),Z2793,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1177,Z3258,Z1177,Z1177⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4035 u27 27) u32 32),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z287,Z2341,Z287,Z287⟩,⟨Z799,(R u116 Z2896 116),Z799,Z799⟩,⟨(R u121 Z1276 121),(R Z3311 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4071 u32 32),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R Z436 u74 74),(R Z2484 u110 110),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z945 84),(R u121 Z2940 121),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u93 Z1495 93) u94 94),Z3922,(R (R u93 Z1495 93) u94 94),(R (R u93 Z1495 93) u94 94)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4119,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),(R u116 (R u84 Z2680 84) 116),(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨Z1076,(R u121 (R u93 Z3138 93) 121),Z1076,Z1076⟩,⟨(R u93 Z1591 93),(R Z3961 u14 14),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2109 121),Z4151,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2253,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z751 71),Z2804,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1215 84),Z3262,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1726,(R Z4041 u27 27),Z1726,Z1726⟩⟩,⟨⟨Z293,Z2411,Z293,Z293⟩,⟨Z803,(R u57 Z2923 57),Z803,Z803⟩,⟨(R u28 (R u26 Z1289 26) 28),Z3665,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R u101 Z1892 101),(R (R Z4075 u32 32) u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z520,(R u57 Z2493 57),Z520,Z520⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u121 Z2977 121),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u26 Z1518 26),Z3938,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2051,(R Z4124 u56 56),Z2051,Z2051⟩⟩,⟨⟨Z629,(R (R u116 Z2694 116) u124 124),Z629,Z629⟩,⟨(R Z1124 u94 94),(R u121 (R u93 Z3150 93) 121),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1597,(R Z3970 u14 14),Z1597,Z1597⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4164 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2264,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z788,Z2834,Z788,Z788⟩,⟨(R u84 Z1221 84),Z3294,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1763,(R (R Z4046 u27 27) u56 56),Z1763,Z1763⟩⟩,⟨⟨(R u71 Z321 71),Z2420,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z859,(R u121 Z2930 121),Z859,Z859⟩,⟨(R Z1389 u92 92),Z3854,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u101 Z1899 101),Z4088,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨Z535,(R (R (R Z2562 u52 52) u58 58) u178 178),Z535,Z535⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z3038 121),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u93 Z1582 93),(R Z3947 u12 12),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2061,Z4132,Z2061,Z2061⟩⟩,⟨⟨(R Z647 u69 69),Z2748,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u7 Z1149 7),(R Z3205 u110 110),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1642,(R (R Z3976 u14 14) u56 56),Z1642,Z1642⟩,(R (R Z2165 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),Z2781,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1656 u94 94),Z4010,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R u84 Z184 84),(R Z2325 u110 110),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z796,(R u116 Z2886 116),Z796,Z796⟩,⟨(R u84 Z1227 84),Z3305,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z4067 u32 32),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z902 84),(R u121 Z2935 121),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u93 Z1489 93),(R Z3910 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z4113,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z579,(R (R (R Z2615 u52 52) u59 59) u179 179),Z579,Z579⟩,⟨(R u93 Z1064 93),(R u121 Z3132 121),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1588,(R (R Z3956 u12 12) u56 56),Z1588,Z1588⟩,⟨(R u121 Z2093 121),Z4147,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z2794,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1209 84),Z3259,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4037 u27 27),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z288,Z2382,Z288,Z288⟩,⟨Z800,(R u116 Z2897 116),Z800,Z800⟩,⟨(R u121 Z1277 121),Z3321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u101 Z1889 101),(R Z4072 u32 32),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u26 Z450 26),(R Z2485 u110 110),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u84 Z948 84),(R u121 Z2941 121),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u93 Z1496 93) u94 94),Z3924,(R (R u93 Z1496 93) u94 94),(R (R u93 Z1496 93) u94 94)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4120,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R Z597 u92 92),(R u116 (R u84 Z2683 84) 116),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1112,(R u121 Z3142 121),Z1112,Z1112⟩,⟨(R u93 Z1592 93),(R (R Z3963 u14 14) u27 27),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2117,(R Z4154 u56 56),Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z758,Z2806,Z758,Z758⟩,⟨Z1217,Z3263,Z1217,Z1217⟩,⟨Z1749,(R Z4043 u27 27),Z1749,Z1749⟩⟩,⟨⟨(R Z296 u69 69),Z2412,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z804,(R u57 Z2924 57),Z804,Z804⟩,⟨Z1384,Z3756,Z1384,Z1384⟩,⟨(R u101 Z1895 101),(R Z4077 u32 32),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z522,(R u57 Z2497 57),Z522,Z522⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u121 Z2978 121),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1553,(R (R Z3939 u12 12) u14 14),Z1553,Z1553⟩,⟨Z2054,(R Z4125 u56 56),Z2054,Z2054⟩⟩,⟨⟨(R u93 Z631 93),(R u37 Z2703 37),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1126 u94 94),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1598,(R Z3972 u14 14),Z1598,Z1598⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z4167,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2267,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z790,Z2836,Z790,Z790⟩,⟨Z1222,Z3298,Z1222,Z1222⟩,⟨Z1773,(R Z4048 u27 27),Z1773,Z1773⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2430,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z864,(R u121 Z2931 121),Z864,Z864⟩,⟨(R Z1390 u92 92),(R Z3896 u12 12),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u101 Z1901 101),Z4092,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z538,(R (R (R Z2563 u52 52) u58 58) u178 178),Z538,Z538⟩,⟨(R u93 Z1051 93),(R u121 Z3040 121),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u93 Z1583 93),(R Z3950 u12 12),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2064,(R Z4136 u56 56),Z2064,Z2064⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z2753,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u71 Z1158 71),(R (R Z3207 u94 94) u110 110),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1652,(R Z4000 u27 27),Z1652,Z1652⟩,(R (R Z2166 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z2783,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1657 u92 92),(R Z4013 u56 56),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨(R u84 Z187 84),Z2330,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z797,Z2888,Z797,Z797⟩,⟨Z1228,Z3306,Z1228,Z1228⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z4069 u32 32),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩,⟨⟨Z386,Z2479,Z386,Z386⟩,⟨(R u84 Z906 84),(R u121 Z2937 121),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u93 Z1490 93),Z3914,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4115,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u93 Z1067 93),(R u121 Z3136 121),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1589,(R Z3958 u12 12),Z1589,Z1589⟩,⟨(R u121 Z2102 121),Z4148,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2221,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z2795,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1210,Z3260,Z1210,Z1210⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4038 u27 27),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z290,Z2388,Z290,Z290⟩,⟨Z801,Z2901,Z801,Z801⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3322,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u101 Z1890 101),(R Z4073 u32 32),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u26 Z460 26),(R Z2487 u110 110),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u84 Z952 84),(R u121 Z2943 121),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u93 Z1497 93) u94 94),Z3928,(R (R u93 Z1497 93) u94 94),(R (R u93 Z1497 93) u94 94)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4121,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R u116 (R u84 Z2686 84) 116),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨Z1121,(R u121 (R u93 Z3144 93) 121),Z1121,Z1121⟩,⟨(R u93 Z1594 93),(R (R Z3965 u14 14) u32 32),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2126,Z4157,Z2126,Z2126⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z785,(R Z2829 u56 56),Z785,Z785⟩,⟨(R u84 Z1219 84),Z3292,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1753,(R Z4044 u27 27),Z1753,Z1753⟩⟩,⟨⟨(R Z298 u69 69),Z2414,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z843 65),(R u57 Z2926 57),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1386,Z3821,Z1386,Z1386⟩,⟨(R u101 Z1896 101),(R Z4078 u32 32),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z525,(R u121 Z2519 121),Z525,Z525⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u121 Z3036 121),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u93 Z1580 93),(R (R Z3943 u12 12) u27 27),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2055,Z4129,Z2055,Z2055⟩⟩,⟨⟨Z632,(R u37 Z2712 37),Z632,Z632⟩,⟨(R Z1128 u94 94),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1604,(R Z3973 u14 14),Z1604,Z1604⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2273 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z791,Z2837,Z791,Z791⟩,⟨Z1223,Z3299,Z1223,Z1223⟩,⟨Z1813,(R Z4049 u27 27),Z1813,Z1813⟩⟩,⟨⟨(R u7 Z341 7),Z2432,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u26 Z882 26),(R u121 Z2932 121),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1391 u92 92),(R Z3898 u14 14),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4096 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z540,(R (R (R Z2565 u52 52) u58 58) u178 178),Z540,Z540⟩,⟨(R u93 Z1054 93),(R u121 Z3041 121),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1584,(R Z3953 u12 12),Z1584,Z1584⟩,⟨(R u57 Z2067 57),Z4139,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z2760,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u71 Z1163 71),(R (R Z3208 u94 94) u110 110),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z4002 u32 32),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2168 u74 74) u110 110)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2313460 ok2313460)
