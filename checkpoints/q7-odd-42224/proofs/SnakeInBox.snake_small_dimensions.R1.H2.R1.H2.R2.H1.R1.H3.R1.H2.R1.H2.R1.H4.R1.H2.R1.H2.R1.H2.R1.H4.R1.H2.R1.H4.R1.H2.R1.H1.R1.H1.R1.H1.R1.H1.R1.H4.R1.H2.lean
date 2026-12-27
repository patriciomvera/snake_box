import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1107986125593821334) (lf 6241820749) (lf 3277117)) (node (lf 7748434236364146507923) (lf 581699) (lf 9076870068535266394310) (lf 3375473)) (node (lf 720662262378037388) (lf 5436448837) (lf 140203907735787) (lf 13087473688)) (node (lf 7315267629) (lf 52232641470535) (lf 17114816731) (lf 13893107776))) (node (node (lf 1122313) (lf 3959791645) (lf 69825364418591) (lf 3457353)) (node (lf 1237015) (lf 112163609419970) (lf 66528037642313) (lf 3187075)) (node (lf 14966841503) (lf 778319) (lf 13577312605488510992464) (lf 109961632350236)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 15436636262))) (node (node (lf 1302673) (lf 106115691405487) (lf 1585320401457250336) (lf 3424599)) (node (lf 18143619768341) (lf 12101532526851584983048) (lf 13355938164705535475754) (lf 10470088732)) (node (lf 123708011454623) (lf 132506252353737) (lf 2023635) (lf 647212)) (node (lf 3959873587) (lf 136903762026649) (lf 3260675) (lf 15034081376))) (node (node (lf 5436219409) (lf 1581121) (lf 7047241797) (lf 3514795)) (node (lf 720660063086346376) (lf 8560262142083443769480) (lf 7584194637) (lf 1695879)) (node (lf 15503581351) (lf 14698602707) (lf 16577781975) (lf 117659958689846)) (node (lf 34638441930791) (lf 14832853147) (lf 3277077) (lf 136353804124246)))) (node (node (node (lf 1409359877) (lf 66524279136281) (lf 121510733455517) (lf 3277119)) (node (lf 46731190542357) (lf 1630403) (lf 9076870068535266164902) (lf 3482023)) (node (lf 1302559) (lf 7315628109) (lf 140203773485287) (lf 116558433779736)) (node (lf 4228243495) (lf 1540278906820018198) (lf 25502253148) (lf 126456722931776))) (node (node (lf 10268844169) (lf 532509) (lf 123710025162911) (lf 3260747)) (node (lf 87421443301523) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3416479)) (node (lf 35736342732825) (lf 1827023) (lf 141303419363505) (lf 117658213859356)) (node (lf 62126769446957) (lf 119311441764505) (lf 141304358904033) (lf 13422420040))) (node (node (lf 1433735) (lf 106115691372703) (lf 123709622460577) (lf 3359067)) (node (lf 31337759301641) (lf 119310502125765) (lf 16040943787) (lf 12214919222)) (node (lf 106113677861009) (lf 8265082710607389065360) (lf 2056371) (lf 15033172012)) (node (lf 3959840787) (lf 136903761928345) (lf 3416479) (lf 16643981391))) (node (node (lf 14026940553) (lf 35737953509409) (lf 195720318304324) (lf 3457381)) (node (lf 972865490711134344) (lf 876623) (lf 7315497005) (lf 14362402902)) (node (lf 1450151) (lf 51132995510293) (lf 25233924200) (lf 139650191573046)) (node (lf 34638307680279) (lf 9224371956933029675162) (lf 3277083) (lf 139653010145376)))) (node (node (node (lf 73735) (lf 4228341811) (lf 121510330736797) (lf 3227973)) (node (lf 117108257235091) (lf 5167980613) (lf 8121032807) (lf 3252619)) (node (lf 6375596055) (lf 14832738501) (lf 9372022478413690945710) (lf 131951596797976)) (node (lf 11879702695) (lf 122610110881991) (lf 210015244501054) (lf 13423370312))) (node (node (lf 900803498022609030) (lf 69823350956087) (lf 9371954918371161129118) (lf 3342673)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 16712081641) (lf 3359103)) (node (lf 35736342700049) (lf 62128917192781) (lf 9445818464106941382832) (lf 136349911810076)) (node (lf 16174686383) (lf 136903762043081) (lf 141303956250817) (lf 123158724870216))) (node (node (lf 1187857) (lf 140200551866551) (lf 9445746397716005126304) (lf 3277151)) (node (lf 10330428896601853558792) (lf 119310502125705) (lf 7584194667) (lf 12886007872)) (node (lf 8265006124671624773776) (lf 5839167571) (lf 1126035161941164210) (lf 17046683692)) (node (lf 12550856883) (lf 9150562459341049888920) (lf 3178761) (lf 117661971955796))) (node (node (lf 7674638256168252833928) (lf 106115624206496) (lf 57731273252903) (lf 3424615)) (node (lf 102814874558611) (lf 1794253) (lf 69826572574823) (lf 16644104312)) (node (lf 1450121) (lf 1531274456545656852) (lf 206716307046456) (lf 13893058618)) (node (lf 11437260579666835849238) (lf 53332555816989) (lf 3522861) (lf 11437260579666835849238)))) (node (node (node (lf 1122439) (lf 1126004372998013082) (lf 69825498701911) (lf 3342663)) (node (lf 117108525703317) (lf 5704884293) (lf 66527500755017) (lf 3449251)) (node (lf 14966595743) (lf 14832738445) (lf 62129856946225) (lf 102265050841116)) (node (lf 12819226795) (lf 8191327264458147414166) (lf 9445881521099734106302) (lf 14228676692))) (node (node (lf 647199) (lf 69823216672815) (lf 53332690051105) (lf 3473749)) (node (lf 6715326495144419672198) (lf 57729796874311) (lf 1925227) (lf 3506559)) (node (lf 87045020344130017658339344) (lf 101553901283135817486237712) (lf 679987) (lf 12885426220)) (node (lf 16174686353) (lf 136904298930389) (lf 1157564758318907584) (lf 14227767375))) (node (node (lf 3288473609) (lf 140200551833759) (lf 843875) (lf 3408225)) (node (lf 84122774184073) (lf 8560262142083443769540) (lf 7315742765) (lf 13422362631)) (node (lf 56628540137507) (lf 5839151123) (lf 16712130743) (lf 109963377180726)) (node (lf 1499191) (lf 6376104027) (lf 3211535) (lf 139652204838996))) (node (node (lf 10134659219) (lf 1153027620231053472) (lf 13208364209916567371846) (lf 3359083)) (node (lf 2214830107) (lf 1794243) (lf 69826438291503) (lf 100065759117336)) (node (lf 58827026571307) (lf 972894631594852500) (lf 140754200477912) (lf 12885450816)) (node (lf 135802505322647) (lf 53332555767837) (lf 3522871) (lf 135802505322647))))) (node (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 6241820701) (lf 3309885)) (node (lf 1220629) (lf 680003) (lf 9076870068535266394278) (lf 3408241)) (node (lf 990879889489084564) (lf 6241787981) (lf 140203907735783) (lf 109961363914776)) (node (lf 11068532859376786292748) (lf 47834326425623) (lf 17114816699) (lf 116561118134336))) (node (node (lf 40133852209157) (lf 483373) (lf 105784551419033653416149022) (lf 3490121)) (node (lf 30238247673875) (lf 116561924366530) (lf 136905372803303) (lf 3219847)) (node (lf 1318945) (lf 909391) (lf 13577312605488510992432) (lf 10469629980)) (node (lf 8781505959783715651750) (lf 123709622509781) (lf 141304358969585) (lf 16107724912))) (node (node (lf 1433745) (lf 106115691405471) (lf 1585320401323032608) (lf 3473751)) (node (lf 31337759301653) (lf 12101532530700077023240) (lf 16040960235) (lf 360455)) (node (lf 106113677893785) (lf 132505178546321) (lf 2023603) (lf 1695788)) (node (lf 3691405347) (lf 136904298930377) (lf 3285391) (lf 15436734566))) (node (node (lf 9731940489) (lf 4362592289) (lf 1603340847951921220) (lf 3375461)) (node (lf 7969714099905612644488) (lf 8560262142083443753096) (lf 7584194605) (lf 14227767303)) (node (lf 15503646887) (lf 14430134419) (lf 16577781943) (lf 123157516910646)) (node (lf 34638441930775) (lf 14967070931) (lf 3408153) (lf 139652339056726)))) (node (node (node (lf 4630585349) (lf 66524816023577) (lf 123709890928845) (lf 3350935)) (node (lf 46730922074117) (lf 1728707) (lf 9076870067985174806694) (lf 3506545)) (node (lf 4228128799) (lf 14027432133) (lf 140203773452463) (lf 117657945423896)) (node (lf 7449468967) (lf 1540282755446259734) (lf 2089087) (lf 131954281152576))) (node (node (lf 110511187435657) (lf 368669) (lf 140202833862815) (lf 3293515)) (node (lf 100615582834835) (lf 98531217785703672605851654) (lf 16712016103) (lf 3441021)) (node (lf 53328528777241) (lf 1958095) (lf 9445818464107210014928) (lf 123155772080156)) (node (lf 62125695672337) (lf 123709622509769) (lf 141304358904001) (lf 13893173320))) (node (node (lf 1695903) (lf 140200686117047) (lf 141302345441441) (lf 3391835)) (node (lf 31338296188949) (lf 110514274869385) (lf 15772442795) (lf 12482723847)) (node (lf 123708011454617) (lf 8855378520966094717072) (lf 1859795) (lf 15435874348)) (node (lf 1499315) (lf 9150593986187843240136) (lf 3449251) (lf 16644694136))) (node (node (lf 11879587985) (lf 141300197744817) (lf 195720318353476) (lf 3506533)) (node (lf 972865490711117960) (lf 12175328519692063703106) (lf 15906717900) (lf 15033491552)) (node (lf 1368201) (lf 1531274456545771588) (lf 206716307046456) (lf 105565599039546)) (node (lf 11437260579666835947558) (lf 1810525) (lf 3178785) (lf 131956831289446)))) (node (node (node (lf 188423) (lf 855786745484361882) (lf 1826911) (lf 3211591)) (node (lf 10537312403) (lf 5704851525) (lf 7047274569) (lf 3375481)) (node (lf 10805829787) (lf 15906480325) (lf 1974385) (lf 139648178307096)) (node (lf 12819243183) (lf 122610110881943) (lf 141304358887615) (lf 1695811))) (node (node (lf 13691388045) (lf 69823350956079) (lf 9371950412022486253726) (lf 3375445)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 16175145161) (lf 3383707)) (node (lf 53328528744465) (lf 62128917192777) (lf 9445818463007429755056) (lf 139648446742556)) (node (lf 132504104607919) (lf 119311441666201) (lf 141303956119745) (lf 131954818023496))) (node (node (lf 2214731789) (lf 140200551866543) (lf 9445746397715736690848) (lf 3318163)) (node (lf 10330428900450345598984) (lf 128107668906181) (lf 7584194667) (lf 1597447)) (node (lf 6644097059) (lf 6107603027) (lf 17114800375) (lf 102266795671606)) (node (lf 12282388627) (lf 9150593986187843141784) (lf 3211529) (lf 123159530176596))) (node (node (lf 1204243) (lf 140750441922736) (lf 61029808365639) (lf 3457383)) (node (lf 981871590655615122) (lf 1925325) (lf 69826572574767) (lf 17046757502)) (node (lf 1908913) (lf 121510599237781) (lf 141303956185305) (lf 116560715481146)) (node (lf 105015642841255) (lf 6241869909) (lf 3260721) (lf 105015642841255)))) (node (node (node (lf 1237127) (lf 1126002723126591642) (lf 53332690001951) (lf 3375433)) (node (lf 14295441557) (lf 5704818693) (lf 8121098345) (lf 3473785)) (node (lf 14966579355) (lf 1695823) (lf 62129856716849) (lf 105563585773596)) (node (lf 16040452267) (lf 9076798002144061571222) (lf 9445881521099733975230) (lf 14362001475))) (node (node (lf 647215) (lf 69823216672799) (lf 53332555735073) (lf 3490133)) (node (lf 7895918115861830975622) (lf 44535120437257) (lf 7449976939) (lf 10200743943)) (node (lf 87046201075363972919820304) (lf 123709085556937) (lf 203416228479026) (lf 548908)) (node (lf 132504104607889) (lf 123709622493337) (lf 3195139) (lf 14228774996))) (node (node (lf 5435957257) (lf 7084410014100092207262) (lf 876643) (lf 3440993)) (node (lf 119307817394327) (lf 7969930299079227113608) (lf 925805) (lf 13422878792)) (node (lf 56628540203047) (lf 14430150867) (lf 17114783975) (lf 12214460470)) (node (lf 34638441930803) (lf 12765570287955625000986) (lf 3244303) (lf 123159664394326))) (node (node (lf 10403094675) (lf 140750441808032) (lf 13208364209916567371814) (lf 3211631)) (node (lf 2214830101) (lf 1925315) (lf 110620845065368920025317422) (lf 102264782405656)) (node (lf 58826892337187) (lf 990909030104334484) (lf 136905708339416) (lf 13087801408)) (node (lf 855784546461073558) (lf 6510321741) (lf 3277113) (lf 855784546461073558))))) (node (node (node (node (lf 1597587) (lf 35737953558553) (lf 123709890978005) (lf 3326269)) (node (lf 46730922074131) (lf 811075) (lf 8781695141208057757862) (lf 3441009)) (node (lf 990879889489084556) (lf 7315529805) (lf 132507192058031) (lf 10201194520)) (node (lf 4228259887) (lf 1540282755446358086) (lf 16846250171) (lf 117660629778496))) (node (node (lf 40133852274697) (lf 483357) (lf 123710025195679) (lf 3195211)) (node (lf 30238650343447) (lf 1630279) (lf 132506789404873) (lf 3375485)) (node (lf 35736342749209) (lf 1712335) (lf 13577312605488242360368) (lf 13892812828)) (node (lf 1450033) (lf 119311441764553) (lf 141304358969569) (lf 16644595832))) (node (node (lf 1695889) (lf 140200686117051) (lf 141302345490641) (lf 3490135)) (node (lf 18143619768329) (lf 12101532530700077006856) (lf 16040943843) (lf 1105964)) (node (lf 106113677893777) (lf 132506252353681) (lf 2056419) (lf 14227767340)) (node (lf 3691405331) (lf 123709622395033) (lf 3326211) (lf 16107044943))) (node (node (lf 14026940557) (lf 35738356228145) (lf 195720318353506) (lf 3391845)) (node (lf 972865490711134356) (lf 647245) (lf 893005) (lf 14228185172)) (node (lf 127005875364007) (lf 1744981) (lf 16577650871) (lf 126456051843126)) (node (lf 31339772698647) (lf 14967070875) (lf 3490073) (lf 126458870415456)))) (node (node (node (lf 4630683653) (lf 1405189058732695606) (lf 123709890928797) (lf 3547567)) (node (lf 10182981046450943836164) (lf 1859779) (lf 1908841) (lf 3359091)) (node (lf 6375612447) (lf 15906513101) (lf 8855513644349823500462) (lf 123155503644696)) (node (lf 7449600047) (lf 122610110882003) (lf 210015244632158) (lf 139650862661696))) (node (node (lf 13490069641) (lf 1423172670513840156) (lf 140202699612375) (lf 3342667)) (node (lf 118207768879251) (lf 98531217821735768159698950) (lf 15638257865) (lf 3473789)) (node (lf 53328528777233) (lf 1712209) (lf 9445818464107210014896) (lf 126454307012636)) (node (lf 11216124835161333678096) (lf 136904298930391) (lf 141304358772929) (lf 116561655005256))) (node (node (lf 1695919) (lf 140200686117039) (lf 9445746397716005191888) (lf 3211615)) (node (lf 31337759285257) (lf 119311039013063) (lf 16846250155) (lf 12483354682)) (node (lf 123708011454609) (lf 8855446076609906966672) (lf 1859763) (lf 16107044908)) (node (lf 1532083) (lf 8265118743802991411352) (lf 3514795) (lf 17046683727))) (node (node (lf 14027071633) (lf 141300197744801) (lf 1892455) (lf 3359079)) (node (lf 10404224882845128286226) (lf 1695949) (lf 1957999) (lf 15436144742)) (node (lf 1908903) (lf 1531274456545771540) (lf 25233924152) (lf 13087752250)) (node (lf 11437260579666835947542) (lf 53332555817045) (lf 3326241) (lf 139653412798566)))) (node (node (node (lf 319495) (lf 1126004372998078634) (lf 53332690034775) (lf 3227975)) (node (lf 14295408787) (lf 46734143692805) (lf 66528037642343) (lf 3408249)) (node (lf 10805829783) (lf 13758931085) (lf 62129856946281) (lf 10469343260)) (node (lf 16040468655) (lf 119311441649815) (lf 141304358756543) (lf 1597519))) (node (node (lf 13691486349) (lf 34638576148511) (lf 1843297) (lf 3391829)) (node (lf 100615985488019) (lf 8486466157489704943750) (lf 16712016073) (lf 3408255)) (node (lf 53330676293657) (lf 53331750363153) (lf 811091) (lf 12214255660)) (node (lf 12953460881) (lf 136903762043033) (lf 141303419248833) (lf 136352864600136))) (node (node (lf 5435957261) (lf 140200551866527) (lf 9445746396616225063072) (lf 3342687)) (node (lf 10330428900450345582600) (lf 128107668971721) (lf 893035) (lf 1105987)) (node (lf 1368103) (lf 5704933395) (lf 16712130791) (lf 105565330604086)) (node (lf 12550824083) (lf 9150593986187708924056) (lf 3326217) (lf 126458065109076))) (node (node (lf 3422724115) (lf 140750441922720) (lf 56631493189671) (lf 3506535)) (node (lf 981886983952621714) (lf 1794255) (lf 69826438324327) (lf 85772107743256)) (node (lf 1908873) (lf 990910679573217476) (lf 1153058410315186392) (lf 131953878499386)) (node (lf 105015642742935) (lf 53332555767885) (lf 3359031) (lf 105015642742935)))) (node (node (node (lf 1368199) (lf 9224227823600260169882) (lf 69825498701855) (lf 3408201)) (node (lf 14295474325) (lf 97926090784102505085681668) (lf 7584161865) (lf 3506553)) (node (lf 12819095703) (lf 663631) (lf 62129722695761) (lf 10469531676)) (node (lf 12819226791) (lf 9076770979996205891734) (lf 9445881521099197104318) (lf 14362894422))) (node (node (lf 9961593105864873607174) (lf 96114251527134608856825886) (lf 1585320401457348688) (lf 3359063)) (node (lf 7896026202252887867526) (lf 12101532530700077023300) (lf 7449960547) (lf 10201653272)) (node (lf 106113677910173) (lf 132505178579145) (lf 2056439) (lf 1597484)) (node (lf 1080969475564880016) (lf 136903762026697) (lf 3227907) (lf 14362001487))) (node (node (lf 3288604689) (lf 9371810785588751483038) (lf 811043) (lf 3473761)) (node (lf 119307280507017) (lf 8560226109437932765320) (lf 7584194637) (lf 1695751)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 17114783959) (lf 13893025846)) (node (lf 31339772796967) (lf 14967087323) (lf 3260687) (lf 126458199326806))) (node (node (lf 14161191059) (lf 1597507) (lf 13208337187768711561254) (lf 3285391)) (node (lf 6241394717) (lf 1925339) (lf 110621361574202983892762670) (lf 105563317338136)) (node (lf 15704899755) (lf 990910679573102740) (lf 140754200363224) (lf 109964048269376)) (node (lf 1107989974220161190) (lf 53332555702301) (lf 3195197) (lf 1107989974220161190))))) (node (node (node (node (lf 13020315782) (lf 66524816023607) (lf 123709890977949) (lf 3244351)) (node (lf 46731190509587) (lf 1614019) (lf 9076843046387410583718) (lf 3457393)) (node (lf 990879889489035404) (lf 6241755205) (lf 140203907735727) (lf 13892780056)) (node (lf 7449485359) (lf 1540282755446358038) (lf 1144052309766652090) (lf 123158187999296))) (node (node (lf 9740205138888510980100) (lf 532525) (lf 140202833862871) (lf 3244363)) (node (lf 47832447000599) (lf 56630687899719) (lf 16175145191) (lf 3391869)) (node (lf 53328528793625) (lf 1695943) (lf 13577312604388730732592) (lf 116558702215196)) (node (lf 62125695688749) (lf 136903762043093) (lf 141304358969537) (lf 17047249022))) (node (node (lf 1302663) (lf 106115691372719) (lf 141302345490593) (lf 3539287)) (node (lf 31338296188951) (lf 114912455614661) (lf 16846282987) (lf 12214255623)) (node (lf 123708011454621) (lf 8855446076609906966728) (lf 2056403) (lf 14362001452)) (node (lf 3959840803) (lf 136904298930329) (lf 3350935) (lf 16107823216))) (node (node (lf 10805715081) (lf 4362543153) (lf 195720049868868) (lf 3424613)) (node (lf 972861642219094152) (lf 745551) (lf 892973) (lf 14362001415)) (node (lf 1035927981531652230) (lf 51132995625029) (lf 2039929) (lf 131953610063926)) (node (lf 34638307680295) (lf 16846119067) (lf 3522841) (lf 131956428636256)))) (node (node (node (lf 1105927) (lf 1531963) (lf 123709890863261) (lf 3195205)) (node (lf 10268876947) (lf 1613893) (lf 7584161895) (lf 3391859)) (node (lf 4228112407) (lf 14027432077) (lf 9372026984762365821102) (lf 126454038577176)) (node (lf 11879702699) (lf 119311441748119) (lf 210015244632126) (lf 13422362691))) (node (node (lf 13490135177) (lf 1564735) (lf 8265145767599913156766) (lf 3178833)) (node (lf 100615985504407) (lf 127008023060679) (lf 136905372803273) (lf 3506557)) (node (lf 53330676293661) (lf 53331750395977) (lf 8892402629997261095088) (lf 131951865233436)) (node (lf 12953460911) (lf 123709622509721) (lf 141303956250849) (lf 117661166649416))) (node (node (lf 927837191354318982) (lf 140200686117023) (lf 9445746397716005191840) (lf 3244383)) (node (lf 10330428900450345598996) (lf 128107668906183) (lf 1941613) (lf 12885426183)) (node (lf 8264866511433774596240) (lf 1728595) (lf 1728691) (lf 16643981356)) (node (lf 1466515) (lf 9150593986187843240088) (lf 3547567) (lf 17047347326))) (node (node (lf 14027202705) (lf 141300197630113) (lf 61029942616135) (lf 3408231)) (node (lf 102815008792731) (lf 1679555) (lf 69826572574827) (lf 16107233392)) (node (lf 11879637129) (lf 1531270608053633044) (lf 206716307046456) (lf 109963645616186)) (node (lf 11437233557518980268054) (lf 6510321755) (lf 3309863) (lf 139654083887216)))) (node (node (node (lf 581639) (lf 1126004372998078618) (lf 69825498701915) (lf 3293511)) (node (lf 10537345173) (lf 4899512325) (lf 62129454243913) (lf 3424633)) (node (lf 12819112095) (lf 15906611405) (lf 62129856946257) (lf 100066027552796)) (node (lf 11745452199) (lf 9076798002144061571270) (lf 9445881521099734106334) (lf 1695939))) (node (node (lf 647185) (lf 69823216705591) (lf 53332690051153) (lf 3424597)) (node (lf 118209782145171) (lf 1646665) (lf 1117024664621465800) (lf 3441023)) (node (lf 53330676293649) (lf 62128917192721) (lf 811059) (lf 12482723884)) (node (lf 16174817457) (lf 123709622493385) (lf 1157564758855909600) (lf 139651399532616))) (node (node (lf 2214731785) (lf 140200551833775) (lf 1859683) (lf 3375457)) (node (lf 88520954929301) (lf 119311039013001) (lf 7315742765) (lf 1597575)) (node (lf 30239724199971) (lf 6107619411) (lf 16712130775) (lf 13087719478)) (node (lf 1458324) (lf 1794139) (lf 3162383) (lf 131955623329876))) (node (node (lf 5570207763) (lf 1153027620231053472) (lf 61029808136231) (lf 3539303)) (node (lf 1286173) (lf 1925327) (lf 61030076833839) (lf 10200907800)) (node (lf 127555161342088) (lf 990910679573217428) (lf 140754200477928) (lf 139650460008506)) (node (lf 135802505322663) (lf 6510321749) (lf 3424567) (lf 135802505322663)))) (node (node (node (lf 1630343) (lf 532539) (lf 69825364451415) (lf 3424585)) (node (lf 954848893111279762) (lf 117111747322053) (lf 8121032777) (lf 3539321)) (node (lf 14966579351) (lf 647239) (lf 62129722499121) (lf 13087506460)) (node (lf 16040452263) (lf 9076798002144061472918) (lf 9445881518900173848766) (lf 15033983072))) (node (node (lf 1187975) (lf 106115691405495) (lf 1585320401457348640) (lf 3408215)) (node (lf 1253401) (lf 12101424440460528091144) (lf 7449960491) (lf 10469212167)) (node (lf 106113677910169) (lf 132506252353741) (lf 2023651) (lf 13422362668)) (node (lf 1466419) (lf 119311307448473) (lf 3252619) (lf 14362992726))) (node (node (lf 5436088337) (lf 9371806279240076607646) (lf 15772475619) (lf 3490145)) (node (lf 119307817394313) (lf 8560262138234951729288) (lf 7584194605) (lf 1105999)) (node (lf 12282355879) (lf 14295916691) (lf 17114783927) (lf 116560447045686)) (node (lf 31339772796951) (lf 14832853203) (lf 3326223) (lf 131955757547606))) (node (node (lf 14161207443) (lf 565315) (lf 131407143526599) (lf 3309935)) (node (lf 6241361941) (lf 1053962173398220994) (lf 132507192090855) (lf 10201096216)) (node (lf 15704998059) (lf 1761367) (lf 17114816747) (lf 12885549120)) (node (lf 1107989974220161174) (lf 6510321693) (lf 3244349) (lf 1107989974220161174))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ba4b9c0f3042d1086210841f109d25c62d585030a5917ae2f5803c92df1ba4209839892db150c1d045f38cfa17ca09cc03d027217ae2eb86a10bd52596276852c91cb010c020825e8a1314242cc439f86520c942294399873215041cf4609847a182401e45dd8cfa177210cc50311ca24fa109c2190a92084a3bbc22f0b221bcc1218776862f259418b42a3850e0a8a4b5c4a50a0614c24a0c351128215b24b4c35106d922be0ff81fd015e22ba18bc5310a660c5c26182fe87bf0f7c1ee8396905f13b441749678492091c0274965850e0a2416c4963836a2212263c55f0b3a166c1958549098e07f40b1850c92c3095c12c804e92bf02cc074495d8c7a1a4a2cfc02900e116762cf853d0b39256e19583250a612566152895786a20e22366c6cd009d2556264817c92a706e44a8c02d02ed253e1ab8415070918463488610929b126c2b4494b805e05da34bc6970d321a124a4c3c9096a00bc17149478ad2251634b869912871aac2c4494190de0daa49fc55b0a06120249ec2bd070a18f430d487b887e190643d864092770e741cf8361086124e640986a4926f0dec1be835b07a518b631682ea9073156441c46a78a820dd22e4c5c90d4d24d60b581fa9267152c245493186a20a4c1b7889108c524be1e484b505bf00bc16f492d87ee0db2495c4af078615f2494c91f03ad249e05280a30b7d24963c68923844e1d42482c2931209248620983a0923f1e9c0498733123b08ac3a847a78de61e9c003491b875a15e248cc5b11021227e05381ec8bcf179c23146698b12179e44f86688b9f173c2f34917877215e22ecc5d900792456153845908f1244e04d81d6922308bc13c490f813a075a08dc11b01e924362548574921715a43fe880892130d442b7886f06d9241e03c81d690470ccc22146278c4e0baa31ac8230c69241622c846292070af41b58437070924061e4857a91ff10e406748fd85261274235487790ee119a47dc29310f123e614983708c5302cc0ff45c385d6170c31445e58ae2033c34e86610bc923de0e5820091eb02cc10048f3802600540f7463d8d6618f2478c3e101e523be0a481b504f118262ee867d0c1123b608c806b009d1c7e057804e8d831c7c360800691d7131c2a848e98362013a473c50302c6120a472c5450b31238e24f872091c312cc29941b3837606cc02748df80d6065402748dd866e149a46dc2b5095a0ac246cc4bb097a118a46bc11b07ca10c246ac351070d234e22c847a91a3067c0ca81768c6f1a6431b48cf846e07b2466c4f10a41232e2b281fe91930abc1d048c7844e1bda462c62505d51c0638086f49187089c3a448c18396075a3abc55f03fd09563ab800684a7094c12a804e916b109c2ae859a848709041214833883216420ccc113042e086c08b81988f231e4436d8833116922fe22b8466917b12d445448bb8a960dda380c7010d7a20cc45b88b98126075a45bc6bd0e02001a45ac1d70126001a2e4c5c90d2a15b2459c6b10d4922c6126824f009d1a061fb84428cdb1a0433648af82be013a456c3c10132039a455c1b102ed22a61e4857c8333066402745cb8d0a172c34b85688ccb19942e486950ad1229e1578561073922962e586970ad9228e2aa85570569227644e887c914314f410b489f8d121ab244ec2e105be0a7c1a6489b88b21244233489982960f1c07448978496157c2cc4895800e224e143828905bd090e121804e912319a434486389117057c4458247111f150c101488d8326045c027488b848e07ea444c1af02be05da443c325064e0b823fec7fd0cc922160d7804e91071a0c440c6a90cc921fe122821686bb0d741bb487d85c20b7c18582a290f7172c32d487986a20dba43bc53506dd21d60e7808f03ad210e421863490e71ce40db874c90e30efc04880e690df202c34a486d8cca172434185268f331e64003486b892a15aa434c6e50f76013a433c35f0101199e34c86668edb1db4366800690cb0f14431c14b01d121862e5863706e1217e0db81768fc30f241d987e090bb15642bc485b8d62195a42cc11b01e5215e04d88558a86075a429c557074e15e2340c6b30d01214611b8590909f00f417585d90d461892426c1fd0402047405d484b8db61e440034849881a0dda32fc6610cbd211e1e0857a908b1a9c421c6a90cb121061ad839c907f1ac4340483d839e02540eb46718d3219c22fcc5cf0bf104be1fc812f087d1ac635986b0907719c434c86b69073072c0ff48378d321a5a41ac8130d2520ce0e780069063106421f482f88261632416c6b70bef1a642fb482b8396058c0fe84870912117c0d0850e90531adc413c6990c8120961ad839690471aa42f1482181220d7c1bb468d8d1a14ea40fc47b0a6e07ba30cc3eb0b11177e30c85c7807a171c2ef481d87fe10fa40dc553102118ee1da87ae8b9b173431d48198d521a9a40bc3c10af1205633188138d6619b22fac6b30be9204625885768b7f000401e85bb0d4617622dec0010b7e16f2407c5530aed20361b083a090171aa431a480988b21192403c00105d616f43488626900b0d140dc85309007139c400c45909221ffe2b586950b92199423247fd8d521a523fdc4a702c605da17dc2fb000d1fe605383888fef0e1c29c81ec8feb0cc41fe844287e30fc420a843e8fe7126c24887ea8fe31b2436882070de1) (ReplayFast.packedGroup 6 0x137632e82bc89a3134426e4a1786b60dd243fc41910fe177c14882bc942b14d423c4a1388be1542508c1d305111e7e19b879e941f029c44f8539070d28362ac881088d314d42344a0b8d6220ca251c555094528262aa84ab0aed281e26f8522921b15541de890c8cdb19b423c49d988f219c435b89e8910b28144ec8967027a22141394a05828a280e0da827a9403202c31f489191220daa094c12906da18d406749ff8256033a4f6c6450ce919762ed865c86230ddc18882a093d727ac2cb421f843e27b24fec4b50af527ee2fa81ea93f3155c1d38824832f065c0be41d583aa03c410b48e9837223a24fbc29308b20a9c49888790c6618e440985db08f2145c15e49339266118a4fac1cb03f91c7e150837482cb259c0fe81ff02ca1c7a4f9c35706b2201a4f8c1c3038a16ea43dc87b130d27be2a38396907f163441f852093db089c39b49eb89da11e24f4c4190b19279e355863707ee25a44f2c08303ad278e38a87a10ca527862ac857a90c30fdc430858893bf0cdc0998680936b16b44da49dd87ee0d4420c892d070e030421f482d846e0704419882d113d203e2d3880e93b70fdc1998589058a187c35549d992ce09d24ebc45105aa113a430c8610d5527560198093020d274e4bf859093a30ffc39349cf81261a420e4c1c906aa14ea11ac1c1014a08d24e6c53508f9272e280857f0b2d2726313845d0b79266e30789a91336213a4e3c99f014a033a4e2c1cf116d270e11b858e9383069429149bf89de163a3abc24b0ead26f639580930d0d26ee20084e189c216224dcc31d064210f2479c1cf04a91b1e47986c6936f0c7419185209193158446449b5884e114211ac23503d926ce2af81cb049607fa4d8c4130b2126be19f8450935b1f1c002800693570d0422849a9847608e42ec49a781261db2198c52706620cdc2ec46a386060c041b845c585160a342a841c78c5a17140e386a2934b0c741908440860f0db4183836e81fb03f41b643ed87da108a4d1c28304fe0dba4d0c64d08450fb61a983d906d90f6e1a983ed082e0f6a4cfc10b021a16422f5c5eb0275267619183210b19231614182850cf50cc62938523066223124cdc4f30b1d246e2ab891a933313b424144dd89ba189a4cbc1cb0402241c4264995845e09c24c9c35307da0db24c8c83f0a45263e39a898d8ab215da4adc5530ab21da2008c0130022034230ec8810c3902ee03c80ba9267220c2914927812619e246dc08907f20db2414c58d10520e120cac1950a192316277860e914713c42c748a18b82227630a82aa90ff105c20e884e905724cc1d047a586aa0db23d1c4df11f91e860e788b88f3f0cc442744a3894615da3cec2af0902152c1cb47998d62163a3cbc0050ed91e5600286c08ef7194421145df863e177c156473d8aaa155c3ee46e1894615d22dfc54706ed09f613e86490b7d1b5e18a837a8da7160c10a46b38b0621fa354c54311411a8e22e867a890b121429f84888d430a1c1bd46998ac620aa025c0470095001e37780068d0f1bac343467d8de219f212ac6c904a919e636886788d231b943cc46738dd219ca330c6ed0cc1194e36286528d1f0c9c46d42ff8dc20bfa324c6df0c91182e007860a8513007c144427d8daa09f2344c32711450ad619382b485630c9c15842b3864e0aca325c6e10c950ab618f82ac85570c7c15542a9863e0aa2156c28105590aae14082aa85530a0415442ff8dae0bfa002c00505fd001e3d180068d0f1e7c003467d8f4a001a33cc77b000d19ce3ce80068cc31e8400346538e7a001a325c797000d19263ca80068c171b4c00342f985f2001a144c289000d09f613e800685170a2c00342ef85de001a143c287000d0a3614680068b8b182c2e246058c1618122f6c60b0bd9175630585d485d7194c17546178ca6185a000c67d0001185634886148c1f1a8c46245bb8d4616ea306c6a30c1d17f635185fc807b1a8401e45f18c1a17c230fc6990c3d14ee354853a8baf1aa42eb46458cc21912311c6610c4518ae34486868c431a2433945db8d121882260c6b309810f6e35983da8a771a3c29d44c18cf213021edc64907b5175e32583da85d718ac175403d8bae00f22e0c5db007900062e080008b8b171400048939126227218bc95b062d1896009892683330c8c312404b8096066243ec89310f9254e25989529013124440448db8512236a467c1c1119d057600a815c86730c7419c44fb864613ea27ec32309f9108e1908422853b09fc14e40278022009a156c01705590aae00b82aa8553005c154498584a22612495c5af1255237e19588de91db0ca447648a38512228a018c01900610d2e192834a86930c941a4434d864a0d321a3c325068d02ee00d80ba8173006c05c450d865614320b3c01d02cd10c6194843085430a1c150450f8656143a219c329086510be194842e856b0a2415a42b185120ac2288c32b0a210ace14482b2817b006c05e49558336255246bc32911ad262e12585ab04f1234e27888d2931315841578480930f0d44053838685bf0abc16f45dd8bba00f24c2c55f0b0616822ddc5bb0001260e1fb85c8911b01ac44645c98b9216224c0c0b703fd1a3624c85688cf71acc346462585d613ec31286a30cf525fe358869292fb0bcc0be46cd8ee21b324bdc02f01d525e64a2856a92ef12542b44975893e)) (q (ReplayFast.packedGroup 6 0x24ac51b83bd144a0d7c3b1876911d61cf420c88b987d6216a0eec1810e5612d40d28a9303ba16cc33c883d0f0507760ee83bd0a331a440e788b883bb15ec2a185410aa6155c0ee85190fa220f433945198a321a4445cc8b91521146639e83eb0a322a5641e87a68a33146453bc83d0fb719e42d880068e7b0ddc1ba8095050d07763e9883d0d0d0606395851f096a29dc2bd85530aaa155c133847b152a16c439e818103ba1d8a39ec5570e7a1f6c3a387df15330fdc54684e70cd1077654a835103022a0c3f281dd0fd12a563c387850eaa1ce43b483f709ce162454386a488f729442d787850eaa1da43c4878b06a2077622c8a8d09e2198c409867b03ba11ea53bc72b07860ec453b4a6f840a29ba3b4c78d040a1da253bca77151f19cc3a381cf03ae024c115872894ef29dc3a4c7490d0e073c0eb822b137929de0c0826714e319e439c891f839e08ac0eb80930e3506061a883650b4e16c449389a7039a075c041892d123e060453b8766924f0894538472b896a147c2be83bd07860ec43958a8f034a2a4c49389a701ee29c611189e2924f2a5449381cd03ae08145384a95952a281413987bb0485249e0e68926952b2814139822f048a090c3e787bf15021f02549c019003a05da547c4b513191cae25a898d0e56247638b822b0e691cae28f8205151e12d42be83b107860ef42bb891d0e5608ac3a4491d8a86203c548891d06a21ca4115874695231c9c1158744923b0fdc48e87290e2a279e27389e6923b236c48e81818c6e1aac31983f7150e16240c08746951f1c6c545c22b0e71210e20c83f90256210a538c09304a9249e49381d68a3f147c3898a71146e1c42283c24d0a0e1662538c51f0e26154c25a8a710dfa169c2bb451f896a147c5458709077a28942aa85570e1e1c2c54786b515261c3452885af15212a4e41989e904ca13c437e85b10e212a3e5458709144a1554387851f1102099c37e85b10e222a3626d8a949517147c54586f70a3e2a3c37c8a710dfa16cc38683f7151a138c2c486a50d622a4a54bc9a90bb210742c84a9588b2123c2324a938b1612d44fe85550aae1c3c53981e111452a4637e8a710e212a3e28f8559144a1c244fe8a8d87860ec4386870b07ee1464545c7110b62099c37e451f896a263428f48e584e609ec4728117009e06740d0817705ae14c228fc4b50df215f41de870907861c341d8851f0e152a260b38176950f1064543451f883206941fb85190e22147c543c63d0d6223540f188328a3f195c352843d0b120cb426785328a370fdc28cc4190a3e27a428d85191089147e35a86b91032197c2c4851f08792a162d385b10fdd2a0e3c385b10fcd2a0620c83f71066216c35a80cb101625a253fc7830b621f5a4e8c09313a129f62bd8a7d0aed29de53b84e30e6924e649c858894fb0f0c2dc4a7b86560ca42cb419f8a6614c40cf8a798986144253bc7610ec61d7c53ac3f713cf279c2c44a738afa1bf4389870b0e1e29442d8870d0e2220ee27889e9107611ee22c848f08f529c60d486f694df1cd40d4876691d715642ab8761040a1c2a167c483059e122a2c9c099077e0df2294c40312d111fe5048163095611fc5378a1b0a5205da03fc1d303fa06842c9820100fe29bc475850e94df153422f81fd0b26143a536c1630956122424183950a9a080250dc01902c612ac24385450a9a1712426c4ab0af6058c0e582010036286c426839514d921360b181cb0402006c255884d12020ac4536c4870a8a171250dc1630396241c10047958e4a1e52447c555143507ee44781fa94d719c435b858c93b30a9c20c89d90a6a20a24e9c2070ada08c44e943e9869e26c41f4480d85f219cc144801b0aba2032534c5ab049609ca533c36f0a6a118a3ffc5370ffd2996199843c9393116c4e44203836a06bc4b3804f015e080a531c0b30aca0ea4420450b8ab6142a0b2c56302c9142e285824d0b31298605780e894bf058c2b181fc8633051418c4a5d89fe117c4c44319827a013a080c10302020c640194a5b8a06156c2cb81210b31296602d80570881295e259853094ab0e9c2bd49a78e6e08ac52689a70e3123b60da81af036e154c2d388b104ea23b42cd859d0afe28242864a53891e28fa528c5b30af9293e2d9891a949b073c3b64a4b87ee10fa524c5390711216e2c8885b087d291e1ad83a70aae27e442080b9023e0ddc1ee8430948b029c15389569093027442449919322163a521c6b51102118a499c4db12652906042808b0b7528fe45184f1132128f635889e89477155c5104a398c7a255a30ec4630c3a0af251bc5530b46204251ac4b10b6215f2519c54106f11b862aa86e0946308bc0918270945f154c2d38816945b154c515c5a70af11906320843c8c73188431c49eb882627aa4a1c63712850e4e1c981fe9453048c3404a278ab227f2512c4b514470ef42bd49db89e613bc42748cd8666125c466486182562072244c4ab0911033626d8293093a218406689da94430ec44fe468189b60ccc48286810cbe19aa422c589108a10f2320c6410709234e24788d2922b13c448a471f88620bc41ee871e904b104c41249ed93da0e2a50fc333088102e61ce8397023e01e405c45f78bee1adc419484391b6210c21f49a7934e075a50ec2b507620aca50dc4ab0af528661a883848cbb0af423c88130c35) (ReplayFast.packedGroup 6 0x15f401883ad077205b403f898d033e23943c2891b0eca0a4c153849308b2187432e84cf12c9067e38187090e161c3c0cf8293054e124c22c84ed0c3a133c296419f8e061c24385870f05260a9c24984590cb900c625880bb00fe2634018416d896202ec03f85b1036e15f45048a0d02da00c6018852d0a620c341a48043033d00c60ce8533006214441798349033f01a4544419d89861444018c04300622342036c52d0a620c34036834882db06dc0b681770062010c40283450a22130c299416d836e067c2248279019b06740b340bb8176248c51b82670f1502ee49185530b4615e450485130a3e01fc05d83ad074e05b412880cd043e1df2066c0cd043e1e1a066c0cd043e1e0a128c38f04a207441c9416d91ca246c06687628177248c2a985a30af22824289851f02da0ee443685a3017505b603f851f0b4628242a98577091a248c26d87890177144c0e585530aee075c0b682570402096405d478991ca1e1448d89290ecb1e2410287649247168c4914929920a27dc1538663018628e2491c5530aee20bc49182450446269a491c17304e520be49187430d8a20bc38a827b04e6093418c49238aa6089411589a70b06091453d882f04e51e163c282050ec11d8e3b182050f0d246e3af82050f05131e064838a84af154c0e582571072131c08f80ba91db191433548c7854e029c4f68478905f1b14476451f8b4601fc381855310221c44504870f0a3e20bc3868577091a1c1c35e88c70dfa241c4768709145209ea483c83d116d20be22c85530aee12342bc83b912361c2438584db126119b633685208b47169c2d1847a8ecf0d7c145431186220de22d1c82f0ece168a475c01b003a08023b3c1cb0b4e154c0b68201120e21322d1c82f095616942d185a70b1621b454282050ecd20be2d3807f105e23ac538486d80fe2394538820514de1d8c3b2833309b612744368a8c91d708140d448e58efa08143ac482f8aa615ec2d381cb109a20bc0eb484d8cf220ee113865284af057c12b81fc905f16942a98003012a01f403c83cd107221342ca8a1d07410e3e2c1825103a226140fe81ff02be0e3c28684c50aa116e64e683888a37058c1004233855e26244178396816b08cc27c858e80ff083428d8713016a01fc25a85b90e1a0f0c52889e113fa1bf437c855504621c3c26d8a528b73083428d871314761c2c05a851300fe12d421a87e50e120ef4512857d13c215542dc86f90e1e0984278848f14e6136c0f089908fcb0d4428b8637125a147e04189c503ad145e1fb84190d56196c35b8589087a145c4f4451b841a12d4407847b918e1bf2106c1ad041a20ea168c6790f421c6a106c4b508f615644f083c3144a02d451d88c105a2213404f80791072147c117820d0a361f92106ca8104190b4646080f7139e0b4406389bc88f711ec0d6883b94e212d440787e78f4e073c49445fb8aa62a5223dc47b0bf509a625a82688bf717ec51285188bf7150c0eb85fb107a02743eec6c10e5708ac32945fb8e8a273c2f9c22b0e4d147e1de8a9088f7162c0d680b50a2628ec25a851f0f0a29f406385550f0e0f0c23d857c8a3f12d451d82690e92031c54742d18f4219ca063c419018d09a61e18a5084cb25542d0420d87ee1f543ee41ad8452089c4f141858e2e032e3d08254816b12d405a857d0aee26341de83c30aa6032c13088eb035a08143b48763030a1d7a0d6c4b5016a15dc06588eb0aa608340d68712819702d4065871103021bf2065c0b5096a15f41e183bd147609940c087850f0e032c3c14181896a15dc2a9857d141226340c04265896a15f41e183bd14761f7c3f380cb0fad06060db818102ee0b5c2988533098614440d082728303059c0ce8272819712d42bb85530afa28244c680c708321e343f787cf0de606dc13988e5048609040b38952816b02d41328a8515362a0c20c82d10b621bf40638a7714fd031e1a881810196031c134892c85a3099405a8a9b1506001c3a681cf09ce29d441e8a7e84cb0994133c2270e9909961328a371245099605a84b5035a083410288c30b5e0f0c4f08766841b1c44495870c835b10640d688c7026a06020d6c8c7040a06b41138744835b12d41de89e10353089c39a4185826a10640c0c3f7030902d651d870b03ba02d410288eb14421d8205ac55914420774113874680ff147c39581810ab2288403f80b504ce077205ac0b504ce2a120c2c43f0cae196431e880b11aa030c4b440b58ab2289425a89e1078606a40e580b50fae1d341fb89e6816b12d40d28a9313c2072c2ac8a25078606a40ec85670b620b44117818504ca20e40fe820d0fb61e0405a815f0bf6013c2f9805103590c4e18982a285a32a041338a7e8353099c541407f834a1cac0c0851300fe12d44f083c30ab228845128a930352265c0aa85a7034a144c03f84b513c20f0c2ac8a21144a0b4428d87d90fa620ec3e8451b8faa0fdc20189bd11810b462d38513034a1fb416887e50a361f720d4ca9f0f1206a43a54a9f951a19ac2e682670f061e143c38351153b24b450dc08311811f5626d866915190b462ac8a250faa01fe25a85590af6058c0bb82d1090a01fc50d4a85950a1e342d1878a953716bc2d9878a8fd71fac2d8878884d3280446a41dd8f0a16c43ef4181896a0694549851f03020774130826504d20814537875f04aa))) (q (q (ReplayFast.packedGroup 6 0x28ec3d541e189b620aa0cbc2270f0214bc3c986dd064e0c6c19487c30aaa12ac4078a090af61f3c2d987c1032e1efc4fc83b507621eec38387ab07ee07820cbc2270f0228242d987c10a5e136c0cb858907ee221a0cbc2270f0212ac1958555064e120440787cf141216cc3e084190d1e1d742a6854509121a9435881970b210bde3e7812905e9065e11782370ee20bdc0cb82148dcb0a9c1c2468f82c612ac347438f876a0e6217ac2f705ea0bb41c7832906561b9412285a0809b073429e804c81f703fc07d843e9173106446a40fd81f603f2402c1cd121d1f1e14984db12860daa1cfc3c7073d14be3e3852f06560c9440282270f0216c4258852a912718f4346c0a1071514be1958325100a1f1c346852f044e06dc3c046298aca18a2026c04d05ee224a389c1cd0e25224e0be821484831aac3338240844f089c3a1468d8f961f1c25384b30f861eac3468695110221e4443c7bb10ff20f432548798526226a3d8c1c10f6121b61c1847c90b702744604845883220cc518843e873f052c1cf48398b622632415c3f70cd319a42d7480585ee0bb427547ef8922242a3f6c695110220223f4c14708a11a3634687aa8fc7158441547db833a288c0d447d3821e033a3dbc4db08d51ec611b81ea8f4b07340eb479f810a1e92369c2450da51e5e1a7836c8a0f1524283430d8a620c34296478d8b62161a3c4c3f7128d1e1e1498a668f0b06dc13b477d87ee0dc23b4c1b704e11d960a385b504f51d8e2c8818d0b191d5640c85888b0f06dc13d42f98b8a0bec17c85868e27025c0eb470f895e288a386c35b01720c422bac4b10ae91bfe0aa89988dfb188c15e4291878e0a4237cc02901c1086e29e821a819312ac06446e58b0615fc2c0838e8d5b007400f84848d1f0c9c1958484838f09fc0e34689933a266a119c56104651a0624b86808437150c10d425784fe095a32ec32313b5182e18e879e88430c84210427d8c1609f231cc887112518d6113891e8bf70a0c4f945df892e27da2e6c48f122908662ad82188b5f124c48245078b56141a244c5550911168e00b85de80970104025452395362a0a23dc4a514b90e4e04e89ce871f1dc43cb42b5839a2932159c01f0d1d099e00f8688841b007c15a4205803e0aca094c2050aa617ec3ec85570fc60e3c05f85550fda256c094820d04a21eda094c55302521e342fd87d90aae1f8c1c7895b0aaa1fb41a882670e6609443db82690fd20a5c31a88da840b150c4f2412992b60e3c10285530bf61f642ab87e3014e0d4413387330112100c094438f8aa61c4c2fd87d90aae1f8c2aa87ed07260e3c25a847a8a3f11641a882a7052611f431c836e871f147c2a98713072617ec3798689071d147e2a987130726155c3f185fb0fb215543f6847b8f6e0086153835108b2124c14984670cc619ac31e86230b9a0e24160836f0142008404180e68727154c2aa87ed0aae1f8c38983c90f6e0a9c1e387e90bf61f641a8845909260a4c23386630cd618f431185cd12050e3e017887c86331fbc54282b1896215f214bc0a713fd0a4625885af0af9099e3d087a684831164249846484371aa410d824102f9095624b82a703cb18f44098a150711074611f81d103f9069e26f81a70a45078624e833309b6162442286ab0d5a1abc20e861f0c56197c290844309de13cc099887e8353007c158419f84e609d40d7831882db0fac09bc4db0b11042624b84f113b1020635a803191022a3200ac51302da0054018808102121e8409b8229151506762ab8a54826f1c5c102871a8213095410287da8103020400a85af096201fc4f083cd0396144c0eb8095013a1f6c11486c08103156401880150b5e12c428980bb00fe295409b87d914fe1f4c372813503961a441b180b7040207fc0b1822f0566042420988d710b62744040413782da02ec492819d045e005441c80b7026d06762ac8031002a16bc0b6807f033a1b6c3d8877d03960fdc09a884b016e08040b182b30212104c42d419d802a16bc0ce851311862a0a0cec19d0d6a202c1fb81cb03ae020c47c419d8ab212c403f858f09da03240ce800306c602dc15989b10741067600a81378a2620ec3ed410986c602dc1d040c98ab229b42bd40b5866a1102018c16d08f500560b684b1017601fc2be8031141a15dc50485410aae03240ce88e9021202d400a81a90e061c4c385870f0dfa1be445b82a70462056c0f281590926116409b81e107721c240cf895683c320f41e6413780e61bfc382828f05260a5c38485bb077202542ec870d06f6106409b88b8835312c42bb8557141215f447287850ed21d940f081a90ea9078615380a703c2094448d83b90ec610641c58259904e1adc2c8425785220a5c403425188b2124c1498a45033f23b4233419d8da21b2410286bc81931e0438382050eb902d6258816d141a15dc2ab8a090afa02ec03f8109016a1c0c389870b0e1e1bf437c849308b20a9c118847d0cde19c444086b710661c341dc870901870a4c23340b591ca1e143b48765054e124c22c80c308fa246c33786750ce20ee444086230c8a1adc3b1894f08320e141c5828300260324053846708ca0b0c3ad87550e6a0a4426b8335016a213a061c2a70526124c22c847d0cde19d4405864510f2030c4ab4031894612c405d807f033a0cb4018419d8a66067429840318962) (ReplayFast.packedGroup 6 0x1b920a9ca4113e2054c29d46e78f7a1b9a4c2c57f0b0226b24b9c31f14321ef2038c68f00e1232e05b88ca914b04d44d288a50cb51fa63f48a1890b30f9442c479b810625a433946e78f361b9c42741d583aa1cc20a9c15303dd01c6016807090eb21d436087130ed918a600188b68333267430789a1033118960e5862883d707ac0f6815b02b2189247cc8f90e61259e23b81f084b3106412c4771853e1dc24aac54b0e7918b6247895484b317dc12c8a0e89d31e84348441188220dea26cc4e909b218b24adc95b06f525962ab884092c7029c2fa863d12c5234e0aa88d292c7292444f4961907a1b0242bc3c110ae2894073488d8a820c423e7c097011e1b023e3c0ab0ce5146e2b1851a8263136c3e3840102610a0e24982828f77157c3dd42df895a0b7a23fc56308fd05b624b816c850b0a144e442038ac6080a3c0c5430f010b7e1d982de802f005c3e747db805a223237cc1490df118162b28604885b157421645098ab61422133c2670fb5256e18a82a091e7072c4794955914611645214949880213942c448f58aca23d23c8c7910e4104c6149849d14ce118c042808b13910496092813092871ef41a8831f06460c84414427f84fe0a1423141d583aa19f249dc505009d1e762b0879c9263228c4bf8976925f194c00384df101124ae43a884a8dcb0d4437247a3893615a434a88810f45247e02781a10a6122ce26d829308d5147e249851e8dff0bf42c289728d471bdc43a8652826304c42ec46318bea1ac43d886ff0b1d18161b180b70735175645985888997247c2c442c58e52024c33942bf899605f2156c2bf058a126415645d38c0a18b215dc3710886035402d86a305760ce401385d50c6116ee52c80d285330a641b8435f8b76174c0134255893e2362073c09b04aa039c1af8310925309540734915805e12d449782e1053e2452492c2a1142d248e2ab89fc920712d401783c913fa099c43e421f843e240a48fc4690d55087e114821f123721d436044698cce18dc234836a843f1c4c10f4915869a010c0b3806892171c8451d8728920b21d4348490390ea19e2480c49f0ad123e63d0867c91d3106453245d786ae175a030c4a91201017602e806091cb15b4505869291b727c40f548c385261cfa458c2551162039a12ac02f0032026c12a45db8bb61a6a460c6930ad1039e04d80e700360a2c14383789173054407448b1811e02ac07348a189622282438c871051122be415856891431a3c0bb48918032039a446c4b3111920d641a856888fb20d423e468d89220a9c20c85690d1a1a4a383c10910951a3631e868d0e0d22361a182e0910f1d1c39f81090e99221620c838680c30184220488392ae18fc44080c388b2124c061487f82121f5a383c6b10e0d20ae32f869c902b0a3c44d47078c7a204c1c285350b221c1c23e46a185161a823f4c95d0ad903f607e843e85071164149889108cd0a0614082830f3610641c2412d91721d1a009c013002e0e2a05ac12d016917be30b85ee8f9f0c7c45047cb815619f23e1c08f0cf906663b181990b191f0604a85c48407058c10145098afe142209fc149027e013a216c581085a165a3dfc3b50af901be295806f0a591eee475848106511eae11784ed08261672241c4ab096a0812159c48b0566120a3c9c4a70a0612123c0c54d02c6284424347778936127c3d9477185fe0014143475d8a06129429545a3894a24fa160c5a305811d0e00d801f07391c9600d801d03f5043e08780d286fb0a3c1be470782aa08bc0fd46dd8a06120a1bec3eb06f90116022896284070114101419f808a067a34cc0451109059602281648d1f01144744005808a0012325c04512cd14be022888c890301144b04253808a094a1cfc04511610cae0228776865301144574325808a24ea0d9c0450365090e02282428637011434c404f808a013a181c3f70f8d01a6034806f02ed0bd6257857c85db10fc1818440844f12ac2aa884682db16bc4418520809b082444f4045910e01143e782270f02013417a82ed0d5620dc297816d0f960c6c4bb87c2809b05b43e580450f9e14bc2ad87c3092a15a434a82270f0220641768771048a013218dc0450f9e14bc0b687cb044e1e042ad82f506360bb629782250e4a04dc02287cf044e1e04192832907d60fdc3e085ad0fd109563b38310808b089c3c0852f02da1f2c24d84db0a26162c12a85b70ad21a5440c887f0b121eec1f584030e4a051c02282ed13aa192a12ac88702da1f2c29782550f82136c24d878884ab089c3c0825502da1f2c29783250652051c22883eb0e86138c193c58906371aac17bc83712990956392822b0e85065e269868882db089c3c0852f064a0ca40cb82f709e20c6c3e085b304d2293c1cf87ab0f7e1c1c19385590eba029c12a86a506561eec1dc816d08990cae113878105ee0c6c3e082690f5616cc1cf8707149e1efc0cb852f064e15643ae8a450c8618842e64327844e1e0417b831b0f82293c3df82690f5616cc0cb852f122e1eec26d85cd102a16ba17bc2270f020bdc1118742863714bc0cb8327064a13c418d87bf021227a43d586b5096a220419587bb077a0b6414784db08b2123c231432b8a5e065c278831b0f7e27a435c865f0c8a1ad440581090f560c941a883f713ba0dac383828f12910c6e0cb852f064e0ca44fc87bb03c2)) (q (ReplayFast.packedGroup 6 0x1b7c007803d0ba20b3c06780d30012009a167c6df0312003c2e38003044208242b6869510321b5421c858909b2194a087c221041215b434985f50a72013405381ef03120d5c1ac8535069e000c34380b90c7a1ac434a80e30d3e173c0a887a7056e0dfc34e865f11020e2c167847102b20b4c087827d06ba0344006846686bb0884104856d0d2a22040058466821f1b5400787d3021e00241af42d3826616ea167c22f056e0884104856d0d2a220405c86d50dbe1bb415586150336140c377849b09a211920cdc55b008e1684356842f05a626ba0a8c221014e106418d83870a7207bc4f4847709da1bb425686ac81c70884053801d0a8a14f407181510de627a420c831b09da0e1c16785390ba611dc0f741518a8e000c2c185810eda0bfc112829f08221b0205cc0b90335038e11080030afe1614379882d0ed902e60a8822101c618a4104856d0d3a197c34a880b0d3e173c34986b100061a1c023801f0036020c1ae86e90732104c21f812b01721b042ae83930de6235c218836d07ba0fa205cc0830442076400f801b0006210405c87970d210d76041822100060a5c4b4823d87261b0210ec6d50dbe003c304823d0266181c06780d3001216f20cdc00303ae1bac15a41518442038c31482090ada1a7c2e786930c7a17d4001868707d60874374815101060d742df819b0a820ddc36445bf80061a1c3748221014e1b54007889f141e070c0e2843901a6002400085e10b7e0ffc04645bf80060fdc343435d87d6000c2df86c88337000c34380e30c520884104856d043a1ba40a8808307d6066c1ae86c88337000c343822101c618a4104856d0d26087437480a702a2020c023842f0e4a08bc34d862b0c7a066c426472580061db4375c2230ca5066e1f58049008e00fc00f801d00060fdc43488bb06ee153c1a78215070e10dc20c87a70dd61684377819b09da121c246871f89b61482375c5ab0b3508760018687043a1b261fb8690843b007c00d839908261a4c35882210092011c01f88410aba1bcc21888d710a20bf436685910a7a150c024821c87d3011c01f80490442214436682fd0a7a150c1f4821d845e05f410e415187d61a7c2e786930c7a08841048049008e00fc00180a7052e04bc06786c110d210e41c3834f07260dda097c987014e23fa071c0030e5a1a44343801f003a006400d80e301d22244091814301061b041fc812f0ad212340bb81b710fa1dda097c01f00361a5434e880b0cbe25a44b7843e81c7000c39686910d0e08842b381d9003e006400d86790fe215b434a869d1016197c0a880e30106025c360812f07f2104c4b483990dd10546023803f02a2025c448425d89361bba110c6c900921c7c107874b0abe011c110825d0e490886364874b0ac6174c2ac86f10abe1bcc00d801d03f608bc49886ef04421e0434986b10aca1ba441986eb036e1d923c0c6c90e96156437887810ad1088638f80030d8208843294781803a0064246885e8e971b2447988ea8e3f1b24023803f00921b34001871f047e2132396c09b11211c7e39286c88a2316d44d542d7834214420ddc3670a75045e01780b3022e222c09f40db827e036c44541178766257a066c27504f606ec1214067896606dc139827b00ce03340bb4067822e019c16b891e87eb0d0c02184b30a6229e41fa4507836e16ac4c5855f11de04fc28387ba87530d6c1d483768da70f042be433787de16220cbc337032d04360e686d2814b029434f85cf0d2618f42fa80cf0fa604343fb4661848a160c2d688b48c8f15742cc45d38ba608ac3a545d38e5a1e843304523853616f2257c2090ad9063e0c7817c87cb09ec13a824900890e5e2e9822c863300bc059887114c5046e1f2811a862b0c541514291894e1e0452f41dd86c602b41ce40bd84f609cc0a48242816312bc454406d84c201b41e08a2f044e02f43f585b11536148c14881dd033a0d6c2ab8a3b090621041cb80b10e3d0a4613083c1145e0c64113837f1066083435c86450c8e0a443d94647844e0f0451389148523106415b82a7070a0d3c04d831080db098453f87d7117a06dc2588291152609cc13d813f034201b205ec8bd0782039a03cc07901790e461c881a88bc7029c31e896303ca1eac1c540898bc6022231ac6350cf1054e1fb841906a20964053887b130e08ec11c81330c8e18fc2ec85f9101624b404581528bcf179c2c44985851e1eda030c55500c124ee1c98726863710641c5411d8396146c52f811d02c612b418d848512a624ea473c09d020d022604482968dbb156c36e40a98152023c07040778abe129c4734075819e034c004808d00ee01d433d48cb8396232a49fc4a7127d224600d8890837b00fc0de8a928b8b12443304289891a26b400285c50a8a0a2424d893f130926be1ee837a935b15fc50949a181360eec075426384c604e2087c10b021d266e1ad83a31091260641e86528e1b0e9c4fe819d09061c320e9c1d313011e4e0b1879291c3162c09485a5122d103e0e687a1121e1a42203c40f080e0bfa41dc0031075227644e86268bc7178c3fec80b0a53022429443f58686238214cc3f5053107ae012802303d51e1e4d583d1089d14362cb85010b8a103c4d744c9893e15bc3fe8786833713240cd850c8b8b0bfc2e2499986a60db22e2c0050b89265e19089728fa7042c3e949919402) (ReplayFast.packedGroup 6 0x197c08686e9079625a40418087001a0384091844307e203fc19686ef09660b72086c0030d220ecc14986da81db007c00d834f06a203b437440e38002087c00180090d221a1c02c83f901a615a434a880b11020dac29a846681a7007400c848d02ee06dc12e408d821a01d637f817c80b3000c00086c10182009e0a180190036025c07040098002087c00180010136006400d80e102861b040eb822505690006023803f0092088402c81c10d9a000c00087a70b06009c374855d017206b4368810d048a00241c68264801306fc02482bf0aa10006023803f0092088402c81c5038614e401386e90c5208242b6869d0cbe188c34a888110161a7c2e786930d6202e4001868700021d8c2c8823b03d20b4c13e8075011600240068869074a1b6c24f889b058101d60248047007e0344011800b0db60dbc1d288688003011c01f80490442016401386e90c5208242b6869f0b9e1a4c35880b900061a1c00f801b0826107403a886906b60e941d086db0ac2174c00080d3044207140e18003019e03540f48023004a163c27c827c8003009c37480b9007e0124023807510d20e9436d801f0826006c1ad83a10ac2174c0018687083a105c11080590c5208242b6869d0cbe1a5444086930d62159c041808d00020fac40a8936811b003444d4001844207140e186d50dbe003c00189f100021784046812b08860cd4197827d1352201c27b858e80eb000c343822100b207140df86290172159c1b283d513ca06b43688221041215b434a869b0c56220440580e280b3000c3438629044208242b6869500ea1a442b380b907aa016401386e90d3a197c405801f00360fdc52584430826043c3d3855d0742153c1a789e506d9043e196841307ee0884104856d0d2a202c34986b1003e006436a800f0036172420b841d060a065c377810f069e0e842a184b305ba0a3c4f28370821f202c3cf86df001e0db429d808b050903b62ae83a08183000c426407580ea016406080030d0e088431482090ada1a5401386e901720e9436d835b0d3a197c4408567008e007c00e801b093e03b41d084130862287c37788610d82027449b828f11361bb428188bf091503b61108209000615842e988030ca503060018687044218a4104856d004e1ba405c835b0d3a197c00f801b07d60dcc21f841310aa0e8203ac0270dd20d6c0018049008e00fc00f801b05fa01d420488f107ba1b041d0822504521b3410d86d080eb000c03a883b0cf101d617880270dd202e41d28567008e00fc03a814f013a030203ac0030d0e088431482090ada0f5c17880270dd202e41d286db00b21a7c2e786930bea007400c86d50dbe01d436080ed0106033c06a80a300461b1424f80ff0dde06dc1388177045e129c0f585d281ff1a7432f869511021b7c00784df0fea0a1423240ed8ace0306150893680eb0bc401f80c080b3016403a40c18066239a03ac567024618a4001868702561b0405c83d5004e01d437440598c52016406082210146000c34381350da2009c37482090ada1a6c31586951102202c05c83a50d22038e00e80190006038c0bb84ad096624bc2e940e38d8a264c36f800f034a06dc377849b09be21dc232852706020a6c14240598c52009c11082090ada1a4c2fa80b90ace07b40f7805907aa1ba4001868701a704ac360812300eb0d941c9835b007e007c00d8003020220140eb811b12d9016600186870c52009c37480b9074a1a4400186eb044208242b6869510160fdc3cf81270dbe04cc00781890bba18042f485c7025604d434986d50c1203b42e483db09b208b2013c2210c5208242b6869f0b9e02e400186870ace0dfc1e78365004e020c14b823c804f000c11086870c5208242b686930c7a1a7c2e7856701720dfc1e983cf014e009c1c3805901a6000c09586c10266105420d8221014e08242b686930bea038c03a82cf03dd01d61108049008e00fc03a40e384420124023803f113e01d60e0805b900a1b3202cc0030d0e088431482090ada1a4c31e80a70ace02e41bf83d3079e009c1c3841508361fe42fa86b10d3e173c0a887a706ca0adc34e865f0daa003c03a889f03e214dc0e181c501c603fc02c835d04fa0004099805a81ff0aac2f7815c81c70adc110801f003a062c0ad86ed0556156c25686130c2a121430680fe80eb000c34382210c5208242b686930c7a029c2b380b906fe0f4c1e78027070e105420987f90bea1ac407181510f4e0d9415b822f00ea1bb4155855b0c2618542d0860d09da03fe28186ef056e0884104856d0d3618ac34a8881003e007436a86df095a121c22b849b09a20d74231852106020a7203ac0030d0e088431482090ada1a4c31e80a70ace02e41bf83d3079e009c1c3841b0bea1ac434f85cf02a20d9434e865f10261b5436f800f00b211641ae810f03de207c0e181c5038227c40c6827d00020874092805b80b61784067844301fe01d2087c4590442079c33d405988da000c2e240278442000c34380b9041215b434985f50c7a1ac4071869f0b9e05443d382b7014e0dfc34d862b0d3a197c1a7853906ae01340f7822f021e106c1c080270266033c069800900b2016c221819b0ba605642e283eb0a6a0d3c34a88810d261b7c00781e506f60a3c46c8463061217ea0cdc0b9033613b428186ef09361492013c189044208242b6869f0b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x178c069c663151901d637780010de2012400f801d0de6143c08480d28067009437782f305e200043788049003e007403a850f0066034e24486ec80eb01d4060c0010de202e401280c10b4e03b407980d30db503ce00086f1007e007c00c84b5076218e2076c00114121bc2069c00300021bc406085a7004a174c37788530d2202e40f08686818300043788557000602e401286ef05e60bc40248047003e007400d86f30a1e10c4192848913f20ec42e986910db613c400180b90d0e0094377833309b605b205cc0010de202e40d68a4f0da102e600186e90172213400086f10772102c17880470b6623842bc84330d4e0c2c22640b980021bc40018691013e0f0c1e38629035a1b442d9808d84421b6c00086f11412023204fc0030d22000437882210032006c0d686d1113209a452886290db612ac046c2510ba5021e0008a2d0de101d600086f10036006444c86e900061a1c5178691004a1bbc02dc3510605016612285830c8d00ce37980010de2011c00f80190036000c44c8687086204241c786e8804b06b436880010de212c400e801910bd008e0e686b280130fcc4cc40019076008c37482210032000401f8049008e002443486d1006618a4053820900b21a4c2fa8003004a104c03a840d028e0e4c081805b041e070446780f5009a1e9c2c0822f10aa16b42cd405b807e0124023800910d2016c03ac0030fb9009e27386c4804b008c37482210032000401f8049008e002443480330c52029c02c86930c7a0e1c1a78025109210340a3839311ce0edc4ad4025804a000c3608225004d00ce0a589a0804f000c0248047007e1b3415a82450119009602c86930d6200fc0248047001221a4000822100061bcc42886cd056a0cac0128027042a01d4024803f081a051c473897d0065009e01f8049008e21a4001854707ce161407982ff081a051c1c986d711cd00960248213042e13340be4023807e0124023800910d20004110801f0036000c4cd835b07461d0c1cc855d0826216437980230da2016434986b110a21b3419586a88047000401f8049008e002443483a306b61d0c2ae86f3003e006c1cc841313a60882004c1ad0002002437486d100b21a4c3588003013e1b040a38023010600943d2858b04420764024804700061db412f8851046e270c20984ed004e174c45180d30ddd009e00f801d00361f8a012c1470dd2011c01f80030f4e109c330880d01ea0402011c6d10006027c3608001028e016434a880b00121ba4023803f003e006c01187a7084e15742d68661073203b440683a107560db407a854f0a8e0fac082850d004e26d2011c6d1013e088400080090dd2021c314820900b21a7c2e786930d6202e41178591138e0004374801f0036104c1cc83ab0db61b4402c8695101610d436f86d50d261ac4110858f04121a7c2e785f5001e0fb432686510caa17b4012813b0bba03540c5802311b50096327861500021ba400f801b08260e641d586db0442082434e86230d3e173c01280d500be0a4c15640b980020024374801f003603041cc83ab01721b6a069c5b50f09030604f80590d2a202c00080030d82051c00486e90d261ac4209858d01721b6c13a83ab003e006400d85b5088a1bbc16d84f1051e1bb41b7834f114d02e61108059013e1a54405800100061b040a380090dd2021c314820904ea16d437784db0991027e00080090dd2021c11282b506ca000c07b809f03ad021e00c801b075e218a004c00300122132013c30f069500261a8837f06ca0004110856700060164349869b0c7a18ac00486c1028e009c3148209014e261c1c4841301a6021c06087a70b5a113c22883d105aa0adc08380b88183000402c869300061a5440580090d8208840138629010e034c31e8987028e206444083510daa1b7c007841f021a16d4377813100b21a5440c80010d26000c00486c10442009c3148209014e021c0a380d3021a16d437789bb0c7a261c20f8351071202e407f80c0821b088431e8629130e107c2098351014e0e24104837f06ca00042b3844f0f0e11441e886ef05aa0adc4dd80c0820f088431e898707b2104c36d85110dde029c2fa83510006100406087a70b5a114419681070a4213b4356859d0ba608bc4b341078006038e271865281831bbc11080a70092007c00e86d50dbe162c060879901c61bb415584850c26143c25c860e81ff088431e898707b2104c00186c1028e1b6c28886ef06a2029c1c489d70b5a1bcc20080c10f32038c25686ec81c7204c2fa881f03ce11d433d40c18daa1b7c27784f1113902e6000808704420164349863d00061a5440580090d82009c31489870826051c36d85110dde029c10488190bea09841bf86d50dbe1e6c08380b913ae16b437985c9083e233c4dd84e309a60e5a05cc22100061b0401386290412250414786db000200fc00f801905ba0cec01940878442000402c800900061b0401386290412034c1f584071282021c37784db128d021e14786930c7a021c14984b30db5021e110801f003a02e436d8a45010e1bb205cc01f00320d0416e408789fe121202cc0d30ad1002602c80090d79016611082090ada1ff434a40098002006400d814b01c2219404186db11f621bc48040018ace007c00c801b00061a1c05c800100121a4402c83f901c60a3c06080d30ad21a5434e86c51016) (ReplayFast.packedGroup 6 0xbee17d87b885ff05740be8321063e099c0ce87bd05fa0e2c05080a70eb6058c100854d02490bf62b382df0e9218f441386570d6e26944ce8135826a1f342d3877e85f7159c16f8749035a0fdc3bf89b90b4e195c17cc7cd0d622672178c323063e0c7424684b10f8a0bbe26d84590cd90b7e3e485b305b706b43bf42d788b2124c15642d58c7a204c1c2853505590b36190831f0ad225741c242c7836e252a156c31f064611e2150c23705590a4616682c706f1094e2d3824b04f103fe12980fe851b16042a8428b82b20742143c22f0d51052601783b303360524494887c8433056c10c42658396222c37c80f5009224d4070425b839609920eec16312a6012414841938316043c2cc414983360772012c049004904862a0854f01ea0524123802480df03d4074403f863204045314033821e059c2cc85970a5a01bc0908033032600fc12d426b8036085a134c48d092206fa129c291005201220d9c24b0365090e1358045044302bc0fd420392fe21aa0f5c2a712ae23b42d741918f42001a08ac63d102616e2035c275032204540358018800300041f241178002045a06dc00101b5033600080cc80cf000403341b38002141a08ec001023902f600080bc80e30004038419f800225520b6c0010ecd059600088a0827f000435040f78002080a07ac001027d03ce00087c0808b000402240ed80020be2071c001033d0306000873c8177000434c40b98002059204fc0010d1d02360008286810f000414640758002225202dc00105f50166000828a809f000417740498002192a023c0010a5d00fe000848080670004129402780020e7a012c0010651007e00088de803b00040d9401b8002090a00cc001009d003e20e899f087d000e1fb849d0526136c18185350bcd00060018001035a19e4007801d0f4e04a4515400f8002000c00c808d0d0e03b400784b510960ccc0f5822103b20124023803f003e006c2c584f1021219cc523886901c605b200dc00f0002000c00c88b7035a19e40468687096a212c07681eb003609a407a86728037000c07680e300061e9c00d8001001e12d4046803f0092011c4348687109603b4199816d03d5006e0018001001e12d4425803f0092011c4348293011a00641e680bb0ae606b433c868701da0ccc0f58459091a088401984ed085a016417f89a70afe0704323822f004e16bc30e866308ee27ea00cc003011a1a1c0768001001e12d44258049008e00fc00c83b5078219cc02d886880330004001800f096a212c0f580ed011a1a1c0248047007e006400d80e9024600743d3808701821a04434401d8006000400784b5109607ac076808d0d0e011c00f801b0b16042404f8672801f07ac0768003011a1a1c0008047003e006c05c80750f4e003c00e884b021203da00ec00f0066023401f8025069a000400f801907920b82007c003011a1a1c07680b900ea1e9c00c800103d600cc01f8025069a007c00785570ce6042442582e105ba0ef4151400f800622dc05c801d003200040bb8653011a1a1c07680750f4e07ac27881a5044200cc0248047007e1b5436f800f09c603cc42583330212125c46682a10ce628fc41f86830d160bfc0ce823b0472105c40c865f097221a44dd89df109d03ce0018001017222dc03a87a7004a023434382210092011c01f86d50dbe003c03f80f3144a19cc0a988688543000c046868701da07ac278801f00360ccc08484970ce620fc1b089208173009405c41eb804a0004024801f003a05740be81eb024a13142878075017109a6000801f00360e9c4b240f78ce60ed404fc557064902360008003013e0f1c45b803f0092011c1dc8869035a19e42d983c3075a0234339409f8006213407680010066000c13485b314a203dc425815d0ce60a8404f88e1122e1e9c35385cd09b60fac49c400180021bc2169c46d05ad019e2368066859f11b41fa419588da0652160c4a30ba50afe49f85d285130a242e9406180c2174a148c2910ba5047608e85d280ef01dc2e942b38dba174a157c7930ba50ab631885d2852f1b842e9427d8f3a174a132c51b0ba5097e52f85d284bb223c2e942038406174a128c5090ba508f63ae85d28467168c2e9422985be174a113c2b30ba5087e11385d2843b23242e9421b88fe174a10cc2330ba5032606485d2842b142c2e9420f9312174a106c2190ba5081623d85d283e324342e941eb8912174a0f3ca090ba5078652d85d282cb05942e941bf92e2174a0dec96b0ba505860b085d283370abc2e941978a0a174a0c6c4ff0ba5058e0b185d28317156c2e941898ac2174a0bec5550ba5059e25385d282bb12ac2e9415b895a174a0acc5630ba5054625485d2829f12942e9413b88da059a098c4850ba5049624385d2823711b43f9410f8a06174a086c45f0ba5041e236820c820b11b425b410188da081207fc7fb0ba503de0008a4f0de103d624e80bf00021bc40018109054e1e9c05d85a701e903b601286ee8067000c019884c818300043788047007e006400d83c1115a22e205cc049037900ce00180b90d0e009400086f1044200fc00f80190daa1b7c00780c10dd200cc36d84b50c720ef41e486910c5201fc03a81530de501d6000880f0de100ce05c80c10dd2000437880030d0e009437782f3006618a403a85a7017603b42e982a7093a03d607685d30442)) (q (ReplayFast.packedGroup 6 0x30602387c9077a15644f0870f091a0bbc3e24077808e1f241de8922808f0c7c18e80770f52127c2b480470d3a0a3c37e407780ee153400280c10f7a03cc0b7881302320434324877103621c1417882f90efd05be00280770a9a0c8418e865702de10f20d8c00506420c7c1df809110420fac1f089b910ce224c32b40f3800a03043de80770a9a152c2a2853f02de03cc4dc83790cae0bdc1df877f05f21c12060c0770a9a152c2a2853f074a03040798378818301dc0c687c50182067e2488835023103061d280c1033d01de03b81a9831a1f12060c189033608141ef877080ef01dc00283210646030424f84910f520a7c1e1816d02de26e432b86b10b1a1f340c5828d051105be00283ff121e1c8a060c077051e00141908323063e0c742b486930d3a204c35886230cbe04642c682bd087a1f343d483eb07fe043c0a782330e46083c164809d0f7a0ddc1a782cc80ef06343e280770f52127c023407780ee1c1406083bf02de1f3400289b90cae204c08c814f046600bc171809b02da0a4203bc18d0f8a01dc2488046831b126c14b407782de1f34190831f029e043c10787bd00ee1a4c34e863d0cbe06341c540778ada082403b418d800a0c844308723014e06320b7c00506420c8c2c686b90d6e197c41b816f0e0a21842b687230412063642d875a82df001406089b88233124408f40c1800a0fac1ff85930e45011e0028321063e0c742b486930d3a18f432f843d07d60ffc391809d06f60d3c1ad83850f7900161908323063a0014023832b069a1f343e2818d07a5011e00280c10f9a0d643e2818d0efe011c08c83c702de15aa0c6c0050936011a0b7c00501821f341ac87c5008e1a6c3158323063a136c24d85208233001406087cd06b21f143bf804706460c741a5830f0e0a1ea410584a10ad61a6c315871e81831dfc0028047133a1adc41b80c106960f3c2b640c1800a011c4ce86b7106e0f1c2b640478f920cd416d4005800a1f24192802b056212343e284db0af20c04094402b8afa1f22002c02b091a07c424f84910f8a1ea41a08005031a14c40db82da800b05bc1a0830f008e0304298809f03620d84002877105c503060b78341061e011c0cb800505c61dc41ee83e3018100161878047005a0b2c00c8263023200141ae83a282df0d0418780470fb60b64170829f0262065c0c6801906c20012098c53102de04c2015c047052e1f14015839f06be1f341e281a880570a5c3e2804706420c7c3de802b06960c3c1c88705055e1ea2015c7bd00560f543d4402b852e1f14023834100561dfc1e3856b03521a4c3e6881306da047c04f81bc823f1164156402b852e1f140238323063e047c22c84790cea19c432286b7133a1f341b6801d05ea1c1404d814b01d609e4015802685eb0c8418f838b0142029c17a411f852e1f14023814f023e1c1417c86930ade08240ee875a85f30c8418f863d0d620e2c4ce80a1014e1f3417ac9b30eb5047e1a0809b029603941d1811f0742007418b429786460c7426d85cb0a41098e1ee83e306e906a64ce897f0ad5011e0d48263052e011c3e482f510ba1d6c22c832106461ea4080849313f21ef44638705102e026c4464047852e011c3d4849108b20ab440986931201011e14b849108b20ab433886b7133a1f3413181a9067e0d041d583ad07420014280859d008e295a14bc26303520cfc14b814f06820eac1d683eb0742001418b818d008e14ac2ce84cf0f9a17544ce42978f5206a413182970f92127c19f82e905ce0b9401d8039006e0f5c3738189124a0e841ec80050d26272c17c43d984c606a42b583c5878e0f143bf433f867e0d741d543d78352098c14b87c9093e0f564808321063e0c74349869d0c7a188c1c282bd069e0f520d4c26306420c7c192839f06960c3c3e487bd0e0a1ea40d482af87ae2404349863d0d620e2c4ce80a70f9a0abc3ad43d7893e0c8418f831d05aa0b5c30d86930cea0b0c4ba8645098d0f5614783d484c71f140f882630f920bbc1eb42638f8a136c0f8826287af0c9412e41f18936127424787c903e21ea2177c323063e0c7417743d586f2025432443d3907e138c3a043d1865215e21e7c20b0e090f1e103820b078d0b56190831f05a90f361a0853287971ee418f831d093e0a4c15e85db0ad10f1e3ad88b10e090f162c3814b02820534382801d041209cc024875a8787073c32442f7877e0c3c38282f184162292131c9b705ee1a120a9c0c702a5042e085826280e30bc40ae4041808201c2163c4b3058d02c62d880b0877710d42db43b9886a0f521dbc43507990d2621a8348868f10d41a343af886a10c21d6c4530e910eae2268748874711543a4414d829a1d220a0c1410e910e8620287488297052c3a4439f87461d221cbc44b0e910e4e1d78748871f0eac3a4438d878a1d221c4c4490e910d161a2874886830d043a4438188521d221b9c4470e910db6215874886c310943a4435f884e1d2219fc33f0e910d76205874886b316a43a4434d8b6a1d221a5c3bb0e910cee1e38748866b16cc3a4432b8b5a1d22194c3ad0e910c961dc8748828f051c3a443198b4a1d22187c3b70e910c262b6882b13710016002864880ef01dc3ad42df87ee26e209ac56705be1d2419083230c36187c358865b0b1a04d44d2430387861d22180c32106460c7441f42ff85fe) (ReplayFast.packedGroup 6 0xeec3c5804b0ee901b602a823700da1dd42c58567077601b402a82310f1608bc025406d894201b427785690d261a7434d863d0d62197c315841900260dfc14084a100aa08e411d83ef07f61a2402e84db023102d620c83ff103a02d42e4843d01f212ec19785d701e503ee1fb86330cae24b402f843f01f6047a02fc05f087d063e277865d0c160bb421e83fd023d063629c81e9070d04fe09f81ee82df1ac431e84190a6a04e41c2413f90da14ea09cc47313d1015602a835111ca10644198a870d6a1ae431986930c8a15a446a81df0a760fdc1a8810d88c20daa068c02f077e03aa036c4a1115e23a202ac05511ca082441e806c80ab239410488330d6a206434888b70136194c09f84e70c31014e02980550881017e02f843c80bb106402e40a5869622c2000c1b700020d3413940578ad21a7432f86930d6220dc130878907ee145c2738873108900061a68000804706b438d80d100461ccc02b872f014a1c64066818d0219008e01181118e320296111871480af0344104856d0d2a202c00488190d261ac42fa81ad0e361c744dd825700ae1c64394810d045e044429c81c3014a0dba086c217040609ca068c2090ada1a54405800910321a4c35885f5035a1c6c38e832b069a1ccc39789bb04ae1c6402b80d102220a1c0c740d1835a08242b686951016002438d832b0e660d3439788191376015c394869f0b9e1afc29c81c306de029411d823903d2033e067813901a102962b68695103226ec34986b10d7e1c740b785910b1e104c277821d026a0a5439040578d3e173c34986b10d7e1c7405380a5019e034402b810d0cba08e42c7418f869a1cbc19587330e3a1ca4088822f042e084c2c2818f04e20dcc1cb839a822316442c781ed09de0444060877a84af070411a823710a2270c44f82570845013620083f3046e12bc10486930d2a17d4358880b009a08d42c889c307da095e27780c10ca108f62d882c080cb058c145406380ca018c16e42339102202c24d84db14cd083e0b088aa841b023c0558264837306e4167420b896a0c0c2be411382260816111877282271d1420785f2809707341398275008a012c08982038b0a063c10941f1848a06f20f0c97709be1fb2000c049029a00020dec27304ea050402241b18282053400c406d920a1c2201bc4b10b6215dc2ab898d0a2606c4117806d006e15f416081b70a621e3403383b7071106c601b85b10aee155c3e8857d131a1d7c0d887d90a26071c3b9823700da1c2405381b7002a09e429888cf0bee0e2201bc1bd006d071e29e8543019a09cc025801c806f16c401b41bd89da16c42bb85570fa226343af857d03621f641608513045e0b4c03684c30e12029c0db80150a6606f43d683b7054e0d1422c8493003611e43b986770bf2233a0dec51300da00540db87090b6215dc2ab87d1131a1d7c0d887d904b206a20d8c5b1103506a625983cc833f15741af859a831b053400d416f8406228a0a9c6170cfd05461928578829f184403840478b7a011a09cc057021900160028152821700140854135800a201a098c0050509047e0028138823b001412b411b800a2a5a08cc0050661043600285ea81e7001442740cb800a071a062c00505d5030600285c2813f00143074077800a176201ec005007901c60028626808f00142e0403b92621d3201cc9a306a20c1c21040258a7a15240124033835a1ce2015c033007200ac019c24b048a032c38b82250ea500ae015803306a2046c2b4869510162a7201cc5ab006f06dc139402b805600ce065891c805700ac24885690d2a00c43ef88cb000d00ae0db8a68800b00ac3e4819f007200143dc8321064600dc3d4803b0f8a00cc0a782a306260c2c11e85330f9a163435c865f12860b7c0cd838f02e221f201dc02b031a1f22019c0370f5200e400287b9029e00ec19e834106860b7c32b863d0d62265c4ce8189033608143e682bf041a13ac2a28027006500ee01b87a9029e00e400287b9064200ec4b988270d6e26743e681bd02d2027c159854503c100ee01587c9006e1ea40a78039033608a402382dd0e0a00ec0988209021e04743ad404783360e3c16c403b80561f2400287b907ee0c2201cc02b0f9200ec01c81a8807700dc3d4802b0f9200143dc83f705be0c2432b863d0d62265c4ce87cd0aba00ec3bf82f1040e1c143ad862501660ecc2ca839b0c0a016201dc02b0f9200143dc82df0cae1ac44ce87cd0b5606a201cc34d05b500de01587c9000a0f2a015c071008e0ba417382e5007600e401b85770056155c3734047800a0bea015c0050f720d441908323063e15dc4148128800b011c3e48321064600ac3d48005025205f453582d6800b00ac3d480470f9203040798577000a1c1402387c909260bfa002c321063e001401587a900ee1ef402387c901821c14079857705fa0e2c09a831d058603144d282ff05aa195a079c04700e21f22060c00500561ea403b87bd008e1f24190831f063a0f0404d8847091a03041a7893d06fa1902060c09b07820c4203bc0470f920e9c1ad802b0f52001418f831d00ee026c42383a906f212341f5828f09ba26e203bc0470f920e9c03889e10e1900ae02387c90056215c382402b808e1f241de802b02fa05442bd402b80ee1ef402387c9077a0c8418f80c10eb6029c1c5864305fa1884015848d023d))) (q (q (ReplayFast.packedGroup 6 0x29c0f581e680f31d3c1948747064a1d14181873f00660cd40f38a1b0bbd01d63a78033066a1d3403a874706520ac203ac74d0e9e00cc19a84b104161cfc03a81e70e9e00cc19a857d064a1d140308a45131d01d63a784b100660cd42be83250e8a018431f880b0a521c54037c1470f19018603086f680b7016c3a740618e9e01d425884b50e9a1cfc030875100de0c6400188570e890186030874f00ea116425a84b10e9a120c24681ad09e21ce403c814b066a01ec3a288c309b624cc31681a5122101ee19d80e680f31d34278873f0666221c2ab83b509b6000c3a28825107d01d63a7807500c206b439c807b0ea201f43a286d30782067413385b10e8e01e43a68419005e136c278848f107e0cb4170407d80f61d441fb807d0e9a02c42d8873f11861efc3a38351083226441b5407d87ee1f5203dc5a700dd01e62d885a7110e1d42030c74f00f2018439f40798e9e087c3a2815d00ea000c3a681ad047a1ce203ac74f067615f419a803280df154c45e873f102e1d1451b85790e9a000c19d406d800e1bda02dc5b100650156195805480af0d3402ac1b104f1014e024826d06860102027c39d07320f8c1d7403f8a6214cc26182d2807b05640b1815b13ea00961248049008a2542011c2a508f9001e003817100da00a402480d901ba02cc05580a102d6009400c802f004600d4046867300b6212c24c82a70ad21a4c31e81e509da255c0d1869102fe28cc0e84007841a00f401a800700461244332892f10f20b1c425403d807a07dc0f9823f04960834076403d82be03d40b48270800f01bc0038078804b0924110400780a60d2c03a8057004600fc02d8673007a06dc0da8169032a001c0128243112e015201ec07502ee055402b8023007e19cc4258035007a028404d804e80a701d402b8023007e222407a803500a62984050804502ee212c3398155007901d602b83bf00e901be037807b077e22c203dc06f09661f5c01a8023129a1a54440880909be1d12037c06f00f30834348406f804600d42b3805700de1e9c0d9810480df015c011810114c601bc33980a5006a1a34011406f8f5a212c02bc0ab0122013a029c88b00dd00d60298057006a083442540578ab2008c0178117096a28941e4810710f9014e106867c809f222c07a80e0806b00d4059888b00da03d407480e1076a1f0a01ac057015619f402b80af006a036c06e805300460114129833b078202840278079054e220a029c0450b6205940fa8278809f1f1c02b403580ae02bc15b8023009e00d40a5812101ea035c0af807b02ca217418885a700a61f4400187de80a7008403c404f80ae02ac0ba89e10cf900d602b80af008a00d40248270806b014c03e80eb012e015c057804501560adc0278347006a167a03eca3500f71f2c02b405380ae014c0fc8057015619f419a857880a702ac02983350cf9015e44580f500da03a444580f500da03843e1806d0782015c19d406d82d600a402481fa80af222c07a855901c2246444580f500da156447b815500ad01e643f87d880db169c12981731319015e3f38023056e020c036810900ad01b6106867280bb1f8431d87b480af1ecc28f87d680ab1c1c3d3405384f22984022403d854e126408a88c0804703dc07f816302b2008c02181cb04be083447a824b00b6021c28782268047072c05c401392361bd405382090ada1a4c2fa88cf0e32004c1bf81cd0dea07640eb86c1010601e4039809500f601f40118726802f0e344bd401380aa10640098351002e076c0f188d50c7e18f4349856910160fdc086853a802f106400980170fd1004e0098055046e014c01e8209014e12bc00b86930c7a0c6a029c0530e321c9c0e6891280a71c4c0798772807b1c2437d88050de9005e20c856d0d261ac42c680550c7a06341bf82810d3a197c34a869f0be217d40098057046e08c400b805f00a601741fd83ef007a0e0c29d8139097a0aac30a8070807b07bc23b82ab0c2617f404f84bf0976060c116401387fe01b42b686930d6210642c6805504761064036856d0d2618f400982390d3a197c02f803d0c5e10fc095843d06fe0a0434a80570462005c4a7818f06720c142e44017883218f40c688130bea08e411d801702de11bc23b813e80db082402a81e303b6015c11c823b046210641ff806d0cae196432d863d0d62206441b838b0b1a16242b484bb0a2a11bc155815309f501b61ff841900be10f4036863d0d62231400983870716163401e8357002e18bc0c7846f067215a4182894480db1a4c35285690b1214741158305067218bc361803c80af015411c823b00ae02d403683ff08320d4454386330cae03f205ac4190ada1a4c31e801306fe0a0405a406d80da146205ac6950d3a1ac432f80b480db01b402b40b5816a1632036c83d0e55015e07c806d093e015c07dc9610e4d01b602a823700da03ce15a890e80db03e402a806d01e608bc3b481b7028603ec2b6869d0cbe21141fb84e881f7015411c823b0462106410486bb0e120d4454380fa81f30154118871b00aa08dc118876b0ef21b3c11c823b083220143c18351000a0fdc14980fb150e2502079c06d00aa08dc118822f08321ae435b86450cbe20dc2b6856903c623541c582b90882048c3b4876b0a32201438d406d80aa08dc118822f00da03cc2508569147a1a4a079c58b0ace) (ReplayFast.packedGroup 6 0xac202fc03f035a29c42d884b10afa0ca400084e7131a08f42d7822b0cc6061431e8a4500de1ca202ac1ad14e216c4493801d134e006c0a680cc809706b45388129123100fe01f81ad14e216c40c0403f80e21e4201ac1ad047a29c2014c3f7083220cc21f805f0ec608ac0854021946e00840ec84b1035a29c42d880b1056206dc01a81e7067601b407a81b7009600fc014834905e60b4c18640358b620ac419d81b7016212c401081d9006a09e406f820f11a2010a01ac5b105620cec0db80b1096200840ec81a100860152010c059047a144c02c85b1016200d43ac849305620f041da806300421d8201ac567006901f602983ff121e1c82010c0c30cd6188c331863d05260a9c01083510dca0cec15e84370505012e09d8176807f00fc13c4015817a0054025402d83160cac10a802c80f70fdc273894680f30644038872e80eb02b4072407184560002036c0f504f100ce22c85af0066198a035c4e7000101a629381870a41019e3d289a680c700dc3eb4059835a29c202ac17d0aed014e1fb87ac809f013c38485b1096206dc11e88390562214c1de870b0e06124c4ec84ed008714c4186834900d2010c09d404f80a6013c38840538fca1c2c51d80030e05013e1b285b1047a246425888390562155c03383b6805b0cac02a802d0b3501361fd84e080830fdc2c4403b811602140984033854e18f440989eb0dc900b61b680448057258426d872707ee000c2c4872112161a9435586af096a240c31e86370cbe203c37a89dd0e65009644088fc801b06ac46e40098012003200ac1b500350006000801480470d8c02c400d813a016a005c29d001a002c06a40098f420232002c4fd018a19fa000c9e30002020c3d282250e6d000600280010e6a002401183f70eaa18fc34a856d0ad212bc10386f70e7212341b280050936127c248874d0e7e00bc107865301ea023c05480e100320284056834300821d1c18a895900c5008e004800500561d340118403064d008e019802d0ea20984002802b0e9a002400087350e761b0c38a80250dee0824257803b0b921a54116840107e6202c2ff86010182116c1198023037500960048033004a0014015874d012e005c24d88c30ad208cc34a4049808a05c4054403b8382082402685c8805b0cac0f881bd0e6e009c1128a050e2900ae0198009036e0d3413d802580021cd4002814b028e1bdc38a820908061722004c0090d45008e29c81c3038a148c1b74009800a000439a84d5004600244058695095d008e01980010e6a001410481ad099e15b434a880b09b61d344398023069a01d4461837108061c540a3827a8047139439d84db000a000439a8209004615b434e865f0d2a202c34f85cf0d261ac42fa80c50c06027c0d686c30efa24b41fb829b06aa0aec09a812b026608b408d81570f61008e3a8802309b61d32011c4e50e7601c401984cf036e008c0b381be804700140008735041200cc0db82690ade1a5444085ab004612cc43c873e8047116400280010e6a08242b7869511021a7c2e78693102618f401981b70c2a14b429984ed08f221e40008735000a082439f82a9068204bc484400180461cfc002849f000a0094011873f002a00cc2b4869511020004459874c804b008c39f8015006600943a8824b0abe072c4fa875700d616ac001874c804b009405080230e7e005403e86530d2602dc31e812c804b072c01980250b16008c00a8365000a159c0ff8201049200ac3a3800702c60ee4080804e80570014011873f0d1a058a012c0230e7e00140ac85650d1a1d1a011c03300da0054012874706a200ec019802303961d5c3a8884313c5008e00a80250e8e0d440028023007600cc0ec80a10396097c248802b0ad21d44349863d1109009604380238066008c0448024804700cc1258751000a0124117801506ca0244498874d068601e4029802d0966254c22c8569062a0b740aa8022807700ec03d4091804a00ca044c03304961d44024822f000a24c40dc874c80f701ec043c56503a6194a03dc0870d2a01ec019801d0e9a253400240878e8e021c37b8015101614a44f1403b800a00cc117824b0ea20094000803a803b0d3413a801d04e5021e003803280d701ac139401d8282007203ec901000901ee01980050ad201e424f873e80f31244012c16302b6009203ac34d0351018612f88d303f9016e0b6837a802b26043a240058e9e001400a85a7006500564f1801500c201d409583ff0e9e001402d87510e9a1abc32f882310621cfc51d8746802b01d41ff800500b604dc3a64005802a1d3c03c874d102212c42ab80050e8d005603c874d00ea018405f874f0e8a01ec3a381ad141a204400a87390e6a04a44168259134e08bc0e3407b8e9e01e43a68557074e15d2002c07500c21d3c39d86c3131e15dc002812880f301e439f81ad0e72018405f874f096a01fc2be83bd07621d143a3807b0e2a01d4030873b0d8602ec0718a050e6a009c002875080f701d4030874f0112263a03cc1ad0e72144c03a874f056e000c3a2885303ce221c417875080eb1d3c019833500f215f403a84b50e7d01d63a78033066a01e42be848d00ea01840ae84db08b215e442e855702521cd43a384f10b9a0a9c33688c70cde0cb420988190c320eaa03cc74f06521d1c192874506061cfc03a8033066a018426d80790e6a)) (q (ReplayFast.packedGroup 6 0x3426f87ad00a6010435286ab0d5e18f440986b10c6e197c00787590ab2001c0e5870300c2277411782470f5e228c12e815d04b6058c0648395016e086c092400f8012137c00280410d5e197c35586370d4a1ac4006878f0db200b400b825d001e00a438189df0f3e088c4d387a5010611a4496829913320a6c32e8689006214d4260403182f205ec0234029817e00a402e402d845623e2006c22b0019009e2c8858f082613b413e400d80b2003404688f8803f034c004400d803e00ac006401f91f20024002805909be009c51d807f0e02007c01e8185005a1f44416893b00cd00b602086a50d561abc31e86370cbe277411182c500cd007e004800509e2007c3e8808113d1007e54c8008802f1aac3338a8d001301e41158009002e0d340274017835a18d2004c07904560024006c08703ad0026004802b1275002600284e700121e244c18491093e005c0068209018e06140ee825b0f5e02dc425400d800a002427383f713061e24248849f00821a9400b86b1003e132c14786af0cbe06dc422800d12561c0a006c00d116e08a4339401f8f9e01b445b8209030a07744254017835a0b42004c0790456002447c400d839e075a002c0050001002e3ff84650d8e04c2002c091006601540028057003d001602c8035006200cc00f804b006e01e402a84df001a06143c4805f041212bc11186950d36220440c862b04fe0cdc00b800b066601a4290813707f600b400240178dc6022c365400d80b2012c01b807909be00cc02a801f0f1200342b486950446220440c82b508d600b42328947066e244c22e807d0dc61a44039811c801b007c02c804b006e01543c4806f002e1a44024827100860812005c5710d2a01ec273869b0c56003440c8337110200b40058071009a027c093806900ed01c64a3843b001500d600f803300b200d4047405f8f12241c3844035806e017c025403380b208ac02580350446269c019804303a9012e03881b5008a012c03a82748123016401b81b7045601c6139827b00e2012a047c1e100f1022627387ee802f005c068405f8922015e27383ff128d002e2b8869510320cdc440869f0b9e251c235846507f6116c0a7800a80ab126c03c401f80b2015402b808900be09d41398141003d015e04480010456016402b804500aa005413b408980b20154044804a8077220424d84db046600ec231408d866a082a027c1b7009d0046008899f0bc900fe24a84f112ee1a5c5034031807e00c200cc26b00d60062045c02b0f4902260a68a02810f088c15a404f802a09ea025c04f00960062042c223045600ac03340138206004a03ac13d002501c60a2801280df050c009406d8126004a035c0ef0025018e078801280bf16743f3405786da1f9a02ac32b0fcd013e12787e6809709343f34043848a1f9a01fc24b0fcd00de2d587e6806b169c3f340338b061f9a008c011019d00c60e5825e805f1f44053875e805b116c26b846480570274009402780020086111822b10e9005e04c8012802b051c009c0fb00561b0400b89270e32009c37a80210e6200b400a801300021e8c390815b005e05dc1378048802f249c38c80270dea0084398802d002a004c289816101ea1b04047816904e209141dd80010f46005c3904027924e1c64013802d00421cc40d6820900621c6a013c027000100c60328716804f008439880130ada1a5440c84e311021afc4dd858907e6126c2358465053604c403986c0803b0da43db4013805600b4397816700421cc40db80130e66043c2d581bf061a14c42678033004e0d141a188e30f11004e0108731006a1c5c0098729003a1bd4018814b07261b0404780748063007437a80210e6200d438b80130e5200b4018872f02ce01ac3c4849f02921c8200ec0350e2e00843988209003a01ac4c1401d8e5e0d3401a871700421cc425786930d6206dc0168167007e14c400e83410e3200dc390403f89da065c2c7822f00ad00761a68531068a006c00e403780421cc425786951032220434986b10bea0824009802d00621cbc0b3871d054207044e1823508ae19ec1a98293129209540cc4035805a01940884033832609442c0879480630084398818b03121ccc0098728805b00ac000803100d600b4010873109221e240a5822300661c64397834d019900ce278856912621a6c117862b138209c2018c0210e6201ac37a80310e2e0824400403180661c6411f806b00421cc424887890ad2007434a80310e5d00ce010873100d600b435f849108b215a434986950d62220440c81c908c616244a4829b06ce0fcc33d80cb042213d42c7402d80421cc4399802d07ee00042738491128d00b619581f102210086010802b835a1c6a010c021066a079c004872f0042000426f802b066a082c390802d0aae1ca42e6866f110216bc07d402d80121cbc26f833502a21c9c2d78663102617341e88728805700243978021066a082c390849d124e1c6439981290b060914016819f02a21ca4393800109be00ca010c00900561cba004c1ad14e20024010804b009e0152004c1ad14e2018c01b806d07d6002402f806d07fe06b453885b100c600dc429803f006a124c02582b70e522764276806f09622834021406f835a06dc538406d8002139c01a803f04821622031c03500be00fc1fb800109ce19a202fc1ad14e2017c01b85b1064a) (q (ReplayFast.packedGroup 4 0x8402c80050012144c26f800300aa008c130800b0f5a1c24003803d0ebe082411582230ad625e400a87730d261a7c34d83eb039a1ac42e7862b001e003401780110106004e00980630d21003600a815b071e06240cd802700522652005c0050012144c26f800300aa008c130800d0db21c0c115894d128e0054349869f0d2a1a6c1f984010446007c2fa86b10b9e2204315803b0ede0074007829b00ca002c3ac400d84c2001400480030a26015426f822b002a007c01e8185128e15a41f984010d261a7c34a869b0bea1ac42e788810c560074007823305360034005c2090022028c005400d80060014004851300aa08ac1118015003e15a434a84df128e220400e869b0c56003c40586930d621aec37d81cd001a1c2c00d8271036a01140d7806b0406006200dc22f003626fc2c880510071003600180090a2601540068568805306d402281af070227bc00c401f800a0024001801f0d62228c1178271034a00fa011c7890a31005e4a3856907d61a5411588810056261402d400f80120014001851300aa003a006c69511021a4c3588009000a000c289805509be119422b800c801f13cc0d3400d871e008c10c40078112000e016800500b20024001833503ce007c35888a3045e06f2001c0850012001c0018112800f0024002802d00b2) (ReplayFast.packedGroup 1 0x400485130006015426f801700b2001400480030a26015426f80230446251c2b483eb0d2a08ac01280150ee624ec0094005810a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h50 h58 h59 h61 h62 h64 h82 h84 h90 h92 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1391 u92 92),(R u62 Z2346 62),Z3602⟩,⟨Z436,(R u37 (R u1 Z1672 1) 37),Z2641,Z3826⟩,⟨(R Z699 u94 94),(R u37 Z1906 37),Z2834,Z3947⟩,⟨(R u30 Z1091 30),Z2181,(R u121 Z3143 121),Z4069⟩⟩,⟨⟨Z141,(R u30 Z1508 30),Z2401,Z3656⟩,⟨Z493,(R (R Z1761 u66 66) u114 114),Z2664,Z3866⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),Z3968⟩,⟨(R u71 Z1175 71),Z2222,Z3263,Z4094⟩⟩,⟨⟨(R u71 Z320 71),Z1581,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨Z547,(R Z1842 u44 44),(R Z2722 u61 61),Z3898⟩,⟨Z794,Z2054,(R u121 Z2937 121),(R Z4006 u86 86)⟩,⟨(R u57 Z1248 57),Z2265,Z3323,Z4119⟩⟩,⟨⟨(R u7 Z344 7),Z1606,(R u50 Z2544 50),Z3763⟩,⟨(R Z593 u92 92),Z1869,(R u62 Z2767 62),Z3920⟩,⟨(R u84 Z950 84),(R u121 Z2102 121),(R u121 Z3039 121),Z4042⟩,⟨Z1346,(R u101 Z2311 101),Z3417,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1404,Z2362,Z3610⟩,⟨Z453,(R u101 (R u65 Z1698 65) 101),Z2645,Z3830⟩,⟨Z705,(R u37 Z1913 37),Z2843,Z3951⟩,⟨(R u7 Z1146 7),(R (R Z2194 u44 44) u59 59),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4074⟩⟩,⟨⟨(R u84 Z184 84),(R u62 (R u30 Z1516 30) 62),Z2415,Z3666⟩,⟨Z520,Z1787,Z2681,Z3875⟩,⟨Z770,(R u101 (R u71 Z1999 71) 101),Z2894,Z3972⟩,⟨Z1197,Z2253,Z3298,Z4103⟩⟩,⟨⟨(R u71 Z328 71),Z1585,Z2479,Z3733⟩,⟨Z554,Z1846,(R u101 Z2742 101),Z3906⟩,⟨Z801,Z2059,(R u121 Z2941 121),(R Z4010 u86 86)⟩,⟨(R u57 Z1254 57),Z2269,Z3331,Z4126⟩⟩,⟨⟨(R u71 Z367 71),Z1623,(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3780⟩,⟨(R Z597 u92 92),(R u37 Z1880 37),(R u62 Z2773 62),Z3924⟩,⟨(R u84 (R u82 Z997 82) 84),Z2135,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4049⟩,⟨Z1353,Z2325,Z3446,Z4152⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 Z1448 30),Z2373,Z3635⟩,⟨Z470,(R u50 Z1724 50),(R u50 Z2649 50),Z3854⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),Z2858,Z3956⟩,⟨(R u71 Z1161 71),Z2201,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4080⟩⟩,⟨⟨(R Z189 u66 66),Z1560,Z2432,Z3696⟩,⟨Z526,Z1813,(R u84 Z2691 84),Z3880⟩,⟨Z775,Z2025,Z2910,Z3977⟩,⟨(R u84 Z1215 84),Z2257,Z3308,Z4107⟩⟩,⟨⟨Z334,Z1592,Z2485,Z3754⟩,⟨(R Z570 u44 44),Z1853,(R u50 Z2754 50),Z3910⟩,⟨Z808,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122),(R Z4016 u86 86)⟩,⟨(R u121 Z1274 121),Z2273,Z3351,Z4132⟩⟩,⟨⟨Z386,(R (R Z1653 u92 92) u94 94),Z2604,Z3787⟩,⟨Z631,(R u101 Z1891 101),Z2811,Z3934⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2143 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4055⟩,⟨(R Z1366 u59 59),Z2333,Z3534,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1497 u94 94),Z2388,Z3651⟩,⟨Z479,(R u50 Z1729 50),Z2655,Z3861⟩,⟨(R u71 Z740 71),(R u101 Z1940 101),Z2863,Z3964⟩,⟨(R u71 Z1169 71),Z2218,Z3259,Z4086⟩⟩,⟨⟨(R u7 Z315 7),Z1571,Z2439,Z3712⟩,⟨Z540,Z1824,Z2700,Z3885⟩,⟨Z779,Z2034,(R u57 Z2928 57),(R Z4002 u86 86)⟩,⟨(R u84 Z1227 84),Z2261,(R Z3314 u126 126),Z4114⟩⟩,⟨⟨(R u7 Z340 7),Z1598,(R u57 (R u50 Z2490 50) 57),Z3759⟩,⟨Z574,Z1865,(R u62 Z2762 62),Z3915⟩,⟨Z932,(R u57 Z2080 57),(R u121 Z3029 121),Z4038⟩,⟨Z1341,(R u37 Z2278 37),Z3384,Z4139⟩⟩,⟨⟨(R u65 Z415 65),(R Z1657 u92 92),(R Z2615 u59 59),Z3801⟩,⟨(R u30 Z655 30),(R u101 Z1898 101),Z2824,Z3943⟩,⟨Z1027,(R Z2167 u122 122),(R (R Z3101 u92 92) u122 122),Z4065⟩,⟨Z1386,Z2342,Z3579,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),(R u62 Z2348 62),Z3603⟩,⟨Z440,(R u37 (R u1 Z1677 1) 37),Z2642,Z3827⟩,⟨(R Z701 u94 94),(R u37 Z1907 37),Z2837,Z3948⟩,⟨(R Z1099 u18 18),Z2185,(R u121 Z3144 121),Z4070⟩⟩,⟨⟨Z156,(R u62 (R u30 Z1509 30) 62),Z2404,Z3658⟩,⟨Z496,(R (R Z1763 u66 66) u114 114),Z2678,Z3868⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3969⟩,⟨Z1177,Z2250,Z3295,Z4096⟩⟩,⟨⟨(R u71 Z321 71),Z1582,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z549,(R Z1843 u44 44),(R u101 Z2729 101),(R Z3901 u86 86)⟩,⟨Z796,Z2056,(R u121 Z2938 121),(R Z4007 u86 86)⟩,⟨(R u57 Z1250 57),Z2266,Z3324,Z4123⟩⟩,⟨⟨(R u71 Z361 71),(R u30 Z1609 30),(R (R u50 Z2562 50) u58 58),Z3775⟩,⟨Z594,Z1870,(R u62 Z2768 62),Z3921⟩,⟨(R u84 Z952 84),(R u121 Z2106 121),(R u121 Z3040 121),Z4043⟩,⟨Z1347,(R u101 Z2313 101),Z3433,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1413,Z2366,Z3613⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),Z2646,Z3831⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z2850,Z3952⟩,⟨(R u7 Z1148 7),(R (R Z2195 u44 44) u59 59),Z3211,Z4075⟩⟩,⟨⟨Z185,(R u62 (R u30 Z1520 30) 62),Z2418,Z3668⟩,⟨Z522,Z1788,(R u84 Z2682 84),Z3876⟩,⟨Z771,(R u101 (R u71 Z2000 71) 101),Z2906,Z3973⟩,⟨Z1198,Z2254,Z3299,Z4104⟩⟩,⟨⟨(R u71 Z331 71),Z1586,Z2480,Z3735⟩,⟨Z558,Z1848,(R u101 Z2745 101),Z3907⟩,⟨Z803,Z2060,(R u121 Z2942 121),(R Z4012 u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2270,Z3333,Z4127⟩⟩,⟨⟨(R u71 Z368 71),Z1641,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3782⟩,⟨(R Z598 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3926⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2138 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4050⟩,⟨(R Z1363 u59 59),Z2329,Z3469,Z4158⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1494 u94 94),Z2382,Z3644⟩,⟨(R u90 Z472 90),(R u50 Z1726 50),(R u50 Z2650 50),Z3858⟩,⟨(R u71 Z733 71),(R u101 Z1937 101),Z2859,Z3959⟩,⟨(R u71 Z1163 71),Z2203,Z3246,Z4082⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1562,Z2434,Z3707⟩,⟨Z529,Z1814,(R u84 Z2692 84),Z3881⟩,⟨Z776,Z2028,Z2911,Z3979⟩,⟨Z1217,Z2258,Z3309,Z4110⟩⟩,⟨⟨(R u7 Z336 7),Z1594,Z2486,Z3756⟩,⟨(R Z571 u44 44),Z1858,(R u62 Z2755 62),Z3912⟩,⟨(R u1 Z827 1),(R u57 Z2070 57),(R u121 Z3026 121),Z4034⟩,⟨(R u121 Z1277 121),Z2274,Z3352,Z4133⟩⟩,⟨⟨Z387,(R (R Z1654 u92 92) u94 94),Z2606,Z3789⟩,⟨(R Z647 u69 69),(R u101 Z1892 101),Z2815,Z3938⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2156,Z3095,Z4056⟩,⟨Z1378,(R u62 Z2335 62),Z3548,Z1378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1498 u94 94),Z2389,Z3652⟩,⟨(R u90 Z482 90),(R u50 Z1732 50),(R u50 Z2658 50),Z3862⟩,⟨(R u71 Z746 71),Z1958,Z2869,Z3965⟩,⟨(R u71 Z1171 71),Z2219,Z3260,Z4087⟩⟩,⟨⟨(R u7 Z316 7),Z1572,Z2450,Z3713⟩,⟨Z541,Z1831,(R u37 Z2703 37),Z3895⟩,⟨Z782,Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4003 u86 86)⟩,⟨Z1228,Z2262,Z3319,Z4115⟩⟩,⟨⟨(R u7 Z341 7),Z1600,(R u57 (R u50 Z2493 50) 57),Z3760⟩,⟨Z579,Z1866,(R u62 (R u50 Z2764 50) 62),Z3916⟩,⟨Z935,(R u121 Z2093 121),(R u121 Z3036 121),Z4039⟩,⟨Z1342,(R Z2299 u61 61),Z3385,Z4140⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1658 u92 92) u94 94),(R Z2616 u59 59),Z3820⟩,⟨(R u30 Z664 30),(R u101 Z1899 101),Z2829,Z3944⟩,⟨Z1030,(R Z2168 u122 122),(R (R Z3102 u92 92) u122 122),Z4066⟩,⟨(R Z1388 u92 92),(R u62 Z2343 62),Z3585,(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1400,Z2356,Z3604⟩,⟨Z444,(R u37 (R u1 Z1678 1) 37),Z2643,Z3828⟩,⟨(R Z702 u94 94),(R u37 Z1908 37),Z2839,Z3949⟩,⟨(R u7 Z1137 7),(R (R Z2191 u44 44) u59 59),(R u121 Z3149 121),Z4071⟩⟩,⟨⟨Z159,(R u62 (R u30 Z1510 30) 62),Z2412,Z3663⟩,⟨Z499,Z1765,Z2679,Z3873⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64),Z3970⟩,⟨Z1182,Z2251,Z3296,Z4098⟩⟩,⟨⟨(R u71 Z322 71),Z1583,Z2469,Z3722⟩,⟨Z551,(R Z1844 u44 44),(R u101 Z2738 101),(R Z3902 u86 86)⟩,⟨Z798,Z2057,(R u121 Z2939 121),(R Z4008 u86 86)⟩,⟨(R u57 Z1251 57),Z2267,Z3327,Z4124⟩⟩,⟨⟨(R u71 Z364 71),Z1611,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3776⟩,⟨(R Z595 u92 92),(R u37 Z1873 37),(R u62 (R u50 Z2770 50) 62),Z3922⟩,⟨Z961,Z2117,(R u121 Z3041 121),Z4045⟩,⟨Z1349,(R u101 Z2317 101),Z3437,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1416 u20 20) u26 26),Z2368,Z3620⟩,⟨(R Z465 u26 26),(R u101 (R u65 Z1704 65) 101),Z2647,Z3833⟩,⟨(R u7 Z714 7),(R u101 Z1934 101),Z2855,Z3953⟩,⟨(R u7 Z1149 7),Z2197,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4078⟩⟩,⟨⟨(R u84 Z186 84),(R u30 (R Z1521 u26 26) 30),Z2420,Z3670⟩,⟨Z523,Z1791,(R u84 Z2683 84),Z3877⟩,⟨Z773,Z2011,Z2907,Z3975⟩,⟨(R Z1207 u20 20),Z2255,Z3300,Z4105⟩⟩,⟨⟨(R u71 Z332 71),Z1588,Z2482,Z3752⟩,⟨Z560,Z1849,(R u101 Z2746 101),Z3908⟩,⟨Z804,Z2061,(R u121 Z2943 121),(R Z4013 u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2271,Z3337,Z4130⟩⟩,⟨⟨(R u71 Z369 71),Z1642,Z2594,Z3784⟩,⟨(R Z620 u5 5),(R u101 Z1889 101),Z2806,Z3930⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4052⟩,⟨(R Z1364 u59 59),Z2330,Z3475,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1495 u94 94),Z2383,Z3645⟩,⟨(R u90 Z476 90),Z1727,Z2652,Z3859⟩,⟨(R u71 Z736 71),(R u101 Z1938 101),Z2860,(R Z3961 u86 86)⟩,⟨(R u71 Z1165 71),Z2205,Z3247,Z4083⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1565,Z2435,Z3708⟩,⟨Z531,Z1817,(R u84 Z2693 84),Z3882⟩,⟨Z777,Z2029,(R u57 Z2926 57),(R Z4000 u86 86)⟩,⟨(R u84 Z1225 84),Z2259,Z3310,Z4111⟩⟩,⟨⟨(R u7 Z338 7),Z1595,Z2487,Z3757⟩,⟨(R Z572 u44 44),Z1861,(R u62 (R u50 Z2758 50) 62),Z3913⟩,⟨Z917,(R u57 Z2074 57),(R u121 Z3027 121),Z4035⟩,⟨(R u121 Z1280 121),Z2275,Z3359,Z4135⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z1655 u92 92) u94 94),Z2610,Z3791⟩,⟨(R Z651 u69 69),(R u101 Z1895 101),Z2817,Z3939⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2164 u122 122),(R Z3099 u122 122),Z4061⟩,⟨Z1384,Z2340,Z3572,Z1384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1499,Z2392,Z3653⟩,⟨(R u90 Z485 90),Z1734,(R u50 Z2659 50),Z3863⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z2871,Z3966⟩,⟨(R u71 Z1172 71),Z2220,Z3261,Z4088⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1577,(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨Z543,(R Z1839 u44 44),(R u37 Z2712 37),Z3896⟩,⟨Z787,Z2049,(R u121 Z2935 121),(R Z4004 u86 86)⟩,⟨(R Z1232 u86 86),Z2263,Z3321,Z4116⟩⟩,⟨⟨(R u7 Z342 7),Z1603,(R u57 (R u50 Z2497 50) 57),Z3761⟩,⟨Z581,Z1867,(R u50 Z2765 50),Z3918⟩,⟨(R Z940 u20 20),(R u121 Z2096 121),(R u121 Z3037 121),Z4040⟩,⟨Z1343,(R u101 Z2304 101),Z3386,Z4142⟩⟩,⟨⟨(R u65 Z422 65),Z1659,(R Z2618 u59 59),Z3823⟩,⟨(R u30 Z668 30),(R u101 Z1901 101),Z2832,Z3945⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z2169 u122 122),(R (R Z3104 u92 92) u122 122),Z4067⟩,⟨(R Z1389 u92 92),Z2344,Z3599,(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1401,Z2359,Z3609⟩,⟨Z447,(R u101 (R u65 Z1692 65) 101),Z2644,Z3829⟩,⟨(R Z704 u94 94),(R u37 Z1910 37),Z2841,Z3950⟩,⟨(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),(R Z3155 u126 126),Z4072⟩⟩,⟨⟨(R Z164 u20 20),(R u62 (R u30 Z1515 30) 62),Z2414,Z3665⟩,⟨Z503,Z1773,(R u84 Z2680 84),Z3874⟩,⟨Z765,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64),Z3971⟩,⟨Z1186,Z2252,Z3297,Z4102⟩⟩,⟨⟨(R u71 Z327 71),Z1584,Z2471,Z3724⟩,⟨Z552,Z1845,(R u101 Z2740 101),Z3905⟩,⟨Z800,Z2058,(R u121 Z2940 121),(R Z4009 u86 86)⟩,⟨(R u57 Z1253 57),Z2268,Z3328,Z4125⟩⟩,⟨⟨(R u71 Z365 71),(R u30 Z1617 30),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3778⟩,⟨(R Z596 u92 92),(R u37 Z1879 37),(R u62 (R u50 Z2771 50) 62),Z3923⟩,⟨(R Z969 u81 81),Z2122,Z3052,Z4046⟩,⟨Z1352,(R u101 Z2322 101),Z3439,Z4149⟩⟩⟩,⟨⟨⟨Z88,Z1447,Z2370,Z3633⟩,⟨(R u90 Z469 90),Z1712,(R u50 Z2648 50),Z3835⟩,⟨(R u7 Z722 7),(R u101 Z1935 101),Z2856,Z3955⟩,⟨(R u71 Z1158 71),Z2200,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u84 Z187 84),Z1553,Z2430,Z3689⟩,⟨Z525,Z1799,Z2690,Z3878⟩,⟨Z774,Z2022,Z2908,Z3976⟩,⟨(R u84 Z1213 84),Z2256,Z3307,Z4106⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1589,Z2484,Z3753⟩,⟨(R Z569 u44 44),Z1852,Z2753,Z3909⟩,⟨Z806,Z2064,(R u121 Z2944 121),(R Z4014 u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2272,Z3339,Z4131⟩⟩,⟨⟨(R u71 Z370 71),Z1652,Z2600,Z3786⟩,⟨Z628,(R u101 Z1890 101),Z2808,Z3932⟩,⟨(R u84 Z1002 84),(R (R Z2141 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4053⟩,⟨(R Z1365 u59 59),(R u62 Z2332 62),Z3505,Z4164⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1496 u94 94),Z2385,Z3649⟩,⟨(R u90 Z478 90),(R u50 Z1728 50),Z2653,Z3860⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),Z2862,Z3963⟩,⟨(R u71 Z1167 71),Z2217,Z3258,Z4084⟩⟩,⟨⟨(R u7 Z306 7),Z1566,Z2437,Z3710⟩,⟨Z535,Z1818,(R Z2694 u114 114),Z3883⟩,⟨Z778,Z2031,(R u57 Z2927 57),(R Z4001 u86 86)⟩,⟨(R u84 Z1226 84),Z2260,(R Z3311 u126 126),Z4113⟩⟩,⟨⟨(R u7 Z339 7),Z1597,Z2488,Z3758⟩,⟨Z573,Z1862,(R u50 Z2760 50),Z3914⟩,⟨Z928,(R u57 Z2076 57),(R u121 Z3028 121),Z4037⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2276,Z3382,Z4136⟩⟩,⟨⟨(R u1 Z396 1),(R Z1656 u94 94),Z2613,Z3792⟩,⟨Z652,(R u101 Z1896 101),Z2819,(R Z3941 u86 86)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2166 u122 122),(R (R Z3100 u92 92) u122 122),Z4064⟩,⟨Z1385,(R u62 Z2341 62),Z3575,Z1385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u62 (R u30 Z1504 30) 62),Z2394,Z3654⟩,⟨(R Z488 u66 66),Z1749,(R u50 Z2661 50),Z3864⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z2875,Z3967⟩,⟨(R u71 Z1174 71),Z2221,Z3262,Z4090⟩⟩,⟨⟨(R u71 Z319 71),Z1580,(R (R Z2458 u44 44) u64 64),Z3718⟩,⟨Z546,(R Z1840 u44 44),(R u37 Z2716 37),Z3897⟩,⟨Z790,Z2051,(R u121 Z2936 121),(R Z4005 u86 86)⟩,⟨Z1235,Z2264,Z3322,Z4117⟩⟩,⟨⟨(R u7 Z343 7),Z1605,(R u121 Z2525 121),Z3762⟩,⟨Z590,Z1868,(R u50 Z2766 50),Z3919⟩,⟨(R u84 Z948 84),(R u121 Z2100 121),(R u121 Z3038 121),Z4041⟩,⟨Z1344,(R u101 Z2307 101),Z3390,Z4143⟩⟩,⟨⟨(R u65 Z428 65),(R u37 (R u1 Z1666 1) 37),Z2632,Z3824⟩,⟨(R u30 Z671 30),(R u101 (R Z1904 u69 69) 101),Z2833,Z3946⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2170,(R u121 Z3142 121),Z4068⟩,⟨(R Z1390 u92 92),(R u62 Z2345 62),Z3601,(R Z1390 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
