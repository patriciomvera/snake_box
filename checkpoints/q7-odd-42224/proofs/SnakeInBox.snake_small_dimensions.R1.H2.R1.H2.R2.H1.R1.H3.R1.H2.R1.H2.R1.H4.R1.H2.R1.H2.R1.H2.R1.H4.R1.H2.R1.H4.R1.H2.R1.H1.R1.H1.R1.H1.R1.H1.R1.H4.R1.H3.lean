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
private def s2179199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 15704899755) (lf 186923151433748) (lf 208914457788476)) (node (node (lf 14026940557) (lf 136352864600136) (lf 14026940557) (lf 14026940557)) (lf 1107989974220161190) (lf 6510321741) (lf 3178785)) (node (lf 10330320810210796666888) (lf 869299194305052832) (lf 1892455) (lf 3342687)) (node (lf 12819095703) (lf 1925327) (lf 140203907735787) (lf 1695879))) (node (node (node (lf 581639) (lf 13423296584) (lf 581639) (lf 581639)) (lf 7449468967) (lf 1540282755446259734) (lf 141304358772929)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575917) (lf 995415378645057692) (lf 3522871)) (node (lf 1269787) (lf 5704851525) (lf 9076870068535266164902) (lf 3506535)) (node (lf 53330676293649) (lf 14832771277) (lf 13577312605488510795824) (lf 10200907800))) (node (node (node (lf 42334217805837) (lf 117660629778496) (lf 42334217805837) (lf 42334217805837)) (lf 11216124826914795126800) (lf 123709622509769) (lf 3416479)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 140200686117051) (lf 53332689952801) (lf 3227975)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 136904835915977) (lf 3473785)) (node (lf 123708011454617) (lf 1827023) (lf 2023635) (lf 10469343260))) (node (node (node (lf 1433735) (lf 15033983072) (lf 1433735) (lf 1433735)) (lf 1548437) (lf 9150593986187843240136) (lf 3293455)) (node (lf 100615985504407) (lf 1581121) (lf 123709890896033) (lf 3375445)) (node (lf 1302559) (lf 119310502109321) (lf 925805) (lf 10470088732)) (node (lf 15503581351) (lf 132506252353737) (lf 2039929) (lf 12214255660)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 11068532865974057410602) (lf 121510599237829) (lf 140204310257855)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 9076653868811560468630) (lf 6241820701) (lf 3326247)) (node (lf 10330428900450345582600) (lf 1153027620231053472) (lf 1612349146718330918) (lf 3473761)) (node (lf 35736342749213) (lf 1053962173398220994) (lf 140203773485287) (lf 14362402902))) (node (node (node (lf 1630343) (lf 14362820694) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 122610110881943) (lf 141303419248833)) (node (node (lf 15944596496389) (lf 17047388244) (lf 15944596496389) (lf 15944596496389)) (lf 106115557187741) (lf 1576312102153994270) (lf 3326271)) (node (lf 102814874558611) (lf 97926090784102505085681668) (lf 8121032807) (lf 3375473)) (node (lf 123705863954589) (lf 15906480325) (lf 141303419363537) (lf 10201096216))) (node (node (node (lf 13691388045) (lf 136352327729216) (lf 13691388045) (lf 13691388045)) (lf 12953460881) (lf 119311441666201) (lf 3547567)) (node (lf 1237015) (lf 140200686117039) (lf 1585320401457348640) (lf 3457353)) (node (lf 103914386186381) (lf 57729796874309) (lf 16712081641) (lf 3219847)) (node (lf 8265006124671624773784) (lf 62127843418185) (lf 1728691) (lf 10469531676))) (node (node (node (lf 927837191354318982) (lf 16107724912) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772698647) (lf 9150593986187843141784) (lf 3277077)) (node (lf 118209782145171) (lf 35738356162593) (lf 9445746397716005191840) (lf 3490133)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 7584194605) (lf 12214919222)) (node (lf 1450151) (lf 8855446076609906966728) (lf 206716307046456) (lf 1597484)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 3288719403) (lf 990910679573217428) (lf 1153061708849987774)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 66524816023577) (lf 123709890977949) (lf 3440941)) (node (lf 88520954912905) (lf 581699) (lf 131407143526599) (lf 3375461)) (node (lf 35736342732825) (lf 7315529805) (lf 9372026984762365821102) (lf 15436144742))) (node (node (node (lf 9740205138888510980100) (lf 16644522104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452263) (lf 9076798002144061571222) (lf 1157561459784024256)) (node (node (lf 10182981046450943836164) (lf 17047404630) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564735) (lf 140202833862815) (lf 3440961)) (node (lf 120409073868947) (lf 1630279) (lf 66527500755017) (lf 3482023)) (node (lf 88521223381137) (lf 15906480269) (lf 141303419117745) (lf 13892780056))) (node (node (node (lf 253959) (lf 1695811) (lf 253959) (lf 253959)) (lf 1080969475564880016) (lf 123709622493337) (lf 3326217)) (node (lf 47830836387863) (lf 140200551866551) (lf 123710025212121) (lf 3195211)) (node (lf 121508719730837) (lf 12101532526851584983048) (lf 16040960235) (lf 3441021)) (node (lf 2886000675) (lf 62127843385361) (lf 16712130775) (lf 13892812828))) (node (node (node (lf 3288473609) (lf 2080963) (lf 3288473609) (lf 3288473609)) (lf 1396146674501730326) (lf 14832853147) (lf 3408153)) (node (lf 7896026205551489900678) (lf 11806208975238779568176) (lf 15772475619) (lf 3424599)) (node (lf 6375858207) (lf 8560262142083443753096) (lf 7315497005) (lf 12886007872)) (node (lf 15637815463) (lf 14430150867) (lf 141303956185305) (lf 14227767340)))) (node (node (node (node (lf 1105927) (lf 17047142454) (lf 1105927) (lf 1105927)) (lf 3154468903) (lf 1761367) (lf 141304358969569)) (node (node (lf 14161191059) (lf 16644694136) (lf 14161191059) (lf 14161191059)) (lf 846779546229620890) (lf 123709890863261) (lf 3359031)) (node (lf 972865490711134356) (lf 1859779) (lf 9076870068535266394310) (lf 3506533)) (node (lf 53330676293661) (lf 5167947789) (lf 62129856913489) (lf 16644104312))) (node (node (node (lf 13490135177) (lf 109964048269376) (lf 13490135177) (lf 13490135177)) (lf 62126769446959) (lf 123709622509781) (lf 3252619)) (node (node (lf 10537312403) (lf 17047486560) (lf 10537312403) (lf 10537312403)) (lf 1432179319744348190) (lf 9371954918371161129118) (lf 3547567)) (node (lf 1286173) (lf 127008023060679) (lf 66528037642313) (lf 3375481)) (node (lf 123705863938193) (lf 778319) (lf 9445818464107209818288) (lf 126454038577176))) (node (node (node (lf 1187975) (lf 14228676692) (lf 1187975) (lf 1187975)) (lf 12550856883) (lf 136904298930377) (lf 3162383)) (node (lf 84023517546408279781031942) (lf 140200551833759) (lf 123710025113761) (lf 3342667)) (node (lf 8117414157133615939732) (lf 119311039013063) (lf 16040943787) (lf 3383707)) (node (lf 56628540203047) (lf 101553901350691461298487312) (lf 17114783927) (lf 126454307012636))) (node (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (lf 105015642742935) (lf 999920078253867162) (lf 3522841)) (node (lf 13745439023113) (lf 141300197744829) (lf 23891640424) (lf 3277149)) (node (lf 14966595743) (lf 1679555) (lf 1957999) (lf 13422362631)) (node (lf 127555161342088) (lf 14430134419) (lf 136905708339416) (lf 16107044908))))) (node (node (node (node (node (lf 286739) (lf 12214362166) (lf 286739) (lf 286739)) (lf 128655344124075) (lf 186922681532436) (lf 141304358887647)) (node (node (lf 10805715081) (lf 17047289928) (lf 10805715081) (lf 10805715081)) (lf 1107989974220161174) (lf 6510321693) (lf 3359011)) (node (lf 10330428900450345598996) (lf 1153027620231151792) (lf 57731273252903) (lf 3375457)) (node (lf 14966579351) (lf 1794243) (lf 140203907735783) (lf 14227767303))) (node (node (node (lf 1122439) (lf 1523791) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 4362575901) (lf 1826911) (lf 3211583)) (node (lf 155033153003538) (lf 4899512325) (lf 9076870067985174806694) (lf 3211631)) (node (lf 87046200935750735069642768) (lf 15906513101) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953460911) (lf 136904298930391) (lf 3449251)) (node (node (lf 14295441557) (lf 17047617648) (lf 14295441557) (lf 14295441557)) (lf 106115691372719) (lf 53332555735073) (lf 3375433)) (node (lf 85837127663781805736230924) (lf 40136939708425) (lf 16712016103) (lf 3506553)) (node (lf 123708011454609) (lf 1958095) (lf 2023603) (lf 100066027552796))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 12617924756) (lf 8265118743802991411352) (lf 3326223)) (node (lf 118208171548823) (lf 35738356260913) (lf 141302345474209) (lf 3391829)) (node (lf 2214846487) (lf 128107668971721) (lf 7584194637) (lf 360455)) (node (lf 15503646887) (lf 123709085524113) (lf 25233924200) (lf 1523756)))) (node (node (node (node (lf 13020315782) (lf 13893025846) (lf 13020315782) (lf 13020315782)) (lf 90673421238059478307651596) (lf 121510599237781) (lf 140203773386943)) (node (node (lf 14027202705) (lf 15033172047) (lf 14027202705) (lf 14027202705)) (lf 35737953558553) (lf 6241755165) (lf 3309867)) (node (lf 88520954929301) (lf 1153027620096835744) (lf 1612345848116068390) (lf 3490145)) (node (lf 35736342749209) (lf 1679437) (lf 140203773485231) (lf 15033171975))) (node (node (node (lf 1122313) (lf 15033909344) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 119311441649815) (lf 1157564758855909600)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 12685107357) (lf 140202833862875) (lf 3350935)) (node (lf 120407060603027) (lf 117111747322053) (lf 7047274569) (lf 3408241)) (node (lf 106113677910169) (lf 13758931085) (lf 141303419363505) (lf 13087473688))) (node (node (node (lf 13691486349) (lf 17047224384) (lf 13691486349) (lf 13691486349)) (lf 16174817457) (lf 136903762043033) (lf 3383707)) (node (lf 30238247673875) (lf 140200686117023) (lf 12986944728738600452128) (lf 3490121)) (node (lf 121508719730843) (lf 44535120437257) (lf 16175145161) (lf 3375485)) (node (lf 8265006124671624773776) (lf 62128917192781) (lf 135255098540210) (lf 13087506460))) (node (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 34638307581975) (lf 9150593986187708924056) (lf 3211543)) (node (lf 118209782210711) (lf 35738222010417) (lf 9445746397716005126304) (lf 3539285)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 893005) (lf 1523719)) (node (lf 1368201) (lf 8265082710607389065360) (lf 206716307046456) (lf 13422362668)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 972894631594852500) (lf 1153061708313116862)) (node (node (lf 1812127763) (lf 16107044943) (lf 1812127763) (lf 1812127763)) (lf 855787295844221098) (lf 121510733455517) (lf 3457325)) (node (lf 119307817394313) (lf 1614019) (lf 127008828350631) (lf 3391845)) (node (lf 53328528777241) (lf 5436448781) (lf 9372022478413690945710) (lf 16107044871))) (node (node (node (lf 10268844169) (lf 2080954) (lf 10268844169) (lf 10268844169)) (lf 16040583343) (lf 9076770979996205891734) (lf 3187075)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 35738356211759) (lf 140202699612375) (lf 3473729)) (node (lf 981871590655615122) (lf 56630687899719) (lf 8121098345) (lf 3506545)) (node (lf 106113677893785) (lf 1695823) (lf 9445818464107210014928) (lf 116558433779736))) (node (node (node (lf 647199) (lf 1597519) (lf 647199) (lf 647199)) (lf 1499315) (lf 136903762026697) (lf 3178765)) (node (lf 47832447000599) (lf 140200551866543) (lf 123710025212113) (lf 3244363)) (node (lf 121508719730829) (lf 12101532530700077023240) (lf 15906726115) (lf 3473789)) (node (lf 159432004911139) (lf 62128917192721) (lf 16712130743) (lf 116558702215196))) (node (node (node (lf 5435957257) (lf 13422420040) (lf 5435957257) (lf 5435957257)) (lf 11437260579666835849238) (lf 14967070931) (lf 3424537)) (node (lf 7896026205551422750854) (lf 11806208975238779568160) (lf 128658297348290) (lf 3473751)) (node (lf 10805829787) (lf 647245) (lf 16108069098) (lf 548871)) (node (lf 1450121) (lf 14698586323) (lf 1153058410315186392) (lf 14362001452)))) (node (node (node (node (lf 73735) (lf 12886425664) (lf 73735) (lf 73735)) (lf 4228243499) (lf 188022797295686) (lf 141304358969537)) (node (node (lf 10403111059) (lf 2080847) (lf 10403111059) (lf 10403111059)) (lf 855786745484361882) (lf 121510330736797) (lf 3408183)) (node (lf 972861642219094152) (lf 1613893) (lf 9076870068535266394278) (lf 3539301)) (node (lf 35736342700049) (lf 6241755149) (lf 62129722695761) (lf 2080775))) (node (node (node (lf 900803498022609030) (lf 12885549120) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416605713) (lf 119311441764553) (lf 3285391)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 106115691405495) (lf 1843297) (lf 3195205)) (node (lf 18143888187405) (lf 7896134315035445444742) (lf 136905372803303) (lf 3408249)) (node (lf 123708011454621) (lf 909391) (lf 9445818464106941382832) (lf 131951596797976))) (node (node (node (lf 1302673) (lf 14362001475) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 123709622395033) (lf 3211535)) (node (lf 87421443301523) (lf 7084410014100092207262) (lf 123709890961617) (lf 3178833)) (node (lf 8117414157133615939724) (lf 119310502125705) (lf 15772442795) (lf 10200743943)) (node (lf 10847144907794593103878) (lf 132505178579145) (lf 16577781975) (lf 131951865233436))) (node (node (node (lf 9731940489) (lf 123158724870216) (lf 9731940489) (lf 9731940489)) (lf 135802505322663) (lf 1810525) (lf 3326235)) (node (lf 31337759301653) (lf 141300197728433) (lf 23891607620) (lf 3211615)) (node (lf 10671579287) (lf 1794253) (lf 62129856897071) (lf 13422878792)) (node (lf 1400875) (lf 14698569875) (lf 140754200363224) (lf 16643981356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087719478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926672416811) (lf 1531274456545656852) (lf 141304358887615)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 1107986125593821334) (lf 6241820749) (lf 3457315)) (node (lf 10330428896601853558792) (lf 1153027620231151776) (lf 61029808136231) (lf 3408225)) (node (lf 14966841503) (lf 1925315) (lf 132507192058031) (lf 14228185172))) (node (node (node (lf 1237127) (lf 1695930) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 119311441748119) (lf 141303956250817)) (node (node (lf 15944596496403) (lf 131955623329876) (lf 15944596496403) (lf 15944596496403)) (lf 4094009373) (lf 53332690001951) (lf 3244351)) (node (lf 87421711769747) (lf 5704884293) (lf 1908841) (lf 3285391)) (node (lf 88521357631641) (lf 14027432077) (lf 13577312604388730732592) (lf 12483493912))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16174686383) (lf 123709622509721) (lf 3514795)) (node (node (lf 14295474325) (lf 17047683192) (lf 14295474325) (lf 14295474325)) (lf 106115691372703) (lf 1585320401457348688) (lf 3408201)) (node (lf 103914654638235) (lf 57729796874311) (lf 15638257865) (lf 3539321)) (node (lf 7084274890716363292816) (lf 1712209) (lf 1859795) (lf 12483526684))) (node (node (node (lf 1695903) (lf 15436636262) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 9150593986187843240088) (lf 3195157)) (node (lf 118209782161559) (lf 35738356228145) (lf 123709622460577) (lf 3424597)) (node (lf 4228128799) (lf 119311039013001) (lf 7584194605) (lf 1105964)) (node (lf 127005875364007) (lf 132505178546321) (lf 206716307046456) (lf 12885426220)))) (node (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (lf 11068532865973856059404) (lf 121510330671253) (lf 1153061708850118878)) (node (node (lf 7674638256168252833928) (lf 15034081376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524816023607) (lf 12839366271999003951132) (lf 3375405)) (node (lf 119307817394327) (lf 1597507) (lf 131407277777095) (lf 3514795)) (node (lf 53328528793625) (lf 5436448837) (lf 140203773452463) (lf 15033491552))) (node (node (node (lf 40133852209157) (lf 15436562534) (lf 40133852209157) (lf 40133852209157)) (lf 16040452267) (lf 9076798002144061571270) (lf 1157564758855778496)) (node (node (lf 46730922074117) (lf 131955757547606) (lf 46730922074117) (lf 46730922074117)) (lf 12953559197) (lf 123710025195679) (lf 3375425)) (node (lf 120409073885339) (lf 112163609419970) (lf 66528037642343) (lf 3441009)) (node (lf 123705863954585) (lf 15906611405) (lf 141303419347177) (lf 109961363914776))) (node (node (node (lf 385041) (lf 13422362691) (lf 385041) (lf 385041)) (lf 16174686353) (lf 123709622493385) (lf 3178761)) (node (lf 47830433718291) (lf 105015911309487) (lf 1585320401457250336) (lf 3539273)) (node (lf 121508719763613) (lf 57729259970569) (lf 16712016073) (lf 3391869)) (node (lf 8265006124671624741008) (lf 62128917192777) (lf 17114800375) (lf 109961632350236))) (node (node (node (lf 1140957193) (lf 16644595832) (lf 1140957193) (lf 1140957193)) (lf 1396149973103861798) (lf 14967087323) (lf 3227927)) (node (lf 6715326495144419672198) (lf 35737953509409) (lf 9445746397715736690848) (lf 3359063)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 892973) (lf 1523847)) (node (lf 1908903) (lf 8855378520966094717072) (lf 141303956299993) (lf 647212)))) (node (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 990909030104334484) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 16107823216) (lf 10134659219) (lf 10134659219)) (lf 855787295844221082) (lf 123709890928845) (lf 3522861)) (node (lf 720660063086346376) (lf 1630403) (lf 131407143297191) (lf 3424613)) (node (lf 35736342732817) (lf 6241755205) (lf 1974385) (lf 16107233392))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 9076798002144061472918) (lf 3195139)) (node (node (lf 10268876947) (lf 131956428636256) (lf 10268876947) (lf 10268876947)) (lf 35738356211743) (lf 140202699579551) (lf 3506497)) (node (lf 981886983952629915) (lf 98530627489893313900199942) (lf 7584161865) (lf 3539313)) (node (lf 123705863938201) (lf 663631) (lf 9445818464107210014896) (lf 117657945423896))) (node (node (node (lf 647215) (lf 1695939) (lf 647215) (lf 647215)) (lf 1532083) (lf 119311307448473) (lf 3195149)) (node (lf 47832447049751) (lf 140200551866527) (lf 123710025212065) (lf 3260747)) (node (lf 6936696433977169445004) (lf 114912455614661) (lf 15906726059) (lf 3506557)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 17114783975) (lf 117658213859356))) (node (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 1396149973036613654) (lf 14967070875) (lf 3473689)) (node (lf 1253401) (lf 11806208975238779502624) (lf 7315726405) (lf 3490135)) (node (lf 10805829783) (lf 181424653697090) (lf 15906717900) (lf 1105987)) (node (lf 1908913) (lf 14295916691) (lf 140754200477928) (lf 15033172012)))) (node (node (node (node (lf 188423) (lf 1523779) (lf 188423) (lf 188423)) (lf 7449468971) (lf 188022797295638) (lf 141304358904033)) (node (node (lf 12013723795) (lf 2080975) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 1008927827197329612) (lf 3424567)) (node (lf 972865490711134344) (lf 46734412161093) (lf 8781695141208057757862) (lf 3359079)) (node (lf 53328528744465) (lf 7315496973) (lf 13577312605488510992464) (lf 2080903))) (node (node (node (lf 24740957921293) (lf 13893107776) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 136903762043093) (lf 3293443)) (node (node (lf 14295408787) (lf 136354877866086) (lf 14295408787) (lf 14295408787)) (lf 106115691405487) (lf 53332690051153) (lf 3227973)) (node (lf 51129237020685) (lf 8486430125394151096454) (lf 132506789404873) (lf 3424633)) (node (lf 106113677861009) (lf 1712335) (lf 9445818463007429755056) (lf 136349643374616))) (node (node (node (lf 1433745) (lf 14362894422) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 136904298930329) (lf 3244303)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 141302345474265) (lf 3211601)) (node (lf 8117414155484147122316) (lf 119311039013061) (lf 1071986469458690218) (lf 10201653272)) (node (lf 10847144912193109417990) (lf 132506252353741) (lf 16577781943) (lf 136349911810076))) (node (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 135802505322647) (lf 6510321749) (lf 3391773)) (node (lf 18143619768329) (lf 141300197728417) (lf 23891640388) (lf 3277151)) (node (lf 12819095707) (lf 1925325) (lf 1648379043718479918) (lf 1695751)) (node (lf 25841543503907) (lf 1744981) (lf 893021) (lf 2080812))))) (node (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 59926672416781) (lf 117112149942421) (lf 141304358756543)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 1107989974220062870) (lf 51132995575837) (lf 3227943)) (node (lf 10330428900450345598984) (lf 9445602264933595480224) (lf 1612349146718330950) (lf 3440993)) (node (lf 1318945) (lf 1925339) (lf 140203907735727) (lf 14362001415))) (node (node (node (lf 1368199) (lf 14228602964) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 122610110881991) (lf 141303956119745)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 12953559227) (lf 1576312652513787934) (lf 3277119)) (node (lf 102815008792731) (lf 5704818693) (lf 7584161895) (lf 3309935)) (node (lf 106113677910173) (lf 14832738501) (lf 141303419363561) (lf 105563317338136))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 136903762043081) (lf 3522821)) (node (lf 954848893111279762) (lf 140200686117047) (lf 12986944728738600452128) (lf 3424585)) (node (lf 121506572230805) (lf 44535120453641) (lf 136905372803273) (lf 3187075)) (node (lf 8264866511433774596240) (lf 53331750395977) (lf 1859763) (lf 105563585773596))) (node (node (node (lf 1695919) (lf 16107044931) (lf 1695919) (lf 1695919)) (lf 34638441930775) (lf 9150562459341049888920) (lf 3227925)) (node (lf 100615985488019) (lf 35738356228129) (lf 9445746397716005191888) (lf 3473749)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 7584194637) (lf 12214255623)) (node (lf 1035927981531652230) (lf 132506252353681) (lf 25233924152) (lf 548908)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 11068532865974057410572) (lf 990910679573217476) (lf 1153061708850118846)) (node (node (lf 1204243) (lf 15435874383) (lf 1204243) (lf 1204243)) (lf 66524279136281) (lf 123709890978005) (lf 3391789)) (node (lf 119307280507017) (lf 565315) (lf 128108608413863) (lf 3539297)) (node (lf 53330676293663) (lf 6241787981) (lf 8855513644349823500462) (lf 15435874311))) (node (node (node (lf 40133852274697) (lf 16107651184) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 8191327264458147414166) (lf 1157564758318907584)) (node (node (lf 10182728842672787832836) (lf 136353804124246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105565801365660) (lf 140202833862871) (lf 3408193)) (node (lf 120409073901723) (lf 116561924366530) (lf 62129454243913) (lf 3457393)) (node (lf 123708011454623) (lf 14832738445) (lf 132507057856721) (lf 10201194520))) (node (node (node (lf 647185) (lf 13423370312) (lf 647185) (lf 647185)) (lf 132504104607889) (lf 136904298930389) (lf 3227913)) (node (lf 30238650343447) (lf 105015911309471) (lf 1585320401323032608) (lf 3162443)) (node (lf 121506572181645) (lf 12101532530700077023300) (lf 1117024664621465800) (lf 3416479)) (node (lf 8265006124671490523280) (lf 53331750363153) (lf 16712130791) (lf 10469629980))) (node (node (node (lf 5435957261) (lf 2080835) (lf 5435957261) (lf 5435957261)) (lf 1396149973103861782) (lf 14832853203) (lf 3375385)) (node (lf 7895918115861830975622) (lf 96716463925156082222497824) (lf 9445746396616225063072) (lf 3408215)) (node (lf 6375596055) (lf 8560262142083443769480) (lf 7315497005) (lf 12885426183)) (node (lf 11879637129) (lf 8855446076609906966672) (lf 136905775456473) (lf 1695788)))) (node (node (node (node (lf 9592613174099549683717) (lf 136351656640566) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 7449485359) (lf 990910679573102740) (lf 141304358969585)) (node (node (lf 10403094675) (lf 16643981391) (lf 10403094675) (lf 10403094675)) (lf 855787295844155546) (lf 123709890928797) (lf 3178801)) (node (lf 7969714099905612644488) (lf 1728707) (lf 135805189808295) (lf 3457381)) (node (lf 53328528777233) (lf 7315497029) (lf 62129856946257) (lf 16643981319))) (node (node (node (lf 13490069641) (lf 13087801408) (lf 13490069641) (lf 13490069641)) (lf 35737416622125) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 117108257235091) (lf 136354475212896) (lf 117108257235091) (lf 117108257235091)) (lf 1432179870104141854) (lf 8265145767599913156766) (lf 3522881)) (node (lf 981886983952621714) (lf 98531217785703672605851654) (lf 8121032777) (lf 3252619)) (node (lf 106113677893777) (lf 647239) (lf 8892402629997261095088) (lf 123155503644696))) (node (node (node (lf 9961593105864873607174) (lf 14227767363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466515) (lf 136903762026649) (lf 3326221)) (node (lf 84022336846697872777953286) (lf 140200551833775) (lf 123710025179297) (lf 3293515)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 16040943843) (lf 3539325)) (node (lf 56628540137507) (lf 101553901283135817486237712) (lf 17114783959) (lf 123155772080156))) (node (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (lf 105015642841255) (lf 14698569883) (lf 3490073)) (node (lf 18143619768341) (lf 11806208974138999439392) (lf 195720318353476) (lf 3539287)) (node (lf 12819112095) (lf 1695949) (lf 16108069068) (lf 1597575)) (node (lf 1908873) (lf 14698602707) (lf 140754200477912) (lf 15435874348)))) (node (node (node (node (lf 319495) (lf 1597626) (lf 319495) (lf 319495)) (lf 4228243495) (lf 188022327394326) (lf 141304358904001)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 35738221912093) (lf 1008927827197264028) (lf 3506487)) (node (lf 972865490711117960) (lf 5167980613) (lf 9076843046387410583718) (lf 3457383)) (node (lf 53330676293657) (lf 14027432133) (lf 13577312605488510992432) (lf 85772107743256))) (node (node (node (lf 24740957888517) (lf 116561118134336) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446929) (lf 119311441764505) (lf 3350935)) (node (node (lf 10537345173) (lf 17047535718) (lf 10537345173) (lf 10537345173)) (lf 106115691405471) (lf 53332690051105) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 8486466157489704943750) (lf 16175145191) (lf 3449251)) (node (lf 123705863905425) (lf 1695943) (lf 2023651) (lf 17046896664))) (node (node (node (lf 1302663) (lf 15033172035) (lf 1302663) (lf 1302663)) (lf 1548467) (lf 136903761928345) (lf 3260687)) (node (lf 118207768879251) (lf 9371806279240076607646) (lf 123709890961569) (lf 3342673)) (node (lf 8117414157133615890572) (lf 128107668906181) (lf 1941613) (lf 10469212167)) (node (lf 12282355879) (lf 132505178579089) (lf 16577650871) (lf 17046929436))) (node (node (node (lf 11879456909) (lf 131954818023496) (lf 11879456909) (lf 11879456909)) (lf 855784546461073558) (lf 53332555767837) (lf 3522845)) (node (lf 31337759301641) (lf 141300197630113) (lf 195720318353476) (lf 3318163)) (node (lf 14966579355) (lf 1794255) (lf 132507192090855) (lf 1105999)) (node (lf 163830319898658) (lf 186923151433796) (lf 7315628093) (lf 12483739702))))))
set_option maxRecDepth 524288 in
private def p2179199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a763ce887112822a643df82911096098c54dc2a710652a5e0418a969533020c0c3802b0f7e1e74438889d014604240808941051e0a44064881910962a5e4d18a9580d205dc549c1eb04fd2a463ce808300752a3e38b84f8951b0c842018a8b935a13da544c45f0a9a2a1e01c836c950b11f4200490b921629c2541c54708b217ea4f8c2550f3a21c413189f105292a0615087fc94ff0c8427b4a7d8f3a21c40054a7b8c4e29e622185f694ef18944844a758a9229ce2b088c292a325442d24a7181a609ba537c3330a1526de1e6894b8326133a38bc9b70e2d19ce39f86728cf31e74438894a8c93192433c4a6d889e17da32dc65b00ad29ae148823d14b529a6061826294cf03141314a6582fe04da531c5410be5298602b86db0e8e196252fc8f905e9297639c85e894b7066435b4a5991ce178a52bc5e914ab26242004a53812a098a528c3cd099d293e07482848da71b4c1ba4a4d83220bca498c9310dc5292e1a783ff097a106a524c0e50865291e2a68a4588be17e2521c4bf020529061908a3f8a6a13fa517c09b145d28f622585f8947711fc51b4a398642100a51bc321080928d622585f6946711742fb4a3181ca0a0a37cc5310bd11b5637c863b86ea18ec36a42038452080a517c17b026d24064808672945b094c142492d835a24b2515c0e5050928a600e801f04e11bb63ac86ec944f096415d8294944b025c23881329447015c15c8a218cbe1c943534a1f82f228760438068943715fc27885188f97038403447618f961d840054a19848a01a250bc58303c6146a50ac2c70c1d284e2a585bc8d9f093c12380688c6718cc3678374942308fc1e985a4839f0cfc2a2833a8393072402d81ce941f05fc23a84b8941b0d44039834e9417161c12285ba844f08c411381f89237246c17a46e58e7e1b924f9c45b13e50b3e09382cf0529282623d8414940f08bc0fc4a058bbe0a0a501c2a10f411b463688374940306d408a49ff85421fd24fec25304c527ee2ec828293f30a344df4805900a002a4fbc2d305aa01a24fac4af0bae18424f9c1b5022d27c604b800a857f0af415f49ef82e6273e14a829902ee273a4f6c79910da250413149eb85a20a0a4f4c54d13a5279e2e2841093cb1eac4f1c0b904c51eae3ae87ab0015278613180b90015190632089df8e76179a4eec2c9059601a24b4c47d099d1c764b4871c93b70aec14149d983be01a24ebc4570182046a4eac24503f1274e22f85fa93a3097400549cf845601a233ec74f0cf9273627384ef02f20712321c72d0c861cf42f149cb8bb20b6414147138e26272632089c78e76178a4e2c3f50825270e347873a9383243c28549bf85ee26f635889bb8c861cf42f346b78d6e0bda4dcc5cf0ba20cfa4dbc7310ea526d629484fa9367070422e811c9363002c4d7c313062a0db215fc2bf00d126b638b87310dcd268e0ef89a3058626ae2e1828693531c343aa49a7844a26960bb806893470b0c13f467f8c9219fa349c7530e621a4a470c8e10e2526861218068933f1cac4cec74f0e25266e16082949333190438284ce87e70fcc208499786de0db41cf832e932b190c3834993895e24962eb84308d6f1adc49285e48d1f1d3c3474991817a25fa4c7c257016a098a4aac4cf12aa1b8a48ec91d0e2526363f2824b0ff1262e22a80b70235262647b873a930f1c4c320872b0b49216642c800a930b0f841b7498388be115445349818f0a221c034497f87ea028238ac73f0e2925f640f876d001525ee22d81c1023925e60618455023525de45088a90c32229a4bac45f089222ba4b9c24b0b7525c62e985f692df05fc099496d8b86098a4b5c5d1087a17da4b4c7590e51259e2bd896580ae0dd432d87490da1258e1c3849e92c30a04142818101dd213e3bd884f0015257e24b841092bb246c17b495b8d6a1c2e386870a92b3115c2fc49578e9a25563a7870492a70fc4219495192321caa4a7c257017a098a350c6490d41253623f81990991252e05e800a9293094c14149478e7e1cf24a2c5091287243439c494184ae002a49fc17b013603b2325c64b0dda107249ec25b001524ee1f884308d3b1cfc34e493984a6078c140851f0a4213c41198590926f0fcc2e54935893212441c4493387e210b2498c74f0ce124be05b83f5082124b60df806892570ebc0254663849606ac184464d80ae00c432c87470c9918fe02b863f0cc524a624184c8924f06bc0e18068924b19243a249238b9a2422490c31b0805247e22588788c8b1914374491d8e9e1aba48dc6af12331d3c3a6491788ae17da48ac3e709d5244e34c8738920f066448343fb87f6172a488c509121f1c44486c7590e39242e35686998eb21a62484c5490be9241e2f4890585e6240e39e89018e7e1ac231cc00500ae18d43a4865a8c6f001431c863691ff1cc438b48fd8b9a17d247dc3f7086d23e632486b691ef1d3c37148f580b6017416d48f3800a0dd431b87370da523c61c384a091df0f9c12685ba91db15b4475c52911d31794473c73b11cb190438984f891c71d34470c74f0e75237e02b82410cb21d1c34b48dd837206a403448db8a52078c43e48d98a7e078c0fc48d79042209c19083fe91ab08041c2c3850015234e069841e91a307642bd8508919f0354466c4a50839232e2968814919314cc29488ba918f1da43b8828d0f31) (q (ReplayFast.packedGroup 6 0x201621784310bb60cf23f4c25905a20a6a3c0c3ab08291dde1d683a908291d263a482948eb309744bf451d8a3a16fc290474982620e0a3a3c31308291cfe2ee8938824f187c093406580be0192005c79500151c7e3c6871e8e1b1e6438647378ed2201237fc7710dfd1cc63c288588deb1e2437a46d78f221b5a368c7650da1073e1df81ce87131e041c446ab8efe1aaa18ac02906290c363ba830c8e5f0efc4dc41e7804e079a19fc3bf067d0cee1df833a867b0efc19e46cb8f021b2a19bc3b7066d0cd61db8334866f0c4419b433586220cd21c4c777071100260048388801721a4005471f90c2002a386c86d00151bfe41b800a8deb217400546d790ca002a368c7e900151b2e42a800a8d57214c00543838706002a18ac31500150c36186800a862f0c5c005437986f2002a189c31300150c6618c800a8d531aac35446898d561a2233dc6ab0cf5195e35586568ca31aac32843758dfe0dd202bc6ff00ad001637f80048d0f1cdc343466d8e6e19b2333c7370ccd1b0639b86c08d771d2436846358e9218d235cc7490d7519963a486648cab1d2432a46478e8e191a00bc6b9002d1a5635c86948d8f1cfc36346c98e1a1bd2342c70d0d95196639886588d071cc439746618e621c7a32ec7310d91074e3ac81d286eb1b5c1ba41d38d06074a32cc68503a5015e33080568c8f196402b463d8cba015a00bc647002d001631e80048e9f1d3c55a49af853e29aa032c06513dd265e4d789968c9b006c3264aa18a962a8240fc825103d2bb629484f8839f0c540e748db8a6e236a06bc01d01ad076e00f81da83bb007c0ee457d877615f21ebc3b507ad12a61dc84a8894f0ee42534329861e0ca2018c01b00610cde0108336866b008419a43d5876a0f521ecc3b507b1036600e80d895d70b445704a838c462a0a50fc3c1143d26e618a89b88077008c01d43ed877a0fb21f5c3bd07d50fbe1de83ee87d30ef41f440ef804a03ba079c02501e503b601280ec81e3009407841e78452079a2c7c3c30b1d2a9601381e689730f0425c432d86260cb22c8c3c30b2113ce18c84f2896f0f0425b433f862a0cfa19dc3150675164e1e18592867b0c5419e4a25845a2a920a3c1471449283e1e08a0e927f009449f4ae9858e187c1844ae7858e18841844ae58bb60ce428c4ae381a61072543c339150d197e32f805695c3176430a4adf81a620a231ac63500092b763a088ff09fd269e04389a695b703a41414ad98a62178a56bc4af07c21104273492b925626a256ac5df01d60a0a569c4af0c292b46072842e959f0094013827e954f20945534acd8072047a565c5810c1d2b2629685e2926b14dc2f441278552049c49a42478a6613e2093c2c10552091c30f86cf024e0a5c14a85c3154a183a563c1d503f12b1630f85830b691a0634080569587170c21b46818cb21d1c340443580ba016c16f442f885e170421a4a2181920462392c2b71442015a32fc7250cbd2ae62c1860e956b2ad455c432f86260cba49ac2c1060d207e40f89350f892b0629e85830b75128609c84a0957f26542f34abd81be10c24e4c3c3077e14823a6c9c90e992766141828101c2276255dc0dd02292ae62dd85bd075a15441c4446f88de11b42164ab7858a0b0c0344ab586260c541b349a184922682559c5d90c212ac616b82d900d12abe072811c955b1bb439c49a980660232478c37d11e11d3e1e183bd0b751ba637489a90c011b8e3a786e307fd2aae124806895530cc420f4aa78eda01a2552c55904012a8e09481589543093454ac03703f11af639b86bc952314cc2f149f18c0a0a024f0c03903f11cf639e873f0e59193e39b864e9333117c2a6803906e126564c483fe929317542c18518928314bc1998871869e106c37686c28de3265437841c9886610d41fb84b882c326643a641138392020c3ce803b0222044c0b088c502e605d40fb879d10e22a842fc41618392220c0b9817702ea05840c3879b10de226c4a488b913e22a544258a91022206943ef89410906179c4df873d0e7e1ac438382f3099e08541e383cf12c925063ce8871051a20644a082830b822782548c1c915212a6620a841707e211a254ac1c901061e7454a49f18392020c3ce89f110962a560d5803a93e30724041879d007606943ef829f0ff925260e480830f3a06b401d41c98072072236cc6d906e907264a481c9152a23124a4c1c91532231217ec5d3129107263ce81c9109605cc0bb817510e2250417e8aa315410bf62a685f505fa27c44194aa384c20a5441941c98392020c2e1817302ea1e74438889d154220cc13089ee954317042e189e18142002a0e4c8330072153417089d1039211642fc49d190e21e744e882ab13c12a7e2a885ba9203041c48082f6953b17042074a95952a19de33b870d0e86179a54cc17702ea2a6440c8a931532206449ec79d10e224f254cc28f00721efa54bc3f1087610424d2c285050608bc4d246418c821d3254aca990106061c01587bf0f3a21c401d8941153a042408380c901061efc3ce8871113a2a5440c80d311622a7c5508263152e0a9c00587df038e0fe40558441014222a409a848f08212a863ce8083113a21c406487bf152a206406988b1153e071454bc263028a2a5a54fc173152f002c1fc80a0952b020c54b8a9500c6077c0e2800b050a170413181450141) (ReplayFast.packedGroup 6 0x11f460bc6af182b2464300495792ae304e4178c0f8c2e20ca5ecc4471735255e4148c0517b22e1428787a50ac2303c415819f16ea111c21e8821104e0f3423e896912ae1802607cbd908862dd25eccb850a1e1e942e985f110661864415819f0a862f5e292876d0a9a208419e8561178e209c49983f109462fd4382899d123213dc300831b08f6103a5e3c561079a29fc4b4870b0e31143e2878bab8c3220ca287cc051056143c22b882708fa117c5c288330c2e20bc5d587510ac218025d9c52f066615ec5e34bab88fa2eaa06bc09101ad2eae3728bac94f714bc19983528a1f174c412876d0bf22eac07285430a1e20bc30b8547067a0722287c5d30bf22eac28785430eda16543178bd901ca292421785c90c0e0a0a287c0e50ba6209430d81c914f6143c5eb82849757174c2fc8bb31052303c5d58c11970a301640d8bfd8c3620ca5d5c82f0ba617e44158bab0ba617e42928341079a0ccc602882717fa0c841a746f18de2106a602c333079a20cc2e985f90a4a20943b6876b103a208c2b08c0508f6120424186d90f8a030420b831b12822f8c25184a50af215ec30a863f00d62ac2602c6010e961d443aa86ed0d8e1c2c20f8353099e03240158c04981f174c2a485f8981b11ec241841101821f1205dc0bb12f9302e1298263053a13e4604c7170c01301e2528a22980b061c08e4c03851a1792600c36917ff0c6c27b4b738b4a1dac40e88230d621d445c28601097a130c20e8b7302da0bd25fec82708fa2f043624a7b8896174c412876d12e229ec30d8bd903912fee15082f097f317542c1861d0c1d2fde5d3842097eb0f342664bf3886610b40c1809501d92fc61d3832e97df256c26641c9885e10cc0e485c9030a2b525f6c0e912f92cbe597826297d70cfc223833c97d3191c329804297cf150c2fc4be5823e02540794be3869e141c48686c28e131c241a74be187e2103a5efc0bf04c52f7627885ca97b7096c18a4bd98a9a0cf25ebc25b12f92f562e9890897a717344194bd1921a141a4dcc5cf13712f3e2a685f4979b27a457187a4979708f43f14bc98b9e150c2fa4bc78e3a168a5e2c4a30c192f0e2b2859e94c7173c2298a628e3b1c742834bc191ee235a5dfc549105e15943f14955879a02ac0c9847f12a92ef60db824906152bbe2e88aee9777100420d8bb991ee1bba5d8c821176614ac5d8832108f62ede27b8bb5935a0ffa5d9c54310592ec61998321151a13dc38887190dda1a1420f841b069e0d4425183c501f2139c22e87a4975f0644200893102052eb61fe88d6975715344104b0588fe0f340cc8b04960f107458381029753064c0814ba78d921c825d2c3f512f92c162678b050b491c2632e8708974710441d3832c97072e0c3064ba18b9210425cfc45508252e7614d8293055204ca0c7c2b5031e0bca5cdc54d0bf12e6611e856905ea16945cbc6830d652e562e8843d12652e4e11782310c1d2e4630c8a78845308a41004b8f84ba04a414a4a19849a28625c6c32106662a3420186e10dce243432e85070b2e0d3a5c5c31b06d128de129828093b709644ed4655827e050c0b480450caa196a4aac955146d1f2e196840e813b027407941e5956e0a0414181e50f952e2625789329597187416885d9159525764ae8600970f0ab43e24b8585421f8a5c1c5790a0d2e063a886e508fa100458087df01460ab41314b7f8ba2110c2f94b7d926204125bdc67b0db129ee2e98a7a96f31f045bbc9e30da12dd62e985f89677188459d4b738b4a167c1e983cb12cd23f630d88fc96e31d445b7c6e507fd2d564458b5496db1f6405c86d696d7067c23e84cf07fe0e341eb4b698436082a5b3c16302de13225b2c0b90e612d8e2c0860c96c307541404b5f8ebe1f244b24b5d8c3e20ca5adc2570f552d663cd886f12c92d5e3c9886712c92d563c5885f12c92d4e0cd82f68dab06340678106891b1b5424649fb858e27ea5a8c2ad0f812d3e3eb80b90e3d2d3603b85a496970ed41dc84c49693095c39b4b47861e0ffa5a2ca290ecd2d0e1da83bb0b392c5658a8b2312c92d063f687630fce2592490c0a31241240e48182f0967f0fdc2e54b3d8dda107a59dc4af09d52c860c582f28ac72c842b186ba9673176412982c705012cde2ec8253058e0a0a59ac19f05e52cce1ee84ea96630f842754b2f817225f2596c0b90f552cae00e801b020d2ca61c7838d08092c9e18b83190b952c961da83b909992c8e1878402964313fc19286ba94f3174453c4b1f8ac61b4a529c459163d0be61298281050a258417c8a52963f15042fc4b1d8946107258dc7e11633174c2fa4af5907a2bd258bc5cd0ba6206258ac01d00360412589c3d70c661b6a588c99d0d892c3e2218447108620e423f8a3706421b9c47f84fa961b1c6c27d4b0b812a03ba584c19f03221f5a583c6ed0cdd2c163858732960702e437f4b0181562bfe23f840095fb0c6c27d4afb878a13aa57cc63d0d820cda57bc6c70e592bd600486fe95e702e43864af18aca2902577c4470be52ad632e867494d71c7c4f1c25713c527be0af815b017204da4dcc53b0be924e600486d090db00244be486980121d82432c4a309912186251861090bb00243864859847a16922c4c53b0be514662ea85890a3121562418199027d214e0bd809b01e518e642f888b0f1618e241bc23912c9))) (q (q (ReplayFast.packedGroup 6 0x20bc410882d030e0f340838ab514f512fe3b680bb063a03d425d818d103630b425f854d11fa20ca25fc31d105202ec3ff80d3104220cc30d8c0d11fa2f244178bbf105a0f341998a7b0d861b3436286ed0c9224642108107097e1802616c5d1087a25ac60f85f90c36150c19e8c2c831b12ec18e819f031a20a421e8c44831b0c745c2819f031a02ec3ff876b103a208c06981070ce219cc48c86b105e60acc4198c0d105e08fc5e08601090225925fec23f1783159c41b418d97fa20ac5e08c3d1052111c410843d104e02ec3ff831d019e063408386730e0e11f426783cd189320cc623cc0d105d2f0618e8bfd1056063461e88290ba202ec3ff80cf188a209c23e81070ce22e6c5e04c459056174418e80f501761db44b58c1f0bf2150c2a4833d105e30b45eb861b18412ff661e8bfc9887173430c85f698830ab41854c3d81761ffc18e80cf179a19bc61e8a710d3e1b240838167083930fe31385fa987b02ec3ff831d019e05940834bcd81761ffc18e80cf0d321bb453882b502e2206c419861b179a20845e4882d0666108261dc6fb094d30e60698333083e1bdc3508270986f12bc216842f07f203b40c08610986b095c4be4c33833e30c623e84c894c32dac2528a60985b0fc421e85d1172a254c5f98183082211b425c4c2b81a62e62613c0c512bd308e4ce84f6983312bc221842e981f0e344b24c058d62309218ec7a5063a20842a68bd3148927162e88bd8863b1e944e2831c97fb20a45d6cb91106527164e2882b146620ca4e2c9c5105a150c2e78c0f0bf12c462e686170be9271605d87ff068214ac4e28b1110520ccc5fe882708fa2eb460286e104d22cf25fec45717572f4c2fc4b118ba228f24e2c52b0a922efc41783cd162220a419989ad06360c844138457018627144be4b118ba2112c5888b8510362ff42fb4b1188960f3429583410eda140419e859b104e2e5461184a30c02235c3aa88330e16306426582ed10350c763d28c27063926b627b8b11069d0c7641985cd068228cc4158c0d105e0c7440d88fd1832158430d8525104e2eac4d68a7e981b173430b89089467173430c8a32863b0c745c2883301761ffc3b5881d1046063c6158c2d05ee08fc6068bbf0c02120441b4c2d81761ffc1e68b850ed6207441182e9181a14945df8734981b173460685f4863b2e1441985cd068202ec3ff876b103a208c3a887550dca1c543858bab0c32185c415882f079a158461582b3185e17e44ac8c2d0896209c0d0882908fa13141ff831d182130be29284f8985b25644b4882698572f2c1784c298a9218942fd4c278f4a1abc47b89190682309c40d88330b9a186c5d54c2790662e141a085cd181a2eae5d585f6981b186430b882b105e1584300847d104e115c5d28c0c9757117422b882b1756209a39ac5a511ae1cd424088f9184916262e78588984b0bc417b818f056606844b24c2388fa209c1f88c0c981f173c22e84571056209c2cd882f0a76303c2fa4c21970a206a60cc5cd0c36245a609c5cd0c3617da378c6f1098930462528964980b2eb42858a8b8cc21b9a05dc5d3017624245454b8389462e0a545ca8b105d2fd64d684029763120c46b4bab88fa2eb2545c0bb179220b458c854d104215842928a8b104e29fc38886ed0ba6094c0f6897d050a0324074882917330ccc20f4a8b81762c642a688210a4a174c2fb82531516113c3d2882b079a20cc0f682810fc60ac45cc82c710352e665c2819f17312a2e2e9891692af167c2bc860e92a305e430848d792a218022cdc3210a6a0d042b083fd08fa2a2c46b457b88520a0a287c187178d0f2e2a68bb0817702ec5d5882a85cb174c5cd40bb980a304c2cd847d104e0f2c28787a51832255c3b5881d10460b9435886b30d8e1a0c5fa80bb094a12f42bd89650ba6078c60f882d104200bc53d457b88fa209c2e981e3183e20b4410852f0af6168a05dc2e50d6a1c2c2cd847d104e143c3d2819f01752fd617286b50e16166c23e88270a1e1e940cf83cb12ae1dac40e8823047e20dc25280ba85cb143c3d2819f170a0b945e582f68b37143c3d2819f170a0f2c172895704ca1dac40e8823181e20bc2cd87030e1e1bb447c82f7047e20dc5fa80d10839166e5c28c110c02303c417850f0f4a067c60c81d505ca255c132876b1046133c26483d30b36165c5fa86ad121a14240f1882c9823303c417850f0f4a067c5c282e50eae1d5447c870b05ee08fc61043cb8a1e1e942408c0f105e159c1e58c110eaa1c2c2678833033e308a608cc110c01308e30d881a983f153460e4bf585e6307c17b40bb89922fd4410845301753086607882f05ca255c28787a504ca1dac4118b85033e0bcc17b84c9183f08e460340bb88f6120c3e280bb174a104260ec4530bf130662e988330c36206c1298c1905090b961728c0496e7064c49442e58ba6094c5b982e505092dce60c82e58a1e1e940f1882d170a255c3f1856d1066185c30c8c1d105e20ac172852709f21c4438a86ed0e5a2dca60cc50f0f4a255c20c8c1904a62e1417085d30eda258414080e705621f8c60d8521105a20cc60ec56d0c2e1864417882b047a149c0cf84f9123b247417a45218a86148260dc60504660b7260cc253170a174c3b6833f0676073c0f18a5317360d6c14081f91056114c1588235033e209c17a87e30ada) (ReplayFast.packedGroup 6 0x1f9213ac0d304ea2b8c10a81710e493016602806898870f0c1e0860c846316f42dd82310aa2164a616c1c70611306e2938508980b039c1414bf5847a1e825f3c7e1047a20525ebc5d30ba2203c14587b4979b17644624bc182f603ba5dfc0c108aa105a5d6c4ab0c212d7624484008b572f240f185430a222d744e485ab03f12eae12d828104660a1404f8b5d0b95293e12d8a4e96bb171c27882810c0a1642215c1e30a86148428d842b0b8e0a124e4c02303c6150c28f85c7164d0be617c873f83c6094c1428025164d0be60f1825305020a140c080250a8617e45e489c9012a03a406e826305f22d7452981f91756148439f8c1a97570d6c19d473f8a86078c1298285004a27245e480dd01d20be4140809504c62d7452981f9053a06041668069006e0cec39f86230fbe1efc45c87fd1106064c241856d181618043a887550e2a1c2c27e8349099d2d7616882ae94a7094c0f18281050a060450c80e91792150c39f833b14a618ba434c7d110d126ae2e78be684ff26ac13f4a1d82e6287259fc5d7167d23ee1c186f5062a00942eb88fa81db0e240048317062a1bd425785d7086e10b422280ec965f187c163830295bf09241218ab700d203841434ac781ba262a55ac0e50bbe10fc4a94a7b8baa29ea0f2c5dd03c929ee2c682c90c1d26de070811c82eb047c0ba811a92bf02ec2f58830842f12bc2eb842c8427085c109850892af078c2ee82808edb06dc3b649418afe13c457247358afe13c428d46cd817620c436687348edb069c03446cd98420a74412876d04961f8c15287c516ba0c0c5de86cc920305640aa83af0091233e05d853310611cd6299882e8ceb12bc30e860c8b371d1447c859b0e7624644a386010ae230122cdc481184912fe2c185d50c1a0614307431d8a9616ea082c03706d502ee46780bb0ffe0c74082828b10361cd415687c5097e20cc47e854d10422efc606882f182619d438286010ea21c542cd8827089e26dc41548cf81761ffc18e81050516206c39a82ad0f8a20cc6098483091220ac22788268ceb02ec3ff831d020a0a2c40d8735055a1f1425f883311fa2efc609899d1232166c3008827090619d239ac0bb0ffe0c74082828b103612fc41988fd0a9a20845df8c0d105e186c412876d17960c0c18582c913ba061c4938bbd10561f1424183cd02c305843004729887a17e233ac44f105512fe14e87e3054a30d459787c4820b20943b68833020a0a745c2881b0c362f2c18189dd177a1f1415287e2820b20cc2e684bf1036186c0828c13181a17d45e4882f0a4a2efc2a6882d104219d44138a7b0b360c845fa467581761ffc30d831d12d6113c414882b01a60ccc1e685a5167a1ca2082c833097e206c30d85cd020a20a45c88ab4820b20cc2e6881b0c3617d45df852509f21c4434c810500e20c7405d87ff0ed6208c5e68a71042a1c9225fc675181a12fa34bc3f1087a1042120c2b3056a18fc12084810db1090632386970c022f044b2857104811b5656382708ceb041418e80bb0ffe208c36a86ad0d5e1ad434c88f70e1619d4415819f0e6a209c23e8b7d099e02b407c826f00e60ffc15982b50696193239ac67510560c7436a86b50e161ab43768699020a02ec3ff876b103a208c39a843d08a620a441088cf005e311c0cf83cd099e12044b282b314e11cd633a882b0e6a17342fc473581761ffc3b5881d104614942a48bbf0a9a20bc39a83cd104119d636a86b30d061abc4ce81050cea209c227818d0a4a15245df854d105e20842d2834b09ed1b562e6831d0d8a20ac30c867518591b160cf82f68ceb2e44362882887970d0c3264105820a20a45d686d4831b173430c85f2820b02ec3ff831d01a61b541e5881b170a0634480818703221f1433a81050146255c413844f092e257c20b85c1063620cc30c85f309d213bc2a185490a9a128c1e2882d105e250441049578daa1b1441946758daa0f2c40d8b85031a19d433986830d620bc4158883312ae1b1441349578c32173422785f30a4a15245df8957105d1b561e5881b170a063418e80bb0ffe20ac0cf82f70d6219cc56f83cb103620ac18e819f170a2f4c0c680bb0ffe207441184190daa209c21e8bab0a8615245eb882e9757208c40e80bb0ffe0c740c683cb10362e1441584190daa209c21e8baa8dab067c17b86b50e161ac4339847d18621b54267895d0722310631d8af78dfa12a21e5c8330b9a186c57b8c41177e29e441483cb185b29b44134af79066186c2e6818d10562ad441485f50a4a150c2a48bbf0a9a20b4417882106660f341a98af70b492ad6415831d01ea02ec3b68c2d104e17d45ec8ab51041310618e80bb0ffe189c61f8443089e116441488271042034c53d8bc9020a20b43378c3d8dda30aa56fcadf020d2f2e12482430b9a186c4ee8305143e1842366c9dd1065166e2928bbf0a9a29fc410418d8d9a20a42e8818d17b22eb441588210b36312255ac54915692df647b8a84956b166c41746cd831a08d418e80bb0ffe034c366881b14f62df453d8401150a122441587c50c4e06ec6204a7b863a028c05587c5055a30d413146cd97963122362c5cd0c3217d45df83ca831b209c0c6882b089e310c41944bf8fc608f4417418d897608d418e80f501761ffc3b6818d103630b441480d3097e0a7441985cd0c36303460f8bc90616)) (q (ReplayFast.packedGroup 6 0x109630b85cd03c6147428f8bab0b1a16aa1adc2d104b22bac140828303be10942c785570b95063622c818c8553078c142427581362f0210ec3a90b79035604c80d50f7d07f65ad826281ab271404c87b5055209d42a683410b9a23f460f85f50f4e1ecc30c87b706b61e8c23e87a90eb61ebc3d587a1011e158415086010e961d5c3a887530eaa1bb447c86950dca1c54341870b041e082454283ff18a2004c19281fd0d7e0cdc20f841b04ce035417a8199098206842d0821d17d107f63328635015e07f40cc8929007a30421adc25306b629844f2435b88fa0be463387b881330aa42a6835b1836174c5ba8c1f08b227242e98099107d1a4e3498208988b1bfc4f187c698370d6c154854d1836272441f884b0b9a17d430c80999086026414e8c450156311e53087c6988b11f420086e50ea2311430040998ee2026437f49c98a9a23f41b288a90f3a22e423e8c49139229f404cc257013127262e185cf04c622fc05189c89837307c2e68c5718922fd64a78a7c86cb15341b24b6b855a29aa508c9e30de90d9622c8c3e86b70aa44e2827505160d945b58b17183e2e6c40684591142067c60f835b0e7f0a843f8435b9736116460f835b114622841298783110a215c39f82b105060a0406481d50ac2149c62887310e221c5404a86ed121a1cb46058c1b142212041118c110839294e51286148e7f15342fa8b9b08b20b842ca862f183e228417a86b30d061abc48c86ad0dda094c05d82d10fe20a0c2b480c90c02107425184bd15d615e42d0435b84a615342fa8c1f110e1e14170859503c60d6c39f828114a62f5e16880ba96d72f5c60f889e86cb0aa42b08365123b0a8c374436585520a2c1b285cd123a2dac5fa829d16f12fd613a891d08fa067c30087570ea21d5447c86e50e160bd41ff896905620c6c1e282a905160d942e6854d123a2dac4e287e10eca094c14081e303d60cfc1b54b6b88fa15a415086e90c021d443728715150a028c05d825516d62f66155826296d71f0c17c8c4f0fb124761b2854d0b9a17d430c828b055209d448e829d0fea15a437487d714c30aac05d46e9815612243748400923b2e6c22c881104a6098c5a7871f0fea04e40c8829f012a159417c82fd11660ac448e8c4e86cb0a2c17082a90b2a153458b8c46857f278c39b42a98a9a0aa42fa8b190b9a0afc1708c570a9a0aa42fa85cd0f7d0afe15482bd8a9a17d42e685fb17922c6442588c3113a1e74624824b06060d9415f82bd154a2a82154c2a918bd0bae3a8871509f90aa6154827514c21eec3c988931186173430c8c1f116a22940cf847d05d61fe2530c2e1055209d45418c0d0f7e315c45c85d3183e22a423e819f0f36226c3fe82eb8ada0a8430087570ea21d5447c86950dca1c2c17a820f04122a1458083ff1862133c10d806f015a0c942528be885532714530427597ea09d415485d317b2318c1758a61915a303445842eb8a9a2dd422c85d3183e0d046378c5f05d60bb45308c0d114a1e4c44987f908fa15b411b823b0c0231cc3a88755094a1b9438586470db62daa530c7fd11361e6c454856d046e08ec23e86010ea21d54372870b14c230c2639c4c90e061c1437688f7083a03ec2004c7187520cba637c8b5181a22e2636c83f047a1fc2631c23504ea0aa42ca835b0a9a2dd422c85d3183e318c30d82350b2a0d6c2a68b7508b2174c60f8c691152319c23e84890fae2d3c635c2ad13f9319e293856118ce2722634c61b117d318e6318845047a1fda631c5610a4e314438c87150c8a1d44631883f108611f45428c678146302a631c56105d608f430087f508fa1fc24e4cc510e321914200435b8a9a174c2fc81e303f20d6c28e8bab1391317e625884b0c2e211a154cbf505520b845f38c0d18ad0aa615482750a9a08d462d8c5f17e91c5e38b8c5098bf317c229883f0c3622a262fc5f90b8217342e788a90bda11ec62b87fd14fa22fc625856d129e314414e8c088bdb104420780bd06250aa613a8bf50a9a17b42fc85cd18be315c45c8c630551317e61f8c568bdb09d42a6823518b62fd422c85ed18be318c408828b18cb31244214c63989211f414e80bb0556315c6068be70fca1f1c2b686e916012f9e1458be698af315c4254c5f98be2044145884318c3186c45c4c5f8552026412b86ff05161cda04cc263164e02ec04b809918b30a5414c85cb0ab62e06115820094e7095c152826301721f1a154c61b0c4a02ec12a826317020aa43fe8a7d054a02e43ef42a988fa29cc30042758a9a08d462d8bf504ea316415480ba98af0a2c40c42a985522c0c155825504c60a2c62b4b038556095458142a985522ef41818c5d8582227415f4c5b8046009c0fc4c598a9a2c62281c64b0e0509d62a68275162e17d213ac54d17ea0a2c62c854d0bf6111c22c8453179223f445c88fd11521f7c23e828b0156064c58086e10dd61b9c34c86ed0c9219fc47f889b0f3622c445f87fd01a6234c2b682a5020213e40a1806d0a0609d262cc5f50b9a212a62bc0b90e6d2c0e581826297eb1efc5fa8c0d0f7531561648c538b0e183a5fac7bf0b9a15345fa87a70c3617d2628c561189f149c27c436586060c2c21a817700d208bc11981f906ca16ea626caa503f1312e30d86251185311e2fc8c470be9301612d8ab71809312615380ba988f11643174c458ad2) (ReplayFast.packedGroup 6 0xcee014833a859b09640ef82cd0501090e181830504861db2555c09f18ad28ee0558a3a89cb2674628403b813e00ec55584e518ad1ca62e88728926f14ac28544e596b613943118549013e03545ba846304a6188c33c826314c224da5d3c52b181524de2e98c1b05f22e9c1fa8937178a10545e0832c978b2f0424f4937870e24da5e0c37d176f13cc2e54ba786260de41c18317093e10525adc5d30a92027c39488a90ba62aac27286230076027c06a884b04a622e43ce8a7d07f203a414281e3067a2c0c2518a0f1866028438280a316f92c0e1fc80e9086d0f3e1e781a1099d29be2958a6e9557027c3df4a738ada082248ec31f064623ca2c9c52b064230ac50a84fa8af720f43d8828b1015139601d8bd5013e315c3df4425864213ea1e8c28503020a021e4c185086d0d6e2af85b483e314ac4d6403b8a92027c06a8625049617ec5e48bd503e200ec2da85bb07460fac02e83c880770d6c2de803b0b260df41f583c9810a31321adc5510b2600ee02e803b044d08c62da85bb074602241f541f1849607c40fc803b00ba23bc1f385930aa216f20f8c24b04621394184822f1549027e04f83c90b9a109406a81f1185a303442388b510fe0a2c2fa88150a4a1fe4150856d07a222944b589e5123a302c2418a610fb507c604f83c90b9a109406a835b181a17d46098bc914f207c443f8525089e22ec4568815114a30ac3fc83210dde15b4611435b8b9a10941e4809f01aa30342fa85f7179229e4423887f089e22ec456828b114a0ccc40a832104a614940f684fb050a1c440648b3c813f30b42e684250bee17d42928bc90b2a0f2406a809f088610f453980bb06b60b4412c857a94e715845e08ba7178a272623e878586422eda07dc2d10c1d027e61685cd084a17dc04f844f179216541e48b030b9a17d41298a72813f158461685cd084a17d42928bc9079203545fb809f10ee247414e86e914c21f3204fc0d5079210945e485cd0bea1494616856117ee1e1407d889f11460ccc1298bd713920754142809f16b5247612985cd0bea098c0f68aab050a0b6458540fb8ac203ec420891d0faa298450840fb8ac217342fa8525179203ec4228253123a1f645308b6d96da098a5fbcbc117ee2e9c07d88450516204a616c42518591e163c887850f1203ee53f8b8d06661c4407d8b3c985b31242e685f5185a0b0405d4c2d83ea0c0a4b3cc2d0fde1d944b387c106160c0c164876c985b1734501829d054a02ec1608c4312ce0c0a5fbc8410516203a5e2c8110516210a5d3c80d051620fa573c1ed050903fe07f842095570bf45598183161528563648718926f13cc49b49518af22f12143c33301a62fdc28341f18b9a0b1c0f88025004e0a1a0f8c2c70b9a17dc5558ab3078217d450a89510eda07c41844aab858e018c4d189f104b6184421480ee942b17342fb8a79142a018c4d189f104b603ba50ac2c715660f0426b84b115562b9a4a8c2c7142a2acc1e08950942b017403182431859254616385cd0bea2acc4a881f1849207c4034818304fd25462e682c7061225445598bc90bee28542c78387096e10a417e4a03879a2faa4b3c7651795143e24884788793109406a87ad0b9a24243dd83c912ce2e9c3db829d0bea14943d8875d14061e9c6318bcb0f66143c1854c63929e1eaa5d3c5cd0bea14942fb844f0f6615845464967853a028c0fe471d8e3a16721e4c4250b9a24243dd856117921ee42fb85f50a4a03543d683c90f6e0f443d9896b0f6a0ccc05d89670c22183c251857908362e9c28349678582318c3d343d188fa302453f43c98ac21ea43ad87af089e29e43d987b5064229fc1998711135a1bb448683c907a2107c20d850702de259a212c61b0c2e186421287a70f761edc631ca0301aa1eb41e685350ac20bb43d981610f3e031453081fc989f2e8c4b4c3f5062d0586241819902c10bb61e6847d11ae180417687550e1625a25ebc5cd12c207544e4c5cd139203245eb8282988f24645f3c47b0c012e8e2098411063611ec60484f688572e8c2094425884a2f9c2154c1b804a009c1424be784a61734539c1ed17ae0a02215c4250a86186430b861b1606317c1458814884b186430b861b0b9a0354215842501aa2f04539828b17ce20441e685610a6a1694587c8e50e5529ce2fc88430dfe1f941e6856114e62c3c6238beb8326120c0b04b0f8a6a095c13189e3129e028c3e38463161e20fa581c0d517822fac42186ff108a1f945818a73853a29ca5f5c28b17ce204440983cd0ac214d44c38c509607314438a87510ac2180424180bb16061f1a5e0c8390516201a212c5cd0bf2094c5e08285004a2c9c074809f067610945ad4bc184a618642e6802703c62fac5938bc108c603a41fc82fd0c0e10da5e0c5cd04a6009c593843d07ea078c5adc2530b9a172c05d84f305a2156c17e8a0984ea1fa24f8c1df05ae0a02215c61701aa317c145842b1029279605e800a8857185c43f87950b9a17e421588a5087a0cec4568425117614ac19989e503aa02ec16882fd019227224f2c61710fe22ec29582530f2a17344b080bd07ea172c27987f906fa15b41968a09181510ae129861710fe186445a8c5f0b9a0ff423189e51176078c4f8842a93cb185c2e6850113ca1c1c61984a306b602ea4f2c52b06421c5427d49c98a161c84260c6c9083d)))) (q (q (ReplayFast.packedGroup 6 0x8f46598163113232ac17085cf06fe0e0464b857a82c732cc655880b04261584428877d076614cc14688750e8a1cec3a088f9133a246434184f702c618041ca82b3056a0b8c4b28b4d05ed0e0617886cb11390dfe412821306fe0e041bb8255113a310c365856102c6226430c87ef04c6223411e82ab10d2120c0cc891b0c01058e10985611956202c428877d07660a3429988750e721d1439d869911f2267448c826f05e20bcc27b860102c608fc11c839512c921d62998c0285db0bb443a4cbf8666106a2b3c5670c0132ee2b38ca1891618021e0c38106fe0ddc42e83c107860b0430a4b5b85022d6c13f4c9f8d5e24643008483111a186444e48958bc2084c2b0855d04aa0dfc1c08377113a1b2c30c82f1111a1abc48c8601090611f44348a67110d1ec612a8a668b37227404c8c4285f71bb406484208427084c44a8549042622541e183bd194216cc30b889c842722646508895077a0f0c10985b705f61ec42cd8291193d166e17d87b107860ef46508895042616dc44c859b111a327c3f78235033e0a844df459b87860ef465088950426166c2d942fb87860ef46508895042616cc17d859b8c3a227217dc3c3077a328444a82130b6616dc44c82fb1016166c64fc24b1079166e3f7888d046a21443be83b305420a342cd85e68d970f041e18c9e85f732ec17d862d0bb2094c0f486cb197b03741424cbb84a6325c1314cb9937a0bc2518c5df146132de03c896499630954631421384262234658889c996b1d4438a8b809963328444a83bd078618740fa85b8842722641098cb095b31054208835f0659084e44a85250a7e152c448887515b21ce43a2873b0e86243447c89190e1632ac405828d042632ce15087ee842721443be83b3031e32cc2408c250db21aec10986fb0e4618fc2be81a100f2141c2668333095132ce0c788510efa0ecc30083cf0ad625941098c249963328444a83bd078620f412585b90c3e2272657c321136931ae0628c6a995b0c8456e85e8986f175c61b49c18666270453f4cab86fe0e041e0837707862174575889c995308ec1204ca784762592652c291194706444df4ca187020ddc2ba4c9f8562185264ec6bb046e08ec32d4c9b8a52296264cc99d15d9019e0338381040128d62e88a3495b32b6443a4c97816a1b2a4c3c535079a261a60ec729183a0cea64ac45908860cea649c2a108fa2572470c8e1136932462b084fe991f112c22f833a991b1fec30c87fc99171e6c30c878a9913212c30c8842990f206430c8810990b231445b861d118101f60ac815d00fa01224b1c25504c50df61be89629907029c2004c8185820a4a1d1c5bb074616d263fc5290bc531ce3128c7298fb15b43f0405780ae1c9a63dc94f0e6d31e61858305049e277263bc8f7080131d65c7873698e7092c185412d825a0a5255ec3f9157931be2b584810c01318e05f8bd88d03151c60e41a38d02068a62bc4a315d531561588610986b152461a4bf387e22fcc2154c358ba217ca608cb930511301e342834e980b04b423c4bdf80660452478c5c317bd20de02e88f0857b317c15e4131800e04c217cc5dd05f115de01380290a3915ce2b9837d0aed0b8e11f883684830b8c12048f1805223c25e3c52f178d2476187891c975717745d54bcd8772301a5c6c3b918210586151816096cb001c6024b5f8a5e2e325acc89b16b12d5e4498b56965b1f3c5af49a598362692089c08302252ae62ea8ab890ab0a8c42a4a7f8a5629fa58bc61f18a927c62ec89f0955703d455546758bae19d2524c5df149114862e7852080cb016c0324b038ba62f32527c5df149d292e2ef8b02928314f44a04939818a2d92498c0bf16591466278851890db1fbc49c485d904a21b2418c89910b91cbe12a8c34839f00a40e7467980521cba19fc029067d0cf6014833c8abb02ec418422b8b7e08ac119855c8133318c2e68679115217444588a4b01ea173c45f8b17126202642c988829263173462b884b0cf222a42e888b114962c5c2e788bf185a1f7c2c9888306ca22e45d48931160130b61568c2c98c7173462b884b149619e445485c3014602ac13182ad0fbd315e58b8a4b0516173433c88a90ba222c40698c570fbe2ebe0558bae98af30b41558832975f12245d74bd38642220a525c5cd0f7e19e445485d11162173c45f8a4b17a6153462b4a8b86660c842858a8b08052f4e63185cd0f7e292c33c879d0e5e2f4a631c5cd0f7e292c2e888b10cf222a42e788bf18af220c626c3330a560c8427d87110e321bb43428645083e0d4420180c90056028c08d4a4b8b9a173c45f85d111621efc22f88830666117445c8679115214ac19084fb0e221c6437686850c8a292a5e9c039132d27462a485fa81e705d407946798cf217344e88bd28227044c0e54ba981a62ea233cc5cd0ffa15b42e687df18ae22e46268679090617342e888b10b9e22fc58b85c118c60c6c209845308ae220c3df833317021c44633c6ed11a5318e60484fc98af31342e685cf117e29f4227879d0b8202f42158a830ffa230c2b28527189d313614e85cd17e9312631f8701094d30b64f18a7c91e3163c19e83e309da139c0dc88f097ef229c1f888ae970314ac27c474984020a62098c13104ba0e1c3a48b8105312f5e1998b3c978b096c3864bc1857609641404b5b8bbe09d24b0cc1b12c1) (q (ReplayFast.packedGroup 6 0xcb45f04d238ba22e6a690c54d0072117c5cd8679132d0fbe1f7805d154a021242cc5350aca0f3442c4d1f8f9a27143ea4d1d80f2133a68dc98f0e61332666484009a33263c37f4cdd99ba1cea68bc73b1a2b14dc2f149ed991e27b2688c9e30e19261e2b2823d130e2bc267ac5d107f2037c2fc8bc50865334605a83f901be046c01c8804920b24142f34a21853e0bca332c19905460bca1fdc25d07f5148e2a08a44803f007400f827282270974089407780ee068a266c0750999072619087ea82270fe4668410f821e343445c810f1152044c2e9857b117e2e6c5ba8883067a14942a483210392230c45883cd0666148c3fe41139172043c46282530cca1f7c23f8d150072044c4418cf50a62178c39c873b0dda23dc68888b10666100420f80a3144134560878d148ccb094c13280f5027202fc49e88b108fa345401c88830cca33d645f85dd03c633d451646658a620ccc2f187390e761bb447b841f083610041ff816f0122005406b80af0cca19aa68accff14f9344e11e89be9a2324f405184009a1f15243174d0d9a1233fc6814d0b99fe1bfa684c0390046030c1bb4d078cba1d02682c7390bc5340e061811b004a0c5c18984129a03072c08e4cff816a037408d4cfb8a9233ea4c5c98b062933f62648ceb0bc533ee44681f898c7008c08d49d98a96318a1dec9430bc50b76012802700be01844ec83bd05b933e61e6887698c70f941b741c98ba603940e44bdb82da107249ec5df01ca046c08c80830fdd133603c84cc845f17245ed8a48821f043c45c884b117e08bc4588c6319ee115c454845f110614ac5da893d08fe1f7a49ec45f11060ccc22b88a9127a032466bc41f0dde2674212c52b084924f62e9893d14fa096c0f58284927b174c08a893d19ad318e6318cf7816a29f2631cc6319eb037453e4c63918a043c45f884b045e22e41298cf508aa22a401c8341113621bc08a818718c61f7c23f8cf70b82098c14e8a7d0ffa0284294812102e6178c0e587450e761d0c035867f133a1c2c0a08aed099e0e4c2b28b1299ef22e408788bf109608bc462825319ea1154454803918c61f7c23f833f0fde02241518cf706d60c6c4ca8c7e99ef14942a585e311861cec2b08c1498c7318c4194cf5918a22c444d886f110614c419987fd0bc61ce439d890d133a29bc28384fb15da088418f85650d7633ce391857c845f22fc45c844b087e112446288a9067a220c29885e30e861c2c11787df129a128c5258a7c99e3037438f4cef816a1c7a676c2f305e201d411b81a299d71c2c3a14ce98ea2251c63f4c6384a6318a673c1d514dd3396294853710f908be12980bf045d33661c282288e8f0c5c3a341b1806606c408a4cb3834a32ca66ac41d07932ab42f3422f81ca177c60d8283050a336466a822f022a00cc18b83c900d12ed61908bb509f531e60118c78821f17741298c1b03c628b414083d101ca03740878cab0632073c11983850b21338e05a86fe95f30edc57c4ce1803a008420f878699bf14dc27c4cdd86421b8a66dc0dd0e19323e05a870c8b57078c2ee8c8f0a8616aa66cc10d19af06c43f74cd587f203a40508a0f1495334e05e8b2699a304a40504ccf87ca2b02666c0e1139522660f1889899970e8c4184cc981460452663c1bd035601a203fc07f02ad3316259860c9987037c08d40e38232047c071803300d13306159823905e132ce0d880688e4f185c30c88b4800b00143934cab911a2362045c5b3011616d264fc4951061325e034885115a9322660d8851101531e601a8068978b150c2a6833c8b57147c28e85c7050a0a0406e82330b55148e2b289ac8a372f1456d870c839f148c0e7851a969b123c5a64c618a7e160c28e4c4382e2288a61ac5c703c62f6c28f4c058a6614dc43f4bef85a209641444bcb8b0218525b2c3f90b952d3624a843900120c544994adf87ee11e255bc0090de92ac61c48009062528762c1867493d709644f549498a7a252250cc2590b9527de0128029086527762c38068906f20dc03449d9804a009c13f49cf8a9a220a4d3ca7f116526964d08c88924f0c6c49349a18c4e31824cfc275052924b611e86c4843308644b2492788f6105a48dc19f17de0bca033c067134123760338c78913b019c50e489980ce2b7a121c067048503b603380ec912b019c5b2489180ce2f2a0e4c06703911db6033876c83cb019c0f2488d80ce2862004c0670011221e0338ab690d3019c4d3485180ce2ac241ec06713ed209603389dc824f019c093480b80ce27623f7c06713491b3e03386ce8fa3019c496477d80ce249a365c067139d01a603380688b37019c46e4085810a022c0fc457b8a862dd21e1c49107ee30121e0c5470bf50efe3118c34877b096414243b3917a152445d43818a86173c4ac437f94fe267c2ce41a1834208fc17b4163851e29c2033c89d02c620f441283c10b860a9c0338c8086ef25a421542ed83ee047a109c9471521058e1df83c305c232cc655880b02c6226444e80990b361864365837f111a028c10988910a420e040ea86ad0d5e1a6447b826d150a15ec0618886842732cc0b188990132227436588250b36084c3f7823d0ac2149c17682f1112a327c15587d085db058c44c8cb319560b842cd889d0c32223404c837f042615841de83770af6030c197888713320bb21c0c2130fde) (ReplayFast.packedGroup 6 0x7ec08186710d1e23dc2b680a30806010c009820c80871b6432b804304190f2e12a8db905262894084809913fa321c30741099ab61f7200dc00d042a08ec11e8653056a04246d6874b0eae1d4437686490dca006c0698401083e0ffc08380ad0795006e3aa870b0eae192400d8b2b186218fc38084a89b5b36b46ddc5710c0136e615587df0fb630343ee4db78c2a175c3b9c7731159006e1588c8b1b3618fc6c2801a9b6b02641ccc7270c1d006e12a82b11b660a4c64587570732006a1dfc8b11172230c1df88c4873309541588db3052607ec3a887570d2a08341cc8b6e803707ec34a8649003602b45f4820c82130ad400682150ca612146d6401b83f6042400d820c9b5b08ec11e8b5916ae270c64e8da1981a1e5a4e1cc0d10d51dce60688ae8ca736b44df800d047a08ec59186410ca619de2b686008ca70ac4242877302da05c466a86530cee040a329c48508fa02b46d98d9b0bfa179c4e186529b37217c437885b1b36219a329c6330ca6010c6d04db38556363c3ef87db1b361f5a6d0c255052607ec10647738572288c3b986a296470ac415a85e70e721d1439d86ed0c9223dc48c8b2b164626545a38601072e3272591c23b0c7e1c0411e847d090a2d542538b59193a2d5c5718d9b10b5003607a8da1164600346d8c7fd013e1fea006cda11b5e1abc006821505ed36be24480ab18ed00360068da08cab02645cd400d891202ac006839d85ee007663b86ae801b2ebc00e848901560e743ab87510c9219fc372810902861014038800d073219521cecbaf003a1224055860108021bac324867f0212050c038800d073a1952591c291164636b610a89be96470a445d7816d09122c8c15c8dab0d4e0bdc6cf86ae9b57122405582b90d4e367c3388b2b021201c432f4b23852202ac15a8b229b53158427c4da796fa1c146184da590b6368e30c89f49b4336245bc4b2393f2179c3a2873b0c9223dc48c8b2b02122c8c03888df11e7159c17141d383a623ca645c7970f361e2c64589f50f0d367e48c88f70c021b8c5a383970c7536763fe87f50ff21fcc6cdc61d13e935966b28567890a159a6ccc0370119365e15086d08ee71dcc35d4d9581ba1cc20d1c1290345364e00387aa9b23255c4164d8f90520aac3ea4a3184a628c25e8cbd10e71363618d84fc84e714141394ab186562ac2167c2cf01dd362e2e285ec939b0f844ec89cc9b130aac3e04d87901a2f544524d858ae21b626c1c94f0e1936062b68b8087b3191c36d83d89aff02f438f4d7384b235ca6bec5d112a535ee34c8a709af30b845554d77929e1d826bac2551ae70aac5334d71984e1f6a6b7c43d0ba22fca673c90d19cd327e2478c9e994f00e42154a83994e2a0c6aec5c10855352e2e48262995b115c6864ca78c4629b2644c0bf016a1d8261ac0dd0de90aa62ee82a88b57156c279457b88820cf20b3c5ab0af501d617982f100ea059a00bc0a9002d2ed62958bb480db14dc656401b803601b2594c5d919112a1e2a28a8686470a8465340178646005a16ec25305b90dfe297837e80ef0ed403b49619a962582036c06d1651270629589c09133177444c45c38b8630d2543c449150d237630f88dc99eb096c6ae4af9889633d2010c02115f10b3e12c82ce93b300dc4ec4a198bb228621dfc443077d34fe15682be97bf06f45ef4cc58bbe34fa60ec5d719892fbe2ec8bee93d717644f546798cf23072478c2ad11e135b61d5832c9693094c5a44d6b832a0bda6b4c1910156040a6acc45b1ab1359e064841e9acb1d8c3f38b4105c6066c4df4d598072356257dc47b15f528ae2ef8a2a9ac7174422185f89ac3154c2794d5f8c4624224b0c9611791350e22c82e48d97062c6a141a383721b2a0b3c16703450c3e18784f6961b0f542d0402d99621f6200bc03f005a005c5864d5d81ce04940504d5b971e1c3228dc5df0a3535660da80bf023d355e409828d11793556403828d1101354e11e8bc294bf297c3a24d518da2002c2b28aec9a9f157c5764487890e353619283fe992b0a7c0ca823b05e926162a589849757121435d4af18a66178c39d899d15e125860f185430ba615ec2218c950a422eac61a89609a97188c29d8b18951714ac5454d498ac229fa6a3c0dd0da135164c786d094431f5c5848a209a87066c32d4af395e61f726a0c29d05420a8c5bc4d3f87f203a42184d3d83f608225a7c253169e098a16ec9fd012e174c16e8b269a7702e40054d398146098c12b86d09a53156c1004d0f8146098a594c00d17d126663cb86771655256e4ad82f286971014267810900e62ca41a583d70062194436f43df87be16da087c10f118a0264687899897a7063c69d4999821e231445488b908fa212c69487510eaa1b9438583ff063634e43ef8199099e0f144cc8bd29a7332c44194d299a5211f469c4d29854634a405f87de9a773274612410f9172212c0878819113621bc3cd828d150234f424085e70e8a23e46128d3b0ff934f64258a81021e206414685e70e76246469c4d3b846e329e146818f194e309269cc6011a6f15b43fe4d35931e29f2699c38b07ad34c611d89f89a5f12243eb4d2d931e1c7a687c9171a1e2562695c14d023d34a614e89631709340e0618d091a060fd42154d279a12340a668c00719a134963ee828d12090fbe01c854d15120dbc19583ee97c3))) (q (q (ReplayFast.packedGroup 6 0xa222ffc5d90c22128c2588cd500d2032460840d9883212bc30a85790b46167c03985ff020e320c06c4689903a208c3b582530d122b246c846918c3a184430784b113b919463288633052200343b58823103a1ffc41582b3056a179c5c2819f08fa1d0c38584cf0e8a23e414886c5132a01e4607468d852232745a989648ca318cc34682910bce1ce4376800d05621ffc41480d3175e19443e28ae30946187430886130baa161c2c0882d103e30ac4108b31035206e4553468d8c660ac44fa861d0ca11a2614887450e7623e448c85670ca725941718b528ca3003441787ff05660ad414885e70e76246440e88230ed62e143f18567047a25940cd89f88c6700342ae43d5981a20521e5c8bd0bb2094c1fe851b050622bc232833f0192107c1ff833306360d9c440439d911a36621a2c0e914090036158800d068a225c1ce888b06e60154029804f1682067c5928705123211f41e4c2a10ced0e7604c889b07720edc6d1861911120e743e780ab09122eea1cec255055601321a2c00d05620a440e982e79116086e0cf8b25040b26ec38341d391360edc1dc8291003622241b9805500a6013c1dd83b513ea18744498b4100a308f42b485a113761cb200dc3c90835004e23a896e801b003415082a30f820ac4006829d171e365a006c0130ffa0954158800d0322004c6c4829501ea006c028841904ea074c4f587c283a736245c786d080a306440cf82551b120a4c3fa80510fe5006e009801b001a0b9c0cf819b03160ac415985e70e721bb40b4841907a905a60cf818b0bce1cec48c8d651b39004e00d800d05ce0ba40cf819b0316004c20c85e70e721cec376891919c2029c3918a230436074a009c01b001a0b9c174819f0336062c0c882b102d208141558db30ebe179c2b48a230e8a086c00942058036003417382e904090b3e2b48208840b0954158829303f6074e2f387450d2a29ca0b4c01b001a0b9c0cf819b0316064412a82b10566179c39d8919014e2d545968b59015a0aac0288292815b216c3c38964814f12146dd40518bae12bc529401b80361ff4158800d0322006c0cf8d8904aa1fd43fd8c8d013201363078043944a0a4a00dc00d05d2067c0cd818b03220ac417080f50036010c2b480510832029c51181690ace01343e48803040a0aac5c782ce809b086c11186330c761b6c37e8209094e1a3434786ed0e56106c2d0859f068a0132053c25500321e5c3af809905562e3c59340518562010c2b48c8b0796288c10f821b02d2159c35d86dd04121a34348868f0dca1cac0288403014e02b40e9416984360e7200dc00d03220b9c174819f0336062c12a82b10566006c0b485690ca2159c596872305561bdc37782930c921a8434a88f703f62c54514820b015a2fa2328c4190566067c0cd818b0e961bb41eacae319c231221a1c6fd094d05a6158800d05d20acc0c882551b720a4c0fd856d069a066c0c586930c0212144b28b571b422d6200dc191033e322c365801b0ad209541a183cb052607ec0b4439d8ad21a4a0b4c69317561802009c6950411003612a82b101ea00340098291040e0e7405581691b4e05c4581828301920f54435809f10dd0f5624480ab16fa1c142678671020201cc3778da707aa100437486eb1b0a19fc20f865102860d1c01f803087ab1ba42b88c40869b21bc4e1886682d303d4158800d00260a44103839d091202ac12a82b1069a100437486e10dd615a42b886ed0cfe04fc090816905360f5417e80c90e1e10721eac8c5190a17641dfca250c1d0d3609c82b1069a15a4374434d84aa0efc2ec89eb05020d341cc829b02f6026c09984750c221c9c64243998ab208a21a6c39906990e7612a8acf05ba0a54149896316b6025c66c42dd85561f7c04f87dc840f0a441458d79102d013602682231619014602682230b42167c1a483d48027004c24480ab073a004c006821500a22c8c5d7816d1b5501460068215002612240288dad02da2eba028c48901561d5c33f8143040e1ba2009c00d0562194c00982f70d5a1abc376868f05ba01442b48c930dc61c8c34482ab0fbe1f5c3e187dd0bb20bf430c80c915a72c74308468984aa0ac43444723856a2b8c069870f894e107c37d83110d751b8e17b86af0d1e095415883430d1334f414943cb90d6217c6d2886e869b22dc45785d715a50d0e1558d8f0fbe1f5c6d187dc85bb12142b8895c840b21ac17e880283bb32144fa88ae80a3003400982f70d5e1ab4376865300a207742b68c9283bb0ac41708043056a2b8c06984a7083e1bec37e83110d7612146cf405180260bdc35786b50e16194c15882e100a2010c23e8c311b3e05c457b405180260bdc35786b50e160ad4028847d1862367c57b40518ca60ac400dc3bf04aa36e41498a251b6a0422009c653001a0ac4170823d0476085400d8013008611f45798dad02da05c42818c32808736e412a82950526010c40c82dd1189004e00d800d042a08ec11e865300260f2c57986011b5a15c4028816d02e230cc6d387030e1e1c1405380ad121a192447b86e3020e2d1c6c286bb0ca21a2439180310afa0d341a18507040a07740e94af38eae1d54324870b1656310c61843cb9b72095415883bf052a0a4c021c3cb012e1cdc5128af30ba60e62009cdb9042a0ac423e848519160efc6cd8a2302da0f2c12a80a30526) (ReplayFast.packedGroup 6 0x34943a2873b03161f1447c891915e63622028c00d00a210641fb405185560142136c7e3041220ba07bc7dd008f0aac2ae401f803e143c0e98047169e00342f3874511f20bcc0cd818b05e2106439c86ed19c21cec48c8b0d04da187407b426d8e7624643488a730ace08e45a040f78bb204ac00685e70e8a23e417882f30316106439c86ed19c21cec48c88f70bfe1a6c42884a30c16335400d828901ee0c44577840304da07222ffc0f50832176409582530bfe016c336404783a6011c5a741d3801a1562023c00d008e01363e4875f0f9e179c3a2873b11f2246417982f103162c0a023c0470c3a0034348820916ed011e006804d142227d42ec86910412011c095c2531835011e2ec84af0c1a0b4416b82d904a621442cd80470e1e222c0e98b3f02560c62387c2530aae172c1fc86d0808f0dec02346919a7627f2026c04d0d221a6e12985d918360b5c2ec88510b36245424887868d2312bc508404d8bb218442ec8bad04a62b3c25784b1009a183c34885810372011c55b466d84a627f45858282809b094c2ec804c8a1f34443ee40478932011c4f7426d8a9623ba00fc01f0832003413683f78bce1ce43a2873b0dda23e448c8ce105e60bc40c58d7b1006202457787e087872cc423384e884db007c136881685cf0bcc178818b11e50b3e006819f12160bca136c79710d6225c00687fb14e21a6c34c89190d5a0bcc178818b15dd074e1fb850e803f007c0284169875a13aa028c00d05c21574414881d0ed6208c3ff85e704321d1439d882b11f2246417982f1030e062c479882f0c3a19d402889f5046605f447a8aa680a3175c257860d0f8a1604336881f15be217200fc169003e0144136800d03a6205a136c00d0e1e0b9c10c88b710be179c3a2873b11f2246417982f103162bea10cc00d059d014630e800d00a2205c40a87e1041308f465c40518c3a003402885e70e8a1cec47c891905e60bc40c5819b15ed014625d800d0f32225c4358797190a20f403587fb047a15a417886ad0d5e1a6434789190ace09bc1368209019e086200fc2d305aa003400f88170ed220f402881d38ab22042028c80f0bae1f0c3b4859b095e18340768579102a1f8411e856900a20bc41e286af188e13aa00fc1d3001a179c39c87450e761a6447c8919003e0bcc178818b07862c363e487cf16072bbc3e043c3801a074c2f3874511f20bc4179819f03161ce434c801f0e7624641e182e710be2bee57787f4878700343a288f905e20bcc0c587390d32007c39d89190786222442d8aef0fe50f0e39d8919001a1d1447c82f105e6066c0c5818704aa175c25783c30f0e2bde53987f90ace33045a04a73847a029c11b8b568f0f18342c0888b0cdb126459941d385a60b543cc883d112e00340e988b7059f067c23e82f30d5a1abc35a86991b3e1c2c13786fd1866033c25441d3915e175c3ee8799095e166c306857901da23043fd823d0ad20bc435786b312321a0c3008afb0b4103b62cd8915092219b42c080ec82d30b3c00687c30fba1f543af87cf0bce34943a2873b0316066c0cf8b0911f224644fa861d05e2074c3ed823902d10b3e1678c748ab3067c48242cf84aa04b41498255001a156416782f305e2062c0cd819f0f0e179c39c873b0d32246400f81d30fce36743f688f283a708dc11e8d9b014e2d540e9868c8f0f1fec11e8c84859f003435686af0d621ad434c868f1232251c38585e7112e21ac3fd80a70d761bec167847d186612a45b3826e859f07ec642823d059d15660068a73033e15643f989f50fe915660068a73033e062c2ac87871112216c45785e70e8a1cec47c891915e70bc4577c0a71939156600685d713ea183c38782e7116e217c2ac85e711161d141c588f9193a0bc2539c2f30d621ad44a3870b0bce22bc2eb89f50c2222dc2518c3094a72df445b49dd93fa02e453e413f832202ac09f49c380e219324ddc54d15dd26661cc828092df028c4fe495f81a63352116c559045a163a445c3891115233e0cd823f137d222e0048b268e572e3c38f472388fe04fa173c2e7112d1c3e3c5819f13311b8e12c85d901ea027c14180c904ea2ebc14a8d89047a15a44ae46cd8b061852365c3b905111a9651c8bb9197d06362a6818c815b2224056469381a62c1a344c443186d194632882808cdb166c24c89148ca318640f68b1881b32e4428d400d801a036441946338522179a144c3b7040b106c44440d98ca2176412982650c660a442f0800d05620b843b5882301b220ac0cf847d040a1b344af87390e8a1d0c48686490e16133c61984a302e2184430a86310af2160c416850903aa087c1448a23019201cc0834205833e0a4434482150cda05c41028c308d13067c14889be8cdb11f40cf829114460ae43538d9f0d5e1c1468e86c481b319441588633001a19b406c8223042a2e142ec8253159e1a244178291119e257c3a086830d951a26148861d0d2227d4308860f175a016c1f388290946160c2c08ca5003620b442e89bf0f8a0ccc0238187073a2082336c6510c660a4400682b102da05c466a882904a62fb450240d9801a208c3b586510bb2094c1588acf04ca18cc1488a23057201ac0cd86a50cda1a44417823f0d121b344af87450e761d0432488f70d06036441486930c2a15e4365c5610b3d1a4e2ec84a30962335403480c903be)) (q (ReplayFast.packedGroup 6 0x8f417b86af1232180435686ed0132307c33682890e5222ac069813c851321ec07a8bc50a8635bc4598c2b115506360068977114202642fa8bc914f2063429288a3113e21dc2ff81d283bb1f4c33687d682d301440b48c0d0ff105a602881dd051205a41ea8483054602640068c0d0ada22943c98867112618043ab88f90bf2114c5f5887f078e2f4a0b4c5490a9a150c43f816907650a262d3828883bb003439380990bea152431740518b4e1fec40b87dd00a215b414f819110d6225c3cb800d047a0bdc4ae86af0906122c34788b707be1b641e582b3056a18fc01e820e80a31fec2b685a70fba0a7c4608051090618043ab875511f21c2c33282b103ba22f42ea85830c2a085e2518b7283bb205c2d387fb00a21f742b68483053e18043ab88f90cca15740c8895d046e08ec3cb8897031e191c36d82b10eaa1c2c3a887150c9208d40068501185e05a40ee80d31752041c05489c283bb095446088af17ee175c2e581dd042e36dc2c084f2842f128c30184cb078a0f5c2db838b0aa615d20eec5d71182184430784a3096616042658d33106105a62b68483053e32d4300405191821f7440b879905c222dc642885f03ba22f42c188ef02d2014419d83e1141612fc03440518b06175455c851d107a2e4c02841698b0617543cc84af183a2d8c0b4883083bb1f7442f8c85116e230400688a705c203d428081dd11020f842268217067e27344c2848f03e61d3a10bc5d7095e03dc5b18c9e83bb140400688b70ada0d04295833d002e085c0ee883690bf003445b88c10a7e152c45e8881067a085c292801703ba15b441bcd7b0e222e0240fc5c10829085e45388af17ee10e410b41dd801a22dc1ef819110d6225c3cb82b105660ad40ee83331872075c40f802f020e2cf4337481f8cbe18f437e8637014a129c583413d83220a7c17b86b10ce61abc3478103027a083a3a4c3cb05e51c3e4968b9710b11b8e1a383d68d6b0e3c24641a18d8a0684120469b85a61d22348c80d0cda2042344c5690c02194c1cd820e83ff07440ff467d88722e222d3c5a70ab919b604c861914d918be04c8727114a29b445a45a7801a169a2ffc2b118aa183c2518579050d169e155825513c6299c39843df914e032406988af17ee10e44c9438987be01a2173c5e91226058a16ec49909220e22167c2a10fc101360038d96803b0b54078400d9a8200740068291118a03d401d88c3040e158437488330fbe0b744ee400d803a0134437889b0f3600342f382cf0e8a1cec0c588f912320bc457787fc809b007417388b9033e013400682f30d5e2464462801d11720264170847d0c5e180453a85f485cf007446285a711620134461886f11361e6c07a82e70bfe20644b08d43117e352444145ff803a00340e987fc8b4f007402688c3118a21bc44d879b05ce110c04c8b9b1ac626ac4418a7514fe22fa026c01d118a169c45c819f009a165400682f30d5e2df405180ab106636e44fe404d803a20642d3804d1171169e04c8d5e82671fa414982ab026514ee034883d18a50b9e006871b0e2a23e43a882e68a1f0b4428d43cb8d5a1a64137401f928617a200ec0f5003e027c00e40d99b5e19c2065c0ab16b9007e00f819101960a4416740cb81b2007c29d88b708fe032c28782530156064400682e10c62294c6d386af0dde1c1425182f5099e0f142ae82d115d6255c2d388b7015606446d3847f10d6225c3cb80f50796146c37288af0ea212945778db08a77007c06c850f0976321407a86e90ad236c2287c0cb0322003417986b10ce635a406489eb0ab9032e0558191001a081c17986af0a1e032c460450f8c3a294a286c3e51425036600e8291003e036445b8207015606446d384a3027e2aca06cc01d0522081c00f80ab0912036409fc2d10ab9036612985d90506032406c84010dc21bb456940d981b222ba00ec01f015606440068489003a0bca067c31b0a4a0daa065c191059e06440068817112e21ac24482f30d5a1abc34c867d123209bc09f8567019e032c5bd812287ef23242f442cf801a24120b4c3dd0b0614fc1d186130b6621a40b442bf98e20dc200fc01f01ea027c00f82910fba011c6884289981a1f6a10cc53b162103de30e8ad680a312fc16d404d859e003410c83b50772246a00fc01f0132013460687db00a203dc20c82890fae2c2423e80bb05a21b8a144c2f90fb2094c60687db1a861f342b089c101760754136c2d1050103de60687db001a1f5468f8b910fae2c2423e895b14a10146026801f181a1f6c00687c300a2074c3e04051809a1f0c3e787d500a208643eb404d803e02642f0804d008e04ac12989e3164d013600f85e1009a011c07b8a6b059e0afa07bc619013203da0e9c23d12160bc207bcbc90bea15344f186d70e6e164c427404d803e1784023801f009a2844006805114d6067c17986af1a722df2028cb91003d01362f0855d142202641fe80f5181a01440268a6a80a300340cf847d05e61abc35a89190e161804592856904320f52026cda30c322dfc22184af0d120b54169860d0052143441b401f803e014400680f7009a0aac07b800d03a610642f387390e8a1cec37688f91232338417982f1031620744118aef0fc5074e15580f7001a09b407b82ab03a617644158d8f0c3a12bc34d861080a303dc00680510f861f243af87cf0bce) (ReplayFast.packedGroup 6 0x2c9459582cd0622091e469885a84131e2c1a188aa8337066c698413f800604fc09e85e70e76267410487f90ac2091a104c13d0bce1d1447c8209071e0f0c0cf882a84130a8459a820911690f0e09e82b1071e067c584839b85561caa1c7c2a10bce1cec48c87450c92344c59589f910ce224c65488b4827f000c09f41d387e2175c4fb82550b9615b4300847b1b1504fe07683f10bae04fc3fa81d3053a2e141c5c2a304aa1f042e58d9702522e3c14c82d31a51074e3f687e70ec604f42f387430e161cec48c874511f22cd436282b104822184266413f827a179c39d8919054204fc0c3819f161220ac06281a385561c7c094856d17ce056209fc13d0bce1d1447c82a10c922cac17982b1027e03da0c5c8b310c6223c166413f8bae183c2c0858307e209545db40f79056207441182cc800704f407680f70976068c00180b10fc21fe43f980d3119e0e3c2f3874511f2330439c86ed0fda1d8c17982b5026502c625d813f032202c43e18d750ffd02c60cd818b032212ec0e985e70e721d1437688f903b635d4058413f827e344c40a413f8bce1ce43a286ed11f2076c17b82f3047a08ec15a8793112604fc45641d3905220bc40e876b104608f40e941a3853a2e1402682a1054609543e084971b2e068c1c540038b2a04f400187630fda1f843f980d30bce1d1447c864905fa0e3e0c381910f82125c3f1838b818a0aac55186d085fb041c4fc82f300e20acc15a88de800704f400181870322062c0cd82fd0ffe1f0c15580c5092e2a8c39b42fd89760bf42f387390e8a1bb447c81db1aea20a43b58823027d0bf62f387390e8a1bb447c80b103b70acc11b8bfa81631d7c17e4003827a000c3b38809101e179c4df87390e8a08ec11b86ed11f20bcc511816d02e21072001c13d0c8200341c788290ed6208c06989f90bce08ec11b87390e8a1a6437688f90c920bcc0818107056a0e2c007863d02721934333868704e202c40018b9903b50e3e6ba8d31120a0e2e15982b5097615b430085e70e721bb43a286a1168a0bf424580ad0687034c20f841d076e312217ec7d50f9e04fe06981338cbe0d0c20e40f785c203dc21c84af07e224942eb89f70cfa04cc4fa860d11ea06041198068826712bc2eb825513ea18342e582d30aae14442c740f7895e175c33e8b63169a03dc50e833c81db04f400687830fe20a840768133101a176417e88a1033e094c09f889f0bce26fc39c8745047608dc37688f9166a0ac414180c9179a107209fc00d104e1764168813f0e610bf60068133027a1fc415088570f06221417084bb0c3a22946368569194a179c68988cf04121d1439d818b0d2a2464300848d14460e6c5b44133827a00343f888570f06221417082cd114218744528c6d03a604cc44f41d38542074c2f382b3056a0f0a099c5690542175c257813305fa1852099c00d10ae1e0c442857910ea1d1439d874111f224643418cc105ee18042d0818b071e194a076c13d001a04cc2f3874511f203b42ec87f1054203d412983df11420e2c45283cb04110f7e2ec800d0fe20a8407a8b3507970ac41418275104e17641df87e8826703b42ec800d04a604ac4f88c9700b6209c12985d905a21844307813f050212cc1cc81328717094c4f8800d01ea0e2c41389eb04ea2b2c10087e8871712bc398825301d2331452582a90af503b609e800d0fe20a8442b8783110a0b8440682cd114203b46368d1303160e2c44f81d30bce0acc1e1c7450e7623e434a89190d110e2e15089f505fb0ac410440ed801a209c00688a5114220343f882a10bc203d4076889f01a6179c39c873b0dda246417e81870ada180423d8b1d07850bf6006889f0bce1d1432488f90e72034c452888513f20bcc0818107046e0ac415a800f13862fe45eb88a2859b0a840cf89f90bce08ec3a2873b11f224641208b3481db106400684af13ea19d415882d305aa260402c80ed0fa6064448241dd929e1b420c6cbfd194105a621e8b9b0e522f145f9413f84b62b6a09ec2cd027a17642d3816905fa0e2c60f82f90c322c2412983df031a0f2c30c85d9047a077414f82f7115621ec45986ad0666243449b813f16c10f7e30b87270fb61fe445d887f13ca15b41eac483174d0e2e2ec8c1f087a0fc44fb825319a610aa17ec5a7059a05a409e866d161217642fa8c1f17aa0be41c583d5031a0bf41e5c7f50fd60a8c14442fd853e0bf40eec29f03b90bf611e85d9183e19b4455887b11660ccc17b813f0d5a0bf455986ed079506360c687d687ab14940b4813d059a169c006862f0fb61fe42b6848313ca302a1c5c2cd12d605a616685a7001a1fc43e9829f071605a21e5c0c9094610820b4c13d059a05a407a85d904a617d44b8854d08c604fc32841698b4e00343e987f1053e0b340b4838b8c2e25dc45281dd890607720b4c00d0b4e0b3409e87d30fe20a7c132800d02d2361a166c38b0b4e0034453813d05c203d43cc85d91b060abc16689eb04ea1fa44b482010ab628621d9c1e318c10e2e2d3813d001a229c1708d830a1e0aba0b4c00d137621dc53c870f114104f62d38051013205a409e818d0546120c0ee800d0fe2307c3f582898ac2280a0eec569182e24b20c6c00d0fa61f04150892d0d661a0c60f88590f9904f600681dd001a1a44006813d0fe219b43fa413d854606342b482a30322))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8a128c293045a183a104c3e50b7508061f885ec83a7176413641d185e20bcc0c482e28347066414f82f6833717641408aa110a106360558ba882a714cc2f2414b86f60e1c2ba4149817a1bfa092c0db016a0452018c5d90a7e285a007c7430e16067c2648171164a0a443a286491656197c35386fd0c7a193c26787390dda12a415c80d30206041c00788d3068e00c2079c2910bce0a4415189bd0d8a03cc11d819f042a120c3a2873b0e86192448c870b165618045b98b250ae205c45118b5904ca000a079c291054626f436282150906067c3b187e70fda18cc39d874312321c2c3008b73099e0e440b88cb68107094c1a2405188ae03ca023c07f018a011c041812500a2027c09e81fc824b27b4131809908ae1724079cb9b0855020e02380831962263c4be408380fe011c63d828d003a1eac3d0825707ea15b447587b90baa2f740418b8f02521a6a023c04701e5020e146801d0f49011e02382ab00fe020c089c28d0ffd020e155897d018a0fd40418455007234ac20840838bc20aac14e808308f6066c2f340f3855601fc079807f14c2014640b87bd05160142079c0f305220a343d140f380061e92041c0831a0502ee079811a810f00946314083887e0cec2288cb100fe0314041831b1ada0cb41bd83a9073e02ec15680870baa044c29f863102660494031858d096e1832099c00712f9044e062807f0266044c28e858d024a04fe02c825118b504963a38cb302ae214c09281b100d104ce01381eb03c232cc0ab88530229044e2c185b703d21472043c55d19ca021a074c811051a210a043c5e30e76267404340bb996203144a7815f02ba069409b4083818a2e9420a407f818a094c2ec80bb183601fc4b4841480ff03141298263055602ec074807f0bb2307a03fc0c504a6098c2ec8c1b017631ac089832b062627c4041896919ea104456c8069087611541b0844d06ba01fc0f181e9026602340a4897f08f209e40048bcb027d01fe14281f904ea01fa089c0c504a6098c15580bb01d335b4196837b073e020c08940bb8bb2094c05d8c1b12d102ee0c6814b0936124c24b85d904a603140d18cf5001225fc5ee80e90b9604cc2ab86150176102419682e502a5068e2ec82530b96094c60d8318831714a436b4153818a104c0c6814b0936124c24b85d918d6094c2158c1b03160c4c004897f13e203a403485cb067e04cc4ec81528343178c0cdc7e30e7615b460a41538c62155c30640bb85b2094c062800707ea214420a841302a602ec074897f029627f205dc0c513fa094c24b80c505a2052c4bf80dd017611a20a9c0c507ea105424d84930012176412985cb0aae125c209800718d6020c21d8453096e183431883e5031a054c1ce418d818a27f20c5c05f19ea0c4a095c8e10bcd021e4da882c8107031463585d904a635cc4fe89f1025605140a68cb30b3625a420884150e8e25fc67a80bb01d20734234808701060d7c19581f904f2078c099813f08f22f2c004413f8c622aca099c4b7070e2eda089c5d904a6055c5178283050a306c42881e903d6023207bc0c308a2047a058c1bf198e043a047c3330a62142a00fc01f14dd000e00180ed027a007416787e106861874058881507e210e411e8c2719461f0a00ec00301da03d404780f7003a04f43f985e70e8a23e439c86ed01a61fb43b181a1071e12ec30e87f9119e330409940f7811e04f400180ed0542082430e80b0811f03b42eb83f1011e0a745c282a10715023e07683f10bae04f400185e105c2023c3b187e70fda03dc31887f50b2a067c2f389bf0e8a1cec3a188f90c9224643858b3505fa0ac412080c9099a128c49284370876044a07bc3f10c3a10e43fc85e70e8a23e41c78cc101ee309c3e040f78bce1cec48c88cf0fda1f9c3b18191137e06345a0408f81da04f400185e105c204fc318813d027e179c3a2873b11f224640478b3514420bcc0628187034620aa047c13d027e0ac4047819f16120e6c415408f856204f42f3874511f20e3c0ed86490336165409f83f10bae03d44df8b2b046a03dc12a85cb00ae074421d81d30a6e044c047893f08520a6c30a855b0b0e0802089c5d7084e1b3419e408f827a179c3a28649165603dc47c81db0e861c2c39c890d07e2175c21b84a30c0612cc25a808f16e6044c59282cc82271f2406281130619023e2eb813d165603dc1f882550f1a023c0c5853f0a321474669888b03c21ddc1c4408f8a1209ac0eb81070206003c31c808f0e3d074e43d884d10e60b3202bc3bb00ae15f20e8c13d0bce1cec48c81d2827f187421c83f1095e249406485e70e8a23e41c781db0e76246434a8c27027e06443ed87cf0f921d7c11e8688827f179c3a288f9071e076c34a86490e721a640cd8b2b1a26041c0818867112635c400780a50cb618fc31a868d1b0a09c40e880410419000e09e8003027e1f841678343902215644de85e70d8a08dc11d819f0e861c2c3ff82b110121d9c511817112521f0c1558c74827f04f400180ed01ea04fc00e81a18bce1cec48c874511f208241a187630fce1fb43fa81a11669007614e8b8505420a8c3e080c51b2e04a45c7801d0eb10d0e2f387450c9223e410487630fda1fcc3fa80d3033e0bf2104c5e70e8a23e41c787390dda076c0cd834304110e3e15a8b208687179c3a1870b0e8a192439c86ed033e) (q (ReplayFast.packedGroup 6 0x2a9c5f7879c8a331144284c0c3010d13ce3148b30881314e42f14077856a01da12ec60f0c222894149829704ba004a127c03901ca093c4d18cc687ef1024206811e86fb0aec12c8292821b331c08689a2849f112455741c7860a0c2c1278c5c8077092c57485d9162e331a016c3f1087e104200ec01d114614241fb87d906fa22cc01d802d117a071c4228d5709e514260e38845005a00ec6ab87b9000622fa1fbc1c7108a0a8c01688bd0076355c00e88a30912179c39d89190bfe180200ec1c7108a0fdc45d837d116600b401d8d57102614243dc801d117d142622880c31a063424693898519860cfa1fbc02d117a071c422803b1026355c44788630f1e16541fb8509114620b43ec82ab0b1d14260e388450b2a00b445e803b1026355c44788630f1e14241fbc35f07ed14260e38845001a1ee41be88b3007600b445e8d570fb213ce6ac887d0fee13362b6806c86bf1cec48c874511f20a8c1af437d838e21141be802d117a071c422803b1026355c416888f10c61e3c3fb82cd0f7232c43ec84830ada0dda265c47d06ef126c2f3402d838e211441688bf005a228c00687b919621f642a98a330af622ca016c02d07ea0ddc3dc84571a4d0dde1bb81c7108a1784266437d85421fda016c37d105a09542f085090b961e442d58377005a132c3ec84831166113c2f644cb905a09540e388450f2214641558415053204a4189437786ee0cfc0e38845117e00ec3c88d790cda1ee460682e4805b22fc016866d116500b63fb856d038e2114150882d04aa178428485cb0b5618043ab875111f219fc38a802d05620a4c14d82ab02421f6442a80a31b1a1052016c82d038e21143328b3500590df60e38845117e0df44598a3309950df641685e10a121e4425d82550b96334c2798bd906f900b601687b886ef071c422882d0bc2142445f84cb04aa0fc42e580c3146632c434b837d09e50b9622b80c305ca0dda2cdc92f1a4d156e12b8990869709546404327858218844fa41c78b36071c41682c1117d071e3c881c7064e22f444888be864f1e4430181c705fe090c3ec858f1146019c0d788b308fe156c3dc80ab049600ec409828f1192295a0e3c55b0f72163c4518603030e00ec40987910606071c3b6877d0fb222cc055847f0fee31a445e828f0bce1d1439d87430c9223dc48c870b080a0c9c037834a838f0c0c2ad86030dae278c031805d038e188445f462f8bae183a301c58f11460c14180860318d222f4244824b117623243fb874d00dd180e3ec89e30dad143e14785e6807700ec41682a70576094c3c88a270526143c0ef8097854e27f404b88d48a1f00ec41682a7144e0aec129827f0a1e2d6a2ffc56d0fed031e2b684f68077211406388a3001a1ee445f803b1166094c3c889f116521f4401986d70b4f02d455d450f81ba1b5a063c5a7117d00ee45f8845007622f406387b9001a0a4445180f300fe1f62063c0c70bb200ec45e884504a60a8c2418b290066169c3fb86d7114615b406e8cff0c0205845168751078a07b438a8b6f09f20c6c672850f06d5170e14880f381e626f433245a780fe1b5c4a783f5055e27ac50c809b0b561fa22d0c9eb055d031e3ec80bf0a8e1b5a01dc03b0b42228c0638845001a156c3dc40c798d21684129803b04c6174c2fa855b0b4e04e4063809515cd169e01d825316d9168601d858f929e1b5a01dc03b1166163c451866d117d163e01d88b30ba616842c785f68b43186445f458f807622cc22e87b9001a166c422403b8076228c2c7859b854e20b201dc5e10b361f6414e85d3183e21f465687b9051222ec53b803b099a21122cdc07f117d163e42288bf053a00343dc857b88fa0ff46908c0d10fa22ec19085610c021d4438a84b28ab7263c36b4553853e1fda2a3c0dd04b606c45944523851a179a28cc0c5017e228c00687b88a1f112419f44c38bca1d04341873b123215a430085a509861ad2284c0991179133609e88be899717843dc84b5813e04f2259c561147d126e4718600892714dc29a8435861a2122214c03901ca262c55a4427814e1b4a1f7c47514c90fae1d5832e87bf14fc2e1895687970fe406f84328787120c037439b858e0374141439386160c0c0de8c5c8717151c4e942e58702115c17283ee871329bc4878b8084630e8c11885bb061210d41f5437b88ae340a1b0c0bd08550d7e6608cbb05c60ad40e842e3997625941718d6a86bb04ac3fb4347847a17ac39e85a4868b003409e88a9116225ac462430d98be0c321a1c58301f50c3642382fd813224220c6c4270675036606c818c82d70aac3e34123861a20fc061845702d6048c5418846824705ac091830d107e115c06187710ac20bf44ac8525189d05ae186883f021e1dc44b485cd061a20fc48b8c5f0ac205ac3a8871512b2149422b80c308260c6c648430d87fa34841868a3310950c3641c83211086043c23e830d108a0ffc372875102d6158410c8846861b11f45da42fd8b8211740b587510e2a030c167cd8d082505ae0b5884b1466210a0b5c1230c02120c080c1011035048e3f282a51842040665887c68127173c291406f8ad2011615286008003064c24480ab107620d463b86ef0ce21c14267892916021bac372867f0ea21c8c0a1860102d601bc1c986d90d76195c33d86dd0df6048c254800101260114080841f0ad2) (ReplayFast.packedGroup 6 0x21e3ae8023004a24c44f9404d88320ff400785530bc2001c03987390e821bb434180110ec206ec0438d93051e034c571841f094601340578a7d0c4213a4275846706c60d042a986ed15c6128c3bd84f30f2a034c34c800714fa188427583c5031616742bc85770c26007415882728317001c0afc5690da102be2a9800f00e61cec00880070ec2021c6c9828f009a11ec16e8abf015e1e54099c99d1b5102be18d87390dda02bc190854b0ef502be2a98029004e04cc3bd8c2b015e1e42099c02900460f841b540af8afe1472039c04d0bc5004603980110eb901ce2a98047851e00562f38daf0e7500460078023004a070408a897b01461dec51c89891a29003e2f0802900460094003871f001e00440238731002a11fc057831b026601342f1873b0e861d9447b870b02be118420080a3022a061c2678073078a1e542a5836a82bf001c398844906421dea099c007008e1cc438f801508fe04e400885530bc2099402f80590046009446381cb0bce1cec47b8cc8815f001c02387310e3e005423f85530bc2099405788c7157d02be00380470e621c7c00a847f009a26542f1404d804e008c29281f90496163a00ac00700221d8404380070e3e011c398847d0aa6178413287750efe006437f88c70bce1d1439d874311f22464385801505660ad4057804d0c020e5c612896505d23472026c007009a1bfa057c007015e1c7a048c47d07fd00562a982650bc2231c003871f0dfe179c39d87390d32011c398847d002209bc0998091002a31da099c0070e3e154c13285e1118e02be02387310bce11f44ca409188fa31dc07a877f012202bc334804d1b3d021e0d98023004a02fc08a40478022017c02c8023004a001c06180870dfe043c08a80470395021e301801100e3030c2844011800e1c7c6c98553051e179c39d80870e6204cc03880110f121d0c38588f70052009423e8c31094629f42eb84370b92343c2004133801a180c3b8408780e2154c6c9828f000e1c7c030805f00b2021c37f8133154e0aac0c5413380be01640e680110f12003c21d83f10aa6364c14785e70e861c2c003871f0bc200a40128193026610dc2518b730ec203140af8d6d1531064e1f88029004a11ec26484a30bfe10da0c5c0f30ec1021e0388087000e1c7c2a98d93051e179c39d80110f12003c21d877b07e21d0c385899d0bc200a40128537026610dc2518b730ec2031457e8a988267154c14780070bb6007447686d0810f001c38f85531b260a3c2f3860300221e2400783f10e861c2c014802508f6102c26484a312da10da039c73b133a01ca038c0870bc2061c6c980070e3e067c3b881930ec2003c235801100e21e22043cd930aa6001c38f819f0ee20a3c2f3873b133a009c0118007010e07e42a2854b1aa20072043c76504961e5429980738aca13e2038c60307fa24e41f880590052009400389010f62098c1f78ac28023154c6c9828f0bce1d14324800f000e1c7c2f0841908ca0ff400880a3175210ca008c0070aa61c7c6c9828f0bce1ce437687450c92034c20e8011020e067c0ce84a50aa6034c14785e70e721a643bf8019097a09c410f87248023154c6c9828f0bce1ce434c8a71000e154c6c9828f0bce1ce437680d30bc2003c20c846908ca107425188d314fa0ff41a082b100e21e4419b85d50d7e1b0430a86b90af2160c3ca83410aa60a3c2f387410d061cec4ce87750efe14cc58f801109ee16741c6832880e3001c38f85531b260a3c2f387390dda034c2f0800f083211a4232841d094a128c46986990e7629f43a086830e861c2c4ce8087002209c415883410efe087c282864d033a01c403984cf0b4611ec3ca854b02660c6c2fe84f6826700a4011836b103e18442d48614810f1404003818a8023154c14785e70e76267400884fa801f003c0998553010e364c14785e70e7623dc3a28649000e1c7c31987890bfe028c0148025000e254c20087308c67028c2a9800717521004219c9390ec1003e0078789000e1c7c0438d930aa60a3c2f387430e1604cc0148025085e128c26481930ec2067c3b8818700be180c31985d71a9610ca319ca0f097211b40ac400f8266154c0438d93051e179c3a1870b0e8a192439c8699000e1c7c0698633033e041c267807304de154c159800e8c671dc42848603800e0a9c4be45098e5e098a099c553010e364c14785e70e721a64003871f08f6180c3c485090146193c09985c1082218ca327c789097b29c42a94133800e1c7c0438d930aa60a3c2f386030f121424051847b02660fcc3194133800e1c7c2a980871b260a3c2f387390c061e2406985090146017c25b813305621d04341874511f21bb43ba877f0032120425e86ff05660c8c36844bd88f6018402f80590052009c003847d1302279c20885c9173a107425e8a7d0c7218543ca822d0af2147c29286478ac2167231cc61f0c21180e003871f0c0618ce23e87308c0700a401289530bff175c3ce45098e8a192439c86ed0aa60a3c08bcae301a6290a043c0070a121cc438f8029004e008c0128117023a021c0d980a30ec211fc52a85e30a4a07e412589971809045e00385090e621c7c2a985e104ca008c01288c70bce1cec47b85ff022e028c05f8aff0ec117fe02f8059039602fc043458f8a661e522bdc87112a22f8a2a9c769004a009c02f805900c2))) (q (q (ReplayFast.packedGroup 6 0xe2c43d83330a5613e4388890d0a0e15e41188bd5102108c621487b7116a0efc1c58265181a152408782a7049608c21dfc72711710d2e16083bf069510a621488a1001a150c4d285088a87150c45c45ff8ada1fd22a1c4291142003442188fd181a153445a887b0ac20c842a187190c8a17fc53587d7080b122405584048bff10a4450800d18c910a62ff8c65085117fe07a85e1096a22e20d5c1ab00d117be19c83ca8bdb10fc49e45dd856e18322edc23d14be178a16fc3ef064d04c609882de8853253c38f42c38b82172428881bd058601ca112c42903662ad207dc5d901f503de15b83ef0117183c30685b50116061407b8225020a0b6a2eac5250a5214122e7c3df006604da2d5c0e100b116a6199841f142a29fa2d1c9e30015164e4c7800a8b1f157c475424f929e002a003c007049d0436003810c838f001c0e3403b800e00ea172c00705c9025e00380968163001c0584201800e08022c6c0071965066e003819a8727001c1c9453b800e14ea1cec007073915ee0038d8a8aaf001c4b44545800e33ea29fc0070a8914460038cc681c7001c0714501800e14fa231c00719a5019e0038066870b001c46e4383800e2272121c00704850dfe00385ec86f3001c3b641e5800e07921bbc00711190c660038b268627001c1894317800e0c620c9c0070705062e00389b082c7001c1c2415f800e0c5a0adc00706f104fe0038804826f001c4434127800e21a2082c00710a103de003883c813f001c4124087800e049a039c007101501a600386ce80c3001c50f405f800e317202cc00700d100a61168432804f120c1bb402581ea009c3868a7d013e0092013c291004b29f40038319070a0de41c1885d062e286400140238a960f9408240198b0e0b24309400f8a6a15844e44007800e140401187ab02c61bfc0078c1314f9003e0148501000e008c3d581630dfe15344278193004e003c2c681370de9003e003819302be001c53e800f0a0200a42a6801900b2018402f89810e3e213c0c983cd06fe009a007c0070a0200a42a680190046118c2f887ab02c61bfc0078579010e1572011c00700321c7c0c985010052153442783cd004e1494030805f00b2008c22584570be217bc37a898106660c842bd8a7c8047140400380290a9a213c013819300321c7c030805f00b2008c012811d030e29f407b818b178e2602014c0070052056c53e402980e604fa013c0730a020184014802707da102c28882e90aae16440ad813e8b1b14040148025087a35f2280c00f0f310d0e28085aa845b1404116401d868600722c4c9b90039024e049801c84a3140412843df87be0072018c031003916165ee801c86bb14041ae43b38766007210cc2190039160e50d801c8aff162400e416782ce00722bbc5011ac10aa6154801c8aa7255c00e454f935600722a2c8990039150e28089a68a83333c00e453f9956007229ec94900391486543801c839f073c00e43818702007228fca7b00390be617c801c8a3b2b9400e45199572007228bc9410039145639a801c8a27298c00e45118a420072284cbc9003912fe25f801c83cb079400e4505958a007227dcac1003907860f0801c89e7145400e433986720072278c585003912f62c6801c894f15fc00e446b8a2200720f1c1e30039119628b801c8867175400e442f8bb60072205c5cf00390fbe29f801c87db150c00e43a58a8a00721b2c5dd00390d8e2a0801c867f14f400e41e78a02079a19ec50115490c9e28e801c85d3147c00e42dd8a02232215bc583003909ce289801c84df13c400e421f8a020cfa0e6c5010a9d06ce280833c833b236400e4137801e1e64003833314fa186c09b419380e61e520c5c00f0f32017c02c8023004a115c4eb8d00827f018409f4163800e003c53e87990aa609946bc813c82b7003c47e8798826f04dc00e855318ce1c446284137801e2f243cc4019826e00643ce4137801e1e640038789026e19b453e4137801e1e640038731026e116422e8d93001a1dc431385530ef6003c3cc8bc902b504de0038731001e1e642a98023004a04dc3b889b306ca30fc6c9877b0a86056e2c9801c826f001c398800f0f32003453e8a330eb903de0078c130f31021e160862e80e71e740078c0d0f31006600787990052009460c401184aa0a9c4cd400f80b2018402f80111302003c00c85190eb9006600c8553051a154c13280030f3900663b880f700321e242a98023001e0164030805f002226040438d9301a60a3c03987390d3212ec0b1827102e2087c25382b70d521c0207bc0190f12154c011800f00b2018402f80111302021c6c980d300e6192c39c4087838203da00cc05900c2017c0088981001e0fc421c85ff13ed00460078029004a00643c48011001a1d74222842f095e1e72008c00f00321dc400380110ec2021c05182ad03761e2402f8059000e29f4257832711f604dc48040878ee2001c0088761055a003c0dd80730e7623dc00c878900be0164014802514fa12bc2eb8621064e10bc47d84370882100409b85c908f6056c3c38087167502be1538262809b0c8455f4019800e013437f800d0eba154c13285e1118e003c011802500321d844988a00810f0e941f64019801e179c00c877b0912337200cc00d0eba154c01480230eea1dfc00c800708b6021c3b0835f09121e544ca83e11715) (ReplayFast.packedGroup 6 0x3fc257889a81ff0f04449812707720edc44483a108a211340c687af01fe21ca1d0c8890742189c43943a18782224c09383e1074220ec33685e50e72226c48684b10b9e0ddc27d43a18782224c09383bb076e0e8428387210d92226c25880690afe1ebc06181c1023e0c2401a809e8aff0ee41db84210192034c32543a18782224c093833f0afe1ebc34687390bd20a3c1d088088d1b0ee41db86ed08420324069889b0c972cdc404457f87c2030c0e0811909de060c24780690e9d0f061dd83b50ac2190c2ce421388da11cc20741278c96084c2bf8127112e0f044b8880907720eec43981b30a562e5444482870f5e245c0618d5c824f15fc09388730a52173c344c90d0e723452093c89b0426192c34383e109ce03a424786670b02184c093831c8aff084c32586870afe0cfc1f084e701d2123c333874f094e049c309889a8aff21cc32582130d0e0dcc02a8053009e15fc056842f17c2084c3258687091e199c5b1889a8d0f0f7424a84e68aff192c109857f112e189e68a83b9076e189a325c21307720edc227843908a2113444b88890f5e21cc19d80ff81fe345439c86ed0842034c44d83b3101103fe29b83b9076e0ed420d864b0d861ce43908353126a1b2407f42139126144c10988970c9e1a1a109c8930ac2144c1094687889e153a289c5330a6a149c44b851310e5193e1dd83b7076a193a33ec4e90112139a33dc5d7095e2d8a2e8c5d10cf3110c2fb466d851a0a44336441b87720edc20d467587c216f2338c885076e0ed429b8321069e341c2f1466d901234343d7465184ae1aaa318c455089a1ebc10dc2910435084e5a182130e59074615181d0859f158416742cd85160b32315c65107d9021e16080868697186c1a5401f8a56007a1c7c28b071d0e7602d839c8c07152c30144b581ea12d22f7c4490bdd006630f80188163017405844bb897618aa316c4bb0c59118625d8460839712ec0e5449f8976127a24ec4bb093911a625d846889db12ec31843e989760fa225cc4bb097112de25d84b681d313b407444eb89d603a2274c4e901d1139e27380e889df13bc07441bf837e03a20e1c1c301d106a60d480e8835b06b407441af835e03a2248c49101d1138e27180e8891f123c07444df89be03a20e0c1c101d1135e26b80e8887310e40744445888a03a2220c44101d1116e22d80e889c3138407444db89b603a21f3c3e701d1136626c80e887c70f8c07443e187c203a226ac4d501d1134e26980e8896312c407444ad895a03a2255c4ab01d112be25780e887bb0f740744495892a03a224cc49901d1187630e80e8892f125c07441b5836a03a20dcc1b901d1134626880e88c5318a407444dd89ba03a2311c62301d1114622880e888bb117407446218c4203a2221c44301d1113e22780e8837706ec07446198c3203a2226c44d01d119a62f38ceb1695199e00486aa8cc700c4404465388fa2d2a326c5e10c9a03a436387070ca5116622c80e885d30ba432b888485d30fb420583b9076e19e439488890cbe108406480d31012078c14285c705d1197e2f0864d01d21bb43818653964a067c3294657801a194e41d861b113519461dd83b7076a14942a488930c9f158438e464d912e186444d464b8a56173a20dc6ed083518ce1dc83b70bc6189e556841a8c07092c4f045cf876e0eec283456798da22921e3c4cf099201e45c64359878e1204267435586b20d5420941bd8c3e06f22a0c61b058e0c220cec5cf033912ce37388ff096509b62868d4f0a81094612c82d10bb2094212ec0dd13d508c612d8cbc81d320ac07487b70ace210c12a825d0c0608c445b8291117210cc13680028c0703a43db8567108608c445b8603052223b43fa4603917203a43db8231116e159c421829103c6000a2d0c3651781097611888b70fea15b429488e7046231fc45b40878c3e2c5c043825c8acf2dac3eb8567114212243fa82a501d21edc11885a1116e15b430087510e2a251c5b78aed0642180a2b3cd7f0acd180e43d85e707420a3c40845ff855a299a2d0c231116e22d43fa85898ad20f7e2998a58859f14cc47440e999de1fd42b680e8821f155c20840e9846222dc45c80e914b2149429485370a6621ec45a80390c3e092c0fc854103c2027c331805881d30f7c11888b7021e03a43208231116e18044ef882b133a258c15587d7091222841678231116e115466f887a837b0e1418181bd013d0e4e1538392859f26742ab82ce8acf20ac057c255015d150e2458dba87bf22e43fa829d054a27fc41587d710860b04395410f87be043c4158cf113d50f7e67887f507be0a9441587d711e2276a1efc3a707be10a612989a317be144409b8a9302290f7e11888b70a521fd42b680bf01861f5c4508489077f1d3430043a784a60aa21bcc3b30a0200e419d408786f2021a1d0c1e3154204dc1ef439b874e0e841b8438b8a9e302453f423188521edc1188d2c85cb263c061845704c617241898412846310a43db82310ac20b94049887b0702228452083210e3219141ff8a611a5d0b96118829d11720264172881104be098421487b70e3e03741cd85470b410b9662887150ea21c643428711121a1bb429385610b2a10a43db88d10e3e2be4455821f05ca2284690887b06660c8465f8a0d0b5205bc2b38b54846317fc21487b7077e28d445588b50b12)) (q (ReplayFast.packedGroup 6 0xaac15387d3107e139614684e48a73229440685330fe21594128883f0ace300c14687450e8223e4341859f0a721566406828d05621cfc17845398af21fc42b2860f11d610ca128c2a7058214e2009c013104e22a412a82d104a2154a009c8270556004c16888a8802709542a988a901f627ac559822d0fd2026c009453d852203b229cc303060a06bc033408b856e0cfc045451385462932014c611052600a430944fb835e070c02c44e5809e21d2262c2b306e5130e14885588983346c3d943db91ce300a183c3e507b6152c2da85750abe0c1c64d851f11510c1e413855500b2017c153829702e60c1a256c3e106dd129e1f380e8891b22a4312892288ef152c33a44738bae12bc30844718b7a18142db446f8962182c231c3770b7510f623a84b88837026420d8a771185106e04c841b1106114c4e785f2883715a4152809914060e2e22785f68447220c4198cb10fbe088c1bd88a884470a7c11188c3047a14d42b28b0508ba12241c542238642188c23f856d16e218020b2c4330bb901f603e878102b902ee15082f702ca15a439d874112321a0c2cf841b04460b8a016c02d125e02ea218c8a712ee02641af413d847a04f43fe4427866613021afc45d0bed013e027835e8837013c261440b809e109a1ecc04f16250b8e02782e283a3013c0e842cd809e0b321e0c04f1b090ef602783d880eb013c03a43bb809e32721dcc04f11bd0ede0278bd28647013c19143b5809e33b21bac04f12390906027824086e7013c4b24363809e12321abc04f0ac50d56027837486a7013c31d432b809e1aea17dc04f0db10ba6027863e8437013c32d4213809e1b4a102c04f0c7906860278a22824f0f8c1b440fd88ee172a07bc7a1001a1f92029c12701ee014c07e40f780a603da093c2c705821ffa07bc127119603da093c2dd0bc61cec47b896f150903fe56484e50e75014e153829d0a52014a07ec61f04960c0a07bcd3f0f8603dc15287e081ef34fc3e185e30e76246423f8c7d0c01014e23e81a0809f013c44b83bd00a502b60d7805880ab0f8c0e180e880a70154029889280ab013c1dd889680a7014c439805501fa221405683db07c20f9432987030dda1b2c2178517113614642ba809f01ed02b6029887300aa226c27d84bf06ed01560278897015a01541e040ad80a621cc027889701fa221423e86530cd21c0c37686cb1136175c056883b04360a343d78809146203942248607086233140af40ad809e225c44d861f0781015630e889a80a7013c44b80fd0ce1013e31580fd110a178407f821308fa0dcc02a8053009e0ee41db83b50cae1ebc3788099147a02b207fc0990be903f610288970132049c4398205112e0cac1aa85f501fa1ebc10288970a560ba207ec3b9076e03fc093887305f62224102889706561ebc1aa85f50cbe108432683b506a603f4592841b0e050d56102862b112d0cae07f812710e60bec4448205112e0ee41db83b508ae030c4ac852510e2249c37842fb840a225c21e83f1024e21cc07f83b7076a0bec0618959005a104c292847b06361c245a542fb840a225c21e862b16ea05a2093c205112e049c3d7809305f60cac4ac42fb840a026444b4127840a225c229812708160d8c2fc412785f62224102889708a60ee41db83551012034c21086f30cbe198409385250b9d0d56102889708a6174c5ba832b8d021494327889285f7081444b84531a4508161db83b505f621cc29b85e3040a1d0c18d8c0685f70cac2e380ff08de22242318355121a0d5c13786ab15620bec3d7821b0d1a20ea1aac0ff0656171c2e283b9076a1c0c1aa84c485f703fc1dc83b708aa02dc497847b08e22d2c4bf82fb0e05118e07f846f11120cac2e385c50b7e0d542318b4b08261c0c318845510761a343d7446f8656171c2e285bf087611bc231841288df0cac1dd889308da0ef629483bd06ad11b621d83a10af50cae19583c18776224a1d0c42f0672145c2378ab086570cac29486510aae226c21985ca86ab03fc23d84830f9e03142ff84110c6220ea195c32b06360edc1da85e30e721d0c486868506ae0d3c44d8873056e0cfc28e863311110cae1dd8893065621cc29b820486570e843d7832b08aa226c07f8b4b0e0624341ab833f0a7a00e41b880c30aae0d521d0c3bb11260e842948204877714cc1e043a191360ee41db833f056e147444483bb0e721d0c376870b074210821ddc5e7051e198a1d0c0ff07722dcc3e780d300fe20221abc5290b9d0cae07f847b09062efc3e7420581fe0ee41db83b50bc61ce43a186ed0e16131423d84830f9e031420a83f1040903fe07f832b0c42226a195c0ff1136187444983a11076084c195866d06ae17921d0c0ff0a66084a1abc0ff1136187444982130e821a0c1dd83b50ac214cc2ce432b81fe226c30e88931076084c1dd83b508a211343d78873052214e42f287410d06191a109c8970c32226a07fc0ff112e07be227818d813217da093c5fb112d03fe09380ff0a4a144c29b8529112621cc1f0818d094e16ec1bb84b1113506360c683e1089a049c10985bb06ee091425681ef15620dc2109c18d07c2113409384f103de0dc4558846d08e60dfa0f7c44d024e00dc1ab8059042605e4333849509dd06361f0844d024e27641b3836f0656063427884a700b212b4333418d8b7607bc19340ff824e) (ReplayFast.packedGroup 6 0x22c2047c0910dca1d440b7873b103201143df808f0fbe0afc1838221008a1efc006884b013229dc2fa88c3001e273a183c0450f7e0034425850f118a312c1e187fc857f05bc39d80450f7e00344258819057e18a44d088c3118a0a3c0a942bf82de1cec37780450f7e206415f88c5005217442848883185622c215fc50f1031024602280910f7d088628788c482df01143df88f70123023c20287de811f01143df800d185a212a022c045057e220a028c33306421ce439d87430dda24344ce8685197e107c537850714fe28341a7816f0442165c02b4045811e23140228529071101161cc845b01220d9440c8051008a1f7a028c0911a6a0a7404788c500a222a44788d3710960a34265404581220d9440c837911861ff401c83a506b60e6422d8051115211fc2b680450ea21b945b7831b060d0de604788c50a660e22098c3c50b2e3002048c2bf110600e404788c500a222a404886e511ee1d4439d837908b611242f18a910bce149429488c306960d6c40c87fd051a212c2888cf7022a15b4022885302621f7a022c47f00890de604788c506f2178a1d7c54b07c20dc2048c2bf110602441ccc379071102460488389811e231469b8a5881230afc441844908b6024418d8039011e231402888a90a4a14cc29484f511860d2c1ad8819060e1f7c05f858d022a214c098884b051a2a0426541318b1a02fc02882ad049605640aa830114fa0ebc0c0813109390c1e3fe805111521124458845b0072023c462847f0802028c15280270c020a343a5884b0dda144453e8115024a032402c841f0662008a048c2bf11060144454830701220de601c8525011e2314294853311860d6c67b8175023e02c402c435b83c22752048c09108b50d2e12981e307a21402183cd3709fe023c38988c4857f0afc39d899d011e231402888a90a6e0c8406387fc857f023c68a88c484470fbc0f18514834b094c515412b82de08841de408f9a6a023c54d884a811f1ff40288d211106026445482230bee242422e8987118501460618557011e231404c8050811f1ff453e8d3504be030c437808f025a34342f680dd1096114422a88b10552220c29483331a2a1ce439d8741121a26743418a6f0a0e2bb442c82210ade0cac679408f8ffa20640d2884b051a023c441853701d9023e40c81a510960a343fe8a7d1a6a030c2ab886f0f3600e44bc845501b624bc209811f08f60c6c0c3814d01621f7c0e5848f09c2138c04784e5046a230c09583ef0e9d069654d8d34825b02d406e84288167037405981b119ea016207dc2ab154503ae29886f906662f4205dc5e50e8a23e405d8bfa81cf06e402c408b8a620e2202ac44100a9021e16280e704fd007e25581648027007c09688a7010e20fc04587f1002603ac076c56d11d1022e009801f025a021c41f88a701d622a421985250a6e03b443b87b30116052c07d81a502ca12fc25b41a58a42145c1d4857481f700e41f0845b057d021e454801f002610cc41382a7010d03ae148828d0f66203445480ad84a609b415480e506f1023e2b682a112b901561f084af00aa006405680e8803f03ac3d9812d114e004c45480fb060e20fc00f828f011e203200fc0fb0026007c43b854b025a229c0d28307107e03ec45480eb0f66007c43b80130fe20f141f283e1013e0c0c2b6829d055a2fac3e94307915203ac3d9812d0a7a229a0d2c58f0b7903ee45480eb0f6604b44538013049614f441f40eb803e21dc00980eb07ca03ec1298b29115103ee4068013003e21dc09688a7115203ec41f828d060e06941bb43078072152c0fc833d11d6161c1ad40fb9152007c43b801301d604b4453824b0c060cf42c3830681d722a4075801f10ee04b44538013034a03ea136c25319990696125883f046a00e43f8873103d2095c092819b030e069440687d3053e27e207dc0390a96018c0fc8731067a095c06e89ca81d7007c43b812d114e14a4009854b00720ddc07585bb03f201642bc81d5122209b2075c54b1415007e009801f107e0d2c075880d025a229c3d9828f11da1fc200fc0eb101a04b4453828d003e03ec3d9401f803e227c45485d7025a229c29480eb101a0a341a081b30fe217a439d899d0e8a23e41cc828d0a521e0c42b856d03b613dc18f8322873311141e5873081f7000c45440eb84a6007c44f812d114e1fc4075883f054215b467486011152209c16880fb03a611cc1cc848305260aac3e94389894612bc0cc8cfc81d7007c44f80131152094c4fd80eb00d2023e59782a7104d007e3f884311152176400f883f058e28dc0ea856d0711007e21888a90bb2094c09688a7003e0a443d984c103aa1a2404744c19b2a28b200fc8a9003e07540e98826886304b445384310df21cec4ce8d810fe110c6406812d114e004c146828f107e1ecc1a5c24b0726209a096c013181a22a2014c54d08b217ea009c8a9005220fc00988a70b9a209c153834a8053004c41388a701321fc4452856500520aac3e9812d0f6617dc218898319f20582096c8a9096a229a014c8a9114e12d42604013904e004c01488a880cb0954181830500ca019a014c8a5101a158c12a85330fe2159429c812d107e00441608029060605fc033412d914a203412a87f1047a300c14687450e8223e434181a30ab2167c3e98029052a15e4096817f0c5e12da2b1c78310ae)))) (q (q (q (ReplayFast.packedGroup 6 0x28ac0ef81e30216016207fc0fd010a177c0728445045e28ac0ef81e301fe1fbc02c8389021706140d98ad081ff00cc0df811c81fb28c404240b7810a177c072800704a60aa45168a0519c6077c49e844903661bfc059c93d088a03941fc80b30142292c0be8475087a27ac09a4085810a22c42ec80b704620c4a05bc08506260214458825b165200cc05b839f0752176406e828303c607543f98007108207b40f4847101fa291445688af0a4e08f42b280ff159102de1968ac7065d021604281ed016d03fe1a0885b0e721cec3a0890d133a1a0c28584f70b4a0cd41c6832b0d7d02de45885d901fd021604280b701fb042c45888790bb203f4457811b0ee503f64588b2900b61fcc09688ad06ee178401985d90dea037412e8cff016a0a0c2a38115037e0224230847112fe15dc07e8134825b00cc43c8007108204b437a81bf0b4d04b6564873d10b1046e4ac889f001e117430c85fa821722c42ec810a816f096c37a4085916202141298b28810b02dc45688b10bb20214085c1e301ff08c437a408580720d0442d821f0a4e2a241b6836b115e11540428ac9113e075439c873b121a2674285833506ae1afa05bc8b104a62ca40cd8023043e078a058c03300b100ee427825b007600cc59488828077213c12d85290076220c594887701ba17840d98cff016a04542a385e3030e06fc3e6874308c211fc3858865149500ee42780dd04b6001c05b897f022a046c0b98451129e05140e5803b016103861168ae0807727ac4104007807609fc07280dd019200e40ce83e3000d00ee09680e1000e00ec0ce85290e2635446578603109d0386003803b07fa17840ce81df03d2042c06e80e101ca09e41898059043e07340ad80ff00150736085819d01ca087c06e8313019207b4003836d07c5056e0e6813c8217056c08541cd804611820adc27b04ee04b418c410b82b6077c28881e903c900ee01d81cd04fa042c0ce82250dea213c00381cf0192030c0ad43e3909e073c37a427d821611540c5403b807609f4161c4551a1909f601d854b114a001c0ce8a910e76267457685650fe100ee01d81cd825a1cc201dc19d000e17840858a7d007607320fac92b09dd042e06e80b702b5001e13e8007021604b442740078ba6067401c80070a9a307c22f821f132d056e4d1810d8a220452085c10b01ca268c13f8511023a04542258c8e821707d406e870d03ea0384085810d033a019c2a084570192056c454833319ad056e61a81f4821707d40708341033a0f8c0ad81c10586144408581df04fa15144b8842b0c360fa444f800f11590fa662688a887c707d406e81f716ea1c320adc1f501c2019c08f815b026e0796130830082b707941f1811f017e07d4070806701ba0d040ad83e9009626a21f1cc2904fb336c0fa41e583ea079413e81f501ba1c344d085f683cb03740f289a10e1907d64d1851104fe04540fa8c8e84ff07ac019813704fd07d64d185110056186c2a081f516310f564ba891f11010ef64a285e2873321fc54588a4871300e422d811c83cb0c244db8066839f0ccc2988b3d1a09067629f819d03c60d940f2805d04a6154c0968a2b058e058c18b8591039d079612981e486ff06fc0d6805886fb06fc1bcc3e301d10c1e27584e907c2119a17cc44d057f0f8427742bb88b62b3211cc3e10b650886147895e82df1ecc3d28d750f3d05ae0b782a702d505be5c3881a82d300e422a811e827b18a40e0830881f708e45d9409783c61682040c25716c901ee040807b06d502461f081b508b613ba047c4f30b6d01f63a1870b078d011605e837f082a1134196402b808a1efc03e800d11522fd404788c514c201f404788c5005601143df800d115229f41fa8099183e0d8422788830ffa15b45fa82610fbe0f5417c408f8ffa15b402287bf00fa0034454802b04a60a4447585530562179c3a2883311f235d428987de80fb212c419802b04a60aec1538045144e0df45ad81df012d00ae04788a9044203ec04882e100561784316808f1152125c03e40fb805617840b7402b808a1efc10380fb0122023c454881910de1e6c462816917ea22c414e80d3106635d43ef87fd057e076c1c782f7046a04f411d88c305d21524311848300561d441e08600805719cc34e810700561b5215fc0450f7e206404788a902d222c40698099183e2fd414e80fb0d5e1ac448c86730206028c2ab842b089e120c33b40fb811e22a402287bf030e0afc3ef8c2d1096067c24b80fb10650afe04788a9008a1efc0c882218442212a07dc0c501f629f2100c439040105a604c81688123023c454809104432a6c5fa40918122212c110807d906601f4155816f8ffa05bc3ef407d811e22a415f87df018a29f41fa812900f90afe425816f0ff9088642580910ffa231404788a9103201143df886f0f360b340b784970fbd05be40c80450f7e231414789bd103201143df88c5053e064414782f7071e076c11d86410f360ba443783c119422d62048c08f1152206402287bf013225ac28485f704422424458844f1186034c048884b084e1ccc42c87fc812330b43ef80450f7e106c3fe408f808a1efc40c808f064202440b782218132273c2fa4091808a1efc40c808f0642220c048816f918a143c39d80450f7e00344258c2d1b5e1f7a048c0450f7e00344258c2d134a03544e287df01b2) (ReplayFast.packedGroup 6 0x179c2f1850f051a1e843f2852507fa021c29985370a521fe43f5803906b61b4428880b5024a045402c80c901be0f941ce87f307d62aa403d405580ce07cc0924019811200643fc83df010d00663fe8087003a1f8402a87f30122027c0c384fb038200643d084a3051e1a4a04fc0910496187418482c10fc5024630e8087003a1f843f280f7051a179c39d8c7711ee11ec24484030f8202440e440558c3a021c00e87e1095e01543f280f7051a179c222873b18ee11ec24484e9036a1f0202ac61d0cf612bc00e87e1010e092c02a801909f6039414783090f42027c22283e7017d03963f5824b010e03942f486f90a4a0adc60e83a310d903963f5873b11ee28e2044c5610ff202243d08087003a1f843fe80e511ee1cec2f3828d0fca263430f83930fc5039654287fd01e603942fe840081e71fe430e801d0fc2021c14687e504a21f8a072c8f70e76179c04340898ffa02242b087f8811315ac3f3821301ea03dc2af824b01120fbc2824089810e00743f0828f01ea03dc12585d50bd21cec4ce861f0112152c65787ea8113021c00e87e1051e17a439d899d0e8a192439c890d0dda03d407b824b0d8216d42de85790a0e32bc00e87e1010e0a3c3f5833507c2045c52b401d81e6021c07f8089003a0994129855300a61ff2044c0e50e760224068801c8113022400e80690ff22a4404340e581ca1e8407988f701f6032c5bc40ff803a0b1c3fe40fb91ee03cc00e80cb16a101a6314830500d20c0a072c007003900d622d805d006a0394490811e80d306bc03440f38fe200740ee80d1854e1f8a044c01d010e178c04485370fd5022629481e3074a049a03fc0870522144c6ba87c0803b1f9407f87a1010e0a4404487f10ffa01fc3e080f303220a8c07d87eb0a6e17ac35b874511f2144c10a801d055e077200ec2b10ffa01fc3e085d90fd600743f983f1087212bc50c8615085a06cc235401d8562021c29b85eb0e76246439c86ed04a61f9c00e8601091603442a9401d8ffa176413287e70ad6158419587f90d46187415c801d02da2f5a07fc0890fe2030c4fe87fd00fe0abc12e86d081f7021c3f280890fe20b0c3d0829103ba1f8c6c480f304c2094c22680870aae1044209848f06362ac41ae83650b090386226810e81b318742394089810e03dc06c87fd04da038416b810518f203ec13c86d1016a33fc08a84490112078c0f6821f0a520dac2f1831b11c103ee3fe85d901ee08c436840e181ee1ff412985d91a8e0a0a06ec61d0a31036607b83fd04a6021c2f0808508321ff44f88b2900663514368826119fe0374230837f0229024e2ab842a810f1fec04980870ffa186c0704087810e1fe417e87fa810f03fc3f580870fca024c07a87fb0a9a03542fd8453088e1fc43f980d90f822d441218bbd013e1ff206cc0fb01261fec06c8b1a81ff021c3f280fb01261fec2b087fd12ce024c07d80870fca0a741448b50810f021c04940fd94761b9c47f842481f71fec07d89a1031a1fec22187f3089e1fc422c87eb01fa03ec4d080930ac203fc3f080d30b52142207fc7fb08861fcc22787f108b21fac07d89a1012614245af80a301562d444fe40fd8ff603ec4d087f901fa1fcc22189d081fb1fe43fd80fb1342152401487eb01fa14243fd80fb1342024c6158b1a81fb1fec2a480fb134217ec22787f101261bbc47b80cb0f8206ec5a88c7281f7024c070c0870fc90346199841f197e0cac0688c3a81271e843fd809301fa14942a4854d0ff21fac3fe80e101fe18642f887e5001e1fc408d80c3001e1fc42b083cd17460fc43f98333135a0c6c18f83cd0fce1d8c209841707e211ec3f988d7066603ec11f8b8d0de1046e14e82e481ff186c07040fd8ff603f43fe809901c2185c4ac87f90fe2003c69087ea81271fec07f80930fd503fe3fd83810fe20fb407e800f0ff208643fe40fd8ff611742fd86190ff903862e689e90fd6245c3f88c0d0bee1fe4007845c810f1fec25a87fc8023231409b82c70a3603fc070805b026e094c4fd8087028a077c163815b01fa09d425b8011070e080c0bd40ff826e05140ef85d901fd038609b82c70bb218e409b811b058e038428d817b81fa157450489ea82b718840ad415f8c52056e27d8308829f137426f8308828b04dc59c88c4826f03f43de8849001a229c6c188c500fe046c38683f5055e27ac50c809b06861fa2096c17b08f103fe44a870c810f03fc03381e9010e1c3207fc1e91092231407e87bd04a6074c00680ff114d046e07e811b0f7a212400688a71b06231412981e303a601fc1574127858a04dc0338a948237025c2ae411183360cea085c2c7005503fe03f82af1b05022e2a5808a81fb1574462825d0e19039602c8c79037e049c08e83311acd02fe0df8033011a047c0fa814f09dd02de2e485c100e502ce1958c3a811700e422d84ac810b021407285df0216112404581b303c628b2045c08501fa022c12d8a4f03be02d4059408b81fa021407285df022210dc0c2810b087e112c07f873103261c3404584b90ec2041405f81b081170214085844901ca022c01d83a6811703fc23f80b7010a03942ef8111086e094c154808b0055044604285df0b920fe418c410b810a177c0858a490796057a085c0850236042c49e811119fe0c5208dc22f0109042e07e808501ca047401c8033045e)) (q (ReplayFast.packedGroup 6 0x1ce4376803500b1014e02987c701e61f740d587c302f6063a0d5c1ab0faa094c07987dd0a521f7c07987dd0bc61ce437687c503a627ac0ea80c9077a10742bc8c568357014c3e3800d0f3e10640bd80f30fba02143e1818f851a23aa029c7df00a61e7c00c81bd031e15a40d541bd85c205aa0c7c0530f3e1f7c0c781ab8fb60e140d581bc831f03cc3ee852d11ce2b22029c0f30fba1f7c0c7805301e61f74287873b003215b464c418f8c4209443e240f381e61f1c2f087df096a1e7c04c818f183e0dea0c7c0f30f8e063c2f087df096a1e7c3e982031a421f32101c1f5001e1f6a0c7c0f30f8e17843ef84b50f3e040e04c861906bd03ce0fa87db0206268401487cd0a6a1f143ef8099058203cc239838b0faa1f4c00c8565031d040e17081f50fb6040c3e6800f0fa607c60b58d768207153447e87de819b03340528102838f0c842b681f080bf017c0e181c683eb303401541ed810a203a0f2c7ad001a21da0eec33d03f1073e2068bf083670a3c17341b19002203400687a2817b02f40594137801202ce01287aa8157003418688390dfe158452089e30e321f1c32280ca808f0ea41d6840e801702ac46081370fb620bc0d8800b0f7602cc4238097102a06cc02388a4836702cc42381b3105d02ce0d8882f04aa02cc40a81cd118502ce00587bb0156230414882650006230a03ec0fd0031002e41781b104aa01f442380b3114a230c0e68815015623044338793003203f400541cd85a2154a059c1cd10fe01f442380ab1182219c3c984551a1a002c0598018839b02ac460834100323014068400b905e006409b87db036201f442388c3086607244528489054602ac460800b04ba15b440a8601051a19020e4c255018611442ab84131a0610442c2848f156101f641782a70b250196153839300fa0192079c4330c42147c07941b18156230416e819d81a2006209bc1370f7606c4423800d114a35d441740b3902a0a3407f407580ea05c40594137996220ba095c56d020b2b742f140fd851a041207dc25313e102ae05588470bc2230c25a87bb0b9a291c07d837b114903ee2f080ab1186173442384b50f76291c43f80fb0c3202ac42385e1118612d43dd832101fa2e1415182a119621f0207ec47d07fe1b943a8817b0c0103ee05588470bc2230c25a87bb0b9a14244f48a350bea17dc43f88ad0a4a1174190847d07fe03ec37040ab989604dc05581b10fb612243dd850913d22ed443f40ab8bc204dc07a81b10fb6067428480ab07fa1e4c24480fd0ba200a4456887f08020e643528333064214ac37086e7151a1bb4486865d0ad6107c2838a0d02560d3a07ec5e1026e03d40d887db033a14240e480fd10fd072617082bc826f178409b855d03670a9c12741b1855a168a0cec8c10f7600346258846833717bc01c83a50315025608e8095023d064e17486de831f29fc07d8710831b0cfc28e417f91ee35320bdc56d003105a61e6856102c1056e0a48262822f0f8408b41458aba05ac4b14137891a2292099c7b5001a227a091c1230f4d03ce310815b01e61842093c4a517b5046e5fd823b05420ed417483c119420bea08bc37f01d1041615084cb0bce15c43a288f9076d03fe15085e70e8a1cec47c891903b60c8c2408dba81f70ccc376890d170632fa07bc2c10c1d03ce258806681cf0c8425983fe81bf120c0cc895c81b314dc068c5e30e7602be4ce856d09f1027e0d480e680ff105403f84168113004440b408784ae1bfa03fc3f108d101f6124805e80330064057407b8bc604cc39d40798906252a00cc1dd003203443f2404f854e019200ec47502fe12da00cc0190fe2027c3fe8087003a1f8414685e70e8a23e4057804f0ec61f9c3e084e50ff2175c03c87eb00fa199421c807b095e06cc499407d89ca0a3415882b50566036429b85e70e861c2c151848314b60f3c1dc40798f820a8c043801d0fc20a342f3873b12321d0c38580af009e1d8c3f384e50ff20d0403e84830332133c30089bf072201e41ec407d88760f8430e84af01be1a1c04484e6809f02bc00e87e1010e0a344de87c10fe6013c3f58763003a1f8404387e709ca1fe4170807d08f6120c245844d07c201fc15a82b30ffa187417c84e702f20dcc035859b038901fe00e87e1010e0a8c14680f280fb1fcc02787eb05461d8c00e87e1010e1f9c146807d00fe03ce1798513030e02fc3d0407f8ec600743f080870fce13943fc828d05621ff430e85190006087c04587a080fb0a8c14681990bce009c33289bf0ad601f2027c2a3010e00743f0828d0fce1d8c29b8d150e8a1d0c47c870b009e120c0cc8a5b0cca0d6403ec2b300f9013e043801d0fc234543a288f90ec61f9c3fe87e30e720d0427287f9009e0ac403f80910f41013e1a0801d0fc2187428c804f187a340c3d040e587e210e420840df8c3a19ea05fc0c302d102be00c87f0813f35d43f1409188a2340a044c48f10d901ee2eb84af0c3a2d8c15b8687183a21b2027c01d0fc210e422887f3187a1e8200cc087003a1f843f3876300321f9407b828d0bce1d1439d874311f22464385807b009e0a8c24487f90c0226541cb831b09ea072401c808908b60eba044c3530dfa0a34483894d14b6063c0cc82b3078e12a203dc7c116ee36243f140198032028c05787e28033021c00e87e1003211f463b86ef0e76) (ReplayFast.packedGroup 6 0x1282089c2c505820162001c22306320e1c1d680030c52092c0e085bb09b602d60de80519a061282001c1e904460eb418c8387062a07d40d6811d078a134c1f384db02c602d41218cd1023200c42508853000600cc02881c7115d01460188595022601420c1cd030942322208ec1ad070e0eb42dd8377023a134422884a105ae06040f98c8902290476074818303e6047218cc1f50a960c7418b8319039d0c762a583e10c5225ca0e7c45b00720aec0e783ae862f08643d387a3051a1ef20d6c1ad062d0c660d684e3062f1384231431583d206161f7827705c20b64269818508c50c4e1d68574861b0aa416b4307826e2bd2111c1f500220eb42af85751936088a024c25d02160b72001c049000504b60c1812c85ff13c42798aa100b1082619f820884a300042f18848828b00044248537028a271a11cc1e3149d051619080011092158429b8c22827f0a2416f41238a6606ca07cc3f1087209b40ea8251027d0306224821e81730cfc11c40ab88a2030407b8410810f123c1f9407984fa0b62000c079000200c404c8b9b04861bfa03cc30d000200c4227845310720f3422b87a70bc2006405587550e1601e404340ab8786021e06281448043008420f400181f21424043816b01f202ac41c800108b2153a055c123061a25544d24087810e048c07c854f0172000422c80aa8003048c000801881f3048c00c80f905fe3114000c2a500010bfe14e812301f200040b540b981721bfa07cc0f908b2195207cc1231072006418680f91082003c17f4087810e098a17fc099134a19e207cc56514fe1c6434283210a5e0ccc5af82ff01f20d42180c3310672234c42042ff8aca16a217ec37706390bee15482d885e715e4075828885d30aa402c42af87c20be42a584e702f207c41bb8a9f156104e609c82ae839704e40e541c58272127a0aac1390389012e09c804a826b04e409a400382aa000a0abc157000505760ae800282b3056400141a98352000a0dcc1b900050b9e24c800285c7124400141a7834e000a0a6c14d000505460a88002836f06dc00140b98172000a094c129000500ae30a802a85c3183401542dd8c2200aa16cc60f00550b5e309802a85ab12c401542d38c4200aa168c61900550b2e2c5802a85930b4c01542c785aa00aa162c2cb00550b06164802a857b0b5c01542b985b200aa15bc4bd00550ab6160802a8557182401542a98b0e00aa14bc58100550a2615b802a84ff182c015427d85a200aa13dc61f005509e630d802a84ef10cc015426d8bae00aa12ec5d90055094621d893a8263166409840df8546037a127c1f5060d03ee21780fa82ff12140bf4001801a000208bc45b022d01161fa8044849b10ec1d0424387ea0d8205ec24d017908fe22d837c84630fbc1ad422f849a1432112c1f50ff5040e081802a84470d94111421d84a6154a10cc207043100c6018883e84332004555828f10910146420876f086a20e429480511a29071e0fa88810666071c00c4215851a08f44818874842722040fa887e813f027c00142038f2e07d43c941f1895600aa0ddc7bd03ea1eea088c3dd043900ce1558002806300ac00c8031114e07d445280130c3204440198876822300c4453802b0b9a12d452387b28067159442c8535161d00c6018880d051a00cc00585e1003200ac00981bb0c3903ee2f78317031900c60158031010a14f43d940318066002c015841901a200c40f183b30b8e0442068c019017714a406840338bc2006401582e10b2a14cc00984ed01760a34148880d0f66094c07d8b2906fe00cc2d38730817708f442b8783017507a630e802a83ab12bc01541c1849618a40e0419b915e10bc4ba819a8327064c1eb41d38626155c209405f854e017a06ec02b056203720e8c1f50b2a32120e4c8af11020ccc0e441cd87c216ea0e0c1c1061507262958321135906ee453880d0f06215c07f40c5818a000a0dac7450e76046c47c8919056a0bdc2a183ba835711f430040cf8dca251c1ff80cf0bc5046e15187450e7623e448c81db05e6144c0c4811a803f007c015418f836a000a04ec85305320a5c0c0809c82f707d400540c18182000a0b2c6b10ea2330465d82e3056a074201ac45b007226dc01a40f7892e000a079c37f023e046401985aa80a706ec001c05300061f4a05ec54b041101a621c8cc480bf18a402f80688007000c17081f0800705ec07987dd000614a447380f30fba31fc0014097872a0d8a03ec23d0175015606180bc8007014c3e987c701e61f743e4875f1aee0a7400c807d00aa1f0c146818f0bce1d1439d88f912321f7c001879f039231bc1db405580aa01f602987d3055e35da02ac255039a1f7a029c0f30fba014c07b87c504aa01543e3828d0fbe07343e140558ec205943e280970f3e03cc3ee805300ca01f400c8af10f9a0e9401c81f905fe01520b2c7c5012e1e7c07987dd00a60194153807d0b2a07842888761016a07a418082c10976006457882bb0f99025e3e280f700a603cc3ee800d051e025c3e340f781ee006204bc0970f8503de07987dd0bce1cec07987dd00fa15a4056c53311c901f602987db07de1f7c219807d0c3a1f140b284bf0a3214ec1f3846e80fb03cc3ee80f70f8e00343cf80530fb61f243af80ad00fa1f0a07bc0530fb61f7c21982b70c3e03dc3e2418f88661f7a01ac73b11ee))) (q (q (ReplayFast.packedGroup 6 0x75403486fe808701b40218015009a094c0ad8073027101b60218015009a1f94018824104a601ec423809f03aa02b41bb81cd01c601b441c409f84a6206c039c28104ea0572021c04301ee005412e804d0fca09042b680c50aae094c20a80e50822024418d8841089a027c41c8d6d0a6e055c27f82750e220e9c6738284808701340188015008607a40058145107201cc40d80b784b209f40b5899f02b902b615c8ad4812309740ef404380860052039c1d500db110466286fe8087094c40d816b04fa010c03c4015809a000418b801503d20244005401580da0054000804d062e20043d38091108e03e4039844d0a960f8405682f909ce0b540aa803704ae08ba056c495091e03ca048c2cf048101b604881e900da002a048c01501ee0004026831710021e9c0368847018a039407080739082034c1208839067624d417987390dda01cc16b82b11af501ce25182d503e210841bb8333022101b600a80f70482200402687a7018a206c072816b04aa210409182b102a21bfa00ac04d0f4e000418b8241006200543f2856d009a000418b824100da07a42f3800b015a1cea036c7e5009a1e9c0008317100200c4036883900e6210405b88470a960f840488149049e06a40dc82e905f9052617182e701e7074c57a82970b6502de12085950a66088440d816b0946095411282b10365024612084a305aa2b8c1bb86ed039a2972039c1d5088201cc02f881a80e706e41bc404d809a1144048825d029203cc02e82bd00e602dc6538ba1023e135427182dc8123013422880910072054c06180bf09c600b20a9c1370072114406180bf1a3200b409c837f0012041626a82c905960b5a048c091009b01340f4800b00f60902026c7e50ada00c40268153048220e429b832102090136120804d03ee01ec423808b87c2022c10f824305fe0bf20fbc13703aa08fc02f81391a31017e0ea826d00be08cc16e404d80621f9412088390a6e0134071c489025901360188839028a211c02688010fca15b40718841067607dc13b83ef05120c9c0f08d1905c20b6401982d505b507de2d482691381044613b83ef0512160c1d18af481c70904644818f006220e40a288470a6e1f942b6826d03aa111407184e9035e11ec61083be809b00c4088804c82a7116c01c8d0a82231f9412081e9001605140a988390e76246409b848900dd013601887e5048207dc244804d10720b3c22d8039108e152c1f08243075e0bf41bb8111052e15d423b41f780da04dc41c406d8ada01b412041cd83d20904292852909260a240e6883883bf077c0fb407b8a6601ea160c1e3027d04de0c78c890575021e2268087026e2ac424a8416857f0b4464242ab891615ac0464009892a0022143c2b900b10a0612e807904fa266414d412d8ada1e1207cc1d501f20fc421c868705020c1c247812d09d219f40aa4281852e017a121c0630485096e22d82be83b309dc0ec424180022122119c23304130b1c02c41a38d621d440d18665047609020d7c2c905f503be13d82090381012608582d3000e09740d784fb03be268c140825b0092075407742838006139a12bc2af075d090e16a8116845b09640ae80c917ad03f616980fc823b0474277422585ae0a4c16e822d04ed03f614485bb07ce0702053c28d01fa0a7c2f389bd0e7606d40ed8919032a06240538372844709f410e415d84ba09f41414045882a011409483ab02b907de15e828083e709dc01541c184ee044c0e041d985120b820e9c0030ae502ce07a825701650746602800b0a6a22020e3c28905b10706144827b05b106b608582d3061105460948294821f0314087414f818a051e12a803304c5043e07b810e823b000c074827f0b710276150808d89361792002c4fb05820232001c1e9000a000c29482890309000e00280030bd21cec2af88e480bf075413682e0800b000c1d681f50b2a21ac3cb81d1023a089441885510aaa017c424855d00f2205c0a78881028e0b8425184d509a20754457809d01ee0614681852b0376064400b80d318720a1c58381d703b215f40528004813b07d445384a100a200cc644809d0231051e0fa814f110207441d6811d106215442ae8079102e017c42485550f2e000c2af847b0b2a09dc136852b115e051c15882c705920aac02c83e702a21e1445341518a5603dc0d68451037606440a841ad8a5603a468181870376054661c8d7b03ae19bc38880cd06ea13da0a3c5c104aa0b5c14d829309a20b540a38033085612820a7c1f503a20eb408e88310aa215741f08151029e0b5a0a8c2c705f9053e16a82fc80f3097403c405f80be157208ec3870625023631484d5061a13ea004c48f08a2030c00481d280a307d42ca81bb001a2122001c3ad000615442ba40038626088c1d681f5070e000c18b8629049602d402584a100a2137c26d814f0b7607dc0468112816b014c0de830a80a3088c18c824302c5000e1d6822306320e1c001818f09be0142001c3ad070e088c18c80030b5a02d408e84d108a212841708c8912d9047668184a119120bb205ac3ad070e088c18c8315000614942d685af016a07d408e80e902a20a742af818388f60efa0a8c3ad0abe22040ea81831a0622bc08c8031019216a208ec29d0a4a0eb42af847b08a2111401884a102a207dc08a80c9077e22042d488ae816b07040de80b508a2) (ReplayFast.packedGroup 6 0x92c021800a800b006c00a800305a600f4005824b001200d40af813d06120aa400b8053000a0b5c26b84d90b72157c00c80450f4a0a3c40380e30026011c2e082d8808f011c3e540458bd21cec47b899d09ee0c6c3d280cb00262a7416c4043802a14cc00d800305a60c2411a806705aa0b5c2bc8643178500d6169804e8037005400182d3058a044c03381c3006a006c00c856d054a00f4005800907ce060c275403d8032162400a40358006044c0e182c500ce042c15682b1002a178416981d503e209fc00d813500321624005800907ce0c742dc811d007a03c4233855b006a1eaa01ec06713520ec402540358ffe06cc414401f854e157200dc00305a60b1403380b4802b000c00a82d3009e157200bc2a90639005600182ad0ab90026292852901f9000e00b800901ea006c00a800305220a8c0c8801f003200d40f480f9008606441518291137e179c11b823b0e721d1437688f90c92144c59581a102e205b420e80d910f1005e00f800901ea000c00d83fd002a0064022800b002e07a406280f70079005e0f482910bce1cec00b85290a6e0a244038079104101161488533002e277a01acd130015007e001801500120a4407a801b00320a8401a81911a26002c0f480f9003e010e22688ed07c207a414480b905fa074c16a84e6803f002c0f4819105420a44059833b0bce27e43a28235046e08ec47c86490a260e3c59582b1036a015c4268d9b01d6007a01ac01b006a1134087403580360054001801905220ff42f3873b002e14dc0a78820802f15b448c83c9133a0c3c04b80c68013000c00d80150012005c3d180190ada0a842ab8035089a010c022813904fa087402a85291745011602a89fc808703dc0628410806b002400180190ada1eb4017c53711ce345200bc0090eb61ea4001801b07fa00541468019002e002c0f48035008603b4294802f0f49010e150828d0eb61ea43d685371a2a0aac0da811b032a0624262403587fa1ea43ad828d002e002c0f480f7018a00d401ec3e105f2021c0d4829705f900d62b687ad005314dc1ed40178a6601f2004c01b08a2030c2ab8ca70822047c004837f09c6135416582d705c2074c11540038036000c01a808880070064014801b002a099401a87bd062e15b4150800308320d14642823d0aba010c0c8895d08f60802001c2650052006c00a8019006a0c5c3de88af007a0afc00a801b003200a401a87bd04ca0c5c457803d0016011400b844d0a960f84026821f06ce157400185b308ee0a5c1bb808715620b54203840d025e11e2001c44d00050136017855c8007000c157402f87c209dc14480ad035e0614170806105f1005e01a88af04ca0c5c3cb886b0f7a220419d804d0322034c06e82b3056a0ccc2958c39002e075c20f86f70c9203340838635005e086a026c19101a60a8453880b30d3e1a6436486ad05de08d45cc801f803e09dc14483ef0b060e8c4454045803600d4021855c807b034c150856d0f2e21ac11e855d008605940c8869d0e92257417b82b3056a122c357868f06e60d5401e868b04e207fc1054043806603dc062870d0aae011201ac2d103dd00a600d84510206030c4f685570822104c0558ca700120fdc09c837f09c6041200dc0150062003400c8035005201cc0f2801b03aa11040218cc50f55010e00685e1054215b43ad87a90f460c5c026800b03d20f8402180e909ce08d40c3847b12b90136150856d001a14cc10a84e500da344a00dc015006a00c400c802900e607942b681330036094c03d800b03d20f8464d825d03c60a241e882fc8037003403985e105421d6c3d487a3062e006a014c00d0ada1ef40dd82d1013214245e7823d0bee07942218a7f02661c6c01489c10b5223e43d1826b04d22fea01ac019006201a401a844503aa01cc037800b03d2013402f88210086091408b406f802a01cc01a856d04da11140ea8abd0832021403a8137091201bc3a8894710ea1cda03ac53307b6201a034c031003200d4136844503aa2af4081870c806b01a400a807500e6094c048837f006a002c0f48077039e096a03bc33b00760b0201ac25301222a4401a803b0446208203ac07b001607a40458073054217840068879100e1de44268d550037179c05387450e7623e448c817f03b6102c03a86c1003623b419b40738a6e0c84095406d868e0acc03b406980d2040c008406980da002c0bd82bf00d21224039808b042501ce1a0812d01c20cec292852b05aa07c413b82890b060ddc6654069915e15b40c78c890576220419d807300d2038423d84eb078a07240ec40e1825a14ac0ec406989a201a2056c28907de16ea04fcb71079101ce08f8119019216a414481eb05bd01b600a82a10ada08f408188af102e01b424483c901ce1d2c3ab875111021bb447c871508b600e4039809f030e0dfc17a82b1015a1494293822703e502b61e487530d061d4438a823d054215b446b8d530af200ac13b821f0261027e0818c8f057501ce01c845b09460b54039818709b2257417a826708460cc41b783690a4a2ffa039c03908b62f941c4406d820616540c78c89057622040e8812d08f601a62ae803302b204a4386404d837e129a021c3e1050611da014c00d002206ec2b0802903ca142453f8711045a157201ac37f006a021200ac7e5002a07a400585890481005603680150086)) (q (ReplayFast.packedGroup 6 0x14cc14f8199002e008c1468025100e216439689470811009612985530562176a011c23d0a660a7c52d40178bc2036401d8d551a2500560088003001a002400c800b002e008c2b68537053e0052011c5c30f59005e0088003001a002400c8023004a15b400b402584ee094c1a5855301220ae4058401780060064004829f001a00442f080171aaa14dc00a4017804a14dc2f5873b1232005a012c779109a03fc02240238bc20a7c06c8529007635542b6848301190046008807b00190046001800d0012006400580110ada1784011802500530c5c12980910051009614f802680470a7c294801589060efa008c00300320024006800b002600c42b68010802700e42a580c3017e0b0c22a8175005a0e6c1bb81cb038a07e402e83e513b2052c0ee808e802300e407a800b0a96066423f801104ee0a2407d834b00260a3440181ed002e05843a587510eaa0f1404f80cf0dda1b94385832506622d7400d841f01ae0cac3354013853e132a008c5290bc61cec3a18c230e160c6c26783c5006500360048019053e000c0cc800d0022159411e8013002a00f401880170906037c3ab875311f21a0c17a885905621eb4103821d0a4e01546054015802a0dec0184015847a159414f819908fe00542a78167006e0f54403801701be05843a587570eaa0f4c37688f90e160bd400d82670566008200ac5650e2e005a009c59503a222041e68bb0802315b400b87510e2a084c0b084f9069213f2006c0090006066400c80150022159411e800d0062004c04c8c1e802702243de828b01bd003600687bd01aa324a008c341053e0664005817b069a080c0dd80510112004405982190ada005c24180df03461d5c3a98755046e08ec2ae871511f219fc3858513071e0ac4102802304ee0a2400940238d7a008c0a08143024202a4052829b0c6e07ec0eb8658804700fc020832909f900560048019000600542b280230062030c2ab8b9f06360bac00b40238032005411e80030aca1654004829f03320ff469084ed002e1d5c3a8875511f21c5438582f50562314413b82dd0946253200ac0390012000c005817b0a96004400a80311306030c02180bf005a05d409c81cb07360ddc55089d9038a008c0c5827308ca0fea00ac003003205ec2b68009002e1d5438587510dca1d5c47c874b0dda120c005820306820a7c0cc8c8f0aba005401282770512066c4a681610036121c251802b05620bd464a823703250096005854b0072008c2d8803306360ffa011c25502f60044005854b007207e40ee80250e1a079c02e80630536072c04d8114802b05ec2ae80390016005401189ec802b0a2400a8231017a0822011c009000606640bd855d04aa00e40058c8f002200bc1228377004600d40ba81e708920a6c4298383022900be0bd80110016152c01c8025005d00f61fe81e5006f14d45824035830205dc08a403386e203041b540238046036c386402f88fe152c01c801103ba0984386805d00c60aa40e582fd05ae025408a83c5094625d40648503098d009650381dc804700e42a581f906ee0984386825f024a05cc0bc81770142170416e40098032000c019803d0016002401180248053097401b40258ada00a4012804707fa00bc476829102dd00be06283fd0bc209dc144803500920c5c129834b043a0244017404982de067c15084c30bce26fc1588739046e08ec10e86ed0ece203c09381a0808f06c412e825314b20244294803786960874017c037050d00962f0802f018a011c3d688070522024c23488ed04720092023c02f0bc214dc68b899d12320f24063847b063601fa017c03100e60792014c2a10ada0a342658031018a00a4017804707e210ec54b841308f60934294809c808f0a3415085e70e721d1439d86990dda23e448c8c6f14520edc18882470f5100d61f8843b031a11b4209402f8f5a1de442682cc805315b4014402380060064019803d0016002464480230062155c0238035008e0064019803d001615b40178044808f000c00c8033007a002c0048c89004600c41328047007202fc22a802d029a01c2023c0190066002464481470ada00a441040238ada01cc23e83c90ea2251c2918c7f00450116403807708320212011c2770e2a322427c802300720d2c0a387fe8047201c46d81a500ed002601e800b0066006400181010f4e00240628023100205ac4fe40238ada0a3c40d816b04aa1bfc47583f504ee0112004c7a70ada00c423e80090c021d4438a89470a1e200412e8253012213e429484930696078c41c803707a20162004c7a7053a30840048801016e09f404186fe8013095423e828f0a1e133439c873b10721bb447b80af0a960ffc294831b04ee0c0409f8583004607841148059001205f414c403d80f600ca01ac0bf08aa10445a4814d14d100ce1208035001605ec008803d00a206ec01880b3018a1574019870d0aae04a43ac8045052a09b416380f0808b04a462c403d806a00f40bd89ec806b090401a8045018a00f40fe80b304c5011601a803d00870b944f640358482006411e8565000600c400680350f7a0a840d5800f0eae079447c869501aa0bc4158855d1a7a002201ac035007b00cc2ae40359912258c2ae401b96ce233200bc4830546180200ac277038d004e10b802a801309540198292800b14cc00540038006001402481ad0032) (ReplayFast.packedGroup 4 0xc80030002003413b827b05120fbc12580ef0b6a0e8c2ba858304de004419d400380161594001800514b1000e00680010026002c2b280090006003c13c8006801f159428480078f7a0a94374800680070024009800b0002005413c8003000f229c00f8d828007000c1e187510dca0004003800d04ee003c440855d033600e415682a704aa0a5420c8853003a2a1401580a3056e043200ac00100ca1572004c0090001004e000800d04ee000c0fa827b05120fbc12585b50746052c2ba81c105c209bc02d84b701021c32008c08102c5003605d80010006003400580090a4e159454783c2801306f400482790aba0ab40844009837a002412480670226069c182400d800209ec2ae82ad009d00260de8303061606dc0894001801a090400088390a6e0672000c00d0482002400c8003000214cc1e18751128e0942000c00d0482000400480190006002c0098011005215b415280268027002c1a0800d106a002400c80030072004413b828901f608c44208ce3002600c42b682a5090618043a587570ea21d5437686950dca1c2c00d8401090e005426784c9094600ac01a805900d60f6200ac187032e04ec08a820f041a03241088020802300340688240801b002400c8003001a004400a8533135e005c0b487ac802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2179199 : (runProg 6 (evenMask 217) (s2179199,get4 s2179199 0) p2179199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h62 h64 h82 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2179199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4111,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1389 u92 92),(R u62 Z2343 62),Z3469⟩,⟨(R Z568 u44 44),(R Z1653 u92 92),Z2594,Z3757⟩,⟨(R u71 Z748 71),(R u101 Z1896 101),Z2834,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4053 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),(R (R Z2195 u44 44) u59 59),Z3300⟩,⟨⟨Z436,Z4133,Z436,Z436⟩,(R u62 Z1515 62),(R Z2380 u126 126),Z3579⟩,⟨Z599,(R u50 Z1726 50),Z2645,Z3791⟩,⟨Z778,(R u101 Z1933 101),(R Z2883 u64 64),(R Z3941 u86 86)⟩⟩,⟨⟨⟨Z267,Z4071,Z267,Z267⟩,(R Z1205 u20 20),Z2254,Z3331⟩,⟨⟨Z479,Z4162,Z479,Z479⟩,Z1583,Z2444,Z3645⟩,⟨Z676,Z1818,Z2681,Z3862⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4090,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 (R u82 Z1331 82) 90),Z2270,Z3388⟩,⟨Z525,Z1606,Z2476,Z3707⟩,⟨Z705,Z1859,(R u62 (R u50 Z2764 50) 62),Z3898⟩,⟨(R u84 Z950 84),Z2054,Z3052,(R Z4000 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1098 u18 18),Z2154,Z3256⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1393,(R u62 Z2348 62),Z3506⟩,⟨(R Z572 u44 44),(R Z1657 u92 92),(R (R Z2616 u49 49) u59 59),Z3761⟩,⟨Z761,(R u101 (R Z1904 u69 69) 101),Z2843,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4057 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),Z2203,Z3310⟩,⟨⟨Z451,(R Z4139 u63 63),Z451,Z451⟩,Z1529,(R (R Z2408 u45 45) u63 63),Z3612⟩,⟨Z631,Z1734,(R u50 Z2649 50),Z3826⟩,⟨Z788,(R u101 Z1937 101),Z2893,Z3946⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4076,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u84 Z1225 84),Z2258,Z3339⟩,⟨Z493,Z1588,(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨Z686,Z1830,(R u84 Z2691 84),Z3868⟩,⟨Z807,Z2023,(R u121 Z2944 121),Z3966⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4096,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1349,Z2274,Z3417⟩,⟨Z535,Z1614,Z2484,Z3713⟩,⟨(R u7 Z719 7),Z1866,(R u62 Z2768 62),Z3906⟩,⟨(R u84 (R u82 Z997 82) 84),Z2058,(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z4004 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1132 7),(R Z2166 u122 122),(R Z3260 u125 125)⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1413,Z2359,Z3530⟩,⟨Z583,(R u37 (R u1 Z1672 1) 37),Z2632,Z3775⟩,⟨Z770,(R u37 Z1908 37),Z2856,Z3930⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4062 u29 29),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1174 71),Z2219,(R Z3316 u126 126)⟩,⟨⟨(R Z465 u26 26),(R Z4146 u63 63),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1553,Z2418,Z3616⟩,⟨Z644,Z1765,Z2655,Z3830⟩,⟨Z795,(R u101 Z1941 101),Z2905,Z3950⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4082,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1232 u86 86),Z2262,Z3359⟩,⟨Z500,Z1592,Z2462,Z3663⟩,⟨Z697,(R Z1842 u44 44),(R u101 Z2729 101),Z3876⟩,⟨(R u1 Z823 1),Z2030,(R u121 Z3028 121),Z3970⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4102 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2311 101),Z3433⟩,⟨Z544,(R Z1628 u64 64),(R u121 Z2525 121),Z3719⟩,⟨(R u7 Z725 7),Z1870,(R u62 Z2773 62),Z3910⟩,⟨(R u84 Z1003 84),(R u121 Z2093 121),Z3095,(R Z4008 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4049 u63 63),Z88,Z88⟩,(R u7 Z1141 7),Z2170,Z3296⟩,⟨⟨(R u65 Z422 65),Z4127,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1498 u125 125),Z2370,Z3572⟩,⟨(R Z595 u92 92),(R u101 (R u65 Z1704 65) 101),Z2641,Z3782⟩,⟨Z774,(R u37 Z1912 37),Z2865,Z3934⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4067,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1191,Z2250,Z3322⟩,⟨⟨(R u90 Z472 90),(R Z4152 u63 63),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1579 u29 29) u63 63),Z2432,Z3620⟩,⟨Z652,Z1799,Z2664,Z3858⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),Z2909,Z3955⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4086,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1274 121),Z2266,Z3382⟩,⟨Z519,Z1598,Z2470,Z3670⟩,⟨Z701,Z1849,(R u101 Z2742 101),Z3881⟩,⟨Z935,Z2035,(R u121 Z3038 121),Z3975⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4106,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1384,(R Z2325 u125 125),Z3439⟩,⟨Z548,Z1636,(R (R u50 (R (R Z2563 u18 18) u49 49) 50) u58 58),Z3746⟩,⟨(R u71 Z740 71),(R u101 Z1890 101),Z2806,Z3915⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2106 121),(R (R Z3102 u92 92) u122 122),(R Z4013 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4036,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1075 u69 69) u81 81),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3245⟩,⟨⟨(R u71 Z365 71),(R Z4113 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1390 u92 92),(R u62 Z2345 62),Z3477⟩,⟨(R Z569 u44 44),(R Z1654 u92 92),Z2604,Z3758⟩,⟨(R u71 Z749 71),(R u101 Z1898 101),Z2837,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4054 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1149 7),(R (R Z2196 u41 41) u59 59),Z3307⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,(R u62 Z1516 62),Z2382,Z3608⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R u50 Z1728 50),Z2646,Z3820⟩,⟨Z780,(R u101 Z1934 101),(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1213 84),Z2255,Z3333⟩,⟨⟨(R u90 Z482 90),(R Z4164 u63 63),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1584,Z2450,Z3652⟩,⟨Z678,Z1822,(R u84 Z2682 84),Z3863⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z3963⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2271,Z3390⟩,⟨Z526,Z1608,Z2477,Z3708⟩,⟨(R u7 Z710 7),Z1861,(R u50 Z2765 50),(R Z3901 u86 86)⟩,⟨(R u84 Z952 84),Z2055,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4001 u29 29) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4040,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1100,Z2156,Z3257⟩,⟨⟨(R u71 Z370 71),Z4118,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1400,(R u62 Z2349 62),Z3524⟩,⟨Z573,(R Z1658 u92 92),(R (R Z2618 u49 49) u59 59),Z3762⟩,⟨Z764,Z1905,Z2847,Z3925⟩⟩,⟨⟨⟨Z141,(R Z4058 u29 29),Z141,Z141⟩,(R u71 Z1169 71),Z2205,(R Z3311 u126 126)⟩,⟨⟨Z453,Z4140,Z453,Z453⟩,(R u90 Z1532 90),Z2411,Z3613⟩,⟨Z632,Z1749,(R u50 Z2650 50),Z3827⟩,⟨Z790,(R u101 Z1938 101),Z2894,Z3947⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4078 u63 63),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u84 Z1226 84),Z2259,Z3341⟩,⟨Z496,Z1589,(R Z2459 u64 64),Z3658⟩,⟨Z688,Z1831,(R u84 Z2692 84),Z3873⟩,⟨Z808,Z2025,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3967⟩⟩,⟨⟨⟨Z334,Z4097,Z334,Z334⟩,Z1358,Z2275,Z3424⟩,⟨Z538,Z1617,Z2485,Z3715⟩,⟨(R u7 Z720 7),Z1867,(R u62 (R u50 Z2770 50) 62),(R Z3907 u29 29)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2059,(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4005 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1135 7),(R Z2167 u122 122),(R Z3261 u125 125)⟩,⟨⟨(R u1 Z398 1),Z4124,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1495 u125 125),Z2362,Z3531⟩,⟨Z590,(R u101 (R u65 Z1692 65) 101),Z2636,Z3776⟩,⟨Z771,(R u37 Z1909 37),Z2858,Z3931⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4064 u29 29) u63 63),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1175 71),Z2220,Z3318⟩,⟨⟨Z467,Z4148,Z467,Z467⟩,Z1558,Z2420,Z3617⟩,⟨(R Z647 u69 69),Z1773,(R u50 Z2658 50),Z3831⟩,⟨Z796,Z1958,Z2906,Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4083,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u90 Z1265 90) 121),Z2263,Z3372⟩,⟨Z503,Z1594,Z2463,Z3665⟩,⟨Z698,(R Z1843 u44 44),(R u101 Z2732 101),Z3877⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2031,(R u121 Z3029 121),Z3971⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1366 u59 59),(R u101 Z2313 101),Z3434⟩,⟨Z545,(R Z1629 u64 64),(R (R Z2537 u81 81) u114 114),Z3721⟩,⟨(R u71 Z733 71),(R u37 Z1873 37),(R (R (R Z2801 u86 86) u114 114) u126 126),Z3911⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u121 Z2096 121),(R Z3099 u122 122),(R Z4009 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4050 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1143 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3297⟩,⟨⟨(R u65 Z424 65),(R Z4130 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1499 u125 125),Z2373,Z3574⟩,⟨(R Z596 u92 92),Z1712,Z2642,Z3783⟩,⟨Z775,(R u37 Z1914 37),Z2871,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4068,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1196,Z2251,Z3324⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,Z1580,Z2435,Z3633⟩,⟨Z663,Z1813,Z2678,Z3859⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),Z2910,Z3956⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4087,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1277 121),Z2267,Z3384⟩,⟨Z520,Z1600,Z2472,Z3689⟩,⟨Z702,Z1853,(R u101 Z2745 101),Z3895⟩,⟨(R Z940 u20 20),Z2049,(R u121 Z3039 121),Z3976⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4107,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1385,Z2329,Z3449⟩,⟨Z549,Z1647,(R (R u50 (R (R Z2565 u18 18) u49 49) 50) u58 58),Z3752⟩,⟨(R u71 Z742 71),(R u101 Z1891 101),Z2813,Z3916⟩,⟨Z1023,(R u121 Z2109 121),(R (R Z3104 u92 92) u122 122),(R Z4014 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1080,(R (R Z2143 u44 44) u58 58),Z3246⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1391 u92 92),(R u62 Z2346 62),Z3483⟩,⟨(R Z570 u44 44),(R Z1655 u92 92),Z2613,Z3759⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),Z2839,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4055 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),Z2200,Z3308⟩,⟨⟨Z441,Z4136,Z441,Z441⟩,(R u62 Z1520 62),Z2389,Z3609⟩,⟨Z626,(R u50 Z1729 50),Z2647,Z3823⟩,⟨Z785,(R u101 Z1935 101),(R Z2885 u64 64),(R Z3944 u29 29)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1215 84),Z2256,Z3337⟩,⟨⟨(R u90 Z485 90),(R Z4166 u63 63),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1585,(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨Z681,Z1824,(R u84 Z2683 84),Z3864⟩,⟨Z805,Z2011,(R u121 Z2942 121),(R Z3964 u29 29)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4094,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1341,Z2272,Z3413⟩,⟨Z529,Z1611,Z2479,Z3710⟩,⟨(R u7 Z713 7),Z1862,(R u50 Z2766 50),(R Z3902 u86 86)⟩,⟨Z961,Z2056,(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z4002 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1101 u18 18),Z2161,(R Z3258 u125 125)⟩,⟨⟨Z386,Z4119,Z386,Z386⟩,Z1401,(R Z2351 u45 45),Z3527⟩,⟨Z579,Z1659,Z2626,Z3763⟩,⟨Z765,(R u37 Z1906 37),Z2850,Z3926⟩⟩,⟨⟨⟨Z156,(R Z4060 u29 29),Z156,Z156⟩,(R u71 Z1171 71),Z2217,(R Z3313 u126 126)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u90 Z1538 90),Z2412,Z3614⟩,⟨Z635,(R (R Z1761 u66 66) u114 114),Z2652,Z3828⟩,⟨Z791,(R u101 Z1939 101),Z2896,Z3948⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4079,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1227 84),Z2260,Z3351⟩,⟨Z497,Z1590,(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z694,Z1834,(R u84 Z2693 84),Z3874⟩,⟨Z809,Z2028,(R u121 Z3026 121),Z3968⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4098,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2304 101),Z3425⟩,⟨Z540,Z1623,Z2486,Z3716⟩,⟨(R u7 Z722 7),Z1868,(R u62 (R u50 Z2771 50) 62),(R Z3908 u29 29)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2060,Z3084,(R Z4006 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z415 65),Z4125,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1496 u125 125),Z2366,Z3534⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1698 65) 101),Z2639,Z3778⟩,⟨Z772,(R u37 Z1910 37),Z2859,Z3932⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,Z1182,Z2221,Z3319⟩,⟨⟨(R u90 Z469 90),Z4149,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1559,Z2427,Z3618⟩,⟨(R Z649 u69 69),Z1787,(R u50 Z2659 50),Z3832⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),Z2907,Z3952⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2264,Z3373⟩,⟨Z512,Z1595,Z2465,Z3666⟩,⟨Z699,Z1845,(R u101 Z2736 101),Z3878⟩,⟨Z917,Z2033,(R u121 Z3036 121),Z3972⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2317 101),Z3436⟩,⟨Z546,(R Z1630 u64 64),(R u50 Z2553 50),Z3722⟩,⟨(R u71 Z736 71),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3913⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u121 Z2100 121),(R (R Z3100 u92 92) u122 122),(R Z4010 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4051 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3298⟩,⟨⟨(R u65 Z427 65),(R Z4131 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1500,(R Z2376 u126 126),Z3575⟩,⟨(R Z597 u92 92),Z1723,Z2643,Z3784⟩,⟨Z776,(R u37 Z1915 37),(R Z2880 u64 64),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1197,Z2252,Z3325⟩,⟨⟨(R u90 Z476 90),Z4159,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1581,Z2437,Z3635⟩,⟨Z670,Z1814,Z2679,Z3860⟩,⟨Z801,(R u101 (R u71 Z1988 71) 101),Z2911,Z3957⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4088,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),Z2268,Z3385⟩,⟨Z522,Z1603,Z2473,Z3690⟩,⟨Z703,Z1855,(R Z2748 u125 125),Z3896⟩,⟨(R Z942 u20 20),Z2051,(R u121 Z3040 121),Z3977⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1386,(R u62 Z2341 62),Z3452⟩,⟨Z551,Z1648,(R (R u50 (R (R Z2566 u18 18) u49 49) 50) u58 58),Z3754⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),(R (R Z2830 u53 53) u63 63),Z3918⟩,⟨Z1024,Z2117,(R u62 (R u61 Z3166 61) 62),(R (R Z4016 u63 63) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1092,Z2152,Z3247⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1392 u92 92),Z2347,Z3501⟩,⟨(R Z571 u44 44),Z1656,(R (R Z2615 u49 49) u59 59),Z3760⟩,⟨Z758,(R u101 Z1901 101),Z2841,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4056 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),Z2201,Z3309⟩,⟨⟨Z444,Z4137,Z444,Z444⟩,(R u90 Z1527 90),(R (R Z2406 u45 45) u63 63),Z3610⟩,⟨Z628,(R u50 Z1732 50),(R u50 Z2648 50),Z3824⟩,⟨Z787,(R u101 Z1936 101),Z2890,Z3945⟩⟩,⟨⟨⟨Z288,Z4075,Z288,Z288⟩,Z1217,Z2257,Z3338⟩,⟨(R Z488 u66 66),Z1586,(R Z2457 u44 44),Z3654⟩,⟨Z685,Z1825,Z2690,Z3866⟩,⟨Z806,Z2022,(R u121 Z2943 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4095,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1347,Z2273,Z3415⟩,⟨Z531,Z1612,Z2482,Z3712⟩,⟨(R u7 Z714 7),Z1865,(R u62 Z2767 62),Z3905⟩,⟨(R Z969 u81 81),Z2057,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4003 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1102 u18 18),(R Z2164 u122 122),(R Z3259 u125 125)⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,Z1404,Z2356,Z3528⟩,⟨Z581,(R u37 (R u1 Z1666 1) 37),Z2630,Z3764⟩,⟨Z768,(R u37 Z1907 37),Z2855,Z3929⟩⟩,⟨⟨⟨Z159,(R Z4061 u29 29),Z159,Z159⟩,(R u71 Z1172 71),Z2218,(R Z3314 u126 126)⟩,⟨⟨(R Z461 u26 26),Z4144,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1550 u86 86) u126 126),Z2414,Z3615⟩,⟨Z641,(R (R Z1763 u66 66) u114 114),Z2653,Z3829⟩,⟨Z794,(R u101 Z1940 101),Z2897,Z3949⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4080,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1228,Z2261,Z3353⟩,⟨Z499,Z1591,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z696,(R Z1839 u44 44),(R Z2694 u114 114),Z3875⟩,⟨Z810,Z2029,(R u121 Z3027 121),Z3969⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4101 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2307 101),Z3432⟩,⟨Z541,Z1627,Z2487,Z3718⟩,⟨(R u7 Z723 7),Z1869,(R u50 Z2772 50),Z3909⟩,⟨(R u84 Z1002 84),Z2061,Z3086,(R Z4007 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z4047,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u7 Z1139 7),(R Z2169 u122 122),Z3295⟩,⟨⟨(R u65 Z418 65),Z4126,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1497 u125 125),Z2368,Z3545⟩,⟨Z594,(R u101 (R u65 Z1703 65) 101),Z2640,Z3780⟩,⟨Z773,(R u37 Z1911 37),Z2862,Z3933⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4066,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1184,Z2222,Z3321⟩,⟨⟨Z470,Z4150,Z470,Z470⟩,(R (R Z1577 u29 29) u63 63),Z2430,Z3619⟩,⟨(R Z651 u69 69),Z1788,(R u50 Z2661 50),Z3854⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),Z2908,Z3953⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4085,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2265,Z3380⟩,⟨Z514,Z1597,Z2468,Z3668⟩,⟨Z700,Z1848,(R u101 Z2738 101),Z3879⟩,⟨Z932,Z2034,(R u121 Z3037 121),Z3973⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4105,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1378,(R u101 Z2320 101),Z3437⟩,⟨Z547,(R Z1632 u64 64),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3724⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3914⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u121 Z2102 121),(R (R Z3101 u92 92) u122 122),(R Z4012 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4052 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3299⟩,⟨⟨(R u65 Z428 65),Z4132,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1514,(R Z2379 u126 126),Z3578⟩,⟨(R Z598 u92 92),(R u50 Z1724 50),Z2644,Z3789⟩,⟨Z777,(R u101 Z1932 101),(R Z2881 u64 64),Z3939⟩⟩,⟨⟨⟨Z264,Z4070,Z264,Z264⟩,Z1202,Z2253,Z3328⟩,⟨⟨(R u90 Z478 90),(R Z4161 u63 63),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1582,Z2439,Z3644⟩,⟨Z675,Z1817,(R u84 Z2680 84),Z3861⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4089,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 (R u82 Z1319 82) 90),Z2269,Z3386⟩,⟨Z523,Z1605,Z2474,Z3696⟩,⟨Z704,Z1858,Z2753,Z3897⟩,⟨(R u84 Z948 84),Z2053,(R u121 Z3041 121),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4110,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1388 u92 92),Z2342,Z3458⟩,⟨Z554,Z1652,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3756⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),Z2833,Z3919⟩,⟨(R (R (R Z1049 u5 5) u29 29) u53 53),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u62 Z3178 62),(R Z4034 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2179199 ok2179199)
