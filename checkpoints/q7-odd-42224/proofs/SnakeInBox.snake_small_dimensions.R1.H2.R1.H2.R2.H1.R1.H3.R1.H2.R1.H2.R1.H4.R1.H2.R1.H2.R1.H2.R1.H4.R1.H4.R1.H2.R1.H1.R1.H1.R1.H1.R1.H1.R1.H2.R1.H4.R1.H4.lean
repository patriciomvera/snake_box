import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2401682 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 1044953874094915720) (lf 1908905)) (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 130303739125925) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 51133398294557) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 12819292319) (lf 123710025212113) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 7315529805) (lf 7315693613)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 103367511432038939215151126) (lf 17248887001)) (node (node (lf 18143619768341) (lf 1695811) (lf 18143619768341) (lf 18143619768341)) (lf 12416639145) (lf 139103053766813) (lf 3252619)) (node (lf 14966579351) (lf 17248493729) (lf 15772459235) (lf 3178821))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 647239) (lf 7449960551)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (lf 3288702993) (lf 119311441764505) (lf 8523833403)) (node (node (lf 7969822190145161576596) (lf 14227767375) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 138001528610971) (lf 53332690034775) (lf 3326223)) (node (lf 15100813471) (lf 1859779) (lf 1044961022799544484) (lf 3473749))) (node (node (node (lf 10268844169) (lf 1695879) (lf 10268844169) (lf 10268844169)) (lf 10994520702001000833058) (lf 6107603027) (lf 7315529777)) (node (node (lf 86321931657363) (lf 11543371820) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 1794139) (lf 140754468946156)) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (lf 1423205655862673436) (lf 8265145767599913156766) (lf 3227943)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 1695949) (lf 16040960235)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 12544200349672429617172) (lf 2056403)) (node (node (lf 118207768879251) (lf 139650191573046) (lf 118207768879251) (lf 118207768879251)) (lf 11437512784544503578646) (lf 68725987057741) (lf 17249067261)) (node (lf 4228112407) (lf 105015911309487) (lf 9445746397716005191888) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 7315628109) (lf 139104127639781)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 999917878962176198) (lf 17181769944)) (node (node (lf 48929945329673) (lf 14362001475) (lf 48929945329673) (lf 48929945329673)) (lf 12416639145) (lf 139103322218701) (lf 3449251)) (node (lf 18144022470681) (lf 140750240546976) (lf 15772442787) (lf 3293511))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 10920940888539839889416) (lf 1695943) (lf 8523735087)) (node (node (lf 46730922074131) (lf 13892911144) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 1777879) (lf 16980598971)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 1126004372998078634) (lf 69825498701855) (lf 3178773)) (node (lf 15100813469) (lf 11953868503918561476612) (lf 61029808365639) (lf 3408215))) (node (node (node (lf 86321394720901) (lf 14362402902) (lf 86321394720901) (lf 86321394720901)) (lf 129205167038635) (lf 14430150867) (lf 13577299093589848621104)) (node (node (lf 117108525703317) (lf 123156845821996) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 121506572230805) (lf 123159664394326) (lf 121506572230805) (lf 121506572230805)) (lf 69823216705591) (lf 53332690051161) (lf 3424553)) (node (lf 55528088969251) (lf 15503909063) (lf 57731273498665) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 1794255) (lf 16846282987)) (node (node (lf 2214731785) (lf 116558433779736) (lf 2214731785) (lf 2214731785)) (lf 1062944631225090188) (lf 121510599237781) (lf 1728691)) (node (node (lf 100615985488019) (lf 13893058618) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 68725718556701) (lf 17249050849)) (node (lf 10805829787) (lf 140200551866527) (lf 9445746396616225063072) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 14832738501) (lf 139104127590573)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 999917328870719638) (lf 140753059381432)) (node (node (lf 10330573015638421454856) (lf 15301640259) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1515673) (lf 121510330736797) (lf 3178761)) (node (lf 53328528777241) (lf 1597507) (lf 13134568226422340206660) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 12214255623) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 6510223437) (lf 1144045712696983758)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 15101272277) (lf 16846250171)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 483373) (lf 123710025195735) (lf 3473689)) (node (lf 8264866511433774596240) (lf 13758931077) (lf 108203214755541699262988326) (lf 3539287))) (node (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 14430134419) (lf 1007735)) (node (node (lf 954848893111279762) (lf 139649520484396) (lf 954848893111279762) (lf 954848893111279762)) (lf 837769598262853778) (lf 14832853147) (lf 14093884496544902398014)) (node (node (lf 720662262378037388) (lf 139652339056726) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216672799) (lf 53332689952801) (lf 3195179)) (node (lf 55528357437477) (lf 15638143175) (lf 15638257893) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 1925339) (lf 8389501035)) (node (node (lf 5436088337) (lf 126454038577176) (lf 5436088337) (lf 5436088337)) (lf 4228259887) (lf 990909030104334484) (lf 8523800631)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530070) (lf 139103322218715) (lf 3162371)) (node (lf 10671579287) (lf 17248542897) (lf 6778806307) (lf 3277119))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 15906480269) (lf 1135037413930598572)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 3288719405) (lf 53332287348761) (lf 8389615707)) (node (node (lf 119307280507017) (lf 16912449603) (lf 119307280507017) (lf 119307280507017)) (lf 105015911276715) (lf 8265136760400524181660) (lf 3211535)) (node (lf 10625756950164884652048) (lf 811075) (lf 130307766132963) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 1105987) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 15101206673) (lf 7449976881)) (node (node (lf 46731190509573) (lf 100067101294636) (lf 46731190509573) (lf 46731190509573)) (lf 450611) (lf 1843417) (lf 1711436586065690716)) (node (node (lf 981871590655615122) (lf 17046683727) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389091373) (lf 140202833862815) (lf 3522847)) (node (lf 11208532131) (lf 125908377247941) (lf 131407277777063) (lf 3277149))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292645) (lf 46734814781461) (lf 1007715)) (node (node (lf 1237015) (lf 12214460470) (lf 1237015) (lf 1237015)) (lf 303125) (lf 1810525) (lf 140204578824415)) (node (node (lf 990879889489035404) (lf 139653010145376) (lf 990879889489035404) (lf 990879889489035404)) (lf 12819325103) (lf 12986944728738600517664) (lf 3244337)) (node (lf 6778363941) (lf 15637979273) (lf 15638257833) (lf 3359079))))) (node (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 1044953874766020744) (lf 1925227)) (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 12544200349672429731860) (lf 679987)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 65425170161703) (lf 53332555767885) (lf 1148555359906676926)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 17114325175) (lf 123710025212065) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 6241755205) (lf 8389501005)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 103367511405016791359471638) (lf 17248886969)) (node (node (lf 13745439023113) (lf 1695939) (lf 13745439023113) (lf 13745439023113)) (lf 12416639129) (lf 123709890928845) (lf 3285391)) (node (lf 14966841503) (lf 17248428193) (lf 15369789603) (lf 3195205))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 57727112241161) (lf 778319) (lf 8523735147)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 15101272279) (lf 17114833147)) (node (node (lf 7969822186296669536392) (lf 14228774996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 69825498701915) (lf 3490065)) (node (lf 88521223381137) (lf 1613893) (lf 1062975421309026468) (lf 3490133))) (node (node (node (lf 11342585993) (lf 14227767303) (lf 11342585993) (lf 11342585993)) (lf 10994736874783114616866) (lf 5704933395) (lf 7047094321)) (node (node (lf 117108257235091) (lf 13892943916) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 6376104027) (lf 140754468946140)) (node (node (lf 88521223397517) (lf 126458065109076) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 9371954918371161129118) (lf 3309863)) (node (lf 1351717) (lf 1630279) (lf 1071983720075411622) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 774711505958748292) (lf 1679555) (lf 15906726115)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 792728653582860428) (lf 121510330785989) (lf 2056371)) (node (node (lf 100615985504407) (lf 12482797626) (lf 100615985504407) (lf 100615985504407)) (lf 11437512780695877238806) (lf 53332555702301) (lf 17249067233)) (node (lf 6375596055) (lf 105015911309471) (lf 8302034753247350751392) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 14027432133) (lf 130307900350637)) (node (node (lf 14027071633) (lf 10469629980) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 999917878962176150) (lf 17181769912)) (node (node (lf 10330320810210796666888) (lf 14362894422) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416639129) (lf 123709890863261) (lf 3482023)) (node (lf 53328528793629) (lf 140750240481440) (lf 1876069) (lf 3342663))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 1827023) (lf 140203773485287)) (node (node (lf 5704425491) (lf 116559507521576) (lf 5704425491) (lf 5704425491)) (lf 11879702697) (lf 14564384921) (lf 17114816747)) (node (node (lf 10404368998033204142098) (lf 15034081376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126004372998078618) (lf 69825364451415) (lf 3375385)) (node (lf 10805780625) (lf 11953940561512599404548) (lf 61029808136231) (lf 3424599))) (node (node (node (lf 95117487743109) (lf 15033171975) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 14698586323) (lf 1657385143260282928)) (node (node (lf 117108257235077) (lf 125355869110316) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 14967087323) (lf 69827243663423)) (node (node (lf 121506572230797) (lf 125358687682646) (lf 121506572230797) (lf 121506572230797)) (lf 69823216705583) (lf 53332690051153) (lf 3457321)) (node (lf 6778298403) (lf 8486466157489704943750) (lf 7047274537) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (lf 30239321546787) (lf 1925327) (lf 16040943787)) (node (node (lf 3288473609) (lf 117657945423896) (lf 3288473609) (lf 3288473609)) (lf 1062946280693858444) (lf 990910679573217476) (lf 137454121795762)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 105180088500219139439820828) (lf 2105597)) (node (lf 10805829783) (lf 12819308721) (lf 1859683) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 15906480325) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 1777753) (lf 140753059381432)) (node (node (lf 10330573015638421438472) (lf 15302418532) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416524441) (lf 139103053717661) (lf 3211529)) (node (lf 53328528777233) (lf 565315) (lf 13134568226422340206628) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 12214919222) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716168335497) (lf 6510223377) (lf 1076488969238724782)) (node (node (lf 1677893637) (lf 126455112319016) (lf 1677893637) (lf 1677893637)) (lf 11879653521) (lf 1777877) (lf 16846119099)) (node (node (lf 120409073885339) (lf 15436734566) (lf 120409073885339) (lf 120409073885339)) (lf 483357) (lf 140202833862875) (lf 3490073)) (node (lf 1335331) (lf 15369674949) (lf 108203214782563847118569510) (lf 3359067))) (node (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (lf 1417261) (lf 14698569875) (lf 974947)) (node (node (lf 954846693886673028) (lf 102266795671606) (lf 954846693886673028) (lf 954846693886673028)) (lf 417829) (lf 16846151899) (lf 14093884496544365527102)) (node (node (lf 990879889489084564) (lf 125359358771296) (lf 990879889489084564) (lf 990879889489084564)) (lf 11732412989545260630046) (lf 53332555800657) (lf 3309867)) (node (lf 2751766533) (lf 14564253833) (lf 128108608659625) (lf 3457381)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 1053962173398220994) (lf 7315742765)) (node (node (lf 5436219409) (lf 138548666662936) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 7896026202252887867526) (lf 126456320278586) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828762948696850582) (lf 123709890977949) (lf 3187075)) (node (lf 12819095707) (lf 17248542881) (lf 7181492323) (lf 3326271))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 1067481769849749676)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 53332287332377) (lf 8389615675)) (node (node (lf 101715094446217) (lf 16913031292) (lf 101715094446217) (lf 101715094446217)) (lf 105015911276699) (lf 9298167940976811344028) (lf 3244303)) (node (lf 88521357631641) (lf 1614019) (lf 130307766132901) (lf 3375445))) (node (node (node (lf 10268778629) (lf 1597575) (lf 10268778629) (lf 10268778629)) (lf 8560118005452542083208) (lf 1008921229322190992) (lf 7449944145)) (node (node (lf 5704491029) (lf 102266124582956) (lf 5704491029) (lf 5704491029)) (lf 483379) (lf 15101272217) (lf 141304224768237)) (node (node (lf 981886983952621714) (lf 17047347326) (lf 981886983952621714) (lf 981886983952621714)) (lf 368669) (lf 140202699612375) (lf 3178785)) (node (lf 11476967587) (lf 117111747289221) (lf 1071984270166999238) (lf 3162463))) (node (node (node (lf 1187975) (lf 17046683655) (lf 1187975) (lf 1187975)) (lf 97318390292621) (lf 51133264076869) (lf 1007699)) (node (node (lf 30238247673875) (lf 13893025846) (lf 30238247673875) (lf 30238247673875)) (lf 169328146415636) (lf 53332555817045) (lf 1153061709118554334)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 12986944728738600452128) (lf 3375413)) (node (lf 6778298373) (lf 1044953874766020804) (lf 1908965) (lf 3408231))))) (node (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1044953874766004360) (lf 7449960547)) (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 97318390243469) (lf 12544182333624451366932) (lf 13651140118577370775602)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 68725987057749) (lf 17249067261)) (node (node (lf 4228112411) (lf 139654889193596) (lf 4228112411) (lf 4228112411)) (lf 17114325167) (lf 141302345490641) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 7315497029) (lf 8389500973)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 12819243183) (lf 103367511432038939215052822) (lf 17248755897)) (node (node (lf 48929945346057) (lf 14227767363) (lf 48929945346057) (lf 48929945346057)) (lf 1515703) (lf 139103322218709) (lf 3326211)) (node (lf 8191210140627843104918) (lf 104465954111648) (lf 15772475619) (lf 3211591))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 909391) (lf 8523735143)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 15101272279) (lf 16980599019)) (node (node (lf 7969822190145161576584) (lf 14362001487) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 138001260044443) (lf 69825498701911) (lf 3358995)) (node (lf 10805813401) (lf 55531042086981) (lf 1062977070777794724) (lf 3539285))) (node (node (node (lf 11342651529) (lf 14228185172) (lf 11342651529) (lf 11342651529)) (lf 102816082665643) (lf 6107619411) (lf 1657385143260479568)) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 6241869907) (lf 139105000063196)) (node (node (lf 121506840682651) (lf 138552693194836) (lf 121506840682651) (lf 121506840682651)) (lf 34638576148527) (lf 9371950412022486253726) (lf 3375401)) (node (lf 24741763391523) (lf 12027664488512300269574) (lf 1908841) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 1026913085091496068) (lf 1794253) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693907620) (lf 121510330785941) (lf 1859795)) (node (node (lf 118208171548823) (lf 13087752250) (lf 118208171548823) (lf 118208171548823)) (lf 11437512784544503480342) (lf 68725987057693) (lf 2105599)) (node (lf 6375858207) (lf 140200551866551) (lf 9445746397716005191840) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 14832771277) (lf 139104127639725)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 972895731106496662) (lf 17181638840)) (node (node (lf 10330573015638421454868) (lf 15033172035) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12416524441) (lf 139103322218653) (lf 3514795)) (node (lf 53328528793625) (lf 1153025970560958624) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 11543085063) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331913224) (lf 1958095) (lf 140203773485231)) (node (node (lf 15944596496389) (lf 117659019165736) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 14564384921) (lf 17114816731)) (node (node (lf 102815008792731) (lf 15301640271) (lf 102815008792731) (lf 102815008792731)) (lf 1126004372998013082) (lf 69825364418591) (lf 3408153)) (node (lf 15100813465) (lf 14295867589) (lf 108203214782563847118798918) (lf 3473751))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 14295916691) (lf 1657385142991847472)) (node (node (lf 117108525670533) (lf 126455380754476) (lf 117108525670533) (lf 117108525670533)) (lf 12550824099) (lf 14832853203) (lf 14093884496544902529118)) (node (node (lf 121506840682637) (lf 126458199326806) (lf 121506840682637) (lf 121506840682637)) (lf 69823216705567) (lf 53332690051105) (lf 3506473)) (node (lf 3020234789) (lf 14564253893) (lf 7047258153) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613411) (lf 1794243) (lf 1941613)) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 1433647) (lf 990910679573217428) (lf 8523800679)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 105181121517887267174711324) (lf 17249050849)) (node (lf 12819112095) (lf 12819308705) (lf 6913040483) (lf 3178813))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 15906611405) (lf 139104127393965)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 53332287348821) (lf 2056315)) (node (node (lf 84122774184073) (lf 15435874371) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 139103053652125) (lf 3227913)) (node (lf 53328528744465) (lf 581699) (lf 13134550210374361710628) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 12482723847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 128104447385737) (lf 12396644407632502292496) (lf 1144045712696787118)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (lf 797232803100295312) (lf 14564368537) (lf 2072701)) (node (node (lf 102815008776339) (lf 16912449615) (lf 102815008776339) (lf 102815008776339)) (lf 1024059) (lf 140202833862871) (lf 3522841)) (node (lf 2617548835) (lf 14295801989) (lf 108203214782563297027211302) (lf 3490139))) (node (node (node (lf 385031) (lf 15436144742) (lf 385031) (lf 385031)) (lf 3288703019) (lf 1744981) (lf 974931)) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (lf 417813) (lf 14967070875) (lf 14093884494345342271550)) (node (node (lf 990879889489084556) (lf 126458870415456) (lf 990879889489084556) (lf 990879889489084556)) (lf 11732696719070832476190) (lf 53332555735073) (lf 3178801)) (node (lf 6778331173) (lf 15637995657) (lf 1908967) (lf 3506533)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 1679437) (lf 8389501029)) (node (node (lf 82209907429036952849055752) (lf 139648178307096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243495) (lf 1761367) (lf 7986798647)) (node (node (lf 7896026205551422750854) (lf 138550948364346) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 139103053766869) (lf 3195139)) (node (lf 14966579355) (lf 12416589985) (lf 6913024035) (lf 3350935))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 1384489) (lf 1695823) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 94569274638376) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 14564384981) (lf 8523833451)) (node (node (lf 6789122479188201341064) (lf 17046683715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911211163) (lf 9298167940976408625308) (lf 3260687)) (node (lf 10805829789) (lf 1630403) (lf 1062977070778040516) (lf 3391829))) (node (node (node (lf 11342520453) (lf 1695751) (lf 11342520453) (lf 11342520453)) (lf 8560118009301034123400) (lf 1728595) (lf 7449944113)) (node (node (lf 5704425477) (lf 11543273516) (lf 5704425477) (lf 5704425477)) (lf 417827) (lf 15101272217) (lf 141304224768221)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 1024045) (lf 140202699612319) (lf 3162407)) (node (lf 15235063971) (lf 125907840311429) (lf 1071984270166999206) (lf 3211615))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 130304007577771) (lf 48933972254741) (lf 1007667)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 68725987057755) (lf 1153061709118554302)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 12986944728738332016672) (lf 3391797)) (node (lf 95119098552483) (lf 972891882010476680) (lf 15638241449) (lf 3424615))))) (node (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 130304007577741) (lf 12544200348022960848916) (lf 2056419)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503578662) (lf 53332555767837) (lf 141304359002337)) (node (lf 6375596059) (lf 17114325151) (lf 141302345474265) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 5167947789) (lf 7315497005)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 103367511432038389123694614) (lf 15638143161)) (node (node (lf 18143619751945) (lf 14228676692) (lf 18143619751945) (lf 18143619751945)) (lf 101717107875993) (lf 123709890928797) (lf 3350935)) (node (lf 1318945) (lf 140750240546992) (lf 15504007331) (lf 3227975))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (lf 10920940892388331929636) (lf 1712335) (lf 7449927727)) (node (node (lf 1677893651) (lf 11274936360) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 123709622509721) (lf 16980599003)) (node (node (lf 7969822190145161560200) (lf 14362992726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855786745484361882) (lf 53332690001951) (lf 3490067)) (node (lf 10805813393) (lf 55531042021381) (lf 1892455) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 5839151123) (lf 1657385143260479536)) (node (node (lf 86321931657349) (lf 117659287601196) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 6241869851) (lf 140754468831452)) (node (node (lf 86322065875085) (lf 139652204838996) (lf 86322065875085) (lf 86322065875085)) (lf 34638576148511) (lf 1843297) (lf 3408169)) (node (lf 2751766563) (lf 12027736546106338197510) (lf 7047274597) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 1026915284114751620) (lf 1925325) (lf 16040943843)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 1062946280693907596) (lf 117112149942421) (lf 1859763)) (node (node (lf 118209782161559) (lf 12482895930) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957927) (lf 68725718556749) (lf 17249067233)) (node (lf 86441664369572614550798358) (lf 140200551866543) (lf 9445746397715736690848) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (lf 127005338427555) (lf 15906513101) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 999917878962077846) (lf 15571026104)) (node (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1515689) (lf 139103053717709) (lf 3547567)) (node (lf 18143888220177) (lf 140749837828256) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 11543830572) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 1712209) (lf 140203773452463)) (node (node (lf 1946361877) (lf 123156577386536) (lf 1946361877) (lf 1946361877)) (lf 97318390276241) (lf 15101272277) (lf 17114816699)) (node (node (lf 120407194837147) (lf 15302516836) (lf 120407194837147) (lf 120407194837147)) (lf 1126002723126591642) (lf 105785658228184424664121374) (lf 3424537)) (node (lf 15100813457) (lf 15369609413) (lf 108203214782563847118798886) (lf 3490135))) (node (node (node (lf 95118293049477) (lf 15301640199) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 14698602707) (lf 1657384043480219696)) (node (node (lf 702645114753925252) (lf 138550008840236) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824083) (lf 16846135515) (lf 14093884496544902529086)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 69823216672815) (lf 53332690018385) (lf 3522857)) (node (lf 24741763391493) (lf 15638077639) (lf 15638257893) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 1925315) (lf 7315742821)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 972894631594852500) (lf 8523800663)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530086) (lf 123709890978005) (lf 2105569)) (node (lf 14966595743) (lf 17248542905) (lf 7181475939) (lf 3195197))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 14832738445) (lf 1135037413930598604)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 48934106603545) (lf 8523849851)) (node (node (lf 88520954929289) (lf 15436636262) (lf 88520954929289) (lf 88520954929289)) (lf 94905178124557991190806554) (lf 9298167940976811344076) (lf 3162383)) (node (lf 10625473221738958618640) (lf 680003) (lf 13134568226422339960868) (lf 3178833))) (node (node (node (lf 9731907717) (lf 12483354682) (lf 9731907717) (lf 9731907717)) (lf 6789194545579406164104) (lf 15101206733) (lf 7449976913)) (node (node (lf 5704458261) (lf 139649252048936) (lf 5704458261) (lf 5704458261)) (lf 1466419) (lf 14564368537) (lf 8389501021)) (node (node (lf 120409073868947) (lf 16913129596) (lf 120409073868947) (lf 120409073868947)) (lf 3959791645) (lf 123710025162911) (lf 3277083)) (node (lf 6644097059) (lf 15369543813) (lf 128108608643239) (lf 3178845))) (node (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 7315267629) (lf 51132995625029) (lf 974899)) (node (node (lf 954848893111279748) (lf 13087719478) (lf 954848893111279748) (lf 954848893111279748)) (lf 3422855189) (lf 9224371956933029675162) (lf 141304358887615)) (node (node (lf 990878240020267148) (lf 138553498501216) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819325111) (lf 12986944728738600517712) (lf 3211569)) (node (lf 55528088969221) (lf 14564237449) (lf 15638257833) (lf 3539301)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 5436448837) (lf 7315693645)) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 121510733455517) (lf 3227907)) (node (lf 12819095703) (lf 17248493745) (lf 15504023779) (lf 3547567))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 663631) (lf 1957999)) (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (lf 3288703017) (lf 14564384981) (lf 8523833435)) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 138001528610987) (lf 1826911) (lf 3293455)) (node (lf 10805829785) (lf 1728707) (lf 1062977070778040484) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 1105999) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 5839167571) (lf 7449747505)) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417811) (lf 1777817) (lf 1153060609606910172)) (node (node (lf 6241394717) (lf 123159530176596) (lf 6241394717) (lf 6241394717)) (lf 1024029) (lf 140202699579551) (lf 3211559)) (node (lf 11476983971) (lf 125908377182341) (lf 1044962122311188646) (lf 3318163))) (node (node (node (lf 1433745) (lf 85772107743256) (lf 1433745) (lf 1433745)) (lf 95119232770189) (lf 51132995510293) (lf 811091)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680279) (lf 53332555816989) (lf 1153061709118423230)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 12819292335) (lf 12986944727638820388896) (lf 3424565)) (node (lf 125905424130211) (lf 1044949476048404616) (lf 15638241449) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p2401682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12843e5c5790e531ca43e547b78d120efc37186e109da1eda51cc32114712cae25684af08de158a594c9830d3a2422593c9710d3e2422592c2cd074d1ed64dd8482880f1ed420349bd83ea17b4126477d8976035c2828133137a1df2572c5950bd22adc57285b28d670cbc3594b2385b20c2a590c469097a1252519c31b06320abc5194b1f89560fcc2584b1d8da22aca58dc0d702652c6626f860100ca100258bc64113312c562cd859d13312c4e2828482962319ec2414b0f81fe03ec3904b0d83ea1ef616c82fa8efb1df43de8a2f85f61a0c241476b945e1daa585c4c909552c2638b8b07898a1ab2582c21104952c0e11289ee9603040434f830895ff0dec0a6834695fb17f42e04afb85a20b240464775858a1dd403c4a51836215fa3f9c6d90eab29443f9474f903e1d3a397c72f0ea91ce639c807895f3134c3544af78b2a173257ac33113552bce05b815a95e30b541d54aef8bea1aa2576c10f02851cae395876a95d708ac18b4ae98c0227e23b4c81f0ed11ec63d8840695cf26f43de4ae58fde1d9a571c10f095929ce2b6812c931b1b0c36286c9123e24fc4ad898d14e52b1605e8ac495c316d433f84849577188455d4adf86622b7626f86ac931b1c4c4c64adb821e0c6256cc331099a1ab256bc4d915ab17ec3544ad38e261b9a568c32706312b3e0f182fa959b035c2424137826e095a4c6c95b127e0d4c1a888bb11e22634565c6350dcd1f661ec85c283df07bc12647b38fb21c8e20387230f652b260388292958f085c1b28306958b06640ad47538fd21d4a561c3d70b812b06087831a957f167c1f485f10bbd2a6e2fa8a9a957b1a7410d8306957717942d885b70b2a07e40fa88ed0bee22f255cc03d007e0c2a55bc5e90436091a55ac349068e1b4c0cc8158955b147455647c7906a1f1a559c2e706ee0d2a3dbc4350c1a106a38dc0790e6e1c6c3db845495631cf44038798955f081c12d4749832e02a404640df8002037c38c88210e912ab623584989557167c1e98aa98be217022a8c55108de12a2553c10b01192a964d188248c2318443494aa381520a9c04647ad8e361eb42034aa18c8a15143794a9f8b2a16ca54ec6090caa0acc156834895370fa452b868d0bbd2a660ce84f50ac51bd622f84a08de71bd433886f2952f19dc33e86f0952b20ac3dfc81f0f7d2a2634c836906110e2e544808d029a0e2c1a54a8984ca2a22549c33114892a46157825c951f0f4c2de4a8d8c8a19924f3c70913cd2a2e1f484b08f5f1ebc2034a8987120d22543c7050dc52a16479835111b12a0e34484aa9503099c1a74a7f8a6611a424a4a7d8d921b3c4c24a3d86f228f253dc5450de1297e1a5834f032a297a53cc2c7011929de199860114c504fe26a80e9027d29d622b859094e71b14363841a94e320cc4124a6f870a0e1c0464a6d84ba076412f4a6b8a0a15fa4fcc7130d551fe64fc87f894d30ddc18c4a6784520232532c9bb0909298e26f86b094c30bbc176801494bf0aac0464a5d8b3e16f252dc6c30dbd2966516840108060f3c22d4a5787d212b2523ca47144129561998a3094a7134c3574a51902220b2527c3d30b8129363c282fa9497137c524c6010d5d291e2018401079a116a522c7130d59290e1c186fc9483005451fc3bb077a100251ec37b011928ee3f988110f8128e61148a3786fe0c7251ac2a5146706540464a3189be1aba517c72b0f0128b62238449080528ae26f86b294530b2c0464a2790161fbe41487ee944b0df41a54a2388d61252510c403080210ac1f047298e521f9250fc4df143b0cc43574a1b8662285a50cc45f0909285e26f8a0e942b0fa42ef4a1389be05124f0c9e10f79284631886e0941f17ec357477190461dc2493c92700291ace38986b2941b21944a1808c8fe3207c3f8490d921a215c00a44db89b607340a24a0b8bde1aa2504c6ed140f20cc3f04a0581f227d41854a038d1e1702500c30b13ff268c3b249fd833a05624fdc4bf0d5927e641a880893ef0da437849f5825a1e1e3c388350e9527ce323864113e301e4203873910461eba4f7c3170636067c08c49ed89a227ae293849493d314cc37149e78d861b824f2c5ef0d551f9e3f487e693c7135c3574827904e278641487e293bf11a425649dd935a202a4edc6670dda276641988088ffb207c3fe47918e5e1e424ebc7ed106720d441949d58ffa207c41c49d3833202f408b49d18c8a199a4e7c5450af1273629f86ec939720e43c5c81f0f1527262508839138f207c3e549c588d61a4a3c2c72f0f09270e23484a8938304bc4dfc77d137b20a43a649bb8e5a1e0a40ac8150d091cc603c80550e6e208439849b98d3a173c340830a936f01b414947418f561c9e03c87270e8126d60ef823a93670f0c24247c38efe20aa396c72d0f8526c602580ae935f0a4c14781db04e126b641488269357135c356447388e61a4a4d4c69d0b2a07c410d85b30b9e269e3f689a5906a1fe24d1c8350f0d1c8600080790e3a208c39c471f80021c8438f49a18b66267e3c0899d90221fca4cdc8290f79266600084070e3e20743d849978a4a1b7a3bfc7290efd2656414877c8eeb1cdc410877493270cf4147499183920eaa20bc4170029263e34f81010972128a4c6c5210a6a106a4c5c21f0c8e173a285c4510a1615fa4c4c4ff0a8215e24c3c3d30925) (ReplayFast.packedGroup 6 0x11444f84bf78a7e0f8c2574bf58dc61b9c36286c70c6a00225f9c01100261f4a5f8c68d09512fbe580830706122f3448a4bed8c2a19ba5f5c3690d320b845448bd5060d2fa6264896e97cf1b8c37386c50d8e18d45f2c013002220425f1c3e907f92f8637186e70d8a1b1c31a8bdf802600444864bdd802600443f44b4781a204cc096804f00a22f74283857f091210fc1d98bd5168e0c1a5eec92d129225e45ea8bca97b71b8c37386c50d8e18d441ac01310692f662a189f097ab085c5ea4bd793461f1c580881f06c614fc37f4bd584262c3a54fc1f1153d2f4e3c787cf09452f46337876910192f3e03e82d4979b03e41088a9a97971a641834bc9918e230c3904bc7833202f408e4bc580da0a2a5e1c68909292f061bb8323074a2bec0858bba977f0b3419683a4977b0f7c01a863705252eb61338b9b0025291e1778b85002128fe1778b670a62054400886d10695289616889b588b202ba49fc9950f1113de36984f692770bbc1768414926f054c3698ab292670b7416f871e908f1b4c423834a925f0b9c1c6892b8d9e0d22493c6cf1449248e16482d111bd23de30e88d091bf28f4046814d068d213e27886d3109e2316176834e9153051c09e84c10239222e348849890db227c0fa88b490cb0b64184485b85b20c1a427c6d3082a211c177834e908f055c20a483580222072414c69105da208e1dd84989043296451f481f8d3e2eb200ac86d0029205e43c88169023210c408480f90a6203a40ec865124d201643488048fff21d43ff47e9908e1fa23efc8710fbd1f6e43e87da8fab212c3ea47d3909e1f4a20dc86108350ef602483bc876321641d8481b8566291a40cc04713690fae22483ea8f3b21843ce43e788820f9a1f2c44107c90f9e1da83e687cb0ed41f2441b90b6106a009c01308350026004841a8023004420d4015925e005240bc93b002920464458014901f23dc00a4805925600523ffc93700291fa645480148fbf24cc00a47db927e00523eac8c500291f4e46f80148f3b248c00a4415882a00521dec3bd00290ec61d88014877f0efc00a440b881600521ddc3bb00290f061e0801480031e74000479b8f3a1e6a03cc7df00f11ea63ef87a88ec320743b047a7903a1e9a3d7c8230f5d1c76411871c8f47208c3d1479790461e5a39bc8210e6d1d76410875c8f3f20843ed418f8f3e063a3b7c79f0edd1d1640f87448e8720a43a1479390521e4a39fc7e90e7d1cee3f4873a813b1fa404e47cf8fd21f3a3acc811101d1d1e40887fe8c0f20d430344e9906a13a2059c83501651a1640d86848e8b20643424743902e1a12303c8050c0d13a63e984e88e7f1f54274418f8eb2063a059c74501651cee3a380b2813b1d0c04e40798e7e01e239bc73700f11c9639d807880031c940004a478dee182432a4a3f947e291a530c41514c1299e1938a66961f00f4587438b85ce0e2a58ac3b916292a762268a9c944328fc51049a98bd226a2398c03b0e612eb625b8bac97770b9c18c4a2b866228aa4c5c69d13152ee61978ae89537132454d4a8985c22a2226dc33109b5088e01f8222844300fc11043cb87660f2a2a7c4430a9d0f261d983c880ab00ec02a40538076014a1f3c04107cd0f9602083e488ab10fc22a4bab871a2eaa551c44d15451d26225874880cf010c033445b888e116a08cc04502310476022811c822f011408b49b5855226d211bc047046d194e2268652846b011c11a423b808e08ea2b1c44b0ac5194622686508cab113432a4565889615922b0c44b0ac10fae1de83ea8473011c11c411b808a046a54cc44b1531274e02289d2976f11640464bb58c8a2ece2ca85ce97631c3c2aa858c975f0fa42ed4bad88be0404250434d869a01e25d5c6cf0e052ea6377866705761bb4333818d05861cf639e83728e3b1c740004ba7827602ba51ac0a914692e96089831897471a0417d4ba1859e02325cfc42f015d205641a8814973b099c1a44b9b8da20d225ccc4ab0d1a17725cbc33d05152e5629f84a89727045418c4b918d161bfa5c7c4ef09d61bfa5c6c435086e0a3a5c5c10f095d2d064888b409713182437d4b8785ce2e16368826906912e0e44081f5112d2e0636886090df92dfe1af835511492df61be870096df2dbc1464b7b96f601e20dbc079036e2dee39b88210eb52de610285c496ef191448d4b758896111c2c74b73843619142e94b7187d212ba558c0f90281201e15d82c306eb0dd439ecab100f10d36403873c868f0d34345834696df185436c4b6d83ea23aa5b5c4350a6d2da616c8abc94c313c45b3817100de29825b3c4ef09e20d2a5b2c917123e151448a4b6380da05c21f0c3bb07c12d861be83aa950729bc04682c90755130e2aa84c315061bfa3b5c2fb0ed6091a5afc6150b892d7622f848296b7113422485e094cf0c6418b810b14cd2d6601880f496af13b427584a896ab10c421683fa96a70e041bf808c96a307e40f688d0969f011c02485e0969b0b4c5144b4b8d220c6a5a4c10f02892d1e33a8482968b117c2514b43883214da29ec59f0bb514ee29e840d0a752abe02e8aae9683215c0464b3f81f214fc2554b3d83fa099c1454b3b84ce078259cc06304b92cde41586d8966b1adc3784b3380da070c0bc471990421c640004b3180ca097239ac81d0e692cbe26f860100ca1012596c1010362)) (q (ReplayFast.packedGroup 6 0x1a5462e8c530dd9317641b85fb0d0a16fc4b7859308be1d0a629c54518a51d8638b89770976241c19282db01ae255449c887703ea17b43b082fb0c3e185c3bd87830f021e1441987530e5a1cac5a38c4906da26f43d8896f009e30c426482631301053e4b2889b0976241c192891d05b6035c43c895712aa24e430a876112fa315c1a882fb06a623bc0f188b90c6618ac0a783a506fe2d4c036828b02f205d462dc271016e316600380f2829f0a1c57d817902ea02dc0a7800901e5315e25d82db01ae255449c88770ef61e0c3c288330ea61cb45a38c5586da314e4b786858bf61324357436d98921b0422f8697182a151424186850dda0db41b585030c0a27c23b0c1f50bda0bec3b587830f021cb44ce875918922b8462685b30cce0f143d885950b3219243b0822298a3191434a86ec989f02dc0794c4d8c2e165c2d94c4b81f204b2624c46109f6120a623c6430c2e199a622c36d0de1310e1e785f10b79276e2f5864513b531062d982470b2608442ee4c0993b2199a21cc43912261c4c6044835801220d221cc079087130e62da87f70fea1e1439682fb0d062b32603c1ad02592f3619289d1875e0ea41c08afa88732f343898c0708720adc15f88d9064a0eba21ccbcd01ae1c4c6038c4316da10e43c087590ef627446204c258b6617d42ca891a93a320cc4e84af392ea30e44b649d18bca1b8c4e886b5131a17d448283250d5a0ea426c84c906c6309221cc2fb150a0b6c37386e311b61b14363832506b618ec1d488a508720e040bc8af302e9310e3898c070bf631024e8c6e70dc618544e8898c988330f45424c3f91b230f619286aa980f1c4c06b8c3d0bca17ec37386e317c218b431a86870d6a1b0c363898d05b6301c60f841b03ea0c9417d83af07521dec15b82c905a20d8c419876b0caa2d4c12182110892178c4a94c3d8dce1b8c31686350d8e27e41928c1e987718c43734c3988be305a5eec00917b92db60f68b6c986f1e0c3968acc986b00f401d812e986713643544115822a12b2618c5950c8a1a546164c2f87c618fc2ed4c2d8f4e24cc1f282fb0b9a30ae3a38780985316542f485b2984f07c42d94c258bea25b43ad897498470c5c18d819f184302d408c4c1f91f6004c0048011101d30763e3874a98371fbc2d94c19944e199a08ac1150ac612a260bc4bb01a2141c2414c158d821d6a609c59f0bde16fa605c6c104852fae34386890bbe0c442564be78bb6177c158865497bf0fa42cf8abf0bb60ac432a82350c1207642df4bcd97ce221a5d8c32514f717ec3554a73864a1e7e26486ac8eb71a5c53d47578992098e2fa86ae84871a5432286ee80f3090c4b2887712aa226c48e82e104c6035c03c89850eae25dc5d8896f0d3e12dc22f810106ca0bec1a981f512fa1d6c185821b13021364505475b8202117c25b87890f1e266c3a987cf090604bc096881f09c601440c081b90a9e1e7c3ad436582021a7c170877b0f06268c3e3875316020c2c251812f06ce0d9410d8051127f1c943d383e68eaf247444d896501ae0b843ab893f06ce0d94539896f0d3e040418582110436260428582fb03c607d44be8a0b0bde167c2e083ed0bbd142e080845f09761dec3c187c70ea61cb42854a7394e607d41a6897c94e7127425d80d712aa21dc17d877b0f0626943a98b470e4a1e9c1f284c915aa25f42f68bff13021a7410d85950ba124fe3ab8b01157a1e4e4b7877397fe26023abc4bb01ae1e243c7899513361d4c3e782fb03ea25f41a6896f08be0404285c81f14e6120a1a6c4c915a901e606b86e900f20da4360869905c213642c6853f0de220fc3c88785157a0bec4c081f5141625f2131c70d0e2e01e64bb898512aa24e443b826306a201e2131c3690d320b845808abd15120c1c4b78bcd130101e606b82e106d21b0460084bb0d321e243c789a30f1626543c9899b0ea6142c41c82fb168e1bc437781e703e615242a18643181e01e42b68c0284872fac48988870e262f8446d82d901ae07b417d877b0f061e044d187530e561d641318c050d32090a19bc00917bd090e1b187130dce1b8c1d586150d0e0adc19b830b0436246c12184b315dd0cde0808301122a302c1234243861604bc108821b0486246c333863f17f5098e3898be111b607b416c80d705f61dec4d18c05157a246c34c8bee829724fc17d407980f20d343b9875704c6052c19b4c118a8615244f84b4780a206d4099450b8a0e06c460084bb0d321d2c3dd87e1168e142c2bc857f0f16150c41c86ef0c86152422989f0981f04cc0968051161d2fae5f38beb06d21c4c6024c0d809e0922059c46301f602ca605c5e517f92fae3898beb18092ec62628bb097d72fac604cbdb06a223925edc94317ea2f6a5f5cbeb0d320b84604877b1346216c1088a8901f22af4580835118152d1e25d856703622d1a605c8e7153623b2604c0d706a20bec47181f50dce1b8c47586c50d8e18bc5f9c00917e52fae06b86c10d320b8456986150c5a18d43188c0703ea0bec3bd8781134620cc395899d0de2110c2f685b707660f1c5f5805105860932603c6e30d8e253c5fa801300221f7a602c98d0dc5300e231848298031a6410b8649060e272c3774be78e262f9c1a8888297cf223c5f34be192222f825ffc5f517fb13243544be197ea2f825f3cbf517cd2fee2fa85dc97f3) (ReplayFast.packedGroup 6 0x16f2691c4310b8934864e582429a3f244468f86c70d8a345419b85290dcd347e37186e10a32345268ec5250e221b8a68dcc0919b5346638286ac9a2f080410484169a2b2444314862f066d344e2cf85de9a231a4424a4d0f8a5e0cda686c4bf1385342e15782b10df934263d283e498730aa461c4d0783f60bea681c01b003a340a5cec2ed173934161778151069534065808cd399a6207a61cc1df04dd0db619286ac819b0db4066871718723402534c2e714d130e661c85f5130126260fa89890d0219fc681ca6505f530e606680d10bca165462a89070d3a086c5a5cc390b9e07d45a58b0d0cb2268261cc80317d31e145864b4b83ea0b643b54b1787ca1e9c3d8498983ea30e23a0c5cf0b9a08643a040cd819a0db630088d4819b262448383250bca25dc0668989120e17ec4be85f5130206c425d850701a22c5c60b87bf0fca15e429f87c50e5e04b407c857f02661f044ce87bb134a21e45f48b4b0d2a0db25a5c44f0096165468183c307fa0f8c1f585d1095608445a54d038b2a16d42d882410cae173a58bc5950976255449c887708ba19d4230846308be25bc50288010fea2c5c2da85b103ee07a430f861713312c5e2ca83c7078a2c5c1f287a50e3a07a462f4b178ba2173410a8b1697d303343564a058ea61f9c0968b3f0af1262668080d112ee06c428380cd097617944aa88770c0223542fa89810b2a1a7410d8989182e331c22e868312de281410d869d0b2a12b425583e30a7e174440087e70af1262610d869d0f761f144d2872f131617440968c85020203fc3a0c74107c903364bb8507036212ec06885e512aa24e443b860111aa340c2bf85fb099225f44b78be90f8a1f043c2872f133a033422881f505f6313449989890f61340e3f1899b17d134062fd897c97d3331c5f44cff84362af467ec5d319f71d1c3c64cf9817e04725dbc58d0b2215645db45178a2e154c2c640cd809e03340994cf78cfa1bba553c32316a60c5c18c8233154d33d617482eb077533ce0f882bf0c422b92171c2e305ca1c72678c3c90f461cca677c3d30b821a3424b47cb89761f2c40f4ced8d6e191434a8ceb8dda33a64ec866499cf193437e4c818d3a086c2e7863f19020c1a672c1f50b65338e3868717123e245c2828ce18d6e17942fd85f51232246c30e85950db22094415882d134a1fc4660c759198216ca66fc74f0fc933762fa891a99b71a5c2a286ec985f1a5c3e38833093e30bc3764cd98bbe176c66bc2b10469335626286a899a71f3c3c74cd18e2e2b5a584c325161128265048576999f117c25b85050db220ac3df8ccd81ae120a665c11308e2295a50cc4b7143133263858ad6996b12ec2828cb50db1331e25b8b5c94d712ec22981b514d527ce337866708a611444f941218a0a117c34b8545162612840908578998b0da41708c1513962c02661c70d0d55330632286950cce08fc2e74cbf864a0e0c38683a8997b0c945a983a8997712ec5894cb985c20da455e89cb181532de1ae88da996b20ac3df848899670fa44b449b785a226da512c06d144932c629f8b34995f05f40c58578958f0b84563436785c203fc1b34cad8f62166438f4cab908a229c4f84ca996f603fc0964ca78f621e9c4f8854d07c932961b486ee9947190c37747b3874a2e4c57d45138f66144a650c3830631327e2878c9d8c461b6264dc43f088615da55ccab910a1326621f84450cc931f62cc8c7c992f30d463589f08c8319042e64c9583ca1c7c0f7c04f03dd07960f28213048d2f561838bd50611324e2d183c09923168c2e14c8f809e07dc1264c8d849a07541254c8b8446092a1b3c3670611317e6268c5f0c3e1eba644c61f0c2e16bc203800108c60324242471b8cce19bc14f871a990f255c00980090022205a41ac94310692f9636386c5111e00245f24c8580a206bc0994c838422173a640c3630df931fe1b8836f0e7131f60f485b297cb223c36286c717c931ee123801b049531e62ce85d098ef10fc222866c98eb0efc1e0869298e710fc221857c98e310942444c6f88a2140c2bb4c6d8906108c2424c6b876e0ecc2424c698be22f7a633c46109c6120a04ec1b50139319639b87390f421c742318483090a108c1e54b7b82fe060437841b996f606e2631c44508861bb2630c3b70772205204ec0510586114c04e4c458d821524622436b8d820dac32486ee98bf31342db83c50f5d053e03c814f11a910e64648438829f2304389814e98bb1324466414f91921b9c37186c50d8e0d4445e8bf50c6a053a62dc7451071315e30f87b0887300240a7c01300221f5203cc0790872053a618c3630ddd098e26c8262829f241c48e814f064a30c262ac32518a713643564c3190f2255c1a889d111dd053e0a7836d8e1a26120a7c91d05b6226c4b280d7120e21e44ab83250e2e25dc0a782b7057e0aec16188ef06da25f461882fb06a6078c1d288b906fe2d4c0368293051605e40ba862b18b530c625d82db01ae255449c88770ef61e0c3c288330e5a31523b0c36307490db64bb84bb0dd20b6c06b895712aa24e443b81f50bda0bec3bd87830f021e1441987530e5a26741b68c4915c231344b783c5078e1ec420384c918621c9c4c0817b035a0fa409680f91655053e38b8977120e0c9448e86c105b6226c4b280d7029e1d844be8c5705f6078c60989810c8a))) (q (q (ReplayFast.packedGroup 6 0x352c460856719c61274386891f16ca1a5c6bfc0f7123a1adc2f285fb0bea24646bf891a9a970ca430086af0ace338c24e83f5110e2cac07b891d0e1a247c5b28d89106e20f44cd87cf0fce04846a54d8b8d1e0c5a6c4c69701ee247435b8b3519b60d8c31f8645062e246c34785f70bb9361e2fe820504b1360e07b891d0d6e1b6427c8b7f06ba236c1668d811b0624342368d8589a612526c1c20300de0a4c145860d04e1360607280ed121933962fb85e099c73394671891299cb2454386891f064a12fc35785e501ee247435b832505fa21544878685149217d448c88c1123618742ca86450d2a33943f687f1106620345d44ce3922a0c9407b891d099229243578ce3118129262648a489afb18746c049d593aa174a1fac4df07e9209e36c88270aed0fd619583f49acb1ca424f4af78bce1a543228af6976b179c5da4ce18c3a2462595cce1110e0c9425983f58d5e17d448d83f516563592670c325096603dc48e870d0e2e247c48b86b70972245434286af1232179430085f50c3a230448d8ce10b2a1a5432285691af936062ca8ce49aff165430e86451afb33944eb86ec9af703dc48e86b710661d6c1b186970f8e17d42508c2f01f21a3c19283189af317d46b4c3250d5d34ee48b80f7123a247c35b88330f8e17d425984c909a61a9448a8b651226117c3ad8697094230bc1b180f91ad1330638680f7123a1ab4354836d065e0cc447988c1110e035c56a89190c3a2c340fa8d3a97230f0c2d84b2b86560bf407b891d0d3617ec48c861d0b2a180446084df0bca21544878ce50fda1fc4419880d1656247c38686ac9657191435b8ba887eb03dc48e85e507ea245434d86010bf6137c460891906da165430e87170e1a247c5b286450d6e1bb441b883b0fde1d1c6604b0997220c621fac4cd064a03dc48e891106da2c2438689171656247c1fa8601028a23040e28ce10a1a229265fc325197e0e0c38681bd1aef2bec1d34d758dca1a1c2df49f593ea21926b9c4ad095206846b8c0b5022d1fae3c887ea9adf035c4894d6d8cbe2fe435e86ee9aa31e3c3c587cf10723542595c4af095a2cac34881a3172527864f0857893930c5c18d836301f227243794d6b89920faa6b4c68f0631357e35e8d5e9acf117c24f4c578c2e315a6b2c10f1229358e23484929ac3191412186f30d7a30426afc6bf13e1357607c84ae9ab720243364d5981d6125c01481429aaf1afc3764d5587aa124a5fcc45317f1354e25c8b010d061282614c1f518513546250867b0eb5353e1f184a49a9b177c0ec8cd89a5f180453b86b1110e134c40f89129a5b17dc3554cdd8ff219b261dc6210ccd261e269898697c31b1c28e86e295bb134c5774a9f97c2236a2ddc7ef19c916e61958adc81ef30ec66e8713187603dc2dc89191a5e236c54f88c109a60db467988f28b7334b42dc85ba953f180461d47f98ff2173207bcc3b1a6e30ec2fd89131526221c07b891518761c4c54f8917123217d448d869b1a9a0f1c1e281f501ae353c66384f917c21b9c37188db0c2a1ad44c682bf0a8a276a6a7ca93110e035c07b89150d3630ec2f28713153e245c42a890b121e1eec3e287c110661e144ce82fb184a313433e89330c2a18843d886e111b615044c686ed17c2244431f8645123e26344f386fb0c5a18d427583369a9b03dc48a8a9f122e2a4c44384b9187617944c44cbd870a194a549c4df152529ce33d8cda81ef1c4c07b8ad9110d03de61d8a731a6d03c6078800501ed28a61978a7f197a2d4c0de8a29074d29fe0e382d3075d29ce3898a7f14e623ca5a5c6c50dc129fe5a580c5019e035c4528913097e29fa5a5cc3b0bca17d448d869d043617ec48c8595169530ee38986a9187634c6264891498771c4c61d891b0d560cbc4608331110e1aa461e88f31a62352e26989129a930b643c3812f04221d342ef89950b3e2c3448c4d3185b22a7c48b80d70a160bec5868d31123130ee3898c3d11e60b6454f89170d3a28ac4438bfd122a12e40808c3b11821acc19784d31986244c5b280d708be34046958363034e0ea261dca2b110e2a7c3898c3d11e62be448980d704361a7416c89170202142c18582fb161a1e240f689191336236c66384f918751e1e1858787025d351e2838d4588be120c24f8d4393361f2269cc32f0d5534c60f181ed182618c446d4d1f81ae142c5864a9f89b21c4454f86ac9a3b0b6410d876a98a71f3c3c14a9f8e2234744898331110e0cbc460832511e634c43c0899d0f061cb406b8c5312221b8468f86e30c2a246427c85290a32331c19b89150c5a2a7c66a4d3181ae2c3468f891898a71c4448886c70d8a0cdc2948be111b6347c48c8c53065e0c9446088f319e6246c26c8aee9a3b1c4426885251a3a34e46984d4189a21aa269fc72d0f1d34f61598652947716c451d84809a77267c612c5e518492a7e46d85e50c0217d44608a9f123534e648886890d8e1b142498433066d262606b89889a6f18044604c538e22314a69acae7025934ce40a877a9a63244437086e70d8e1b1429483369a1f17ec2de47d989a21ab22ddcd2d0b7618a43ec8d0f0dc534be6968be10c5a343a696c6e10dce1b146874d2b894230740964d298bd6086c322830b19f6173a68ac4690d251f6648886c70d8a34543ec83369a1f244428e8d0e9a4f06c40964d258d0e) (ReplayFast.packedGroup 6 0x230407b891d096612e448b86010d521c2c48f854d16691fae19787170d611f761fa88f30b7603fc09388c106e205fc48f8131065e1c3425986ac8f870fd447985bb024e23044d187c716020dc40c6891f065e1c34697454f8fba153a1bac9c11619049e1ba891b0bea049a3a8c1b5058604c433787590ea1049e1ba891b139a244c0938adc8e43085c1098720824f1f0c2dd89cd12262f7c48b84b907ea23cc080869f093a36dc07b891d10aa242c487870d123e2d946a9836f06e230cc06980c7024e1fac18582130e3a31fc22981b50afa337c09847eb8d6e12e43c7878b0ea61f3c3f388390262128466d81b508ca190c6c68bf90a1215da093c7c30b7612e41fa88f302021a7c6db88551216243c028812718fe1c740e98213121a1fac1854c3387ea23cc2dd8375139a244c5ef87c30e1a247c6a9837106de12745b289170972040434f8db710aa243c61980510e4a1e9c1f384a50fa21e143c882fb04820c2a619c7c30b760dd448d89cd12262f7c48b84b907ea23cc080869f1a9204bc1f1874b0f8e12925efc7171a8127361fa88f30b761f0c6db80f7123a2f7c48c89cd19a2245a4e6c0d7096e117c080869f1626273428587c505f61cbc5f7c241025d2f7e3e185bb07ea23cc68f89170e2e30ca5ecc1a1022d1f0e48a8375123616ec1fa88f3047a047c07b891d0bea2ffc1f487170e1a2f7c48b891f1b62246435b89130c3a141406b86d90f862c321bac5bb07ea23cc07b891d0d3a086c1ba84b309b2134c2648917122624544e6c10105b2362469f830a86eb17ac2dd83f511e603dc48e8855121e0b646c78bd9122611a44e680c5092a125c27c83d3123218746be8a550fda1fc416182bb134620ac1ba86b70db127365ec89131b1e0fd447982d904361a742dd811f01ee24746de89190bf60d3466883d30e1a247c6d886b70c8a0f8c4e685d310061fec3c2874305f6164c0f185c097b3363c1fa88f305b21a742dd80f7123a2154485890f01ae36f448c8cd11982245c48f84bb0d6e19144e68b130f761f143df89a310662054397882b17de32a4376859b168e327c1b78bd8939b191410d869d08ba19fc69485cf01f21ff42558839139936f6586899f1af9363e1fa88f305b2086c34e85bb01ee247448a810106161e243c587ef107235f448c85fb0d520fd4479869d01ee247438b8d8e9b77268c4d2830b0ba236e607c83e3095936de1fa82d911e50dd610d869d06162af407f83749b6b155425484af0d1211c408b819f0dfd2fbe2dd83f511e62af45f7891a9b6712ec28285789aa703dc48e86b70dd20fd447985bb02021a7c24e891716ca1d6c41f883d0f221f3c6a94a078de2281c2bc4db188d212fc68689df1ae6068424a84eb0ac5302660486ee9b5f032406a871c9b5b0b8c1854dab8aaa13142574c25848619146044a5583ea2b922ddca551182221c26f83f511e603dc48e8855121e0cc42dd891f0e1a2b5435889190bea246c16c81f50c3a1a7410d8c2515ca1fb44d1885b0616062440345bb94aa23041fa88f301ee247434c8dab0bca17ec2fa89191236187410d86450b2a173c2dd87fa9b57287c4434a558c0229544434da99066090a538ca710485369e3e38b4499c303dc48e85fd19c1369610881e304b1368e2fe86ae96ef17dc5bb4da18bee1aba6cfc1c501d205026cec61d0b6d366e1b181a7074936662f786ae9b2f1c344d54d659aca15da6c1c4d30d5935fe269836c9613064c0cb8b0887eb0fd407b891d1222215c5bf835d11b60c945e68d77838e06f45a98d769adf17f43554d3b9a7624641fa8bb09a7734ec25980f7123a244442b861d0992137c26c8915110e245c6c485050f7e20ac36c8b7f06ba1adc46d8cbf123d352e33c86d88f6b19ec3da4d3b864a0fd43564c838c7e320a671c5ed03ea091a130c2610c0d2cae16f871c87eb0fd438b891687eb338c24e83f5110e159c386891f16ca1a5c5958d3b01ae35fc4894b2b96560fd44438d4b1ade338c386891f0d2e159c24e8b651aff360c6bf4d91878612626c0c5eb0c8e19b26bdc3291b252cae2b38ce3093a2cac07b891d0a12188c2288d7b105e1f9c2bb870d16c935ee07b891d0db21adc6bd4d3b81ee247427e8ce308ca150435c856716561c34192891f0d2e360469d8cdb106e266c58989131b2635fe6bf88c09a77247c07b891d0c8a195c48d86d90bea209469d86ae9b03247c2b38b2b0aee28243f08645123634ec6bc4d4b9a963604460822b12360ca46c88d959226364e3008a52921b03dc48e857909a624326c1cce31a9608ac48d869b045208942b3849d01ee2474386891f16ca1adc32286ed106e26b46c186150c4a187446d89190bfa08141e985c49b23338c34d8567093a2cac07b891d08be2c4c3dd88331b1f1c3448f8b650d6e19143764d819b1e35ea486c4f90a1a22946c0849b092a0f54236890c9b1f338c59580f7123a242c48786970a8a363c32286430f621e9c6c889130a0a0f9c6a24d9199c6151434b8d7e9b1f338c2a2869701ee247435b83f5110e2cac3768837107a266c3e787e70242244c6bfc3251afe294a6c6c6490c8627c26a5c3251a95362622f80d71625352e6718d4b0d2e35ee386891e9a97338c6a58a531226117c1fa8567093a221c59580f7123a1c3448f8b650d6e035c58987bb106635ec5bb86ec9a97)) (q (ReplayFast.packedGroup 6 0x37543228211139137664b0868512b9375e3a483a49bab191434b8d4914e61ff407c883906320d8c5504d43897615146c48d430de9374e1d282b50e9137464d686d89b9f1c4c4b24dcd8e2625da6e5c2ab04dd3726021804704b9371e3e386f49b8b0ddc1d34dc38e0a1aaa6e0c61d1b6d36fe34c8c7f0e7236f62a486f09b6f16542f385b28cbf1adc2a28db719b6197c32c88269b6f20dc41e89ad0fce1b6433085769aa7187435b8d529b2b1a545da411185d604426a9c6d90d2a354a088cb53022202326c7c44d08961bea596c5071659354e3228825134a3522539c5450c8a352440087fd0f9e20e453984a09a9316542f385ce9a7f34fc6a4895f097225726a4c4bb096e25a269fc891112a12d444949ef8812111c22489ef07f5044608883189a6f1804032825e9a63018c12f460797f2197c3034d2f8332046226ac0e909aa126a670c5530d9a1bfa66bc5690ae633aa5eec695105a1d6441288330bce1914546856f0dd92e860a08025028927be01483e08def0ba41de43f3800a003c106426384b2029412d40c1845617dc69686af09661d5c06083f3062e1a3c17385df00e60f8c26f8d9304c61c4c3868353116221fc45988af117622e434b854501ae14146a2461181b6033c44843f38bee1abc3088d2d04560acc37b85df07e60e6412e46f79a5a08ac5ee4611845617dc2ee8b4f0d1e137c4f740c18bee1abc1158b5b000a002c00782eb06360c5c0cf80c119ca17741f9859f04b6097410782a5174103061158d2d05d60c5c15986f7063603045ee86110ca92f7634785a5062e1bdc32a48ad915a2f72660c67b0dd932f636486d3190d0bc600980110012106c1788c7497df2fbc1854cb796221b62658ccad05f6008438c4cad83ea0b7c06382fa9953121433f85b08b5f16bc6448461090913fe27f85430af1327e2cb8cac986719142e74ba3865a0b4c1658b53011a2dde085831c96df043c26089de96cb124c24a83c3018a2e8c2da4b09884a1c6638c87a107912afe32783850df927b6193810b0289242e14c857f0af2026c0c6872485370a6c14b85ce90ab07ac38f477983ea16da3a4c1c7037a02322ddc59f157e335c5d743f581260254337418187060ea41d38b091545049e2758b8f197a1bea07bc095012215f2039c12711820cbc09388c10c02049c46087790e2e245c0c0807314922152039c3f511e601cc0258127118203dc16c81e30b761dec17d80d71b2903de07b891d024e23043a4825e90af12fc3574855922e03dc48e88570d6e1ba42dd83f511e624545b2810110a9215e09388c101ee24744888857123e0cbc3868511074e29bc53f8b7e8ef31de435548558d32268c3e388330942129466d868307c618fc18582110b96178448d47dd865e364a039c0f7123a049c46080730e930b3465b451185a60b2c197870d14de0ea43a486ff0e021b2c696865280e7049c460832f1b2a144448b87dd024e230419785bb01ee2474488885710aa242c487850500e61c3448f86b713da0e940d380d702662dfc3a6874f037a071c4d687e5011a1b6464f8db314d60a5430c8c1093db1c3448f812711820cbc1b18d53149224524e6c2d901ae052c42d49c1865e29223e1c5e7184901ce28889170fba049c460832f00e616ec1fa88f301ee24744888857074e0ebc1b181a70f8629bc53f80a3114a0344099874b0e9a268c4cd8cbb0d0619d418382110ef209723e1c363123e354c48a87c309921ac23e1c3f511e61a6407b891d0d6e049c46085e519c22ddc60445118fba049c460832f00e616ec07b891d1222215c38b8c31074e0ebc4528363034e073c537891f1382244c068851102661d344cd8cc7122a13143e149c181ee247435b8717024e230419784d11a5a1fac48d85e519c230923eec127118212cc0c087dd122d060609388c1065e16ec25d8d9480e7049c46085bb01ee247415b8181065e2dfc6188917097603dc48e8181056e049c460832f16fe30c448b85050b76035c1fa88f316de1c3448f86b70d3201cc3dd87c50f7e20cc397882b02661b640d38659139901ce15b80f7123a049c460832f16fe30c448b818100e627044f6891896df03dc48e8181056e049c460832f16fe30c448b850506ba236c2dd80d71222215c1d383af14fe069c0de8a6f02661df4046891f0e9a078c15586b7135a2dba618c71703920eba4f6c5bb01ae049c460832f01ee247442a890b121e14146c48cbb1892122448a845d0cea19ec1e284c90c021ac4386891f0c3a1b64412882f10661f9c5028a6b034e36344e6cc310749270607b891d06ba236c2dd818101ae0fd447982d9024e230419782b70bfa361c6618211123e1a643c381010d0a24520c0c1811225243630086a88fbb18043f54779824e34da2a6c833196106062a6877880e7049c460832f00e606046984073824e23046d189190ef201cc4894779824e364c460407387ea23cc2dd87dd122e06b407f807300ee049c07b891d10aa242c06b85050efa12ec095835d03f607ac3a682c513361de424184630e3d1f760c08915098a049c46087c38e2e153430086b08a9b049c19788c083030fd447982d907ea23cc34f85bb01fe1f0c3a587dd16021e3c3e7854d025e04c406281ad0352060448b88a51a021284489845d13d915361fa88f30b761f0c3a587dd16021e2c41c869f024e) (ReplayFast.packedGroup 6 0x24244bf8971113a260c34f821b0b2a04045844e158d6e39b447f896b12da370434c82d90b2a3852736ce6d12e622544ba89010b2a040416c8d289cdb1adc3ad883f106e20ec3c289ad0eb21b6427c8179018a2a34676c97b161a241251ac8cf119a235446b88d30a8a33b21f7c3ef0bba0faa056c4d3146a0a9404680a5015a07f4247c40507fa17d41f5448b89a616a417682670d120d24730800d049f248c14541fd891e122c0bc41e184ce0bb46c981fd167a093c0f042918402396c1484e6b8d6e090a734c3ab0d4a0e92733c6b70eb5399623484bf0b51396e3158e5a9cc70b645804e61801a01b451e4e5f801a001c54086c90a661b9472ec6350c5a004a72dc633002516a6006800715020bb472780130b52396636886929cab395472bce570bda17ac4bd4e5791a2179c4694e559caa233c46688d111a616dc4eb8aa09cab395435b86d9104a20ac4d187f10b6e240c5b4897a9cab25f448389810b6e394e16c8ca7157939462498169092d393e1e68531092539360ec81df045e2f1446f4e4b87aa03b424b4e498e0a1b0c723c6e1086a1b8a5e5c36917952d0e2078b429c8b14742978c1e9c8718c436386e49503054c369893b15012a0e0ba806d150516be06b8d070b5e0bea064c0c91805390616182bb1821195e32b86490afe15dc0da8c109c7f1afc2a186ed0cae15da71ec71d04471d7c111492b86fa24aa71dc74902c238e61bc83469c6f191460c4e35822e12b2719c26d118938c619880f29c5f14142444e2d8de20a843764e2b836a0144098426b86f209ac1a44e29933626b465b4e27933628ba462c6d111893896132828a9c471b4c710c15306952e6e3068b9a80d3071c03481789c3f1c5c268836c9bab07cc0f3871e9adb0c8c18c4b3b85da169c0fe8b3a985717a46154ca78f221fda63bc067144130ae2ca869d04362c3461585d089ef054c27b4c6b887e35b238dc03f0e352ef625a8dd48ea301443a84b2d876a2ef2017c3db005d1b3634f8b2c824f1b340934b17876a2c5a059c0c90165211e00588468c7b1b3c36586cd066d18e631c840f0c792ea66318ba898cb31ac6324607887e181a38dcc770e351d46229875093e731dc4f94bbd8886329a539c69b14e5242e639890a824312d4090402f805e2ef2596c4bb1659049e20c81269b1b11146c64bf9887e2fe2390c03f0e4134a634c8d2899ff1a7467f4d0381ba340a4edc69513b52ede5ba8bb69823110c6084821945a208250ac32114292c5e2218b169c1b1a34706422586420892088c00b022135f62f58d7c8e330ecc38c4cab915632aa5e4c84917912eb61768bac946737a45194b03801a2c0a6c0c2bb1b0116ee2f885ba9b1312ec6c44a25839e2892059c2e5016520a61778828908f1b4c42349ef93de28b26e4c3291b41365e2ff8dc881830ca40604d37866634da621c59f18852fce1988d9691c7238c5f9433792220cda65ec6d1197935ae0248d6a87d701241f54e1d82f205cc03781510fb52cde4ad8009166d26d603689b48c83118423180010c81386e0ef82368c831eac20383e50c81052e16c80d702960c2a70cc0b50289385e07c804b018a050a70ac8150fd9384e134834e9613235c4bf81e310f624f410682d903a60c2c3c489950fde2c3465685b50b66034c5844e0f87a6125a6e5c62d0dc134ee08084b91a4d2e465c884929a6b01f402f811d02892cde4ad801300221f6a303c6610c0d27364e68bb91309273669a81a71a76242416c887d12b6035c300850506aa0d7403988f1059a0e941b18a3d00c6344c12e81e3040a084417d897f139a1dfc30e8671166d34d669d8909177226146e584bb01ae36240808d349b9729244b84d3b9b9634ec194860113f20d544c24dcb865221f44ad860113f208944c2835f117510ee0358005006a009c13c8281069602bc21d816502b134c62a28d00908f055c177800f000a10644238dcb069d344e1698d3099d30ddc1738316963b33a43794a158bf208ac1f48a150bbe0b4c1658e0e87e312c41f884aa942b08ac2fc8b1d14292c5e2a28543162d2abe2ff8aae963b1a3c11585f9163917ce2f98d129c231b1431486e09367164c33f89b30b812f6e5ed88e48b5f07ac2d74e0f8d1e383a513c6211c02289c5464e0b86ee1b247054e0f96a62e4c046438985ce08a41c483169c1b124c24a8033016a0f02705c2e71566382605e83189c0f14d43734e058d8201ca701c3170d2212a2700c1f90c4236da6ffc61d120618543128c13040a23626fec3a707520b2c3a44a038066280a581c00f160537ee0a881769bf30c6c0cf83169bef1adc3764df5934e17326f9c6cf071a1bf26f8c3af074e0e143a44def808a011c18e4ded85d604623fcc7f90cc937ae37e86fb034615826f4c045008e0c6a6f3c259004e0972581c2e916053796101825e954b2a9436c4dc980ba0f5c1ff4d2f86aa0d4447740bd817a34ba58ecdc9062e09740318b52844b0b9c1bb8319062e08a41128dd7059a0b4c04688df03322c7413747c38d2a191430e85e70f86199c1b18809062e26941088d4893bb1874282866713ba1b6268dc5e70c8a346a6f1c42f08b51f0e35b861d0f85378625a85050a8a1adc41587e510721b642bb865719b5377e3008dde965b117c5964ddf89b21faa6eec3691829376e21983e09bab117c4e4c69b0a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x12c2fd8a2c852b08f404580890102111c20482d705b60b6403988fb172a0ddc1928e1f06320464002800f00ce08dc29e83e1052913564ad84d51222363c3618b0986aa255a29ec5ef0a792bfe3f885f518812ae62fa86aa937f254c2fa89be953b12bc08bc471022d28be26e8a2e95030fec01480668e6b014c39a8724860b086c18242e185c22f2a3adc5450eb6366c2bc4a2f839a2dd24dfc449011611342ed8b5b0b4e08d24dac1f5049123162248081088e134c1fd8a2d07aa019a3f9c4110826112c204844d0d761adc19b8bab12b514f6224844d0a79180e25789468b170ca412c44d5889611345be42e585ca03ec185448b8c4238042f38c18849f29fc51e8dfc83c329244b741dd8bea2eba058c0df0161074e0c4812c829338dc6db413b92c2035c44b40b18162103c056800d000e099c24582ed001e248c495828f171a10bc328813b147a071c057817900c203ca09dc26709160034491828b03b202c4147842f171a02b4003800f1ba60ad446f8749015e05e409d80f281630034133848b14f2122c133800d000e2a0400988c5029a07845d6836303ba0a4417680b111a2248c49580df0516235c46981e3029102c62458267001a001c5408013118a05340f0824f03a602c2127c00d000e2a04133848b0522037c72b41d383c6093a058c00d000e2a0400986150916099c5d683630c060774056829105da074c491892b01be0ddc0588a3c8293370435b8da90fd902c6058890312f625fc5b486b71a4102c60e3808f016236dc09f85b712a224144b1893510e6260c34086730cf20f1c1e284d50f121d9c405883717aa162c37888991c8205244ba40b18fee1e143f6873f120a260c67686b701611cfe41989a316d239ac48445a983ea25ea186c5ed03ee0f1c6ce4305861a19dc182429589b217d4202414980c226d206fc2ed04ce122c0068007015a248c2d48295051e393449585a7001e1c5c6188991066203cc0b88341153902c606f82d90bda03140bc84f90516078c14786150db213544158789101620dc3f88c991b3a04fc1d980210ce62c745ea8309113a02c4378818b0e41037e16c85ed018a05c40a4817909f20a2c0f1828f0c2a057408f86d909aa20ac417878910161fc464c8d9d027e0ecc01086730cfe2c7455c83090162037c0008721078a062c39f84068b530a5400680ad000e003c133848b12462a040ee86d5083a05e4079828f1c9a169c2d4842f137e1fcc40d8bfa937f0eac1d78ba7147916a6006800704ce122c4918a81051e39342d380130c122fea20ecb8d0a6d0a5600680071502099c49181fd09160a2c0f18291015a0a3c6ed86151c9a0bb449581dd03a6069c0e481c50e92071c6f18067052a0de415a8b9d175a0d1c31f86b5083a16a405e831f137d277606b850509761b64418882b0f0a1efc51749bf9a7e26fc57f89dd12c2225c667896a95ff232c4408ccf1199277657f889d112622442f685050cbe277257fcaff124a218c4b388fd12ba17b416c8cdb107e20dc3c287ef1962367257fc0d7199e1df4494804f15fd26fe69f8973119e257c480889512d2035c0808b0d137e04b257fc505199e38a44a288ff0e9a303a3f9c007001e05e471883a4894713e43f941dd815a00340038a8104ce122c14882ed001e2c2472e896512fa2cec59e828b11aa07640ee892b15fe26145ca89070d32241c30a84a3066207141d283af06c6206c5fd89811ca630a2251c9071136045c06b8b0d0ef61e043e3899d185226042fa8a9b0bbe25bc1f184b709452e561928ce8953b2a745fd4b3f8fde30a259dc00d04ce248a251c45f0202128a58ec6810ce60c1a584c00d04ce122c53cc923051d28d64d2883315ee31441f18b9493af1b44367865493632cfc37842a7854e19522d4c4c917c5162e147828b0c2a078c337824d089e26c226ac995135a2c3436c80c509f205e2245c00d000e2a040388e61175907f61138b3a83c3003459e82cf14f104fe147828b0c2a078c2d940ad85da099c0068e6509a616a4346868906920d3c730819b09160764056828f03c204fc0fe83950d5907f6176826709a616a4344834f0d1a0d2424581d91cc20034732819b015a0a3c0f0839b027d07862fa8add1036177209fc26705da134c2d4868906920df4006800715020bb472f8e6509a616a4344826706920d3c0cd8e6105221a340f0848b03c604fc70a83630aca162c0fe88cf119a234446a88d711a6399c4eb8dc083fb134c006800715020bb472f8e650b521a241338349069e066c73082910d1a078424581e3015a0a3c0fe813f1c2a15942c58e57009618541b1845d08ea0ddc26a8a3d09f214c40308013146a2c24301843f1caa0ecc20f8e6d0d2e2c7473786b700421b641e488250f4220cc3d6854b0de139b64b788ff12d625b410d8d5289ab395c0f1847502f213540628b091cde25bc4b686b71cda090a737cb1d0d6e39b4733824312e939b641f88370f0a1dbc3f78ced0492370410d8902963b2c744bb458b8a4e162a70ac0a714792c764be89811542275c614413f89a616a417682670d120d2473081fd001a39941a7819b015a0a3c30a848b03b21a340f0800715020a4422e8e5f091e113c21780130c120fbc20085e30bca28f44da837706c611d45e3813f06fa28d60f18a35161238544bb896f130215143228b1c9613) (ReplayFast.packedGroup 6 0x304c2de81e3078630dc17d45578d321a5c2ab85ef0b3e035c33a867707d223fc4b78325197636643e283ed0f0a2b3c2e0453d84621a5c34c85ab19a214f2118c0d70d2e1a642dc85570c1e18f44b58903046225ca31ec6730cee07d42f6861d13420bea307c97712de08c448345b981ae1a5c34c86770b720bec0fa896b1206180e19287568b73035c34b86990cea1e0c3968cbb0aae25bc2fa8557099235a4483458593760bea2abc7130bea2ffc61e88fe861f19cc1874551834e04b21e8c5ed0b650c3e31085ed184d08c62fa8cd50bea13143578057898a332c11885f500ad08c604084c507d215442fa85e11536177c30780450b4e0f0400483d108ae0fea02bc08107d22fac665804704620c3c119831118ea2dc42ab8585011a015c201453d92d224044b984c9064a3662232c0c501ae112a226c469130d112e4b68b2112c511264b288b90a62147c64344478a66147429788ac822b169c34683e9097a295c4e18115008a13ac70644138bee0ccc4f144118a8a3542204c3290d5d022e3f78e008103022c4ab8bb901010cde38986e084df1c443564227972a0ddc4fc8251074d048635e8bf881170204090808b1bbe252a090c355066d022e04580810892111c35b8645044e251c66d88370c021fbc090894309a60fec1e183d3129e18742ca85e70b61048635b808b0c8a089c4a38cdb107a1f9c3e7883713360204223845f096a14140908481111e0f0c597422793820202045c081065e254c2fb86af145e020419785f71a5a1c5c4a58cc312b61adc357853d129e187404586d90a0a134c4a1408b81020cbc2fb844d0892176c661895b1a5a1c5c4a58545081223ec34c86b70d5e12cc34786870b263394113892110ba022c2098825105e20cc3f38b3519b638b41b1837106d2190c488834904de0b641668815074a11940d38bf90af90cde19b895a8103020446444098102232411585f716b50cde209841108120cdc225844d0c7a0df438144af961e0c2a21ec21b17690a561918089838a0e92040c089152a020411e89bf010223ec044870d12b61adc14a83d59a422da214ac3d510121d94044808111f61c344ad86450d6e086c34e85eb052a252c16c892110ba0dbc1b8843d061634a43c5859b107231442a18bf9151a19b43118e40887b0d8c044870d12b60a544a5808111f6112422580f9095e223c21e81010c0512be2dc8331038a0e9415b824b0096284a1eac0890e1a256c32286b7010223ec10d869d052a252c16c84490896268c419873f0616336c07c8947095e133421e888e852b1c5c044408181122c2404086cd111e11242258d0d12860224389832512ae1fcc1ea89dd03ea0a521eac0890e26255c04083250c3a0a56342894e810302243e189470f3a223c4ed84b9052a13e42dc8089047a02042238a2d13de253c46285ed03ea1a8c2fa8a0f12a60f54247849b01da019a1eac5950a8a21841e183d50b6a33d43f689c91066296633d8c5093df159c2248081088e17ec5408a58918b23144f74a2d8f3a022411e86a1118a283e4ed82950112250c2828a9493b72c24044429581122c243ce823d089202042238295145a253a14ac79d111e283c4ad854509722a7422685ed03ea0a544ab87f30cbe1b644ed88311056254c3b78afe953b022454e894f0c3a2a5254ec79d047a11240408447145b2a742fd8a2c953b022454e8b098e2e252a54ec4b30f3a223c0448a0f12b6134c4a1845f199a1efc6f08a958e26255a507c70d01111e7626f80890f3a1f0e386895a8f3b1e7414a89568f3b0cac2dc835500e607141bb8a69172a0b9c1d28107056e283c4a787c312a608c43ce8a6381ce016c0a346cd8892112c2668b8a8b7310242088413115a0a541af895689ab37543d842958e26022208bca950db10226044888f0b721354044888f15b2251c34b8331022e0d8c47d8a630bca17ec2fa894f12a61654322821b0b9e200c1d3876f056e338a044c11709aa0a54044843d09b2252a21ec8fb06d21a6442e843d153a014463f87970992134c4a389430202151406b86cd0a16350c3de81ed06c12a7647d8699047a28bc4df810105b212cc269821b1286035c3c34089852a0224517c4c9128d0226192811f022e0d8c11e808b0112127461e8a9d05d20bac08c8a2f06392a7611e811f093a022c0448319062e04640078a2f8bea08da14ac36d052928b61fd8a2d07ae019a14ac4d511f60b6414a823d0892112c2548947145e26fa14ac11f022e0d8c26a823d0892022c226868d0d221a241b688fb05b20da40398295128e28bc4a985e303be0d22517c1011a52165456a894e83bf077c11a4295889202242258a9c822f1124044844b052a2b6451784a9095e0db408b4a2f89920a564a38295129628bc4478b090b7223ea584c33109aa298c2fa895316d2272c5504a2f928e0a544a584b9023e13542a28697047a28bc47d8325163a20fc41b883d0f0a266c3f787cf1676244416d8b09064a248442e843d13f20db42fa85fb09a6254c4a789430b5e30a259dc325128e022c0448b9514d203e408c86f5001e250c56e8236963b251c7338c1512ae382c0394a2f8a8a0b645808d010f16250c41c8add1542254a14ac9470822104c223844b081228bc447829518aa23ec58081010f121e3c4ca875309b2163c0d381c9115a033c586812b129e)) (q (ReplayFast.packedGroup 6 0x17be02b85ef0c7b1c3438b89788bdf19d433885ef01ae12ec4e886d50a0a2c4c3e287bf06aa0d7c3c2882b00e61b6430a861d0e1a015c33b8329117625fc1bb89370bf60bec5c38b3703c60f3c2e245ef93a2276c2fd85f50e1a015c33888d712ce25fc4c1861d0c7a1a6c6be80c50bde25c24edc0df00ae294c661896693a31c3402b8713130927260ec82349387258c34d895c92af132426c8956937f1a7448349a1864a24024c8c4f90935256e469869b1199255e4ba869b12d1254e4b5869b12f5253e4b7869b13012436269890c92972d445b688bc928f0bbc00a494397b212a2127c5fb15f10206040824e81630204058492381022852490c081169924460408e5c91f7020472d48df810237c2148c081052102b604080ac919302046eb48c581022e8a460c0811bf90bc604082f0844b0204112411181020442447c081145121860408d768a230204288485d810232fa3a4c0810e911fce0408bcc8fd7020455347b381021eca3e1c08113a1002604080088023020400847b781022fd23cec081147d1e2e0408a468ee7020457d47038102248a366c08111bd004e04080128d4f02045e0460f81022d4a301c08114dd16e60408a668aaf0204519453d81021eda251c08114bd0e2e040838a88cb020451e408d8102023206fc32f00ae119419280df06521c3429e835d0946236229ec0570d9a0ca6478835d1309037e192846500ae037c0398355120e2614307869d0e1a1dca0efc17102f213c40ad40df864a015c19486870d9e29f436886d312120d7c59b869d0d3e22ec4c1897117fe020403880df0d460e7c1d081df05160a3c2ae86330419077e13281df0caa1772194c32500ae0ca42ab832508ca16e438686cd06be14f435388a30d3a2ffc45b453d973a341429e80450006011c429869d0d3e1ffc54d88048a7b02040388d050e1a1bfc37e8b9d081e180c29e82650e922d843298afb04fa09e42af814d182605d40b88531018a1c0c34f88cd0c7a25aa29ec08100e21c342068671068e248c145828f171a157471d814d1322078c10486150a7a1d242b0864f093a1c0c34e897513ba112a381c8bf120623f406b863c8d9b1c34483860f0d3a1dca2dccb9d0aae047c192846500ae2614484835f0d3a1a7c45d898312e234143ed8bff081e1a943518717073e0e842ae826503be19542ee868d0d1e0d2c4e98a9909551576038828b171a156e01881788aaf0c9423280570aae0ca61be83970651155e5ce85570e1a1bfc2dc84f50ab62e3c2ae834706960994177860f06be1a9c366800310a61a7c40246cd81021d2454146a791461a7c458460f920e1a7c4b745b981021bf45ce8a470b720d7c353860f0006214c20d869d0c961ffa353c8a3115a1a7432588b68c1f020452386ff173a180c004806f04d22e0453c46038102203c34e869f0ffe201455f855f0e922bec5b045b9920e321c34e864b1301155e0408b9d00ae19d446b898510fa24241af869d0d3e22ec4c189711a0a1f6c0378557166e054c1a3834b04ca1a3c3a4817502e2147c28d80c5006200cc4b3897919761f143c28b0d155225fa2abc08100ae2e7468287db00de21f41348349068e248c1458691041200d44bf863d01ae259c25f8e508a7b03b459083db09a215821eec63307b90f6e07683db09350f7610483dd0b89119619287130a7a11940398a8506a2128e34e869f11da2ffc473446580ae047c1928713131a1b8472386e308ca0df40408b81171e004c251453d8102015c08f83250e2626343708e470dc6284431684650a7a01cc17883530a3214740938521113e22bc45188b3116a347c5ff88b08a7b02041be8b8f173a128e008800908360efc1e080810dfe2e3c60f80090d3a1a7c3ff83bd100a33642af86a71c69119602b832992121a7434f898317fe25c2188c35100e508c61a9807280af08c434c80570d2e132447f42318d2a08c402b8697099225b2118c23104560c4402b84c90d2e25bc1aa8b9500e508c6040831104621a5c46688d506be0d541ae889f118222f419282e7172a0ddc6f482330e921eca188c311065217dc4fc43118462015c34b8c5c80af08c434c86950622241445f85f70fd61a6402b831111fa035c11888bf0d2a241433a867112021194483850519761efc4158dff0db1119634c83110d2a241411888bf0bee1aca08bc11719750c4634a8d790462234c1948697149225b202bc6950d321a5c118831100ae241445f85f7065e215a02bc6950d321a5c11883110dd2015a08ac5f710ad015e23285f5022a215c02b86a888cb35ec46941158bea045442b4311919a25b46e488fe822b045418842318a7a16e411e86970d2a19cc33882310b5225ec72b863d0c3a119425185b28463183c118811f0aae1c5c56e45578dd2180c2ab460f8d2e08c434c869512da23fc19285f514a517be2518b208a7b1a5434c8697046217bc48283250a7917be2fa8add14a61c4c192890686230fa44ef83110bbd16e611886970d2a16e419285ef0d0a25b22f7c5ef14a516e634a86990d2e08c4374811f120a23fc2f78bdf0aaf0fa46d8453d92da260438989fa84631a5c34c8695046225b44828963064a14f4342897a8a7b035c31e898109921c4c1b642318d3208c447e83250d2e1d5c4ae42318dd219d433b80d70462167c2f7853d0976155c5f385db0c12) (ReplayFast.packedGroup 6 0x103421d4d7b8bf636e25d6c2bf1af5272e34c89ca96a7015c5a94afb8d3a2eb23d4c4b50f5119d625a8afa8c8319d43204c2d80ae30b232bc6430cad060602b8180887701f421d41498bce0522533c32114cd1ece6f787b2965b01045964c0186de30025bec69516f9272e1b489ca993f0ee464f4b53896a2d4a6f8c0b11c39289e2f38a269a871a5c6a149f580ae27d25d6c5e917592bee34b8afa8bdf10d42f74a6f866629ba21ec6950879052e02b814a927f010449f4de98a42390a42dc05710b528562928a14890f1b2419b44558cfe121a210c6670cda108422a4de7858e02326dcc5c518320f3c5e04b999b722bda2a6c54d1731323631788e2959714a45654c398c6a307a5c5c2e7062e2cec1a386d1171630e2645cc8d1915376e3408bd49baf0ecc1dc85b09ba70d7c44f4dc782a2371c0b94dc98da634126a8c6871aa1371e28d852b17832f0436880109af717ac6bd4da987c20ff26cdc05f028d363e1da83b90b9935ee0f88621029135e62ca85e9184d1b9629a86e4983b2d1460e812e953f1b8c3648a9e9aef28841f08067014e0fea3bec60117f9135625d80d71892032426a409581ae12ec2828c5d0fc606d404a877c99cb27c439e8ce5189135d63118d8c9ad30a742e74d518bf616fa372c62f0dc9351e3188d749a431b243714cf7816a03ca07bc0f7026133b6080841099cb1f143c287bc99970f1424445f78a0611442bf458b8bee08ac2c54cbf8a6a148454e4cb18b4216fa649c53518c318d43724c5d932a389a62ac7a307951bc635f85430de130de1db83b3124a2b344444423884610a42db4c198bf617142df83d71925305619984df1b452d7e1e181e316bd255e34486d30da2255a5fbca49116129960ea822081bb03741e38a6517ed300e06e83c717ee26ee4dd848897ef03746834bf58c8a122a4d8c2c71c4921963c487ef0b691d5630e85ed0db21d543bc4181934620cc4d88864815b02b4348868908d611b41df8349030209a40044beb92721adc630419b8692066c1a74be38bf62a3a5efc79d09292f661eb85c496fb19145be4b998f1220dc432885b0dde03e4108863f173110462088864979b078c6db4bcb8196300a0cdc19b02b1272e36082e113961bc2239c2ef08e52f0617781511c2600425dacbf90cd92eb610d8bb2975733dc1834ba7944200d42004b8f83ee2e3a04ac0950afd285628e8a1492af255c24c4ba38c622b3a5c7c3c70b692e2e1328e1a956303145584b7d934a20cc2e7867918a1296652c84a096eb0f4c2ff840096db010c0a14b638e5a20f25aec5fb11d52ca60c484a0837705340dd42bd857a2ca25adc447115d2b8e34886f715c52d4e06d8d46969b039c070801490470efc4114b3b85ce0d2418b8b2f8552386a594c0f7049906ee0dd8170964f14d459b4a75808629d258ec00b02a22d8c0464b098a8a25ba3d4c50701b62d723b1c7a90ec52bee2a28d66927f110449f4af980de2072554c0e915512b3e36486e0955f03e46e34aa981c2039c40e45f384562abc2f94aa78a5e2a76004801315392a6611588c494cf08ac462825c94bf1b3c6824a3d8412170a338c1cb037e023202bc67100ae137c51f805780ae28f453c84c900ae28f41b68aa6947b17d451e4a3f86621ab251eca3f0662330c51e4a3f97fe17d402b8c3d153128f651e84c900ae2aa43564a3d80ae28fc26f836d14bd19c602b870d0e262aa45678a3d0ce2299c57d8af915ff0d540394afb930a1a544c04acf959e015c3868aa90ead2be60878a68959f1c343898ab900ae28fc52f835506ba01cc5ca82e7008e1fac0e586a706521a5c4734ab9930a1a5c4b74aa986620c945234aa7910a1a7444c4a9d8022204254cc8850d3e224a54ac3330d092a16004801100261f7a27bca6109ed2a0e28f89568bdf227c2f788bc950323a431689cc94fb137c68c4a7991261a6c44c41c380c2070a53ac0610119070e0e1814694df137c6cc4a6796521a5434c890494bf2c9c34c869711fd291e44e8699110910263008408947f227434b88928ce319c434a869712d928f644e869511311c1e36187070df528ce38486c301bd24564b78355122928be4b28355122528b607c8bf6844b0c84112804719d128a6347822b0bbe379c37b4a158a5e2732509c153139917ce11586f70be5112623a84470891283e23484bd1c9d27ee297851d166d1bde17586f68a47148c2678a7493df0d4c45c49db801200440098804939b004400480130029270e004820a92b70d6c50888e492af0f7c1ec894f8836004400983ba90c3004400980090ffd0f6e297862f14b5060629883da822f03b424c41158a0a045a06fc1811485015e06f81150d5a015c4ab467790c21fca02bc9db00ae273406f81150d5a12cc35584c90bf6270c4a785050c0219da4a9c60111ad015e08a89cd01be1aac4ed8a7b0c02045402b898d0dc613e406f86ad0966132433bc6750cee270c4a9895b01ae120c0fa858493b7037c08a8d8293a326344f4495792ae273606f8115157117be290862d0871045602b863d00ae27442f780df022a1c3402b89cd12cd0456386811493a31c344e84991818a0f0c4c849d193a217bc02b887d06aa01cc1af8225117519c63388982822b242434e869f130604544b845ef8e1a015c2f780df12121a7434f89830eae25c2338c69b12e1))) (q (q (ReplayFast.packedGroup 6 0x25604a87131d0f2604727c35506ba0d7c48d88ed116e03840738e4e812b3a7c4b188990e2626043868983030a25b475280950d0906166f087bf1b11025674f8963113203c4386871313020314282835512363a941ae88ed13061adc25d805712a224d4439832f064a0e5c469890505b230040c281e318ba02544ee87e3106e188c30c8e3f0f5e36fa0c2c875030a0bbc7118e871af5061605888750ffe30640158033030a054c2744ea593061adc4bd861d13ba333c2d4896d1382234a74fce9f12360d4c1aa8351116e2604476871301da039474187fe9d471c4c57a4a438e12290a74fce9f11da3a841ae89809d431b2438986e29d3b0cd474e4e9f9d3622dc139833506be260474ec713153d2eee1bb832517753a6e07680e51c9d39de05888751bfe14c428f87ff10c201bc7464bab816205cc4cf8baa9c6b0cb428b4dd39bfe05ca6e3c06d00de01c423287ff1b6b11ec6824ce78e9238e41328163051d32ee1988cc299230cc426b86b0980b1a241a446b98d7213f436c418786de061a4fbc027015d1c3e36089f689871c3c2614bd987ce24fc3d282171b5906a607f81a902590c3e28c886083df0afc0f7830e976f1b1c362886095e71aec35b891b06fa260a573c56712da2bcc5738e8894a3141c5284a878f7e32ea4f7c98106ba0d7c1aa88ed116e246c0e485270162267c3ff80e51b8d267e0378e348e171c3437f44e99c7205d223dc6d30da221820c2c6330c561c2c0048e870ffd02ce0c281d3031a02cc23d84e913311c2e47d8c908c2717fc5ec45d18202035c16c80570f761f144d187850e5e398c18582fb025e04b40e9829d17de006c04887308b03015c16d86c11029148e10d85eb0ba1145e1d783a7039611921cac6c3150d00de60284cf072a0314664870b1a822b7430080370a4e072428b85230c26164453289eb0b0221c443c8853109621d4586899f1af927ae301837d15fe21e208dc0b5023500de6028395018a33243858add1a8218044f58bf3099e015c16c89ef113625f446a8981161a086c615877b07c6268c6da8037061527be664870b1a82180456e8dd313de0d7c45a49ef818a2c343c0899d1afa0d7c45b49eb91461f661af89068b031b2c37f89eb0b022eda1cacc05072a1f624f5c6cb19cd1f6638784cf15ba1f6403989ef0392149c0b98e77033a16323ecc6cf1d1e1bf437f869105de0ab44f589fd068d0e5660284cf06fa0e1c03987d9072a39dc4f7cb7f13dd39de29381731cee27aa602c7110a4a3012532c41b0026002400883bb077e124a120c24114c9296634b87c71066296274cc6470432174a74bc2c3049532963608ca49d2b07b41234e93819e34ea70bc80305b21e143c8876f0f7a0c2c70b82489beb015c2ca85e91bea30a265dc7e5139d1f2e05b834a8ce7141434c86b70a8a117c20881010f96207c1b8836f036a1f443e487390f22266c65d80d50ce53a4616182bb13e13a3e3678349055a1bf269ec0b1110520a62a284a4904702c4038806d00de1194411882919c3388c3c547078e0e34f46704aa78a3a2a9a5cdc46517353a361348703051d38e63a482651c711c1e2a9870696f317f45bc4e8b8a661b9a744c0d11a7509b613683489d0f18cc31580109d0b2bec32c8ab69d071b9c37186c712213a0605b80b91c2539fe34083d09cfb103420c863a9ac712fc6b141058942127c082893e83e30afc0f8499789a214944cb86890925380e4d288331b2a2bdc1218c5104220f8c1b1853f1c0528b6322821b0bd626944dc8b7d145a174a4dcc9a5134619142f5821b137139ee37686f30532357a5b6c04516d939e60c981189cef11b4235815a805b00c40168170806f04044b7402f80de00dc017826905152a0e24b8a83092932c63158cb0974b0bac5d24de78c3a25826c8c0c51b21098e1318de704b1175634e87d10f9a1e443a3830b0d02175272dc5310a3e27323ecc70b0fb121560fd885488ff140c27d847f1cb539d60bb80a102e527d608089f49a97352c2d94e7383c61ef2738c6d90cf20f42737c63f15f539b627985649cd7113c3324ccb8a06332a6edc2d905b623ca187c5ed061e376c613438d871a0c5a309c4d908b21642156c613055a194a54bc41b152d399e2308482952f004454b41f18bda07c41234e65917214ac4bb4daf888639820e9c17f03a519ce6d782e30ce61d0a72fc9451cbd39862208d67128927f627a89fc9cbf24a443389f08ce719cc0eb830a9cbb14fc40f4c6398c61adc4aa4e5b993e16d272ac6c70021384e3688e129ca702c446c4e4f81621ffa726c00b0006204210fc3070612087c10e8b0e939f12e44e74e43897233b2208c1010972104271dc0b100e5355626985fb014d253e6aa8493079a253a677c8ed01622f043ff40a787a610041fd80a700ce009c0128cee9c6f18a441a4b8b85ce0c6405e8b8a99db015c676418188d2060270ece1d092938d607681789c4f03940768014822f083401a81169c3b124c6aa80e50775153635b80570ef626542a64d5d8a7e3572116c22d0639386e01a83ba97c718a42d08be29c2b17ec44b4e0d81ca03b44084dff8a62147c5e04dfd808200fc2e84def92de043c44d4db982a20cf4079803117892eae0a887fe952f00240098c74830f20cc4d18649042e2eaa0c1c8331346061c0c18a970611190622f86408877) (ReplayFast.packedGroup 6 0x10c006800300160f3c2de83ff0802164c22b84b30992137c2e7801510d2393440188010ffa1cbc3c887cf10721042337c049008e17942f585e110e9172e68f88708a3b01240228daa84430f9c3b1822081ef06d407b441182ce04042a28411105212841b783710d0619ec1858cdb0b9618fc43a893f169e38ac2fc884a8837034c683416782ce14744298047001a000c022800b06a20d4c3e987e9064a0c6c345871319261b8c6e58521083516a62fd88708a3b059c1aa8878863f012402284bf13bd09c6138828c82cf214c042808300f6011c0228b4105ce0ddc18f40b38d9e1bf204ac0b3012a25d443a81671302393c1ae835f06aa23b445b891b1b8e06ec19887731861059e04a89750e2a3a9c04a89750a5a22dc1ad816711d90c3e196851707520b4c2324199868e0bbc4fe418588321c1a0b3c09512ea1c540b38acb176d059e04a89751b962b2c0c240b3833202cc4c0809512ea21d44f7835f06aa0d7445b891b11da07246e381670a56146c4308cef04d21c0c1d5828b08ca009c512416782f2059c2744199812a1c5c4ba40b3816602544ba89630a4a1c4475340b3812a25d438884d91bbe0db44698905061e25b466a834d033217944bd85a9176e2b2c059430f812a25d438884d906da241444c80d712a212dc2e88cc709f23a9a0ccc09512ea377c38884d906da24144698cd10d5225ec72b85a91c8e02cc6e58185861e1b8a059c89901ae2c343c0899d189a1d6439587830ea61dec4d182d9012a015c4a8893510e623b40c2862103e20afc1e283c7184e31f412686790cfe01445ea80b30e35061655d88ec822f019408780f1147219c204ac117113206144c08e4f012a0d7c45b81c506aa246c1ae88ed1b8e05c42788567037602c40a887ff03322dac43a86a70ee610d443082690516009c23dc3311151066643a87731b8e02542b38e77051e0a4c29b8265004e10b4057808c830b045c5498898822f045c389809510ea26041af835506ba22dc48d88ed0162371c0cc8435030a258c28f8dff10c21834381828b1c363a6c08b88750e1a134c4c1849708d202b44b6836306ee12e46768904830b02540cc84350c2a26041aa891b06be22dc08b856708ea035c5b58b430c6e1c340c2898312da1adc4ee8cb503c60f0c34285fb072e17043478e22833302544c0835512360d74476835f116e371c08b856710ea39dc4b1870d030a25b4752819908f614dc2788e3902e213841a583970d091386347893b006628f20ccc09513020d74476835f116e0d5448d896d086202c434285fb072e0f742de87ff0d0e34120c8c37705ce0d2208bc117012a13e449a8873033222dc0c885330a62147c4c0886106aa0d741978325123623b446989051cee1b4467786150c1218ac00b897b1cae147436c8825106220ac41689a30f0a1fc43ac8cad18fa1c7427085f788a60b0c33744e185b2015c4a8893510e62f5463f836309c1147635b8af309c31bf44c141ef905e1fd47384191833222dc08b8963065e0c944698905032226040c2896d069a035c25d809509f225ec2d4861d161a1ed44ee41c38e5a2c420c8c11712c60c9448282d9065e234c06b84bb033222dc04a84f912a224d4290853503222edc43088ed0dc207b430a86290f7a31744bd8e570f061e043c4874d0ece300c0f8872d133a2d1c0f78bcb03a61c820ccc117012a13e44a8887306be0d6c1a980cf03622604476891b159e2e8c19783250c2a10d4316897b11a6241443081f5161a0b64270851d0f061e044b1872d0fce267425d8bcb0bee300c64f83d0822f066445b835b06a623b448d811713021b2404a84871c8e18b443084f10a3a2acc4b189050f3e2b9a0ccc1171302025427c88750a66148429a896310c212ec06b819111da0d4448d808111a607b462e8767090e18a44bd879f03e225b41088d1f172a24120c8c0950a6a14844308bb71b95045e04a887506be0d541ae88b7123623b442e81651c71025608b8b331302070c44c8199012a21d41af835506ba22dc48d88ed0cee02c46e38dfb09d205e40c881a7038e1d243b9846504ca339c1d3828b0c2a0cbc70d8239056a1824328892b0d9e1c2c445853f12c636cc06b85051c521f8a08bcb331302070c44c80950e1a0d7c1aa835d116e246c476811712c6371c5d58ea49b8f02c443a8dc6975702c443a8dfb02f21ffc1d187490412389208bc0b110ea2eac411839b07461d246fd82650ffe0a2c10482031c36045c4458c048387070c4c08b338e263a9a0e1c331012a070a225c331172a29a41bb82e70d4e2cbc08381c51569070e43a835f06aa0d7445b891b11da0714599817308ca05343b983a48333070c0cc88988387025425d84b9089506662598095066206645228980833321d41af835506ba22dc48d88ed038a070c2328141074a05cc0cc87729d3f071419680650996051a743c20313612e5e3928b9713e136d6032832d04bd2e5e42a8c4c9693363473d866681e3132c5a44095812a03c4753898081e33a7c74380f1012a21d41aa835d123623b40b384e900da01bc03884651b6a03ca0b3c0f11d5202dc0a6816701e61dcc0188b9707553aa60b08e3890bb0ebc1d482d108c919de1928676830b258c1ae88ed0976254443a8d89030a17444c1885d12093a1e74380951d4f1b8c69086e7176e246c31a835111d9)) (q (ReplayFast.packedGroup 6 0x1fae00188c88f87000c4624773800623023a4c003111d144600185108e07000c3a446cd800633d2353c0030fe518e60018d168c1f000c3f54603800631d22e7c0030f85171e001893a8b73000c3b943bb80060eea1e0c0030781105600184148a3b000c52044178006105a1dfc003077d136e001884e8947000c381440b8006102a232c0030d9910ee00186a68823000c30743fd8006180a1c5c0030b710d160018a608687000c551431f8006128a0b3c003071502360018464805f000c0464029800603b41ef8035005218e43b9802e81eb2b8c0878323174102161f585f10b81020e1f28c7880f7000c216843500de05340b287730aba0a4c4c98265068a0d0c21d808c809323cc72988a2808f15245bd8578808b1a8443c4043897a12a201cc0cf1a4d00de2698496801b12fc005c9430959000e0228601000603d401b807b08b6012402184df0805000e006800b0006011419789f9102e204402387db006e00540b38085010601ec42c885f007210446c988050ce62832022c03700f601240218003008a134c18f85f510410c7e006800b00060ff401b8015008a0c7c402854509a6059c34f87d500f60124021821b09b61c4c3228817104237dc2fd883b0fbe1d1c6ca44db8006003400587d502ce086c1fe804509a60c7c402869f09b6324419885e50bf61f7c21e81f51c2d136e0b38003001a002c3ea821b07fa011418f8805006e005402488111aaa040425c8a730fbd0ff6022800d0006002c2698167063e201434f87d5006e03d403d80490086136c4088d5502021f7c28e8873043616542f4845b07fa0f0c16c81f510ca0c2a28ec003001a002c38687da89b70034001800b0fb62fcc022c04500f602140418a0d001a000c0058037002a059c42c885f00721c3438987db102e136c26484df100a19cc40844db81ea00dc03d845b0092010c00188210bf636a2022c03701ea01ec0248043001a000c00584db1022137c56a83e10089136e006800b0006136c402807b006e03d402480430a3a0f8426480448a3b002c001800d09b60d3440244db801a002c001807b010a020c5068037002a12ec0b387d510be117c68f82d901ae1f7c2e8850b0bf62c4c66682fb102e13e40f181ed1a8e1f4a022c45b07f900de26c8ddf0e2e011402184db0006003400587d501ea012401b87db0b8e1f7c28e85f510e635da2e3c1670006003400580450086136c4088717010a020c03d804910be0d346aa85fb100a283420084b708be0f0c2e88acc8a3b059c2e7843d0c2a2cfc3fd4037801a002c00180450086136c40887d502ce0bf4042808300f60124374851d1992201401b87df020207d45068a210296086c2fa41858b8e0612225c5c708950ab62e382ac93cb171c747454d8b8e2e2a04ac54d0129277e577809493072bac04a49819b4202522c5c58b012925ee2e38b3a92eb353404a496d953202522f9c5f30129258e2e38a7892a328a404a493594de0252495ca67012907760ee80948827104c04a49238b8e2cba48dcb71012924165fd809491db171c72b48d39246025245bca8b012907f60fe809491532afc04a40c181820252093c5c7024d22662e38d6a90fb2ebc04a487997ce025243aca5d01291d5e3ab80948b7716ec04a487395ba0252438cd2d012921a66cc809490c330bc04a485399b202523f5c7eb0129212e65980949087310c04a4819982602523ffcc4101291ed663480948ec72ffc04a471b95560252383ca9b012919be52b80948ca7282c04a422f845e0252119c23301290fa61f480948bb3176404a464f8c9e0252325c64b0129169e2d38094845708ac04a45f98bf202522fac5f5012917c62f880948ca3171c40c42378b8e08da2f1c5c70ca508ee2e3823a8bc3178c04a45df8bc202522eec5dd0129176e2ef80948baf176c04a45cb8b8e19422d2c5d70129167e2d2809487d7167c04a42718b8e0faa11cc5c70471083e4f2809481eb083c07a842f0866012402184d907f9083e07a842f0866059c0248043001a000c0058015041e0ff41ff84d3099218042fd881d10d2172c425420f908603d421784330092010c26f83fc81eb0034001800b04e2005407a884b02ce0214041807b0092010c42c885f00721c1c43486011042134c26f881d1c9a011c43e8673198a19ba023c04700860cbc12e82cd04b60034001870d1ade083a383c0f5109609c4208c07b0092010c001860109922082138c0f51bbe212a07ac41104e2210c26f833117e6010c0018045001605145b681c501e909c6208870d081e1034042827110e2310c66485fb079e0d3432985bd0d0e37aa138c16708221c34374840f081a0bf4042808300f601240228271141a2b7426989df0ca600dc2b08deb0e021b0c4f542718bda1044207804304e221a438384b709b2115c24783c313111c1e207841102ce09c4434800d0006002c68f801484e316ac386823d02ce02140248047001a000c022800b09922a6c25680950ca61ab4344820d19e602cc13886fc8b530df4367870a81670df40594271872609c43e94411882216a42fa88748b5321f42e785a88cdf2d0424388788823021420786550092011c2f0809510fa104443885cf82ce086c6ca87fb0fde200c3c88085010601ec1708b41090e35f443c441182ce021420786550092011c2f08095043621f4322866f0d32) (q (ReplayFast.packedGroup 6 0x156e19f8a79122e02c406f86d505020a241a3815102a600545b5855a88430c341cf83a1072e1a9435180df06be22cc53c8917067e1074210806f0062009c0bc8a411425108619f80b115160dd400a820d170a388c0a88d05139a1a1c03885bd086205d220ec33f05262b24037837514710c364af8331112a035c06f86b706be22cc53c8917067e0c3451484f9083a1e0c3bf872d1056331c36c89690c3a0d344b9441d861a0cfc4af80df0d6e26841af88b314f2245c25182790b7205340bd827d07260adc55d8331112a035c16c8a8b119e30044a4892d10d61cd43de897303e6079c40c85eb0436092e20e805104961d944dc8b7d01f214fc0d2441d8c8a17ac3938b0f0f7226e44048420861b2aec4af8331112a035c06f86b713420d7c45982d900ae29e448b833f1516233c4a4892d07560d8c0468a3d011e13e418687bd03c607cc4db8bd50c2a2a92186c95f14f2245c046808f06c60cc444a89a105b2015c54588cf01be2524496877b0f02268c419899d17aa0c3420e897295770cfc53c891701be1adc4af89a106be22cc0588331112a035c16c8a8b119e30044a4892d10d6069c1ce870311a624ac132815102c6185400a828b002e078c10482fb12e61e0c3c085ed12da1d4c4ce876318fa34fc6074aab90ba06f438185b906f20e9a195c32b142d28e619f80b100de01b400a808d19c1284e19f81711242284a167c3e910a6003c00542c7859e0b1c01741378ce208a409b8a389547078c69b4a9b86be22ca54cc3e91ae52a2e54588b315270d7c06f4a8b867e0b340ae8a79122e2a2c19783af03160e92545c33f01621c0c469815102c63a1c00a4a8182a2374a53ec32f075d29e61aa80de863f0cfc0588375002a05446ff8e75063e05ca537c237062d299e31f85e094c3072c6cd4a5d8396183a1c6c2e70719295e2fa86ae948310c421684049327168c1e048e989be260240dc32d1661107616c8abd0be2216c10883eb0bba18fc02b80df0d6e1bba19fc0df06ba23a20c5c0df06fa25e435b88b3011a071c1bb837b06f20d8c058806d147a13e40c58171163a0cf44c984f1002a2f145c686151036080c00488cf046a182c36c89050e7e20920c5ca3d09f222cc05880df06fa25e435b808d011e0ddc48083630daa2d34713889512be2d0c20e8339067e062c4db8615086a2dac31b86d909da2094419824307d61a4a0c5c2d9018a037c35b8699125a21ac0f1803105f600543bd87830efe02d405d89a310661cb4415830916022cd437786d9031625a429f8d75095612cc633441d978a107401884da947b22cc046806d0162071c0bc84e9169a389c6dc4a29894616e413d814d09d128962d389c5033528560d183a8941b12f433742278642089a4d9c3e30b9925de50a894e928f10441c541af826604bc0d78b0e8ec302341a546b38c52296a183c2bf1d29094e10882530ec20c1a33bc32d07322ddc410458183c626ca1bac2ed128d037e4bb871301bd0d9626f89de81bf1acc4bb836512f2037c1988a7c81bf25dc359836512f2257c44a80df06ea279c1ca8e490efa160454081270ec5160646781ed10d625241a68a3512e50dd64d0879e81bf25dc359836512f222544c6895f129225a469f83751202268406f437581ae174466384f907290d964af8a0d15be22544b9886b129219dc0fc83750f3e25a469f845f0b0224041b28ae9119d16063cf8c3d1c1617d403985950b021fb4700436588be035c58685d106ca331c03984f91d410dd64af8a0d15be225406b897300ae21ac496894913420cbc39a82d9119e1dec4d187c7146a25a469f845f02022c0406e814b06ea2d141b8821b00a22f6233bc95f141a2b7c44a80d712e621ac4a488e9144a233c0fa867713421cd45148a358ec628ce2f6896c94531e0c396889512be21ac4a489691a7e117c5144677912a23a451288cf12be035c43589490f3e25a469f845f0cee240458685d114530d9466384f9153d19de3cf86771c1608c44594a2592be225406b832f0c021df41668b25187a25a469f83af06c624040d389f4941b283451280730d92121c5d18e470c5223a44e6852106b622ca512c35106a623a445986311422381c6f486c51399283637186870d8e1b144e6862f13fb0f3c68746b392ee37343598a151d4201cc4fe8e830f6e2b4c37180150c6a3952359c6c51b9623a4269887306da24045f1897319e6233c30086b294170cbc438408b81161fea4fec35111d127be1978d6e93d7132451a87568e6b0cbc4d08b0d119d0a8e300885681530ddc6e283a90546064c054802e8127086c16c805706162da40c48ab7136a0a64049873492db086c2ca82d900ae035c0a587bd18561dac08080ff0ef61e041f289a50e561eac14d89b500a21c9a46fc85d0a2e06fc2dc430f800e003c718419b801e099c058819a80d3222c03488de8007000c18741178006045a270c00309c1112e001844a9287000c754485d8006217233bc0030ced24ee0018e349257000c67344e9800613a2490c0031d19237e0018b9a91a7000c71c48238006208a464c0031c35145e001851684c7000c13148c580063872460c0031af502b600180ac911f000c60c4865800628ca42fc00312d913de00184f68ce3000c33840df8006037a42cc003125502060018080909f000c4694821800624823f9c00311bd) (ReplayFast.packedGroup 6 0x15c2ca861d0bce1fe21a2c443088210fc25984d7099a13744a08945002a141422f8d64867f057c0c28443088a015c19f89591bee0cc441b87ef1afa285c4a6433f830a057c2108cba830b057c4468185068a231c00a8443088210fc02b8421083a250425d850501ae0cfc6a28325128a23e42648c2b129a2b54386857712b228b43f04421888a11042fd894d0c3a37d220ec8c7111a110c2228441083a12e44a2885717fa0c9438688f912b2086c210441d918e223422184450882294c19288f9043610744a28bfd0e1a2564210cdf70bd6275220ec443088a110408085d509490d1600a8057065e0d1419f8d9312810cfe2218445088210fc02b84bb0a0a035c6a2894509921ac4386833e868b1114220843f0bca17f44a6861d06890f6e08084a4867f256435b8a08830b1c5c26c888d02be1b54222844100ae0db447c82d9030a0cfc5838cd5065e1794463821b0ba61ff441c8c62867f377c44689450202110c2228441118e086c2ea830b094e1e3433f87470a4506161b688f9088a11044ac86a90d5a179419788c7043633fc2e9836310061e4418580f90202130c4a2415f82be2554222844100ae06141ba88c70e2628ac2f285fb129a16546fa81f5067e185440187fb0f0a1fbc56785b5121e0b6c1a982fb115611f47458940830b057c2598955111a061438886a90e22111422080570bca18042fd88c7129a16546fa81f5067e185440187fb0f0a1fbc56785b5121e0f0c16d899705f6035c4a0418582be25542228441002a1c4c25d84b9128225143be834d118e25346fa86151d162b3c4558353121d057e4aa84430882057c4a08185118e18041ba888d0e260cbc61e8ddf0f3e23e400a894505b234045a983630ee622aa1bac601145509be38989ee830b015c22181851cc21f343a387c913361f443c2894508be1c4c137888d01ae333427c8ea1121e0b6c1a882fb11c207d43738631129909be3898445088228ac26f85e506da174c10d88f8830b1324220871306da2b641a688f9111a253406b8c2a82bf25542228441087e015c0af80150e22149413789591a82296c2f28615030a25341a2c5950ff10616292871109a20f6c359818514c909be29284d108863a8470f890f11f2272c10d88c7065e09ba0afc15f0fc226944aa871300ae134c35485e5067e165456a894c82bf2554221843f0aee31cc3898345129a13e40af88ab13d21a244c3434589f20d140af88aa868b110c222843f00ae348448789d11d161b0430a85e719d50cfe22084450b9908361f48b568317203433240df862223c2016c1d31b79005e1f585f1187a25d200ac02d15160cfc06f86d506be0d5445989170162389c0c58017145228f40148375041a00541a2824b150100a6514899f037a1c0c495802904ca222c6028498802f0cfc06f8355122e0d7c45980b1005a396c6ff8269002a128c037828f002e25e41be870d1701005e19f80df06aa245c1af88b3016200b46ff80151cb609a4251806f051e182c30486d10322240416c801709f22a2c467818b12e607d430e80570d6e300436c8825106220ac4d189a50ede1fc421e85f501be187454588cf0bda31f40168949125a059c2ee87ff112a084416184ae831700b419f818b1cb637fc134862b0c72128c146431f9d0218e4658418b805a0cfc0588e271046255c0bc831f0412092a0b3c33113c500b606f8a9b14f2245c0c589790d9e0cfc1be8b9d01be257c54588cf14be0054037802d04960c341328421136e10740b3802f056e24040a6892702e21a3c16b80c5169a00cc2e1889512e618f430e81f515ca2c343b1877b17ae25a2210ca79122e0cfc0c589790d9e0df45ce8a5f002a01bc016830d049609f43868b60861b128c145424b837a1c0c2dc8e24805b29e448b818b12f21b3c19f837d173a297c00a895f1516233c4a4886b03c608244b985ed005a0a042ad892f038a1c0c480889512da1c34454402d867e00c4153806f125605e4016807b1425062e53c8917067e0c342108a9311662aac0c5824b054e24ac1d242a784f2128a125ca79122e2a4c19f88b30842037c35b86e91516233c36a841d056e28a427c8b43054e092c40c89730c3a17b40fa85f50db220c4415876f0fe21ffa125ca9311660cfc53c891701620c3455583a3094609ec2dc814d02e22d3444a80c502f60adc0c580df0d6e2a2c4678949125a21ac2f58923172a240416c8c0104361dac0f981e70495108606f8a9b14f2245c19f842104fa128a210ca79122e123c1738901067e0dd403782ef12be05741868aab03162a2c467894910d60e943f581c5038e099444a8de30516078c1048027006a25cc2f6896d0bea1082247ca79122e057419f830d1556062c05880df0d6e2a2c46786d5068a2e147118b6b139a28a42748633086610bc1d287eb02a225cc0e28265002a0a2c1a480270d1210842fa86a11afa123c4f587ec8843257c44a80d7061a015c53c89171516233c35783ff096613241f18899109639e45348901161a04046d3877a83170cfc1cc818a868b0cfc0388a38861b29e448b833f01be1b541af88b301620c34351839707420e7c210834506ea0054711815116d61e2c03884e8868b29e448b833f0ab6037c36a806f051609a41328735086a2dac31b8e2314060d1239ac33f00de05e42748025029a054c0178b9f1399)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c40a8807b0fb50fce058817100621f6c19786a31a0a34941f945bb8da6138471042f38a62147c59b428d81622b24149828d00de09a43ed8dc9166d00060e1897f06ba23c41aa891f06be22ec05884bb0a0a035c02b893d10f638a43c487fb0e9a2d1c2c281e303ce07cc17985bb022a333c36c8cb508ba118c4b8882b105e0f0c00084c9140a1efc04287ab035a1fe41f285668b77035c08f86b50cf22c442dd8325156629a434280bc8b7707cc0f3823d01ae015c49e887b1212201c2e88bef03a625c436d85bb0c8e17ac3a045858976141406b89dd0cfa161458841c38976141406b81f50c3a07bc0e189dc92a726144c689530dc21b8c30a84f9138623c44e6896713aa27e4356879f0bf617d4259897112fe117c6bc87f50e5a33324eac87b064a242406b81ed0f7a1e0c3968cc712e223e41a6897e939b254c12784d310e625fc1b68909057e29524e1c98512a6270c4e6896692a7235c4a98d38939b26144c686e30dc218b433688bb1c8e2cdc2788519142225fc43d81f515be22741a9891f1566242468f88f912e1270e4c68dcb13f61b8a0fbc1f71819268602b8b229333014474b466d8a422c9a13bc66d04ee19924bcc5ff149d1556078810f0aaa155a4a3c979128d265e07380e10fb525e617482eb0fb525de34688528857100c2158400849b37cc6418b94809b0b0c026824c92e7191462886650a5314fc227852892db02341a449698a32133c41a46df899e1b7a4afca8d13b2302a4aac6010faf10fc3584739832a2552263c40d083218da0e7c5190dc507060e081cf005d12be09e8147095e131c1d483770239145628a87390fad111622286a892b71d8c4ae495985b2015c50089b492af0c74174823692ab0aac017494d929a0d7c4b281af12b525361af8dce929321741d381cf0119251655480b102e605e40a88af892831b44369883483b7076c464492f80c2104456d492d8a161ef2493c1ad0f59010e2348042922f33c402a45c38c5a30e22c8c43f15a9163604881b8835f09bc2c8858d0402170c2c886c70d8a1a1c2fd81af0b7a0044464490f8e26133c5f289018662123c356458d8b221b1c362858d035f170c34389fc82bf057c0d748f982be28d2049c15f012523860af8a32919f057c5cb467382be19ca2e8c15f0ba1231e0af8c569167057c74848ab82be39ea23fc15f08fd22560af8998843f057c10f488d82be339226ac15f09a921c60af8d5e90d7057c64f473d82be1cf20dbc15f036d19060af86408b5f057c2d7477582be1dd2425c15f1b7d20a60af8d608e43057c390474182be1d02411c15f191106e60af81b8900f057c5ea47f982be31923dcc15f18fd1ec60af89f08a27057c28947af82be317a3d6c15f192d1ce60af87ac8e47057c391473782be1eba203c15f080d1c9e0af87268e6b057c39c473182be1cda392c15f0f611c5e0af87248e2b057c607471182be201a387c15f16291b6e0af8b0e8d67057c39841d983b208da002c005001e082a31cc4111ad917560e784108b87164436386c50c5e002400986310db627bc10545918d8e1b143438d510c5e00440098009077617ec2e0458f810e2f3a077c15d01dd163600989c28b131514628458780da023204bc76f0e5e0144097813301f2025c582831a802b11640e780148b0717c41f58a8e80870fa402145658aca1b8c73681971429159628c8525142a159219fc33f094e1b8a196cc991691087e34e821e859f17d416741058d3e04120f7c61d03dd01163868044802f1c3400b41878d32061a0c1c699030504de19681368acf17ac74c45638d2e20a22b0c32d14c1156e34c8ca48ab31a6438741178646045a19fc441067d155603f867083a3159c0e845398ace14e229bc5670a6d116e2b3845a8aa7159c2b1453b8ace1582296c5670a7500562c780148a57163400a45298b120052293c5910029073e0e780148383070400a451b8a36005228cc519002907360e68014898f131c00a445988b20052292c5830029148e2ac801489bb154c00a44d98aaa0052268c52b0029133e294801488af115c00a44c58a4e0052261c52d002912be2c38014894f149400a448f89ba0052232c7170029111626280148393072400a44438e2a0052220c4cf00291086043807d08c90f6e21a8d22868b18bc421433f8d121b143638976830b0fa42ed415f88420c9447c833f068a22340c288c702be110c220805710e6250406b8763128a0f6c25b8d67002a1f4456b8785161a25321edc345111a12ec06b82d9030a231c02b89451b5e040428587d105f61cbc3c88bee867f10841a2888d02be110c222844100ae1c5c00a871312aa0cfc4a0870d064a256447c8df7107a1f3c247894509720f6a247c3e91b6110860af85f500ae0d1444684210e26255419f8a5312810cfe38b833f0029108621086aa887f136400a442182be17d21a2c15f06620d144aa841d8bea27e21a2c331030a231c02b8a17129a18742f6834512b21c341af835506ba22ac0398aab11c10d162218445087e1adc675418582be17e40c28955065e27e20c2c32f02be015c0c2888d10e21c5c00a834512820cfe25d833e868b17e4529433f8e2e005436a850519361c343f089591066318a0c2c15f0bf2015c1a2415f80ae057c0c2833f118e0ccc20e894d0bfa0d161a286ae883b057c2228441087e) (ReplayFast.packedGroup 6 0x239c68f88e50a6627446628a9e88ab252c45e88eb02ce1b541d6884d0ec623e4472853313a232e454f442182ce0ffc47586d5075a0fc40678421117a252c586877b0f061e044d287530e56267474988e70ec62bec55b86591851108636a83ad065e10843cf88e688430cbc0b380cf07e206c436a83ad09723a4c4fa874f06c60d4c3f283a7153e144427c89cf11e10ffe0b3842111b21b541d683ff11420fc4067824f129a0d3425d850711ce1744663443193321b6a210c6d5075a2ec21ffc1af0dc21b8c29083fe87e311941ac843f08ca0db446c86a90d5a0fc45ae43ff8c5232321f8c32f117a07d41f888ef08ca059c42688e1067e23921f8c3f108ca0fce21f86ac87e310fc19288d905b20cbc45e846500f617942fd85f511d60fc42ca8d7d11e21fb41aa89a3134a01cc3678c8084b711041b6416787e611944418167143623aa11fc68511cd059e1f983ad0e1a23c435b88830662059c472850504b622f430e85ed0db22094415882d09be26943f8875914ae19146ca8dc1047e199a1f9cadf11050fc610d861d0bda1adc21e8d53134a1ff427c8809107225ca199c3830e161c0434586cb0bc60ac418b416791062bd4441816717e623c20b3c3ad04b6119419886b7117a0f8419987ed1afa23ac2fd816686671914374883318a20ccc66d853f11b2239c4dc885708d203e41f843e18bea059a1d6c71311dd0de61af88a0866723c432281a319b6239a12dc60106ea0ccc1bc83ad11de0f8412d8a5311c9096e1f988f10666141435b861d1aa61b6410880651056096c3f88bcc87e71c3453b43e1982a23aa1d6c33311d10e2e22f84b50a8a21821bcc48f08ca1ac21acc43f13bd068e08784c116de11a46ac84ab0dee2b6c5608555055e068c53a432786aa0e941bb80728047008c387431586420e04208882116710c4e3c187810e5a267465440338066051a12ac62f0c520042128caa9115d06fe6368c670e6e153a08bc3ff0b8a113c5f6405980b2379206fc0df04aa0c9c03281170c02364c50b84df04e22e9a06fc0df14ed04e66c9896481bf04e406f82290ce2019469b89ed1041037e193867704ae017c20880df071504e6193813908220e6402f825082730c9c0df810b02722084128c6a104bd06fe06f8ad0826f25c46ca896a81d713ac29d40df864e019406f825704be04dc18a8313075a1a840a240df864e1f0c1288cc3104206fc0328327021604f43e18251059a0b9c347825506f203ac01985c101be1a543e1825104220b341f0832705ce27e41ac43e184aa191417382d71a9216543fd87ef1c02236c47286c10e86117c08b88e686f31f0c128821105a60b3417482eb0d1e095436687d3128e170402b86450fbe022c6a4425590be162c42f832706f2017c12a89510c1d0de62fc885886b325f448c835911d50ce623683be86532fc40c2891b042203e44d042ff86aa226a0ebc7170e621c7c3ca81d70b66187431083608207119c08184a0851b02640db857882ab20cc0aa83e719b61e9435e873682ab1bac40a815505190bce0588944854f221c43f8d3d1c190a3630283e70f4e1c9213fc2cb0ce109f605c87ca813302642bc426b84220c046a785de83e71a0c17f84a082ab20cc3e385450cfe127c33c85c919b5026604c8576825f04b42c6812e81b30c841158ce880031b541aa835f0652247c00088ba817707cc06987bc8107040407f87170db61e9c04140ad88ca2522050c2ef0ec20554017402981b20f1c22a8b8e804f217436482cd044e2c9404680a101460a2c12b825f0a7a0ce432885a50d2500060588001081e106436882691782064421087db00de2484186862d0062009c0148069015a227423d8537066212ba056c02900d202c4000840f08322f043ed826900de0c3436881910406235c490862b12fe18b44c288c90062182430584a30176259c13589c909a600dc48280ad1afa0d8c39f87ec84d71b441bc826b04a70e941d5869104971a9424b40bb805202c4000840f08322f043ed826900de0c3410188d7124218b4315897f03c61b440c8890910f611d429b88e1015f10fc2fa807b88ca1aa2034c16511a500a60588001081e10645e087db04d201bc186820311ae248431689850c5625fc464803100d237c44b381c50392070c44e4001800228a4014894300f62cdc369815309d201b403785c70ec101ee058807102ea05440a687db00621574012829304ca10bc057802e8053000451480b11be2071446981c912561c0c0b1889d02a2054c1bc824b0fb62cdc10482030c6a25fc46b89850052070c4b3400180f6234c05d8435166e13b4275800109ee161c0b84001817610d459b89371212146c30a807b11a60bcc4b3866d130a13e405880c502de265c44e805705b212ec2638e290b0a1e240f1830d04fa000446b832f1b0e17f4129825e817701ec46982f312ce19b44c280b1017626dc046828d068e0b3413d88d702e2265c44e827f166e1b4c710851b09c2070c4bf427f936e023414682cd11ae103426881c3118225fa05dc07b11a602c40f182a704fe0d8c046837b06ee01b44848171018a00c43ed80e1017602d444e87bd0ef6268c731897107c22cdc268842d0aa62c7c05743e189d62c2a13fc07b068e09fc1f0407b82a601ec59b43e1854e24ac1d283ab05e605c41f9803108620f842dd8b3680f7)) (q (ReplayFast.packedGroup 6 0x8146f087bf0906120417a83c30e8a164c57e45b791220cbc34285a5912e144444e86b70a0a0cbc30e86d9104a20bc41987e706ba020c16685a51382224a2d2c4b50eb5105620584150a6d168e2d184cf1cc9168e64384c31159151e2f98982893f151c59441558a8a20cc3e38cdb0a821bcc33e867b02aa127a203c54510662694322859515422964628854107fa062436084070f360dca2cec509193916362348a0d1532274c5e18d110695162e2ce82151865161e2e780828aff11944f745778c12175a29dc5f10a9d106628286d887071a641b887b90e4236b2199c6011a7102fe386832507060ccc37c85770a7610642f18d0b146e0c5c05f81188aef0e0c04381a112ae328200bc70d13de005c0424529856e0eaa182c301133207dc36d42e38d6e20ac40688390db2199437684f90a5102ae30a8ace8067100c5108401015600ca0f9c5e90a8a12e4080821b06160c140f987d10e5e1dbc71581f705c61ee22b1c7a70e2d11c6348868908de11c41a48b9d0c0609a41ee80088a230cbc38685110fe515762ca83c50c81111e3718dcb088d089e38982268a1f143c2bf45418a86355a287c4e30af90ff61508d6881030ff4040447b89a629121fec5330e2627a434486c50d8e0e56269894e84eb1c4c439409b80ae19145fa8e010b2a289c2f382c1057209d43f687f70fe211444d288330306203457b88ab10e2181c2a0809a81d700ac079408181061c4c287808108f6232c2ae8967131a22a438183fd00fa0d643b183951c92279c0758521171220d22aec9610bda020c15f862103f2015c1ac83650bea1d8c4ef8891187a257425988fd1c860404662854506e20dbc3a88913127e1b2424384a51c8e18ec3e887c90c121dbc3f787fe8a1f11ec4b08e010fee1dbc1a889130102232c0f88cf304222e5447e409b8c8a0f943d587a70a1e2a34333809b08a21c9c1b888288a1f186c3138b171aae1c92040c6d51b9e0cbc0408351122511ee0d7847b0dca1b842908e3684ff15144e5426d8da20bb4136400384fe000a265c56b0cc9060e0d683710305063e27a819d0a75060e07f81830a92063a263cb0d1b221de21fec3fd15e1007e0c487108033006400f824886f3199c1bc8664892b143c638447b835e1b8a236c4cb15d90fc60c9802e862b08ac2fc8314875b199c332829906f3026c3ba423f8c3a131a0ffc211176608aa0edc5a303fe25e20ebc59f1cb1059e24a8bc3093611b40ed834881070eb44778379047e23640b3805701060eb447783f10e1a23c435b847b0d461a9419788bd03ae239425d80d708ce070c47388eb09da269422683e30f6a13a62f58b72889b20cc2a789b91aba31420ebc47b065e020c1cb86a50d461c34478815d047e059c1d688ef023e11340eb83e909d20d5446d41d7917a020c38688f1047e23640b382d900ae0fc446e88e709720404721837103ae153c1f185630e361f440f187850e5e1e4405d87bd1c560c2c063872083af08fc46c80830e1a23c40b383f11c860dc4662810109720b641d688ef0d6e22f4600805711ba2134475894b0c3a17b43a8893f0ac61f443e487850f221fbc05d8cad03ae0c2a2a7c3eb0bae21e44ba86091031113645e823f11b2059c1d688ef023e32e427b807311d611341388d54889b08fc0b3811f08d213a450783d3089a392c728851f0f3a238c71983bc89d311a40068d7317bd11ee274847b117913b6282877b0f7620943de8e2f16be32da23dc3ad11de08fc46c816707e2364c472846708f513a6276823f11b2020c38688f1075a23bc27488e511d613dc29ec4d314ad13de10d8d7d134e3652276c4e909da2392274c23f11b2059c1d688ef07e2119c0e188e70d0a23aa257cb4719be29aa11fc083075a23bc1f88167095e2394282870d064a23c41aa835f00e622841128b9514d222f427480f911d6350c11f44af81060eb4477835506be01cc3868325114208945ca88f1117a12bc27488eb09db17ec52944e98d6e18746e884e8895f0fc40b38083075a1c3447888ef06be22841aa8073044a22f45ca832508ea213427c85090dae12bc475894b09d2265426344e984220ddc3fd87671b2a338c11982b70fd5131e65685ed0fde0f442db84c198fa1c64340841a895f0eb4477835500e60ddc1af88a1044a0c940b3811f095e11342a644af864a17c4529446789761302041c3ad11de0fc40b388dd109a119c1978325117a236402b84c711ce0d343b188eb1296179c10d8d7d0c3a070c57287ed0fee239415d82c3134a1e1425780bb0105131e1d688ef08ce0c9446c83f102ce12e408084af11ca13062e88d88895f119c19288d9065e22f41d688ef049e21cc475821b1afa329c4d0446788ce29ec47544a38d6e197c68d446788ce360c4724467875a23bc30e8467117a0fc40e1816688cf0eb447783f102ce180435884d309922394473845f08ce228404088db0d76035c08a4467875a0d7c47744558c321352210c21b13410ffe2f88874875b0ffc47586d5075a059c08f80570842236461f832506da11544a5886511e21e7c26985f511ce382c472859511b6035c22f82db0d8234cc17d44558daa0eb42108601187d108621088a108aa0cbc233847b9492239a233c6d5075a0cbc3b98a7f07fa23c41b183f11c86059a22ac4211142059c1ff88eb0daa0eb41f888bd08aa) (ReplayFast.packedGroup 6 0x1a404141f783ee020a02cc059010509ce1398e7c810309cc040447188e2020a223c44701050bce17980828b87170c04146b598c2020a056c0ad0105009e01380828b1f09cc2c7431f863e020a358c8df01051ab651280828337066c04142c7858e020a353ca8101050016139800483fb07f4041469d9b96020a270c4e10105112e22580828d37267c041469790ba020a349c92101051a2e5bc80828cef3a0c041466d9362020a131c2630105197e7098082816302c404143dd87ba020a323c911010518ee47d8082827f04fc0414635973a020a148c291010518ce13988468c632c94041462f8d4e020a316c7b3010518ae3db80828c531e2c0414627977e020a2dcc5b90105186e5c68082887710ec041460f967a020a303cb87010501b6036808280d701ac04142838506020a143c28701050a16142808284f309e4041427b84f6020a164c2c9010509a6134808285130a2404146058c5a020a2f9c62b01050a0614080828bc709cc31d406f80de020a133c26701050b361668082841709cc10542d584e60b52147c28f010501c603880828bbf18cc04145dd8c6a020a149c2930105080e10180828413082404142d185a2020a2ebc37712f50ace15985e28b9f38ec04145c9838a03842668109028116de2db80828b77119448045a786fa0e9a2d1cea100e5022e0458d9480071c4c001426584ca020a04fc5070a8a027a001c00312750a8614f82a110b50a2e1458082887b1af465142ab90fe0404458401984362bec0fa88030f0a1e443b78b0d0032024a13fc6150c62199c15f8082810f06bc44b80870106159c44286c9110e1b0c44e8369148e1ad434384a50c421c4c19988810bda0afc5d68c090bea168c31f85dd1126084413f408797ca18d421e8881059a2b4c5f286350d921b1425286dd197e10dc5c689af00fe021c15581d1075510f625286c3113a2f9431a86c9110e06bc44b86c50d0e159c44285a31126377441e883b15a61f3c3a38aa7087a22442fa867507c621e22d1c6c3113a1b244438567110a1c4c65c87628b37268c41982e10dde084453345678e26159c2fa8c3c8b3317d43554567864a1aac2b38e14817f02fc52145678d5a132426988911126117c4b184a510ca382c44e88870a8a2ef436082d70909158615f8c3a8a8f10441d34511862a151a252c443094a3a8437386e3110e2f9431a83510105129622184c3094a243c43f8dcb06b6020a252c519099e2a72102c5ff040a36d210cc5eb0c8a114c22887c7134a20cc2a0830d16fa1bcc37682190cf219ec35e88710b9a1cdc24f8d08861b17ac322845308a215142a487410b36304458b856680d302c403481c70e06234c4a1826502a2058c18684999192222c24c868912d9127636286090dc110ae30c88b31769102628c8a848807146c2d143cd887e194a1b0ccbf10fd089622f8101160212dc5e942018402020a0fbc39d051d07c6009800900220ef20f4c10101ae12dc60e41378b4e0f0207fc5ed020224a407f803d133207dc39a86db0f4607a41248123024a07a42cc813712de18741e88be90fed04de2cc8b0d0f061e04396899d03e104862f681011252086c09087650ef626640fb81370db607a41248123161907c60f485ed18fa185430b861f0b6a397c1e48e6709f22b4a09bc1210eca086c15d8ce28243040409b812112dd04de4d2821b0b5604dc2f6859513461b0c38282d91901048610d89a31342268c5b480ff134a187410d8d950d3a17b42ca8dfd14aa0d54388409b8d3a36ea019c8d509a600cc48383250d5e295c2fd8bad12f900ce4b788d5020200cc127887312fa086c4dc876503e100ce4b7810109a6047c46a8465097200cc52b827104363554539897c806725bc2328e4306de0dc446a82bf0972151408086e91572047c49c88770d4600cc4be85ed013618843a88717127e12943e887850ede32b464a40338a8a35541e983e304e20ffc25283eb0c2a1f443e689c70f221d6441c89a10422177431f866b0a8204843764023893a09c40118907127221dc232870d130a00cc07e889b0272072e721836f06e204042a28645096a207c52c89c70e961f8441c8c6f01ee21c466d40fd8c02137c58c8065079e100c22d81cb1a6a38642b040338c0225f407e8965044a137c0328033080610ac22d42258046241c44d8409198a01ca07ec023093a038c1b0889a81c7134c3008b1900ca0f34201845b039634d407185608047180401188b901be226c35584650e1a12e40d889850a8a294c4b28507013f27843d4402381be226c43b822500e6027c34d87490a2211944c284b90d821514628883f106e20f43008a530f0a1f3c3f389650dea31bc22f80fd13360b6c06b8acd0e860bec6248022813f0894039849d013e0b3469744858b2a316c628409f8e92037c2fc822b12a20c5c611825d06360e6c20880bd013e05c2204c93910ee10241968906881303641738bbc865b035c2a2845f0d2e12ec7218101103e0b642e8850b06e234ac3e689c705f6121463685af189206d43ac88390b5a0cb21b0c60112fa24e443b84d30a7a215c20486b112de241c23284b9198a390c080854506e20dbc52c874b0fc203dc39a87970072026c1b045b7835e28422d2c2050105128e30e84a2890329b411d42f58a0a11d435b805706be21fc2d285b7112612d422f835d0106))) (q (q (ReplayFast.packedGroup 6 0x1f9c25180470b9a1bb412185410cca27cc1f285710f4e242a0e4c4f90a1a126c0748016837f0ce446241a9865e2552056c32f0159057e0d480bf02be0fd43594199836a0fd4099408186b6020400b4183898a005a0aac62d1c11042e0e2832501d2135c0a08107021616e40ef829500da1042000c155000226120aac7130daa2b7c4a9889c8263072400b4127899e1ad2089c5b9075502fe1508667052e0a6442d40b38d6e1622054c6b30261029e2348a0c813b0abc11d40838646161c338837f05920e9a00bc083113e005c04e88b9014e02a405988bb0d2a02fc08988af024e22d43cf8adf116221fc2a2845f03e6228c5de8e0b05ae01cc3608484824f029c00b8a7a8227027445c801708f502fe00b80a707e502ce04e88b9002e346421f809d11721b0c00b8d191b8602a40538083113e17ec26f84d30f3e22d443f88af0dba02fc45140a9814e005c2cc40a7813a1c4c45c409d802e020c44f809d116a029c38680a902262dfc1c680b30bb2330a089c70d0bda015c6be85950fda26941268afe8153020c44f809d116a029c386861d10da005c45180a916fe2b9415b85a68153029c00b85f51985029e05480a7002e1c02054c0a7002e21fc0548155022502a604188bb013a22d45bf80a70d6e18744368017172a29a4054846513ba044e29e88ae814f22ec04e88b50106005c44f84f70df22dfc08988a2813b049c00b809d0bf6330a04ec09d0bf6119400b87d6813b027400b8083030622bc2fd84d302ae029a0c1c09d010621fc00b8355114a044c2fd818282272e541bb82e714d2248c2a681131569060e00b809d02ae22ec041889f06aa229406b84bb06ba17ac4518673043613b44dc873f16fa03e41b1853f08e212c20abc8990d5d027600b85f110d2027404283ed0aed049e00b8a16813b005c50b887f0be2005c04e8a53115d027600b820f0e1a22ec35b84650be221a404e81e30966229c422835d01ae0d5428285850412080462e88a50c461fa43f1883706ee195c5d28cdb1161027600b84df14a622bc6618154802f0cc4192809d0e1a049c00b8873115d005e041889f002e22d42f6812711460274374887f114e035c4368b0d0ef61e0c3c0876313461f1c3a9872d133a22c4731881f189a117c25b8d1f03a606fa00bc1271146027443f81570ca621cc45783cd01ae005c1a683ed116202142858e72802f21cc45780d70ca612cc4518017069a0f0c45885d11431055e386809c824f228c04e8083113e1c340ab8b7f11721b0c3718e47024e22b470885bf19e622d20abc70d06fa16a405982ad0332279204ec083113e22ec19288a3013a086c2f582d900ae21fc453818311721adc27b8c01116a17ec12781570d4a09bc4578d5507c609c427484691006383c3c287910ede031405d82fb084226640f386da84df228c45d8083113e13dc45a86b700ae035c25d867309da269422683e309d1093e041889f030622e427b88b50bf6086c16c887f08ca111412788b1055622bc25b85d11a52052c06b85808307020c44f821b0c8a21fc389818304de22d4127834d0b6e22bc15581ed029509be3898083113e120419f88ae83071c4c3228083113e32e445284871d4218540ab88b5090226a42df8b5a82af21fc4538845049e0d3445781cb1161027619288a305b221fc041889f013a22bc06b815511721c4c3b183591162347c28588b505f607b42db415590fe228c45d8083113e02bc33981c307d214ec45a40c1932a1fbc4d682fb0ef2264436c409d91760c9404188730bea0e5c38988b9013a22d42a7871b0b062dfc1ae8201041217cc2ef8281077a22b40ab8346813b228c16c8083113e21cc38988b90d6e300423284d308ea015c43f88a7108a17b40fa861d16fe027427c84fd0a12163445882ab0972390c3a883711b1a32ac0aa87ed1899027638988b90c3a020c44f81f50bda0b6435b8c0108ca229c42281ef0eaa1b6441288311056060c3c287f1017632b463e84c10e3a109c04e873481070cbc04140ad859a02b2041c08308ca2552041c60104de020c060853d114622bc5248cc3149622ec339887e8107020c45a826f0c3a18045fb8cc311761adc322870f19b60adc41b883b0fde1d1c6db8da51b2909be3008720810715fc041826f1171020e1978da30bfa0cbc38887dd115e0d74166825f198622ec35b808307ee2fdc43f868b0c2a333a2bbc3eb10d2083c022857710311c462fe832f0e221c864fc88b88e230d742d24255890e18cc12a44318c8a1a6435b85eb0436199c612880910260dbc4d289b90f0a1dbc2c580bb08611c3e35b861d1a351c2e21d82e714b91c0e198870189be295a37cc35f06ba2dfc00088a3172a10ec37c82330ce11be611e84f70896228a260c84503ea18742f687550db220c441587850fe232b426083d0847f07d411f46f18de2150c716873c8def16fc72246eb887e1aa2339c8b1108a229c33941f38d2a211445388b103e6151466940198bd20062252c4a511351b96466888108ce2352240c5e90dba210400c425d8902097236ec0d7185601040fa88e08daf003c1758a6e8ba70f8c40085d28d9b2a1c66346cb93d6257235dc3c70ab903561e380d515c11a762fd8ac28c7706c44e78cdf1a7516fe362869c8a9732e403944938a962182219c63b0b7d081621984350925020e102808280d3) (ReplayFast.packedGroup 6 0x207c62987bc824f257408088fc823b0c5c18c823307e1043e253896882070574201407580ea241a04dc2c704060a2a045c09b0ec901de101866c80eb295446a406988d212f4707402b88860d62001c02b0e260d9403480730056000c03a84c3031901d601580030886123c19881cd15b2159429540698056000c22180691a42130c1ad801680d3110c011c3310d61000e000864500d2179c2ca86950056008c07a86bd0d821afc03987130156022c74e84f9021e07d40fd81eb00061fec4d287fd13361fbc40488391bae16c45468667078a114c39b8777058a01d403b8895115615bc5e5400380d20004011802b01ea1b0403986bd0d7e1c4c055808b1d3a13e408781f50cf62b6408180031199040e34a85e70c8a363c2ca8dfd021e07ac0fd8545096a28ec1e2889517961eec3e38103080d043e32285e70b2a1a546db81490fda1fd43f889a510661f9c4068dfd15ee363c14d8a8d17f2114c228854910521cdc0bf87a50af212d41f2408b8c8a179c34a8e010116122c51387ed007e0ae416084510f8e26944198af71b1e2cb439b8bf910521e940c483e5096a1bd207ac6450b2a1a5438980f5106e20ec41c899b0fde1d1c700810f08be12d43a282db00e62a7c05584f91b6e0bdc241410f8e262b6404188ff15f60dd446640f58e26191466d80f515b2219a07ac6450d2a1bbc1b186ed0a82336c38980f50c2e187c055862100e60dac08781f5023a1fb44d28b1715ed04762a486450bce165434a85b507662c5c4598bf919b9043e1988ad90c62233207ac6450d2a1bb42a486ef19b6043c61480f4821f179c2ca86950fda1fc44d2880d15ee0ff454683e508a6158a07ac6450bce16547008db71bae16c40fd81eb01ea20241d6410d8532199a07ac5e70b2a1a544d28af70aba0f9440a8b2b0f4900ae03480230002015c2dd802b0d6e187420c8825105620b44d288330fe21d6438185950bce19147008d7d1bfa31441218a8d0cce1524078c3fd08a61dd2015c00100d20cc401587010c8a022c5d6848b0422235415b8601103500ae01584df0c022872015c331005628c200cc645003100ae0008069005601cc2fa88d510ee047c322844b0032241a015c001004601a42dd80f10d422354198887700ae11d408f86c105b617d43228019120e00ac22f8545090900ae08f896f1bde04341758ae301ea016c33881c5074611b451b82a916b200ac145410d925e1552078c8d510ee047c2fa864509be00641b689068163011c146406989be01a42dd40898b7e049c20486e280d300040118331143629144be811d12d601a41af801680d3286c1988a4512fa1adc02b84750b92071453187df00d20434412882b105a269441987bf0eb2068c04480f11206043c322855b00e60d74058410f8bea0fa451040898a9214fc498886f00ca04d4468819f0ade246c32288ed0a820224546410d88320d5431285ce80d30cc42e481c514c61f7c522897d0282051c74f810f021a29d4468890300d217d41f48137045e176a0d1c6b718a2295a0cfc145028201940628b1308ba19fc33784ad0c8a23b44d9411d92fa015c000845f096a15146f0835f0f7e271c00b8b130dea071455840fd8a8a12d432287a9013e06cc3dd87bf035620cc3f28cdb154231bc1b7887081133604311842a80d31adc1ea835f06ba0d8c00b85b90111008e07e806900460cc47518a1712f9008e07e802307c1042e5e3834f068e067c67c40238002047c011811d004608f407e806900023a8c4838bad089601cc085818d86a6005a08ec59505b21914694803d003103f601180690002047c43189651b9e28ac26f85f50bf60db43228961003223f2011c069004625941ba88ca81d30b341d740238662135c522833100d223544d58413066201a401181e080d3137c03440b3831a0de2034c06908ca28fa034c001066201a41aa80730166037c07489350bfa2a540ab80fc81d3037c47e823d10c60cc435b89611bce03a4412882b105a269441987f10eb2260432285e70b2a3144700898b0a920de2059c00100d20d540398331119604740598a1b1bce03a2059c825105620cc3f880b31afa376208ec33114ad03a635b835f0db20d7400b84f9038a0bca071c32706ba16e2034c069066200040ef853c80d3038c198800100d2215c2fa8a1703462344481821b0c8a1a5419888570bca11a435b80e90dda14fc2558d0d01f20f8c67e842081d320fc3c8835f0842005c07c8d9e80d3038c000806901d204740dd40e9839203a4286801681d30cc407481c5028e0fe44f141bb8662000435b81bb0db104761af811d002d06ee0dd8000823b0cc4312861501d207146cf811d0a62147c0df806f001205c43498ac4837f2bfc05886a70672105c54187de8377209441980b30a79047634d8d1114462f0c0b981bf03362b12034c3310d6e1b54466896b10d204746288837135a01a435b81bb0db1047619888690bd6191434a886712521adc08e81bb0db2209441689a50eb20c3433241bb87a6072208ec3310daa01a6312835f002e367c0748915016201a421d86a7023a201403781ba81c70cc4524841301be0cc413880e283bf191434a86b70c3a16542f381df0b621fb43f888331056203437684cb0db1077e2f385950c3a191434a86b707860ecc0e486d91aa62094416882f17ba00fc4d288330eb2)) (q (ReplayFast.packedGroup 6 0x10b40d381bd068636cc1d387e3065e266c7148c5d11a2125422a442d8606008c44b82f706320eb4000897d0c5e0eac48185b908ce0c9c4b543ef859a0c841d2437d86ea0d0607280ed0fbd0b5604682d50682112a162c14d05890dd60b9817902a20df216ac06d089605e40a9815101da066c3ef401588ca0054050c91900020d544be4015815a04c4468862f1206028415280150882060c293852b089e14fc43984590bd6191410d808d16fa14a46ad40a182621b4c3688a8500e2100c0ba8341029a044a00ac961026218bc34b8331015a0a9400a83ab0c6a0b442dc82c9014205343ef834700de09a40ba83fd08062a1200ac43f000225f435b890305b2225c4688363011a0f5400a87630a7e34044b542a586320eb41d5838f0b71000638980008507182c304887c84e70bb41a741c182a6112c0ba808d05060d1a013c323038100060138273112e000418880811d42089c27c8903044a1df44b5428186320e42112c0d70549009e000832f085a18142ee8a850d8e08943718435004e0a0410184da84e70dd4000410b87de1782044c1a107550006468842d02162b6444b8001062202041398b5106b63a8436480d709f2101c1f984bb150a317430687670322240c3b188ed04360c1a000c10b15b2225c21685bf0bba2a143638be108de1b8c044822512c204ec27c84f109d60d4c0398ab30002240a0b4c319075900060d884bb11a2015c3b184c911da086c0008a05095219142e9410b885a25ac2508311010209cc1ad8ea10d9211d427c83f3150a18340c8810b120605a444b813b054b0aa466341698662071428b83a9054a0b54052813d01ce03840b48e33082d128621685bf0bba2a143638be10dc60224112896109e2036c1a987a900e61f1455987850e5e240c3de8e8900462e0a247c4070dcd10b65a5842d150a1134567843586a62462216c6c70dc109062c385d504810f2e3d8889501f638aa1c2c3f500e205e21bec06f0fbd0c2e0a88016853b161c0de81c70b72151a149c1c7005d09061d383a9059207020a0c2f706fa050202ac2f7070a0152112c6e10dc6391c30281a3150905060a6834a80d701ac21a842d13ee0a4a048c1411742123a02ac2650691006e08089a10f1e1d4c3c4899b132a0b644be87870f7a04b40f1801b0122293c02a89650e66117c5668c6d18a907a606b845f020208945a281e90fa2340c3c2879107961ef418587a1053a1d74120448f81c2205a245c9d705de05441a544858aa20e92241c06d00de023431a881705de05443b0448182a2205a06cc2db05b2247406c890688e70834053433f801207c40098011078217820d0c379067e00ba003c00718ed029e05381a1008511b60a98ab2889b0fcc373444b80da05d2200c53f01f222da162c17504f60d1a130c19f1445018e20083fb00c6116a10ec45d172104ce30e86d90b3a1ae41aa85e706ba165433284530ae615d410e874b0fda370400ec5b105f20074099421d8bce199c2ca80571346269405f8d49058a08743bb877104c21cda059c645104a20b44d288330eb2262c62880b304850d3e133819b02a60d3a222c14d068d10ce322855b107e20ec3c8874717322a22135c8330f8e015c0808545097209ac250863f198109ae3e389a302021514721826b134110ae269846915322c82213c3f90dc5109625c8545020229643a58e92834306841f8441f81ae266c26a8c5c8827082434e431382a2197a159c71313bd016e02d80e7028d074631081f906261ef2000c00105660eb20afc0cf02bd05760ae81d08813057429c417182ba14b20acc15d02b1005e0b8801682eb05d400b417782ee005a0b9c173002d101e26180168807134400b43fd8a36005a0dec1bd002d01b6036801682db05b400b416f82de005a037c06f002d05a60b4801681cf039c00b40ed81da005a0b0c161002d071e0e38016838b071400b43f98a66005a070c0e1002d0396072801680e301c400b43f58a62005a1f9c535002d054e0a9801682cb059400b416b82d6005a0a6c14d002d058e0b1801682a3054400b43f18dd2154a1f0c6e90b950f36374865480031bec00043ad8dfe00021c8c6fd00010e3e2918000871b192c00043878c9a00021c2c38f00010df61c8800086f30e1c000433f870a0002193c55f00010c8e327800086330df4000430d8e120002181c70d00010bde3678000818307d4060409383ea024a179c67f0c8108fe0e1823e825f30d409742198d2a0862167c69506190b1e34a848484d70c0c13541ab8a1206aa0b3cd1102cd0abe26482ce8113110c044409f896a027a156c0df0895089634f822483d3015c0f442ab85da1ab2154c4b70ba10a862f88576852f17b42b042958d2a162a146c201086509be34a84e8803b007448b425789762942127c6d308e50936190851083370bb40cd4207840e184a001cbf3000508ee60f85c30dbd08ce2d28afc845f09a41a3420f89ba00020f9c52f0d69077e00087050dc1073601e803f1342214204ec25f04ae02742fc41c9807600fc12441bf89b200020ddce23002d05e60bc8016836717b444b41ab884a107c41340b987a635541f5871b0b06080410485df0be60ce41de81f1130e00dc05c84ef1389068e29080168207040c00b419f8a3e005a0c6c68d0d82166a0c4c2cd074904d64b288d512de226c48380d703da) (ReplayFast.packedGroup 6 0xc0c1978311032f0bdc18c8281075a0ea41d381970685003e0078c5883bf2a4412e41b7955a222c54b417f931a077a0bec2d9017e06dc0bf817d061105ae2ee816a840b07cc3708be102d5079e37085ef0dc5075e2fc89f8839f0c5c6f6831c822700042ca88ed0b65001e0898007087e29120dfc44b189e05e2089c325022505860df86e08227001c4c6863d02c2044c1d641bf9c8e073a089c20f0226001c31e898d02c20e4437184cf037e0cdc30482f08227001c31e898d02c21b8c1d6863d071e149408941cf8c12178a0dfc49d159e391c2f14161800e058418c807306ae0c644c6863d039e16fc0b4ce4705e105864c6863d02c1001e0138006811304c41d54007837e022431e80010006096c0b488d5094a241c0678b0d0f02267400386211af221ca003c00102d223540df808900061294067863d04b6241c586877b134a08c431e82f7000e39bc14041bf811218f40b489650b76129406686ea82d30d7c04441038e062202052c2f702d1022604480a50c7a096c081835d120d040e05280890002040c0c8c35d11a9040e31e8102825f0c8c1c8410399e621ca052c10301120d744838325014a0c42081c2d9000202240fc81310c7a04bc0c888d512ca042c06b82bf161a1dac21f8781042226743ac810283230d74044412f811200041ae88d5094a33cc3814089825e04c40c1863d088214ac293838f0b721164044412f8c7a04bc0c881a98142241a0a0c0a111f904be0d481310c7a000402b814100e6064446a89650dba035c58687630ef61e0c4b789a30ea6040425b8367158e04ba0c8c131032106a609884551136064657f81418c7a0bdc152405582820154017416b8c0a10e20b3c07102e9039e073802e821717b400041038c4217b40fa85b31852164c08185270a56113c0df86690c7e042a081c103071a24120b0c4070dc5051e17b8272827b0c0c56f402788ca06a2003c63d05ee0a0401382a48003001c000835f12f904ee18183a8800f00044be835d000d0296098863d06320ea202fc017069610dc03785c70a6d0056036806b002e02940a3813d099a2f1a003c00112fa125402f8007002a0e6c1d181c7037a023e0b0802e802b017c003808f06fa067c1fa8a850da209a40c8890306820052047c00705da099c1a786890da61b44542807107ea05d416a814d0b720e9414786a5040900560038385002a0df416a817304da054c5424015800e0e1402f819f150a1b44134819b002a18a41a483470d2205340b585b905160e94464824a802b001c001889700be023c00a8363072e04ec72188d1054625aa050c3250539017e050805f038e06f401785b9000e02340b0c265068e05940b1816105160256269816680bf028402f837b011e005400382d5033e0fc41b18095112e1a5c317832f1206234409d8e43091a12446b884ab12d5017e1d5805f0b72099c222413b800e0e14000897d011e1adc00a836305aa02341ea8e43033e01b44b58a85002e11a419d81d6811f0c0c04740e785ee18d41328055068e0bbc0b2816302c2222c464828a811f00044be808f092902560018006811f001c17b83190c6a017c0e381bd0b7200bc1328055068e0bbc0b2816302c21f7c44580350515017e00383ab06fa067c1fa85b9150a05341174007800225f400a842d12c20f2c02f889706aa01cc003839b0746071c0de802f04ca0d1c0b1828b083e0a3a003c05f112e258400a800112fa039c003832505ce29a431680f91a8625aa003c0e7002a258402f8897097604ec000897d0d6e1414437890305b2119c4b58007074a0b342dc88d102f6300411a87170f4e0f940f3826f0ead001e437800112fa258400a805f112e240c233896b05b2023c25d813b0d6e1414498832f0d461a944688c01046a02541b887170f4e0f940f3826f07d2001c6b9830f12ed001e00a800107d208340038374841b0fa41068b550a6d08d625d84ae811f039c00a896100be225c25d813b000225f435b8505126221bc047807f00fa0b441d28325065e1a8c352890311a20b642338c0112d602541b887170f4e01ac187823507ca35c4383826f03cf200c3fd87851336317405d81e70ff101ae0368179002e054c0a885370c3601ac21840958d6e0b6460084bb0a0a015c18583d5012a02ec17d880703ce1e244cd87f881cf017c44b8961002a00044be8363072e0ddc481846712d6039c52488d0861706b42a48a0681cf00044be88971206119c4b586b707aa1d5a02fc00112fa125419880150002017c070c1c5074a16e40a6834704ce09ec00b817501ce038420a405f838a10ec1988399011a01b425088d10c1e017c04e82030fbe038418544a186c6071421d8903000225f435b83d50e0510c61338414879700044be8495000225f400a89610046225c1e581c7037a02342dc802f074e09941a3816303ee0a2c20fc61503c616121e5c01512c2008c44b84bb085a04ec000897d0d6e141402b893110de18bc34b8903065e0b6423388d112d6300425083ab0a5216e40bd876311da10c410d86190c461dac20f81e70e9a1d9c3f1883718f638fc1e544a19206225c000897d0d6e2344233896b06c60f543b1442d800225f4216849586aa246222ac303038a0cc41d7843587520de42dc442d860600044be801512c21414498886f05ee0c6414083ad0a7e008c44b813b0976)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c4d288331bfa2bdc6c78541105204f41f2854519b622ac33d86c106e2127c03980550972020406440998a7a21cc197871311a90206389889a80a7014c040896480a702640038053000207e402b86210976035c05f8105175a26241d983c501f60bec33e868107a21fb43fb87f50fe220cc397872d101a00b45a38c351892363414b410580a6001c04c80bf01ae12ec00081f900aa05842fa810313f204140974055864a015205fc0d7097600040fc80070c420bf43de81d10ef61e0c3c083b3134620cc3a9872d133a1d640e680be81f707e431087830f021cb4395899d0eb231241838c7d052e1ebc14f822281bb12ec4c483c700ae0b64586876b0ef61e0c3c082170426268c3a9872d133a03ec0d68714817f31242d98199017e1ebc33c884a813300042f685e7013209b44b24099800e014c00085e701ba17b42f281f901ae0264081812f049604165848104825f235445f832513f1041602b832f04960364483896f05f608ac18a877b155e0c72081c4c90566241c42788d48133014c06b80070002179c06e85ed0bca047c0fc862105fa1ef43bd87830f02142c4d188330ea61cb43f38759039a332c61b8311066a026429f8103119a092c4b7410387d2132419440dd896612ec1598964813312ec02b809901ba196c22986ed0de61af41b783711119037625d8c490cd615f43248643036a249a04cc2c10cc619742be81ad1155014e000812f0276063408180991082222444d88910e260acc2b38763096622140298892813304bc000813b031a1c0a029c45f000e151415f800103f20b6406e8191019602644de81e50e3a1e9439983e700a619d439482bc8133117c003854500021d943b3876d0f8e061c3f787e7020a11fc04c419185b207e4586876b0ef61e0c3c082170f8e1f9c39582bd020906360038001175a04840b0413b8bda179c081412f847a04840978161027608f4090812f0e06058600081f900ae001c3108a270c8a16546db8bf508a611443f682b705721f1c4d2883315ee37f46c78541105204f41f2854519b622ac33d86c1093e01cc25a8dcf019104f63d287ab0e6e1c9c35e854918a104be00085e7025e04ee125889a825f00042f3870281cf20cc4d183690ab22a240c6840081930ebc1d381c70119010e05380c90085033610a8718801711a41f484bd014e18cc00540c9833e13d40b94007819a0d7c0034055865e22fa00fc163068d001e0b0813b0192015400080cd02c2001c0e185ed0c3a0d540cb807305ee0c0c1928147027a06f40e3839d005e039c097814110c6007a0a3c61d0bda07d440488131016268c3c28177039a142411f405582c2015409dc147027606f42dc8303074d051e1bc85b90606068202ac1610192047c00080cd0daa001c30e8197041e01cc0a3819d037a071c1d0839d005e0154073826505de0d1c0c88163070e07dc145863703c6102c2c28203119506760b0814705ee0c9406686d5000e0cbc45f830307560eb40c885b905920c9c0ce848b0dca0d1c3ea88cb04f603b400b420f86aa03320f9c0010bce21ca0cbc31915fd05de4d687ef1a95032606680c90606065c57f40c9819200040668161000e0cc44208303064a18741aa888500e6007c1af82f70632051c0c8812f075a122c408806f03e613e42828891054e2c840c7817683e707d402b823d03de1f3c29f88730bea1d8c4488893031e12d46b3834b07c61a3c429401f83ea086c52a81f310b6007c4d040c981920d7c06640e7863206f40e380e6827b0c641d582b70cce18fc0c840c982c2048418180c903420b34440412186620cbc44040fb968e332c62487ad0db62fbc62640c98342071421a402981a212ec2f687c50fee00a40648ccb10d60f42077c12d01f61b6c38f819908a6143c46340cd819a03bc1818003113604f409080cf10e600040bf8d7f120d048606680ef0006226c0008161027a0c0c0d4887301170b642f681f50b2a086c0bf81f30842048c09089b508d212fc04541f38b2a1e243c687ef0e561d1c74283d082ff086c2ca82d90bda07d4586876b0ef61e044d2899d15f619641e8413d8606243446a40ef82c20c344c685bf088e07cc5f080090022000c077830d131a16fc5f081f30026004400483bb067200da066c20f02fe04f44b280071136141c0008303019a0a0461e829d91aa226c48386dd044a1e4a140c89b019a0c0c69c417f841e05844c6830d000e05fc2ee86e3081213ac1d68319046109b6465824b865e075a049c50701b617a45868c2b0ef61e0c3c0804113461cb4395899d0052024a117c1a31069083e0b0800700020c0c107822f12ca06a422a889b0dba347c3c9422f847a05840038001131a092c117817f0142177430286e30346170c54e88350c8e00440048d1f077e0f0415789da849726340008161045e08d62df86e11c8e1b8c0d180a10b862a7436e8834845f058422a420f860605841178303041e235206ac4bb0bce16543de87830f02142c396899d1996312462680d5185a1c92117c98d03ce083e166832f034108360de829283230bdc1404161832208340b0820f06060d4403982f70632065c1d683250a7e0d7411e88730ec604d2107c20d0e0506861d383af038e0682106c00103220c0c70087f1101a0d4403982f7050218fc14b4191841a06440b0c303131a05841408310841b) (ReplayFast.packedGroup 6 0x13dc36c83c5078e035c065847d08f220944208a9d102a1d8c2fa859f10d6124c44940898016001c35b8001117e23dc4408849044a1b6446687630b2a23b4059403182621a5c0448393011a01b422581bf02f20cf4018828a811304c404e8088827f2bfc015413d800e1adc000861d0db220c441587850fe239fc17d413b800217b400385b30fe220343f680571066205416e82df112a190c5d4409d858a16e2015c00b015a00ac23280a10352101c24786e30d8e170a015c4a50016035c056813100020bf4232812b013a2c3436e877b0f8e00ac14e843f0ec613e42958e5d12dd027604e88d482570b3453e40ad86be002c11880ad08ca04ac4838ea10d9216fc28c823a8257119409e40ad8002129411880ad0dba1194085802b05fa00040688b0d0ef6268c0e68781133a1e0c3a986dd03ea08f40038939053a1d8c280896f0f5e12dc7318c850f7102b6005812b015a23540b585191d4104ae00580ad090e235208ac14d02e903a603880e880f30ddc1cd8078820b001c00088950e3a10f462382c30f71040e3688104809b000c02640bf8d1211ac0cd404d822a04c40058183088202fc1aa807301ee031407682a701ca01341bb8607020a09cc236804f86720e52026c103000e000430e85ed03ea015c35b86d508ea002c09d82d9161a0304600877b0f061e043bf87890e9a1d9c41b8beb133a20ac0e68c4d1b3a0f4463e86d90cfe108c28984e709c62cd41b883050e761c64026804f037204aa09ec3250481010632287ed0fe237d4419880d00822ea209dc049101d04561af80bf801602fc08a8465094a040c000808b06b1045648384a7120e1194086cad317c2170a084c6d1033503de5e1827301ed040e00080270016040c46a861d000e1adc22080bf08ca0d6445f805703e6165432282d906be0b8c0c187f1043a1d12082c6890da6253a081c443094e2f840b586e681ef05e424d817300de05441dd40ef82f20e14074ccbd0905037e07280ed102d02fe232825a81530394076880e80ff099415a4059800e000402c80650d6e01fc46188491196220430e84190976035c02b8825106220b42c28cb5022a20cc397875903f607ac2d683c508c2118c0168199112a2f2421e8299188d01fe032805900fe02a447e832f00160b3430080df0456213c05f40df80fe015c000832f000e1adc36a85e70c8a27044ae8cdb10761d1c0ff8ce9145d035630e866510160be460d40a985fa001c005805900ca01fc448832f059a180406a80df1492049c4ae80e91c86151413580d306c60dc41b7874b0fc20e9407b81a7015103a617e8007024e2574721826b06c61d2c24240df8966260206ac2d9000e002c492886300ae000430e86b70b2a179c32280b302662024419881519b61174365407f80ae000430e80070d6e0bd420c84bb01ae2094418882b105a161465a811510661cbc3f887590b5a0ecc1e2846108c630d401681991b1a233c08686ee80cb0164003800b000201fc461884911aa232c4408713013a06c404f88cd0f3e1d8c02a864500c902762df81e70d8e05ac226843880ff001c0058059065e01fc0eb889b12ca24e443b82cd0002027419781d70bf2241c081822b017f0c544a88df9039d01fe003832f00b201fc4b2889b017e06c404f81e0817f226c005832f01aa241c05f807306ee0e2453483ef03260a4a05fc0d7000e12ec49c88770c8a00042f3859500ae1b0416d80df106e20ec05f87430e8e0f1423b85e7180631740f582f281bf001c360832f19b6078206ac007127221dc1978001013b0cb40f0407f865e002c389863101d216fc0ca809d17b601fc051c3f3045d0276197800b0e2618c40748195013a01fe0ae807f044e08c203fc32f00161c4c07480a300fe0b34300825c813b0cbc005871301d2069c31883630002179c2ca8007059a028406481c700e61ce4605883f106e1cbc3f7813f02da01c456986770dc60a2404e8be5009612ec58d40bf81ae20fc41b878513361fbc2d78ca880cb141c06881b10bce12ec16c80d5180607ac03240b7805e09941a340658a0e019460b84891892208c35d8803134a1cbc3c8880902bd01962f385950f761f143e087bf134a1cbc3ac87e5131603ba02cc0070002047c02c86b700ca230c42488cb0c3a141420c8825105620b4417813b0e0620cc3df87f10eb21f9c546864517ba090c6288dc10cce15c45e5885512150196381805900160b3436a806506be07145178627011a01b4035860f04a10196000861d00160b3400386b7083220ac3f88aa31b810166003800b0002016446a88cb0e260194381405980b21c0a032c0f50046381202cc4df00ca002c16683310c0201645108271066202fc300806501be002c166805903be206c5108a6d0ca20ef40848143016e0d4c1a3807281f700042ca80070c8a36dc0a487ed0fe22694419880d15ee363c6fe829b0a822a341f2845108a604f205fc0df00160b340e2862700ca18040ef40818d321ee459a40758d9a25ba005c35b06ba002c040843f004e02bc00088d5057e1194310836d00e9020621f84650262101c24785270dc6115c36285e280a721f4141818505620f32005c053000e00040018081047a2eb429e8873064a1c4c44d83510066002c039408180a6001c00180570002026451386450b2a179c5fa8e0108a6114415b82b90fda)) (q (ReplayFast.packedGroup 6 0x25201dc00b120e08f408f8027000e000406280ed01ca037c5868137017e1dec2fa82af04d625ba015c00b01d2009c00380ef070a005c0cf8449197a05340a8859f04d204242dc828b119200ac1b1833b1c8634544b7402b84a60d22010c0150042018200fc1bd038e16e4046802f04ca007c1474021802a009c00386b7001600041aa80730056214402480a9004223fc25c8545007613e403281bd038e16e4017808d04ca0d1c0b1815109320a2a01dc0010bda18740fa8027000e1adc00c813d0eaa1b6406380d3035620ac38c87f118f900ae0138007000218742f681470bee07d435b82d9180200ac27e850900b62c340628021010e00f401d803f12b1021e0008cad0176009c0158509000e1adc16c8c0100ae08fc3c48767100e0e0c18080fe80b7001c35b877b00b6268c0e640658016134c07b402b800217b430e81f5005605dc3b381c880c3006401380070002218c47e896500b21a6435b861d03ea17b416c8147180217dc01584fd0a12016c11f80bb161a32b43c48767106e041440383830426048c4da405b804e001c000877b0f0220cc4ce884b189a1cda015c0070d6e0b6460080010bda07d430e8699027a1b640bb80c701a620ac3c487670fe2201c1c18c7d06090056030801500b6159a00ac061002a019444d801911220c940158d93110100ae0038645004e1adc0008d7d0fda0d544198cdb00550196001800b00c2071421d8019145d0186030801500ca021c44d8885004e001c35b80011082165400582d909ee18742f380b30db20d5427c82a71642224c2a282c708ba3612043c0150006019600c88fd12ca009c003800109ee016200ac01500ca0206192853c80cb00643818890802b0054030c04d00b61c4c043842680b7000c02640518bda131a026c6d50032002c6e78bdb0b7e028a00ac015004e0164090853c807301b404640158032005443180031081005600c802d06aa0054381802b800e1adc00580190002224444982a7004312fc2348b21092e13e41e18754802b002c00c802d004e00e4003800103ea0d5403982d90d6e015c2a2802b0966005444882a710e617b430e853d01820e843c487e3101620dc07b85f709f202040be813d0eaa1e8c2bd802108a20f2201cc8fd00062212015c019005a009c00383550a8a00aa00ac05700060714013800b000e000419880e106c6023459a8015107e03145f4402d92ca000c44d402b800217b400582d900e6001c02b8019004e1adc30e8c010e06224429e82a710e6134c1d080f7018213e43f18837016100a63af873500a20b0c64540198002009c23a802b00ca07d4016850701b6006425d8c5d0e9a00e407c835300e600a45dd804c8053001c23a87130002009c00c84bb005601942f68989078a00b40d881f50a0e036c62e87e309fe0ecc3a68b47186a00e46578d8d04ae20dc405805700e602ac01486670f0a0aec6358b0d0e790066005801900b61c4c041856680b70064005802d0056226c11882ad0e150066016823108ea0064389800b005a036c013800100560194011888501262c343b1878311261cb43d4402d804e11d40158065000217b4003800b03ea015c04480a10e2621dc49c805b0976035c4c483c5005a0b6c17d877b0f061e0441987530e5a267406e402d8002009c02d84bb08ea00ac03285ed001626241e383c501ae001c04480a10e2624e443b832505fa07d40398b9514d2084407c802d00c2165c35e8617189a04ec3fb868314990186392893305f61dac3c188b30ea6301a016c08900e60b9c013847500560194005805b01ae12ec00380a10e2621dc19282fd000217b40fa80570d7e13ec6248c5d0f8a1d3441b8097005a1bc202dc00b01120284389802b11361c0c005808901421c4c015889b038a0c9426f805b019602440a282e900c218e2065c02b1136009c0038001020e37bc40b82e91779022601384750056019400085ed000e07d402b8089023e12ec06b898907660f1402680cb05b60bec3bd87830f02268c41987530e5a26740e680dd86d631145a38c49189a1ec2065c713001616fc11e800100e62a7c364827307e6068c11a8011001207c42fa813710a501360008027097611d401580650bda26241e383c50766035c00381f500ae21dc4838d1f0dba0b6406e8b0d12de0aec161804c8113032c003800b003202243608713004e000444280f506c9032e005800708ea006404483350e2616fc013802b00ca32e40568365010d02b637181a302d1022638985bf00e62a7c01183608033009c23a802b00ca001c0008877120e226c00c8702809b1dec3c1878107d2268c3a9899d01ce201c62681d3111900c658b8cdc8057009c000802b0386000401581f5004e141400386b706be00c40d9861d0eaa10640bb83c3104a20ac40587f11afa0f442fa85930716224c26481dd07d218fc73583fa806311d40e28331000200ac00581f5004e141436a835500e6038421d808d002a031409e402b88ea0164013c00b009a00ac232802712ca2f6c2df810e804f00ac0268031004e232a018c04d0056001c005846500020d7c0a084f7015d00ae2dd8001009a002c056813100561194050812b027e00c427c808903ea032c44280d70279032e026802b08ca002c05680a1026204ac09f803109f202241fe840305b200040fa8057000e1adc30e8755027a) (ReplayFast.packedGroup 6 0xf4c00040158bfe0002006c5fb0001002e1268000800f16ac000c0150032002c0008007064a00744b28dcf148a020c2648e0b0461001e000832500060034003823d004200ac1bb854c804308f400a8231064a00541bb82e7172a175c5d28b9312461b4c0ac8346801b02040004007802a0c9423d835f1b262352000c0150032009c000800d00b223f401088910c2205fc003402180320054005835f1b9e008c11840078032003400a8007001623f4013835f12ca373c5ed84f9019e18ec4ad400d802a00343ec800b0e261bdc010400d8052002c001802f001a0054000835f1136033c0bf402f8006002c018800d8e262f842df803700262a7400481f1002200bc19c800d100900de00585dd0a5e2b4a018c015003200c41af802c806300541af802f11aa25bc19782a2805f001c0138425002900a600a802906be09d44834029803a00a413a80070006005401380011136033c58684d30bea1dec135896f08e610aa014c029005701cc1a9801480530074001802b0052226a015c00b0e261b2412582048053001c00a802711aa0cbc2fc885712de3a4c135874a803b0d7c00ac0190016001c0008015076a249400180291272007430e802b0bce2bdc4d38dd680570064040892480530fe43898ad317c219dc31585bf0bba00441d8401d91ea0b6400080571112001c0138019124a0ee41d983b7076a24e45f586b70c3a1fb441287430db216c43e484f90bce263c2158928802b002c00e80150e26028200ac01d001601341fc801500431c4c0864015800e007400a800b009a00841fc800119722b4c30a85dd0c0a00c42f6877b0fda2c340288779018a1a241e181b6802b0074026800b0052005401785c2802b005400e804d004200ac0148615006e001c1b482db004e0004605895f107e114c3c287910836087a01bc01d009a1b5404c4031934620cc170855b042218fc19f802f8e262f82015c6d50002179c04c4029803a01341fc8ad280430fe42d1401d802a009c00380010042007443b8057007623542f681f5005600a408987ed0fe2203454680fb09720862014c001005616540058021003200744b28015005e00ec46a81f50bda001c013832510ee1854014807309a61b0416d8031097225bc2348e030ef61fb417d85b5018a0f0c01b40318002185c30f859503ea17b402b8019004e001c01882190cc21d943bd87ed048e323c65680cd0b6900c60038645000216542f6802714123904018402986ee00a43038448805f0004010801d10ee009c003802f007623542f681f50056044c3f687f1101a2a342b982188057008400c801d005500f6192837705ce00fa01dc325003204e2017c4f90002002c0108019003a259400380270c2a10a430b85150d7e150c272802900e60b6c1638019005702044b2402986ee00aa00ec001003a00a42f480070d2a1adc01082fd0c3a35f41aa8040805300bc00e8027000e1adc000802105fa005402b81f506aa18742f681ef027a1b640bb87e7018e034c4158767101620dc3f881c9175231f4324871d1c7a00a41248129008d00be01780270a12007400a800103ea00ec41f88370f0a1dbc0e4823e8077000430e801d03ea015c0178027000e00ec3218c4d1bee1fc42b5818a80770084013800706aa01cc1bb82e700ae142427e86b705fa1c8c3cc803b166a38b41b9817b064a00f4071403b804e0084000801d06aa01cc1bb82e70c3a00bc2b58325172a084401d82b7007f0e9401ec1c7023900ee5e88ce2805f042c00ec027000e1adc00080210016016419280570c3a007436c8825105a20bc4d288330eb21f9c29e85950bce19145ee8243151a37f4333804701e1007600080210c3a009c02b80070d6e005401d85e70c8a335c00386450002179c2ca80270a12187402b86b7003200bc6288ceb107e20dc22985750e5e1fbc00e85b280770084013808100b100be01380010c3a0c942b5856d0cca0354409835500e61cbc6258a68805703a400f8179013a037c133828e80430054013800700020184010802b120e235404c802f00e633144b784bf08d210ca017c32f00160b3407480c90c1e037c01d81bd038e0e6c017826500ee12041a3403b80160b34307832f00ca0e9400b844906f6054419e809b082d00ae00a8061004200ac02a88bf0a7a00ec1aa88f28077002c166833501920124054803b037a071c1cd802f04ca0d1c0b1815100ee203a01dc0010c3a001c35b8065074a13e41b18a710db100ae00a802100ae00ac00085950bce00ec0e68cfb1bf900ee00386450002179c30e8595004e1adc00c800b01661b6409988091026202c4d288330e5e1fbc6ca824318a2370418085690ada0be4096402b802a01840108aff001600ac0de81c70b720234047402b802a047c005802b01da039401d803d085623340fe8804807b002c01380071c860d8c04e83a507560cbc35287d502060aaa01dc0c50002187400386b7001613e41fa819f092205bc36c88310f0a1ef40f185f50d521abc1cf832f051609a421c402b8002187400a8027000e1adc03284f90db220942fa826b00561f74466402b804e010c0034021802a01840008021120e022c00081f50bda001c013890700561b041b48cc512de12fc23481810ef61fb45b2819f014d00ae483800b00e603a401d802b037a071c2dc808d005e0994145834702ca))) (q (q (ReplayFast.packedGroup 6 0x72c22f89071a560c9420880f90aae08b434782eb006e205a008c003000a001c4b2889b0976003400882fd064a30f400a812f0082006c4b7836300f2117c55084f916c63332008c003000e226c0028965127221dc48381cb12de00fc02084c9065e0e5c00e854b11a9001e00381c7001e004419280150822000c2a68afe8023000c106801706aa01cc00f805304ca00ec0a9816301460f8411c80108043232c37288be802f000c0de85b9001a0cbc05582630ca20a2c0b1805315fd003e01f83a10081001e0018005001a001c11e8021064a010400d837708220dfc1c0806d002e003c610823706361a3c175803701e5005e001801702f213c405e815b018600d40ec831a8037000c1928041074a0b2436b8023004a005c00780f3046e362c00d402580060e941648155017a255a011c285050e0132010c007000a00841b18023007e0e5c020402380061adc1ea8243110a23f447f883713363622010c00706aa01cc11e802b003b000c002800d004209c4013801d16aa14dc5b3868f006e171a00ec005001a008c043801d010603cc314815102cd007600e86d304f9008e035817302f205440a9806f01960284033851c804300140068095006200840118025095613ac29b83f11482011c03e8066804b00340124021868e099c04a8021095600bc256403193a605340a983f1095500be0178087006207c41f88071022900c60e084f509e601941a5402f82e605e40a8806f077900ae002800d099239a4014caff004f16e402f814d00460d1c08d8279034a13ac01a40078006001c1aa8073004e0c941bb80410a99009e0018005000e232c44080d706aa01cc25d86b7001a22fc372808b007e01042648833072e314404a853f0956274c0108023004b02d46b880f300fa00c4012804708b61012011c017007201c429b402182ea05cc0378cf6800f003419780ab0042344c0468afe800b003400c84d3000a01440038062800b000c00c800d04e2358c03483f5033e03b4072800501420ef2010c32f0311005600a82cd01560c8412c8d130452104410683ee803b054c06680eb02e500460e381bd041a02342dc807e800f02ac00a802f00390016343868f00422a5a001c0030e2610740538bb9064a0d6c01540038bea000c19286af187a0c0c21f80050e060104003835f113625bc005c1b1013d000e002835b015e001400187030c2201dc04880070a0e0d7c483889b05b212ec112802712de00cc23782ae800f0014001835f12c90016003800b064a1c0c020801100460014188800700160c94534803d0b1e0462011c007064a00440f180410e0617d461e8465060601dc0118061005201cc16d83550d82226c4b780d707161dec17d40298bea0c943578c3d00ee0ddc040860703e20112008c5f50135001e38180af000e0c0c5058763002202741ae8907113623544b780d703da24b2008c00706061d8c2fa8077004600dc00880731bb600a41aa8907113625bc06b82a90a16286417d83c303c6016a014c02300ee17d401b8011000628ba003c0030132001c014835d161204d2003c09d065e010400382f51135001e2fa832f0d5e12cc11e805700ee035c1ae890712de036469882250552142c0038a1906de140c17d81d50442032204ec00306ba259204dc05b01660fb435740998bea01dc0118037002201cc048802905fe0d5406940918bea01dc19780c7059a02ac35783f704bd00462fa807700220bbc17683bb077a0262008c07701220c4c1278010812317d403b80910da21b4c05081f1077602660638852812309cc301406180ee17d401b80230006259457f800300ee2504139881d05de0c4c1278a96804f01dc2fa8061004e078c1e189bb05f500de01880b1006d021610583bb006d020e023800881030b9c1bb81ba80bf0b44046809c80b30224186808f015900e6369815300be00e400b4035810a14da015c0830bea022404786e3034607c4009802a804700bc02c401d803a008a014c0350051014e0e381bd011a02da01ac0770bea014a014c0770bea0fa44ba80608007000c0144033805e00ec643402b80ee214a014c275010200cc44d802b06ba0d54017803b00e62a743698028805700cc44d835d013200ac03080350bea00cc44d809b102221cc529835f06aa1a941cb80e500e60984314403380660c0c4394033817202441ae80cf0bea01dc029803281a7241c662896e8173033c05c40298052033c2fa80770556214c1de824f03e100a601480b100b5033e2fa832f14a503360a9817480030cac00040cb9326000200dc4130001001e003801a8193001c0f440c784660002060c591000102e605c8000817f095400040b385420002034c069000102c610480008157169400040a984fe0002053c5b70001028e148800081430a34000409b8402000204cc3ff0001025e08b8000812b11c4000409383b60002048c5830001023e7088000811713b40004089835e0002043c31f000102161ed800081070d14000407787d60002032c4e10001018640c800080b7021400040599086000202ac207000101466aa8000809b223c000404996ea0002023c3dd0001010e6cb800080831a14000403f869a000201dc5f3000100de2e0800080630f5c000402f8bbe0002015c3d9000100a61ef8000804f16f400040238b8a0002010c5a1000100761e780008033) (ReplayFast.packedGroup 4 0x5c1f1827114a600fc2348d6300d20c94197830309f203144df890711aa191416c821b04de17ac67f880310020dbc1b887910ede281421082e51332049438b8dd50491006e1af8004802f1f740284005801a287c0068005087e01ea008c4650181001e18186aa800b000c0068057000a0c0c3548c3d066600fc25984d311320084003889b120e25bc4b285eb05b2086c154810108be035c4d0814b159a1e1c3c681e30786012c1228759012d001e1ae8005060600fc0038aff00a6063c0524007800a003418186a909a600fc0cb8c3d00520eaa002c00300ae0034002801110ee24e444d80150082055c4b78007097215144b280d70396117c483801b002e069c0e381bd041a34ac0e780f9042208a42ab88d505ae07b415f85eb0ed5005e00180050022226c00a804112de00340ab800712ca24e443b81cb120e006c00b854d0621005e001804112de24e444d8877001a055c00389650396241c58180170749006e1bb8310802f0b2c1698111102e0154021842f08b500560018645127221dc192832f120e235410d81ed057e17ac12387650ed226945be880d059e09da008c35d0009001e006801909a60144024806301260174206840f07ea013a002c00300ae0034002800710ee24e444d89650976035c00881a7038e0834007896f0a8a)) (q (ReplayFast.packedGroup 3 0x1b8c0478e47015213e40d18a9d101612ec06b8c5c801f000c44088bf1092230c0e588cc800f2ee4000400580060004389803f04e200345158017014e30f444888fd024e2ee4465821b0bd610844ff8306800300440018005001a003c08f800106620104003835f10ee24e4016890701fa25ba007c003000a006c44d801912ca034428384bb02e206c449c800d003a0c94197890711aa089410d85eb12de00fc264800f06060e5c0a78015012a28143c788010eda1e0c2108b69052a266405d836f0db50076002801b113600644b280d10a0e06c4006804100ea001a00cc003000a006c44d81b1127221dc006801909a6) (q (ReplayFast.packedGroup 2 0x3438986eb00021c4c053800306b600045dc8713014e003461e808900b21b8c0478e47017e068c00480cb00260212001c003000a0004389803f04e200345158017014e30f43228007001e07b415f85eb0022184400a8885001623fa00acd1d0005004600180010e26003451585eb014e07b400280890dc2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401682 : (runProg 6 (evenMask 217) (s2401682,get4 s2401682 0) p2401682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h64 h90 h96 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401682 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R u100 Z1868 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u71 Z322 71),Z3940,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1109,(R Z2138 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,Z1358,Z2336,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1585 96),Z2463,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z940,(R u37 Z1908 37),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z362 71),Z3961,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),Z2193,(R u124 Z3095 124)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,(R u96 Z1425 96),Z2365,Z3322⟩,⟨(R u71 Z749 71),(R u96 Z1651 96),(R u121 Z2519 121),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z428 65),Z3983,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1198 56),Z2253,(R u57 Z3118 57)⟩,⟨⟨Z595,Z4114,Z595,Z595⟩,Z1489,Z2383,Z3390⟩,⟨(R u96 Z794 96),(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3712⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3920,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1044 u5 5),(R u57 Z2070 57),(R u56 Z2875 56)⟩,⟨⟨Z467,Z4006,Z467,Z467⟩,(R u57 Z1248 57),Z2276,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z679,Z4134,Z679,Z679⟩,(R (R u30 Z1524 30) u32 32),Z2430,Z3501⟩,⟨Z859,Z1763,(R Z2645 u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,(R Z2143 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z523,Z4049,Z523,Z523⟩,(R Z1364 u28 28),Z2343,(R u96 Z3294 96)⟩,⟨(R u7 Z722 7),Z1590,Z2482,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,(R u37 Z1913 37),Z2784⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),(R Z2217 u123 123),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z561,Z4087,Z561,Z561⟩,(R u124 Z1429 124),Z2369,Z3333⟩,⟨Z759,(R u96 (R Z1655 u94 94) 96),(R u121 Z2532 121),Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z994 u28 28),(R u101 (R u71 Z1997 71) 101),(R u56 Z2815 56)⟩,⟨⟨Z444,Z3989,Z444,Z444⟩,(R u96 Z1210 96),(R u124 (R u100 Z2257 100) 124),(R u121 Z3138 121)⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R Z1495 u94 94),Z2392,Z3412⟩,⟨(R u96 Z800 96),(R Z1734 u36 36),Z2606,Z3718⟩⟩,⟨⟨⟨Z284,Z3924,Z284,Z284⟩,Z1058,(R u121 Z2093 121),(R u56 Z2882 56)⟩,⟨⟨Z479,Z4010,Z479,Z479⟩,(R u121 Z1276 121),Z2299,Z3211⟩,⟨⟨Z685,Z4140,Z685,Z685⟩,Z1566,Z2436,Z3510⟩,⟨Z868,(R u100 Z1799 100),Z2651,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u101 Z1895 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),Z3951,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1127 u94 94),Z2156,(R u121 Z2944 121)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,Z1375,Z2348,(R u124 Z3302 124)⟩,⟨(R u71 Z733 71),Z1595,Z2487,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,(R u101 Z1936 101),Z2797⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R Z2222 u123 123),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R Z571 u28 28),Z4091,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 (R u96 Z1439 96) 124),Z2373,Z3351⟩,⟨Z771,Z1659,(R Z2562 u58 58),Z3665⟩⟩,⟨⟨⟨Z158,Z3905,Z158,Z158⟩,Z1003,(R u56 Z2025 56),(R Z2853 u120 120)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,(R u96 Z1222 96),(R u124 Z2261 124),(R u121 Z3149 121)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,(R u30 (R u26 Z1505 26) 30),Z2409,Z3436⟩,⟨Z806,(R u100 Z1751 100),Z2618,Z3724⟩⟩,⟨⟨⟨Z293,Z3928,Z293,Z293⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨(R Z489 u90 90),Z4016,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1282 u90 90),(R u101 Z2311 101),(R Z3234 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4146,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1572,Z2444,Z3519⟩,⟨Z877,(R u100 Z1852 100),(R u100 Z2676 100),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R u101 Z1901 101),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z343 7),Z3955,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R u57 Z3012 57)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R Z1390 u123 123),Z2358,Z3317⟩,⟨(R u71 Z742 71),(R u96 Z1641 96),(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z967,(R u101 Z1941 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z421 65),Z3978,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u56 Z1186 56),Z2230,(R u57 Z3111 57)⟩,⟨⟨Z581,Z4099,Z581,Z581⟩,Z1484,Z2377,Z3384⟩,⟨(R Z782 u32 32),(R u37 (R u1 Z1678 1) 37),Z2568,Z3696⟩⟩,⟨⟨⟨Z181,Z3913,Z181,Z181⟩,Z1018,(R u100 Z2055 100),(R u56 Z2863 56)⟩,⟨⟨Z458,Z4000,Z458,Z458⟩,(R u57 (R u26 Z1239 26) 57),(R u124 (R u100 Z2266 100) 124),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4130,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1509 30),Z2418,Z3467⟩,⟨(R u65 Z840 65),Z1755,Z2627,Z3746⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3936,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1103,Z2126,(R u57 Z2923 57)⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,(R u30 (R u26 Z1305 26) 30),Z2329,Z3251⟩,⟨⟨(R Z704 u94 94),Z4152,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u96 Z1581 96),(R Z2458 u64 64),Z3547⟩,⟨(R u26 Z882 26),(R u100 Z1860 100),(R u100 Z2683 100),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,(R u100 Z1869 100),Z2700⟩,⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,(R Z2140 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,Z1359,Z2340,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 Z1586 96),Z2465,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,(R u37 Z1910 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z365 71),Z3963,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),Z2194,(R u124 Z3096 124)⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,(R u96 Z1426 96),Z2366,Z3324⟩,⟨(R u71 Z751 71),(R u96 Z1652 96),(R u121 Z2523 121),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z980,(R u37 (R u7 Z1973 7) 37),(R u56 Z2808 56)⟩,⟨⟨(R u65 Z430 65),Z3985,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u56 Z1201 56),(R u100 Z2254 100),(R u121 Z3132 121)⟩,⟨⟨Z596,Z4115,Z596,Z596⟩,Z1490,Z2385,Z3397⟩,⟨Z795,Z1712,(R Z2592 u122 122),Z3713⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3921,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R u56 Z2878 56)⟩,⟨⟨Z470,Z4007,Z470,Z470⟩,(R u57 Z1250 57),(R u37 Z2278 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z680,Z4135,Z680,Z680⟩,Z1553,Z2432,Z3505⟩,⟨Z864,Z1765,(R Z2646 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z911 u90 90),(R u101 Z1890 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1123 u94 94),Z2148,(R u121 Z2941 121)⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,(R Z1365 u28 28),Z2344,(R u124 Z3296 124)⟩,⟨(R u7 Z723 7),Z1591,Z2483,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u101 Z1932 101),Z2786⟩,⟨⟨(R u71 Z369 71),Z3969,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),(R Z2219 u123 123),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z567 u28 28),Z4088,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u124 Z1430 124),Z2370,Z3335⟩,⟨Z762,(R u96 (R Z1656 u94 94) 96),Z2541,Z3651⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,(R Z995 u28 28),(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨(R u26 Z450 26),Z3990,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u96 Z1213 96),(R u100 Z2258 100),(R u121 Z3142 121)⟩,⟨⟨(R Z621 u5 5),Z4119,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1496 u94 94),Z2394,Z3432⟩,⟨(R u96 Z801 96),(R Z1735 u36 36),Z2613,Z3719⟩⟩,⟨⟨⟨Z285,Z3925,Z285,Z285⟩,Z1064,(R u121 Z2096 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z481,Z4011,Z481,Z481⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3226⟩,⟨⟨Z687,Z4141,Z687,Z687⟩,Z1568,Z2437,Z3512⟩,⟨(R u26 Z873 26),Z1817,(R u56 Z2654 56),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,Z919,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z3952,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1128 u94 94),(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z535,Z4056,Z535,Z535⟩,Z1378,Z2351,(R u124 (R u96 Z3303 96) 124)⟩,⟨(R u71 Z736 71),(R u96 Z1637 96),Z2488,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,(R u101 Z1937 101),Z2798⟩,⟨⟨Z410,Z3973,Z410,Z410⟩,(R u71 Z1175 71),Z2223,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R Z572 u28 28),Z4092,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u124 Z1440 124),Z2374,Z3352⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3906,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1004,(R u56 Z2031 56),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z454 26),Z3994,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u96 Z1225 96),(R u124 (R u100 Z2263 100) 124),(R u121 Z3150 121)⟩,⟨⟨Z635,Z4123,Z635,Z635⟩,(R u30 (R u26 Z1506 26) 30),Z2411,Z3437⟩,⟨Z811,(R u100 Z1752 100),Z2619,Z3733⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3929,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨(R Z490 u90 90),Z4034,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 (R u26 Z1293 26) 30),(R u101 Z2316 101),(R Z3235 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4147,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1574 u32 32),Z2446,Z3524⟩,⟨(R u26 Z878 26),(R u100 Z1853 100),Z2677,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z344 7),Z3958,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u57 Z3013 57)⟩,⟨⟨Z543,Z4060,Z543,Z543⟩,(R Z1391 u123 123),Z2359,Z3318⟩,⟨(R u71 Z745 71),(R u96 Z1642 96),(R u57 Z2499 57),Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,Z1957,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z422 65),Z3979,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 Z1189 56),Z2236,(R u57 Z3112 57)⟩,⟨⟨Z586,Z4100,Z586,Z586⟩,Z1485,Z2378,Z3385⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2580,Z3707⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3914,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1020,(R Z2061 u120 120),(R u56 Z2865 56)⟩,⟨⟨(R u26 Z459 26),Z4001,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 (R u26 Z1242 26) 57),(R u100 Z2267 100),Z3186⟩,⟨⟨(R Z651 u69 69),Z4131,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 (R u26 Z1517 26) 30),Z2420,Z3469⟩,⟨(R u65 Z843 65),Z1756,(R Z2641 u123 123),Z3750⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3937,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1105,Z2128,(R u57 Z2924 57)⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2330,(R Z3258 u123 123)⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,(R u96 Z1582 96),(R Z2459 u64 64),Z3563⟩,⟨(R u26 Z884 26),(R u100 Z1865 100),(R u124 (R u100 Z2687 100) 124),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u100 Z1870 100),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z328 71),Z3943,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1114,(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R Z1362 u28 28),Z2341,(R u124 Z3291 124)⟩,⟨⟨(R u7 Z719 7),Z4167,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u96 Z1588 96),Z2469,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u37 Z1911 37),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1163 71),Z2195,(R u124 Z3097 124)⟩,⟨⟨Z555,Z4085,Z555,Z555⟩,(R u124 (R u96 Z1427 96) 124),Z2367,Z3327⟩,⟨Z754,(R u96 (R Z1653 u94 94) 96),(R u121 Z2525 121),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,(R u37 (R u7 Z1974 7) 37),(R u56 Z2811 56)⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R Z1203 u32 32),(R u124 Z2255 124),(R u121 Z3136 121)⟩,⟨⟨Z597,Z4116,Z597,Z597⟩,Z1493,Z2388,Z3401⟩,⟨(R u96 Z796 96),Z1729,(R Z2593 u122 122),Z3715⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3922,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1051,(R u57 Z2076 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,Z1564,Z2434,Z3508⟩,⟨Z865,(R Z1787 u36 36),Z2647,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z914 u90 90),(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1124 u94 94),Z2150,(R u121 Z2942 121)⟩,⟨⟨Z526,Z4052,Z526,Z526⟩,(R Z1366 u28 28),Z2345,(R u124 (R u96 Z3297 96) 124)⟩,⟨(R u7 Z725 7),Z1592,Z2484,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u101 Z1933 101),Z2788⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R Z2220 u123 123),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R Z569 u28 28),Z4089,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 Z1437 96),Z2371,Z3337⟩,⟨Z765,(R u96 Z1657 96),Z2557,Z3661⟩⟩,⟨⟨⟨Z153,Z3901,Z153,Z153⟩,(R Z996 u28 28),(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨Z451,Z3991,Z451,Z451⟩,(R u96 Z1219 96),(R u124 Z2259 124),(R u121 Z3143 121)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,(R Z1497 u94 94),Z2401,Z3433⟩,⟨(R u96 Z803 96),(R u100 Z1749 100),Z2615,Z3721⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1067,(R u121 Z2100 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,(R u121 Z1279 121),(R u101 Z2307 101),(R Z3232 u64 64)⟩,⟨⟨Z693,Z4142,Z693,Z693⟩,Z1569,Z2439,Z3514⟩,⟨(R u26 Z875 26),(R u100 Z1846 100),(R u56 Z2660 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u101 Z1898 101),Z2753⟩,⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1129,(R Z2166 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,Z1381,Z2354,(R u96 Z3306 96)⟩,⟨(R u71 Z739 71),(R u96 Z1638 96),(R u57 Z2490 57),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,(R u101 Z1939 101),Z2799⟩,⟨⟨(R u65 Z415 65),Z3974,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,Z2224,Z3105⟩,⟨⟨Z574,Z4093,Z574,Z574⟩,Z1447,Z2375,Z3353⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3670⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3907,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1012,(R Z2033 u36 36),(R Z2856 u120 120)⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,(R Z1231 u120 120),(R u100 Z2264 100),Z3158⟩,⟨⟨Z637,Z4128,Z637,Z637⟩,(R u30 (R u26 Z1507 26) 30),Z2414,Z3439⟩,⟨(R u1 Z814 1),(R u100 Z1753 100),Z2620,Z3739⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3930,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u30 Z1078 30),Z2117,(R u57 Z2921 57)⟩,⟨⟨(R Z491 u90 90),Z4036,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u30 (R u26 Z1294 26) 30),(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4148,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1577 u32 32),Z2450,Z3545⟩,⟨(R u26 Z879 26),(R u100 Z1854 100),(R u124 (R u100 Z2681 100) 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1905,(R u56 Z2764 56)⟩,⟨⟨Z360,Z3959,Z360,Z360⟩,(R u7 Z1146 7),Z2170,(R u57 Z3014 57)⟩,⟨⟨Z545,Z4063,Z545,Z545⟩,(R Z1392 u123 123),Z2361,Z3319⟩,⟨(R u71 Z746 71),(R u96 Z1649 96),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,Z1958,(R Z2805 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3980,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,(R u100 Z2251 100),(R u57 Z3116 57)⟩,⟨⟨Z593,Z4101,Z593,Z593⟩,Z1487,Z2381,Z3386⟩,⟨(R u96 Z787 96),(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3708⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3918,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1021,Z2064,(R u56 Z2866 56)⟩,⟨⟨(R u26 Z460 26),Z4003,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1244 26) 57),(R u124 Z2268 124),Z3187⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,(R u30 (R u26 Z1518 26) 30),Z2424,Z3498⟩,⟨(R u65 Z847 65),Z1757,(R Z2642 u123 123),Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3938,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1106,Z2132,(R u57 Z2925 57)⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,Z1341,Z2332,(R Z3259 u123 123)⟩,⟨⟨(R u7 Z710 7),Z4156,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1583 96),(R Z2460 u64 64),Z3564⟩,⟨Z891,(R u100 Z1866 100),(R u124 Z2688 124),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1118,(R Z2142 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,(R Z1363 u28 28),Z2342,Z3293⟩,⟨(R u7 Z720 7),(R u96 Z1589 96),Z2473,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,(R u37 Z1912 37),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),Z2196,(R u124 Z3098 124)⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,Z1428,Z2368,Z3328⟩,⟨Z758,(R u96 (R Z1654 u94 94) 96),(R u121 Z2529 121),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z992 u28 28),(R u101 (R u71 Z1988 71) 101),(R u56 Z2813 56)⟩,⟨⟨(R u26 Z443 26),Z3988,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,Z2256,(R u121 Z3137 121)⟩,⟨⟨Z598,Z4117,Z598,Z598⟩,(R Z1494 u94 94),Z2389,Z3408⟩,⟨(R u96 Z798 96),Z1732,Z2594,Z3716⟩⟩,⟨⟨⟨Z188,Z3923,Z188,Z188⟩,Z1054,(R u57 Z2080 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z477,Z4009,Z477,Z477⟩,(R u121 Z1274 121),(R u37 Z2285 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z683,Z4139,Z683,Z683⟩,Z1565,Z2435,Z3509⟩,⟨(R u26 Z866 26),(R Z1788 u36 36),(R u56 Z2648 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z915 u90 90),(R u101 Z1892 101),(R u101 Z2738 101)⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R Z1126 u94 94),Z2152,(R u121 Z2943 121)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1369,Z2346,(R u96 Z3300 96)⟩,⟨Z728,Z1594,Z2486,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,(R u101 Z1934 101),Z2796⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,(R u71 Z1172 71),(R Z2221 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z570 u28 28),Z4090,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u124 (R u96 Z1438 96) 124),Z2372,Z3339⟩,⟨Z769,(R u96 (R Z1658 u94 94) 96),Z2560,Z3663⟩⟩,⟨⟨⟨Z155,Z3902,Z155,Z155⟩,Z1001,Z2011,Z2850⟩,⟨⟨(R u26 Z452 26),Z3992,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1220,(R u100 Z2260 100),(R u121 Z3144 121)⟩,⟨⟨Z629,Z4121,Z629,Z629⟩,(R Z1498 u94 94),Z2406,Z3434⟩,⟨(R u96 Z804 96),(R u100 Z1750 100),Z2616,Z3722⟩⟩,⟨⟨⟨Z290,Z3927,Z290,Z290⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z487 u90 90),Z4015,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1280 121),(R u101 Z2310 101),(R Z3233 u64 64)⟩,⟨⟨Z696,Z4145,Z696,Z696⟩,Z1571,Z2440,Z3515⟩,⟨Z876,(R u100 Z1850 100),(R u124 Z2675 124),Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z922,(R u101 Z1899 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),(R Z2167 u122 122),(R u57 Z3011 57)⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,(R Z1389 u123 123),Z2356,(R u124 (R u96 Z3309 96) 124)⟩,⟨(R u71 Z740 71),(R u96 Z1639 96),(R u57 Z2493 57),Z3599⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,Z966,(R u101 Z1940 101),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z418 65),Z3975,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2227,(R u57 Z3106 57)⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,Z1473,Z2376,Z3382⟩,⟨(R Z779 u32 32),(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3689⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3908,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1017,(R u100 Z2048 100),(R u56 Z2862 56)⟩,⟨⟨(R u26 Z456 26),Z3998,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1235,(R u124 Z2265 124),(R u30 Z3178 30)⟩,⟨⟨Z644,Z4129,Z644,Z644⟩,(R u30 Z1508 30),Z2415,Z3446⟩,⟨(R u1 Z827 1),(R u100 Z1754 100),Z2624,Z3742⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3935,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1091 30),Z2122,(R u57 Z2922 57)⟩,⟨⟨(R Z492 u90 90),Z4037,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u26 Z1296 26),Z2325,Z3246⟩,⟨⟨(R Z703 u94 94),Z4151,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u96 Z1580 96),(R Z2456 u64 64),Z3546⟩,⟨Z880,(R u100 Z1859 100),(R u124 Z2682 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z361 71),Z3960,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),Z2191,(R u57 Z3015 57)⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,(R Z1393 u123 123),Z2362,Z3321⟩,⟨(R u71 Z748 71),(R u96 Z1650 96),(R u121 Z2516 121),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z971,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨(R u65 Z427 65),Z3982,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1195 56),(R u124 Z2252 124),(R u57 Z3117 57)⟩,⟨⟨Z594,Z4102,Z594,Z594⟩,Z1488,Z2382,Z3388⟩,⟨(R u96 Z790 96),(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3710⟩⟩,⟨⟨⟨Z184,Z3919,Z184,Z184⟩,Z1022,(R u57 Z2067 57),(R u56 Z2869 56)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,(R u57 (R u26 Z1245 26) 57),(R u124 (R u100 Z2269 100) 124),(R Z3205 u122 122)⟩,⟨⟨(R u30 Z668 30),Z4133,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 (R u26 Z1519 26) 30),Z2427,Z3500⟩,⟨(R u65 Z849 65),Z1758,(R Z2644 u123 123),Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3939,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1108,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,Z1353,Z2333,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4157,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1584 96),(R Z2461 u64 64),Z3566⟩,⟨Z894,(R u100 Z1867 100),(R u100 Z2689 100),Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401682 ok2401682)
