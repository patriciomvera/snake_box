import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104466155454618) (lf 1013430876934635680) (lf 3506545)) (node (lf 1220629) (lf 55531042086981) (lf 69826572574767) (lf 16912678936)) (node (lf 121506572230805) (lf 62127843418185) (lf 140203706269886) (lf 13087801408)) (node (lf 59926672416781) (lf 136904298930329) (lf 3547567) (lf 16913186902))) (node (node (lf 1122313) (lf 69823216705591) (lf 13208364209916567371846) (lf 3473791)) (node (lf 30238650343447) (lf 12101532530700077023300) (lf 13577312605488510992432) (lf 16644276252)) (node (lf 53328528793625) (lf 1728595) (lf 3244303) (lf 14228676692)) (node (lf 35737416622125) (lf 1810525) (lf 3375445) (lf 139653412798566))) (node (node (lf 9961593105864873607174) (lf 140200551833759) (lf 62129454227529) (lf 1105999)) (node (lf 31337759301653) (lf 1695949) (lf 811091) (lf 2064428)) (node (lf 106113677861009) (lf 1531274456545656852) (lf 3277083) (lf 123158724870216)) (node (lf 3691405347) (lf 139103053652125) (lf 3293535) (lf 3691405347))) (node (node (lf 82209907429036952849055752) (lf 106115624206496) (lf 16040943787) (lf 85772107743256)) (node (lf 1269787) (lf 14832771277) (lf 16980476124) (lf 16912924726)) (node (lf 15503581351) (lf 999917878962176150) (lf 3408183) (lf 2064591)) (node (lf 11437260579666835849238) (lf 8265145767599913156766) (lf 3408231) (lf 11437260579666835849238)))) (node (node (node (lf 872488965) (lf 35738222026781) (lf 6778806307) (lf 3424627)) (node (lf 46731190542357) (lf 116561924366530) (lf 110620845065368920025317422) (lf 102265050841116)) (node (lf 86441664369572614550798358) (lf 53331750363153) (lf 3252619) (lf 117660629778496)) (node (lf 11068532865974057410572) (lf 9150562459341049888920) (lf 3342663) (lf 131956428636256))) (node (node (lf 10268844169) (lf 106115691405487) (lf 13208364209366475784230) (lf 10470088732)) (node (lf 84023517546408279781031942) (lf 119311039013063) (lf 13577312604388730732592) (lf 12482723884)) (node (lf 53328528777241) (lf 6107619411) (lf 3522835) (lf 819267)) (node (lf 62126769446957) (lf 53332555767885) (lf 3490133) (lf 2064632))) (node (node (lf 1302663) (lf 9371806279240076607646) (lf 16712016103) (lf 14362001415)) (node (lf 10330320810210796666888) (lf 1925315) (lf 1859763) (lf 12214362166)) (node (lf 8264866511433774596240) (lf 972894631594852500) (lf 3440925) (lf 16644636744)) (node (lf 1532083) (lf 69825498701911) (lf 3440993) (lf 1532083))) (node (node (lf 14027202705) (lf 565315) (lf 62129722712109) (lf 105563317338136)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 16980476124) (lf 109963645616186)) (node (lf 1450151) (lf 136903762043093) (lf 3522871) (lf 123159530176596)) (node (lf 855784546461073558) (lf 1585320401457348688) (lf 3539303) (lf 855784546461073558)))) (node (node (node (lf 73735) (lf 35738356244535) (lf 128658297348290) (lf 3449251)) (node (lf 14295408787) (lf 98531217785703672605851654) (lf 140203907735727) (lf 109961632350236)) (node (lf 14966595743) (lf 132505178579145) (lf 3514795) (lf 131954281152576)) (node (lf 12819243183) (lf 6376087579) (lf 3457353) (lf 15435874404))) (node (node (lf 24740957921293) (lf 106115691372703) (lf 1071984270166999206) (lf 12483354682)) (node (lf 100615985488019) (lf 8560226109437932765320) (lf 132507057856689) (lf 647212)) (node (lf 53330676293657) (lf 14698602707) (lf 3375385) (lf 2031683)) (node (lf 16174686383) (lf 139103322218715) (lf 3424599) (lf 16174686383))) (node (node (lf 927837191354318982) (lf 96716463925156082222497824) (lf 16175145161) (lf 1106020)) (node (lf 10330428900450345582600) (lf 5436448837) (lf 2040024) (lf 13893025846)) (node (lf 6644129827) (lf 1540282755446358086) (lf 3457315) (lf 14228774996)) (node (lf 12550824083) (lf 69825364418591) (lf 3539297) (lf 12550824083))) (node (node (lf 82814444134824463330082835) (lf 1614019) (lf 139104396091627) (lf 13892780056)) (node (lf 837756402579759250) (lf 778319) (lf 1720444884832075838) (lf 123157785346106)) (node (lf 1908913) (lf 119311441666201) (lf 3522875) (lf 16644735060)) (node (lf 104465886920854) (lf 1585320401323032608) (lf 3211631) (lf 104465886920854)))) (node (node (node (lf 1122439) (lf 35738356211743) (lf 1603340847750594628) (lf 3359103)) (node (lf 954848893111279762) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 123155772080156)) (node (lf 12819095703) (lf 123709085524113) (lf 3227913) (lf 13422362691)) (node (lf 12819226791) (lf 14832853147) (lf 3342667) (lf 17046683748))) (node (node (lf 13691486349) (lf 140200551866551) (lf 1908841) (lf 1105987)) (node (lf 7895918115861830975622) (lf 647245) (lf 1085497268139327664) (lf 819244)) (node (lf 123708011454623) (lf 51132995624981) (lf 3490073) (lf 17047249022)) (node (lf 16174686353) (lf 139103322218701) (lf 3359067) (lf 16174686353))) (node (node (lf 2214731785) (lf 11806208975238511067168) (lf 16040960235) (lf 2031751)) (node (lf 720660063086346376) (lf 6241755205) (lf 8523833435) (lf 12214632502)) (node (lf 56628540137507) (lf 1540282755446259734) (lf 3391789) (lf 16107044943)) (node (lf 34638307581975) (lf 140202833862871) (lf 3457381) (lf 34638307581975))) (node (node (lf 14161191059) (lf 1613893) (lf 62129856929895) (lf 10201366552)) (node (lf 18143888187405) (lf 1827023) (lf 140203773386943) (lf 16644522042)) (node (lf 32438613270563) (lf 136903762026697) (lf 3440961) (lf 14362116182)) (node (lf 94905178124558541550665754) (lf 123709890961569) (lf 3408241) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 1859683) (lf 3539313)) (node (lf 15944596496403) (lf 55531042021381) (lf 69826438324327) (lf 139648178307096)) (node (lf 2214846487) (lf 62128917192781) (lf 140203706269886) (lf 109964048269376)) (node (lf 11068532865974057410602) (lf 136903761928345) (lf 3227975) (lf 139652339056726))) (node (node (lf 40133852209157) (lf 69823216705583) (lf 13208364209916567371814) (lf 3506559)) (node (lf 47830836387863) (lf 12101532526851584983048) (lf 111225344864161882050265136) (lf 16912711708)) (node (lf 53330676293663) (lf 5839167571) (lf 3260687) (lf 14362001475)) (node (lf 62125695688749) (lf 53332555817045) (lf 3391829) (lf 16644964464))) (node (node (lf 1187975) (lf 7084410014100092207262) (lf 132506789404873) (lf 1695879)) (node (lf 31338296188949) (lf 1794253) (lf 811059) (lf 17046683692)) (node (lf 123708011454617) (lf 121510599237781) (lf 3326235) (lf 13422592072)) (node (lf 3959840803) (lf 8265136760400524181660) (lf 3318163) (lf 3959840803))) (node (node (lf 10805715081) (lf 106115624206496) (lf 15772442795) (lf 10200907800)) (node (lf 32437673631771) (lf 15906513101) (lf 2072812) (lf 139650191573046)) (node (lf 15503646887) (lf 972895731106496662) (lf 3424567) (lf 17046683727)) (node (lf 11437260579116744491030) (lf 9371954918371161129118) (lf 3424615) (lf 11437260579116744491030)))) (node (node (node (lf 4630618117) (lf 33539064438813) (lf 7181492323) (lf 3506547)) (node (lf 46730922074117) (lf 1630279) (lf 140203907735787) (lf 105563585773596)) (node (lf 10805829787) (lf 62127843385361) (lf 3326211) (lf 123158187999296)) (node (lf 3154468903) (lf 9150593986187708924056) (lf 3375433) (lf 16644833376))) (node (node (lf 13490069641) (lf 106115691405471) (lf 131407277777063) (lf 1105964)) (node (lf 100615582834835) (lf 114912455614601) (lf 132507192107241) (lf 12885426220)) (node (lf 53328528777233) (lf 5839151123) (lf 3211543) (lf 1597540)) (node (lf 62125695672337) (lf 53332555767837) (lf 3539285) (lf 17047683198))) (node (node (lf 1433735) (lf 1581121) (lf 15638257865) (lf 14362402902)) (node (lf 10330428900450345598996) (lf 1925339) (lf 15168323762) (lf 13087719478)) (node (lf 8265006124671624773784) (lf 990909030104334484) (lf 3522845) (lf 16913072200)) (node (lf 1466515) (lf 53332690001951) (lf 3473761) (lf 1466515))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 62129722662989) (lf 13087473688)) (node (lf 102814874558611) (lf 14832738445) (lf 2089087) (lf 13893058618)) (node (lf 1368201) (lf 123709622509769) (lf 3359035) (lf 14227898452)) (node (lf 104465887019174) (lf 12986944728738600452128) (lf 3441003) (lf 104465887019174)))) (node (node (node (lf 188423) (lf 35738356244527) (lf 13134568226422340206660) (lf 3187075)) (node (lf 10537345173) (lf 98531217821735768159698950) (lf 140203773485287) (lf 13892812828)) (node (lf 10671579287) (lf 123709085556881) (lf 3522821) (lf 16644571200)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 3490121) (lf 16107044964))) (node (node (lf 24740957888517) (lf 140200686117047) (lf 1044962122311188646) (lf 12885426183)) (node (lf 118208171532435) (lf 8560262138234951729288) (lf 132507057660081) (lf 14227767340)) (node (lf 53330676293649) (lf 14430134419) (lf 3408153) (lf 2031811)) (node (lf 132504104607919) (lf 139103053766869) (lf 3473751) (lf 132504104607919))) (node (node (lf 1187857) (lf 11806208975238779568176) (lf 16712016073) (lf 15436144742)) (node (lf 119307817394327) (lf 6241787981) (lf 16712007896) (lf 116560447045686)) (node (lf 10699552943005631823907) (lf 12617996332616565440534) (lf 3227943) (lf 14362001487)) (node (lf 1458324) (lf 105784551419033653416149022) (lf 3375461) (lf 1458324))) (node (node (lf 10134659219) (lf 1630403) (lf 139104396091597) (lf 116558433779736)) (node (lf 981871590655615122) (lf 909391) (lf 1720444884831944766) (lf 12483067962)) (node (lf 127555161342088) (lf 136903762043033) (lf 3350935) (lf 16913170516)) (node (lf 855784546461073558) (lf 123710025212121) (lf 3285391) (lf 855784546461073558)))) (node (node (node (lf 1237127) (lf 69823350956087) (lf 1603340847951945796) (lf 3383707)) (node (lf 1237015) (lf 8486466157489704943750) (lf 1974385) (lf 10469802012)) (node (lf 14966579351) (lf 132505178546321) (lf 3195149) (lf 13423370312)) (node (lf 16040452263) (lf 14967070931) (lf 3440973) (lf 131956831289446))) (node (node (lf 647185) (lf 140200551866543) (lf 62129454243941) (lf 1597575)) (node (lf 7896026205551422750854) (lf 745551) (lf 1007715) (lf 15435874348)) (node (lf 106113677893785) (lf 1531274456545771588) (lf 3522841) (lf 13422420040)) (node (lf 132504104607889) (lf 139103322218653) (lf 3211615) (lf 132504104607889))) (node (node (lf 3288473609) (lf 11806208974138999439392) (lf 15906726115) (lf 2064391)) (node (lf 972861642219094152) (lf 5167947789) (lf 8523833403) (lf 126456051843126)) (node (lf 56628540203047) (lf 122610110881943) (lf 3522861) (lf 16107823216)) (node (lf 11437260579666835947558) (lf 140202833862815) (lf 3506533) (lf 11437260579666835947558))) (node (node (lf 10403111059) (lf 55530505183301) (lf 69826572574827) (lf 126454038577176)) (node (lf 85835946946058649289785356) (lf 1958095) (lf 17114710238) (lf 16912957498)) (node (lf 58827831877675) (lf 119311307448473) (lf 3473729) (lf 126458199326806)) (node (lf 94905178124558541550600218) (lf 1013431976714764496) (lf 3441009) (lf 94905178124558541550600218))))) (node (node (node (node (lf 1597587) (lf 855786745484361882) (lf 6913040483) (lf 3359091)) (node (lf 46730922074131) (lf 117111747322053) (lf 69826438324271) (lf 10469343260)) (node (lf 2080595991) (lf 53331750395921) (lf 3195139) (lf 12885549120)) (node (lf 11068532859376786292748) (lf 8265118743802991411352) (lf 3260743) (lf 15033204832))) (node (node (lf 40133852274697) (lf 69823216705567) (lf 13208337187768711561254) (lf 3539327)) (node (lf 47832447000599) (lf 12101532530700077023240) (lf 13577312605488510795824) (lf 139648446742556)) (node (lf 18143888220177) (lf 6107603027) (lf 3326223) (lf 14362894422)) (node (lf 62126769446959) (lf 53332555816989) (lf 3424597) (lf 16913399920))) (node (node (lf 1302673) (lf 9371810785588751483038) (lf 16175145191) (lf 14227767303)) (node (lf 31337759285257) (lf 1925327) (lf 679987) (lf 102266795671606)) (node (lf 123708011454609) (lf 990910679573217476) (lf 3375389) (lf 126457259802696)) (node (lf 3959840787) (lf 1826911) (lf 3375457) (lf 3959840787))) (node (node (lf 14026940553) (lf 12953452704) (lf 1941613) (lf 100065759117336)) (node (lf 32437539397651) (lf 14832738501) (lf 2072796) (lf 105565599039546)) (node (lf 127005875364007) (lf 999917328870719638) (lf 3473719) (lf 17047347326)) (node (lf 105015642841239) (lf 1843297) (lf 3457383) (lf 105015642841239)))) (node (node (node (lf 9592613174099549683717) (lf 35738221912093) (lf 6913024035) (lf 3539315)) (node (lf 10268876947) (lf 56630687899719) (lf 140203907735783) (lf 10469531676)) (node (lf 10805829783) (lf 62128917192721) (lf 3350935) (lf 12885721152)) (node (lf 7449468967) (lf 1794139) (lf 3408201) (lf 16913268832))) (node (node (lf 13490135177) (lf 140200686117051) (lf 131407143297191) (lf 12214255623)) (node (lf 100615985504407) (lf 128107668906183) (lf 132507192107217) (lf 1597484)) (node (lf 53330676293661) (lf 14430150867) (lf 3277079) (lf 15436636262)) (node (lf 62126769446929) (lf 53332555702301) (lf 3359063) (lf 17047715966))) (node (node (lf 1433759) (lf 35738356228129) (lf 136905372803273) (lf 15033491552)) (node (lf 10330428896601853558792) (lf 1053962173398220994) (lf 16712007896) (lf 109963377180726)) (node (lf 8265006124671490523280) (lf 1761367) (lf 3440927) (lf 139651399532616)) (node (lf 12550856883) (lf 69825498701855) (lf 3490145) (lf 12550856883))) (node (node (lf 1204243) (lf 680003) (lf 62129722662957) (lf 109961363914776)) (node (lf 120409073885339) (lf 663631) (lf 69827243663455) (lf 116560715481146)) (node (lf 1908903) (lf 136904298930391) (lf 3391803) (lf 126458065109076)) (node (lf 104465887019158) (lf 1585320401457348640) (lf 3506539) (lf 104465887019158)))) (node (node (node (lf 319495) (lf 35738356244511) (lf 1603340847951945826) (lf 3219847)) (node (lf 14295441557) (lf 127008023060679) (lf 8855513644349823500462) (lf 116558702215196)) (node (lf 12819095707) (lf 132505178579089) (lf 3547567) (lf 16913006656)) (node (lf 12819226795) (lf 14967087323) (lf 3195211) (lf 2031716))) (node (node (lf 42334217805837) (lf 140200686117039) (lf 1071984270166769830) (lf 12886007872)) (node (lf 118209782145171) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 14362001452)) (node (lf 106113677910173) (lf 8043744303020015894674) (lf 3424537) (lf 2064451)) (node (lf 12953460881) (lf 139103053766813) (lf 3490135) (lf 12953460881))) (node (node (lf 1140957193) (lf 11806208975238779568160) (lf 1925227) (lf 16107233392)) (node (lf 119307280507017) (lf 7315529805) (lf 16712007896) (lf 117659958689846)) (node (lf 1368103) (lf 1540282755446358038) (lf 3260711) (lf 819279)) (node (lf 1499191) (lf 105785658223678075989245982) (lf 3391845) (lf 1499191))) (node (node (lf 10403094675) (lf 1728707) (lf 131957302051020) (lf 117657945423896)) (node (lf 1286173) (lf 1712335) (lf 1720444884026638398) (lf 126456320278586)) (node (lf 1400875) (lf 136904298930389) (lf 3375425) (lf 139652204838996)) (node (lf 35737953558553) (lf 123710025212065) (lf 3342703) (lf 35737953558553)))) (node (node (node (lf 1368199) (lf 69823350956079) (lf 1892455) (lf 3408255)) (node (lf 30238247673875) (lf 1646665) (lf 62129856946257) (lf 126454307012636)) (node (lf 14966841503) (lf 132506252353681) (lf 3162383) (lf 1597519)) (node (lf 16040583343) (lf 14967070875) (lf 3178833) (lf 16644882534))) (node (node (lf 647199) (lf 140200551866527) (lf 57731273498697) (lf 13422362631)) (node (lf 1253401) (lf 876623) (lf 1007699) (lf 16107044908)) (node (lf 106113677893777) (lf 1531274456545771540) (lf 3195163) (lf 116561655005256)) (node (lf 1466419) (lf 139103053717709) (lf 3244383) (lf 1466419))) (node (node (lf 5435957257) (lf 12953567408) (lf 15906726059) (lf 2064519)) (node (lf 972865490711134344) (lf 100344827939109294114897932) (lf 8255266875) (lf 131953610063926)) (node (lf 10847144907794593103878) (lf 122609976631495) (lf 3457327) (lf 2031695)) (node (lf 11437260579666835947542) (lf 140202699612375) (lf 3539301) (lf 11437260579666835947542))) (node (node (lf 14161207443) (lf 55531042054213) (lf 69826572574823) (lf 131951596797976)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 17114710206) (lf 139650460008506)) (node (lf 15704899755) (lf 136903762026649) (lf 3506497) (lf 131955757547606)) (node (lf 94905178124557991190806554) (lf 1013431976714764448) (lf 3457393) (lf 94905178124557991190806554))))) (node (node (node (node (lf 13020315782) (lf 35738222026797) (lf 7181475939) (lf 3391859)) (node (lf 15944596496389) (lf 112163609419970) (lf 69826438291503) (lf 100066027552796)) (node (lf 6375596055) (lf 62128917192777) (lf 3227907) (lf 116561118134336)) (node (lf 90673421238059478307651596) (lf 9150593986187843240088) (lf 3293511) (lf 126458870415456))) (node (node (lf 9740205138888510980100) (lf 106115691405495) (lf 13208364209916567142438) (lf 10201653272)) (node (lf 47832447049751) (lf 12101532530700077006856) (lf 13577312605488242360368) (lf 12214255660)) (node (lf 35736342732825) (lf 5704933395) (lf 3440913) (lf 15033983072)) (node (lf 35737416605713) (lf 51133398294557) (lf 3473749) (lf 139654083887216))) (node (node (lf 1433745) (lf 9371810785588483047582) (lf 136904835915977) (lf 14228185172)) (node (lf 31338296188937) (lf 1794243) (lf 1666398938913718322) (lf 105565330604086)) (node (lf 7084274890716363292816) (lf 990910679573217428) (lf 3391773) (lf 131954818023496)) (node (lf 1499315) (lf 69825498701915) (lf 3408225) (lf 1499315))) (node (node (lf 11879587985) (lf 1597507) (lf 62129722712165) (lf 102264782405656)) (node (lf 50031738724379) (lf 15906480325) (lf 16980476124) (lf 13087752250)) (node (lf 1035927981531652230) (lf 119311441764553) (lf 3506487) (lf 117661971955796)) (node (lf 105015642742935) (lf 53332690051153) (lf 3506535) (lf 105015642742935)))) (node (node (node (lf 1105927) (lf 1564735) (lf 15772475619) (lf 3252619)) (node (lf 10537312403) (lf 98530627489893313900199942) (lf 132507192058031) (lf 13087506460)) (node (lf 12819112095) (lf 101553901283135817486237712) (lf 3416479) (lf 126456722931776)) (node (lf 91277957943850287122169894) (lf 6376104027) (lf 3424585) (lf 139653010145376))) (node (node (lf 900803498022609030) (lf 106115691372719) (lf 1071984270166999238) (lf 12214919222)) (node (lf 118209782161559) (lf 8560262142083443769540) (lf 132507192107185) (lf 13422362668)) (node (lf 53328528744465) (lf 14295916691) (lf 3326231) (lf 16107724912)) (node (lf 12953460911) (lf 51132995575837) (lf 3408215) (lf 12953460911))) (node (node (lf 1695903) (lf 35737953509409) (lf 16712081641) (lf 819207)) (node (lf 10330428900450345598984) (lf 1679437) (lf 2040040) (lf 12214460470)) (node (lf 2886000675) (lf 52232641372183) (lf 3391779) (lf 14227767375)) (node (lf 12282388627) (lf 69825364451415) (lf 3514795) (lf 12282388627))) (node (node (lf 1812127763) (lf 811075) (lf 59930162339885) (lf 10201194520)) (node (lf 120409073868947) (lf 647239) (lf 1720444884832075870) (lf 117660227125306)) (node (lf 15637815463) (lf 136903762043081) (lf 3440955) (lf 131955623329876)) (node (lf 100617260679318) (lf 1585320401457250336) (lf 3539307) (lf 100617260679318)))) (node (node (node (lf 581639) (lf 69823350956091) (lf 1603338648727339076) (lf 3416479)) (node (lf 14295474325) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 117658213859356)) (node (lf 14966579355) (lf 132506252353737) (lf 3178761) (lf 139650862661696)) (node (lf 16040452267) (lf 14832853203) (lf 3244363) (lf 2064484))) (node (node (lf 9887797121270329483268) (lf 140200686117023) (lf 1071983720075411622) (lf 1597447)) (node (lf 6715326495144419672198) (lf 8560262142083443753096) (lf 1085498367650955440) (lf 15033172012)) (node (lf 106113677910169) (lf 1744981) (lf 3473689) (lf 2064579)) (node (lf 16174817457) (lf 139103322218709) (lf 3539287) (lf 16174817457))) (node (node (lf 5435957261) (lf 11806208975238779502624) (lf 109412288176133265261609002) (lf 2031623)) (node (lf 88520954912905) (lf 5436448781) (lf 8523833451) (lf 123157516910646)) (node (lf 56628003266595) (lf 1540278906820018198) (lf 3309863) (lf 1695844)) (node (lf 30239992635415) (lf 140202833862875) (lf 3424613) (lf 30239992635415))) (node (node (lf 12013707411) (lf 1859779) (lf 1957999) (lf 123155503644696)) (node (lf 51129237069837) (lf 1695943) (lf 14093884496544365527102) (lf 131953878499386)) (node (lf 32438747504683) (lf 123709622493337) (lf 3408193) (lf 123159664394326)) (node (lf 94905178124558541550665770) (lf 123710025179297) (lf 3375473) (lf 94905178124558541550665770)))) (node (node (node (lf 1630343) (lf 34638576148511) (lf 61029808136231) (lf 3441023)) (node (lf 47830433718291) (lf 44535120437257) (lf 13577312605488510992464) (lf 131951865233436)) (node (lf 18144022470681) (lf 8855446076609906966672) (lf 3211535) (lf 14227767363)) (node (lf 1450033) (lf 999920078253867162) (lf 3211601) (lf 16913317990))) (node (node (lf 647215) (lf 140200551833775) (lf 62129454243913) (lf 13422878792)) (node (lf 13745439023113) (lf 12175328519692063703106) (lf 1007667) (lf 2031660)) (node (lf 123708011454621) (lf 1531270608053633044) (lf 3244315) (lf 117661166649416)) (node (lf 3959873587) (lf 139103053717661) (lf 3277151) (lf 3959873587))) (node (node (lf 5436219409) (lf 12953567392) (lf 16040943843) (lf 17046757502)) (node (lf 972865490711117960) (lf 14027432133) (lf 8255135803) (lf 16644489270)) (node (lf 12282355879) (lf 999917878962176198) (lf 3359031) (lf 2031823)) (node (lf 11437233557518980268054) (lf 140202699579551) (lf 3359079) (lf 11437233557518980268054))) (node (node (lf 7748434236364146507923) (lf 55530236715013) (lf 62129856897071) (lf 16644243480)) (node (lf 85837127663781805736230924) (lf 53331750395977) (lf 17114579134) (lf 12885450816)) (node (lf 26941055131661) (lf 136904298930377) (lf 3522881) (lf 16644751446)) (node (lf 104466155454634) (lf 1013431976714698912) (lf 3482023) (lf 104466155454634))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x227a2cac2f30b29042e13788a4809f013c08542df90620b7a28bc0110a2d217e22888be829709cc0a54489837e217a0aec01502b90c3e176830e87ab0bcc24443d385e20f52149c2f107a5009e0088026802f005c1494291802e0a42147c017051d02a600980a883270bec0c9431f85f221aa17ac2f5063d02e600d80b88177006c05d40b7803602da24ac2fb0929059e00e816687c70be41f1433584ea0cd2143c271050d125e17d8496882309dc20843e185f20f8214dc27305350a5e139829689330bec24c429984e60a620cbc197118100be00c802e8203040443647ff88fa218a2ddc23304c5148e2918040857f0afc3ff85ba8a0b1414000482b878a140a2b8c5810ae115ae30d856a80cf019c41548dd816a07b22f8c3d9062e0dac1fd45258c3614922cac2bf0912165430a85f091b70e5427f41f3803600740f948d9891613f246bc2e105d212d21e7c3d1079e20022f9c047008a0922291c5f30a4523561cc820091a71bc437e83c90ddd0a26138828891a3110c24684b6919f0c8c19e48cd88ee13c2117c231045e0142465c1b51051232611f824100a1231e05780dc918b06d402848c386460d5a460c46102f922fe0dc802b02e522f601681729177026c1ab45198c1e146245cc43f051a22de1508351116b16b42c540d788e61382017c06301ae00ba3d7c44f09a91ce632f87390f5d22ce35288b1841a1b0a2ccc599057d1f2e44b87cb04a922be06787c504b522b61bf881091570cb41b3834691530c2415241e982d607a2453c32304fa0cfc2ec841285670e0c229802d05652296205840d0f6d228e0fa8211037e09443e58896914312f419e489f81420274284489d82aa07ba406c27d1019226e32f8739000d22661b684d0912f02940ee4895851a109229dc12907e114d630885348a2b145429d489386ea134228fc51f00812246146888f880a1082446c09703a5201609380891009222e0b188709113058c0f548878fea0fc2442c30707e1220e05a81ee8f7708243dd45978b2e0afa3ddc12704a9168e3dd85a2901b10142094605880a0c8c19f880d0b42186c302488184fa110420d487f8262032a43ec3ab10f121ee13e882490f309f41a0487786e6134243ac38109a121ce0db84b88a73173c29c487183de07ac04d820f019609443e2c7c50a6921be05781ee8b5b186c2d6486d80ea0e64079486b8222019c028468f815a0142314c68f0c52001a0d8c1b100a106ee22884b8836706ec0d9805090d30c6c028419380ce064c028486788fa0f2427a414d835a0c34254414b8536112c14b405b829601140a6405980b6016412c486586460d52431c4050845218626d81f68b4b18442d2485f8442077242ec47d093d216e14a836490b3165415f4857840e1bea42ac1c703a51b2e3658006847708ec11e805090a70f6427f482f845220ba420c3c909e5042e08582010406043c42048519036211a3f0c23903d919ae33586270fc22134427c08f03a52136313866b000d212e32687270f5d1c8639086470f5d212634786290f5d211e32c87330f5d211612f8807846a08dc02845df900e177a421c1b102e521060ca80508a8f185c2a347e78c4e19ac3f087e6880311941d084e0828f0fec2008111028d20fe17382e509c120f624684fc8b0b17cc2c2483b838e07ba41cc29506c520de132810f04b920d622984ce8287050c1c080dc906708cc27e483184e209cc159482f845601422ecc5d90bfe169a416c15f045e07c23f8c7f107d520ae0c8810f00a1152e28a854a905306bc02848278bf2175630b85d485bf0ad415982df05112096191833e8a7b14ac30a853c902f205c33148238aee156630b85588e371c6c31f87ae9037114c40d48218caa1cbc3d7481f8e0218d43d7481d839602340e9481b8706135240cc3f10fe31fc42d147d18fa2175240bc6ad0c561ebe00381cb0f5d20562a480fe90271f442a3450f8baa143c2fc84a886f30de4408c45309a9203e3908006901b0c8c263437b87060dec3b847518c8e1d4402845d78c22175a373c6e70c62001a2aac5f30aa9202e3f485c4822f045c079480986d21342403c61b0bed20160ee80cb0abf157c30d8530900711fc23c880180820afc28f87ff8c2a16523fec1eb03de046405c47fb8c7e1c6c00347f9877e13923fbc3ed0feb15f42e6c5cf0b991fce1be84d28fe3185c2e347ef865a0d8a3f6c7e90bed1f560e5809103a518663ea86188bc718442f145698a2a15a23f5c3ab025a0fb23f4c61b0c311f9e0e98091000d1f962f186110c3d1f8e0e381ec8fc3072c00347df8c3e158e30885628fbb071c0b181eb086610d4207819d092d1f6e1aa87d98c3e16c630885b08faf119427147d58c3615d23e9c32d06bd1eee30b85328a4b181426345178082009c28e86130a2d1436020850d0a4916a63dd833c8a2314442d447d18c2e15da3e7c37d09a11f3630d85de8f9715d43e4c61b0abd1f1e22784ce8f8b18442bc47c381fe03f401980e501c6142600080410a0a185428f45078002142428347c18bfe17623dfc5ab0f7b09442bfc5150afd1eee2bb87b98c2e168a3dbc001057e141c30785968f6b050413247b3863a06e425b42c9888a058c0b942198592001a053c0a7079608641aa84c503b90eb618183ad07e11ec637c86bf0f46081c10881a904a51ebe0e9808d000d) (q (ReplayFast.packedGroup 6 0x1b9448c86f10dde199c09888350dd2249437a843f060e11dc23e86fd09f60f141f785cb0aba1f5c25446ef924a1bd4379840509a220d4374843f12321bc418387cf06e61bb4377827d051a0c8c48e88b708ee0f1427d88d2924b1124267491d8bbe129a45cc4fb09fa0f1410783ef0fea0962422c3c509f51bae23684a08c631ee419e460f899e247431886ef0dd6138c23287c70dee133c21c89190de2114c37986e9080a0c1c14688450dfa13941d9860f08b213ec27e823707c1211623e885d0bbf177c21046eb8c6224643758829899e114c1c284d08dd718c437784d106fa1bb419183830dd2133c21c89190de2113c22486f30dee1bd4202827d060e0a3415088b90b160f1446987cd11fd1a2621085e70bc6164c30f835109df12f427746318c6221dc3334631899e10e448c86f10dd618c4227845308921bcc37b86e90dea202418384050dda09f449186891242138c23284130bae17ec42e86fd108a201c4144923860e2066044812907562062414c13510520972490c13d123f06d413249199232133a48dc19d0929246627184650872226437788930dda1bcc22486f512321014191891b04fa0e8420985d90675247622486f492370a34191840504fa229c20985d30bb616b42c8835706a20a8415183c505fa02fc1fd83810ccd168e2d180ca9233114c37446ad87560c1c09686ac8e030d5438080ca8c1f1bac1d9860e922f04a406549158b26179a489c3b709c9244622c84e28d5b0fc435684a885cb0d1c172828691ff23fc27d460f877a183a487c257095224362ae857a92171f240ed47d386d21f4a0cdc199033613f2482c1d101d608020d8c1b90361153e21c8089120a113c3d2845308921d2c3cf8797093a22643c0449d84fa101414688a7104a16842d387cd0a9e108424e82a0921308343604907838e07aa482c0890f1a04a41d5844f08a61e943a58797060e206640c8878920715442b2468f897e13c20b2c22f03d607b40b2868e91b308e446c49018a6a172247fc477084113be1e484ee91fb1e1c44c877a91f71a1447cc61305ed23de2a785a6823f038c08f80fc900712a4250830d0606200a3efc221037e190c3ef889691eb175c20d41078d3a023c2da41038206041c1f648f3811e170210fc1bf0142087a478c48b09f510262cb84090a0d23be0e5884c91db08842784485890a13c20fec47b09e10546292815103f909b60e585ce819b0334136880091d71d54394864f100123a619884ca91cf11e4210421f843e0772472c09b11390c5e18b83fe825704ac1f848e3841204b412a48e1811e213243fc87f037e1b2246fc3a307d923060098011019d22fe17682f3094d0b4e16982d10681229613a827709950b6619e82d9067d0e4e19280e7074e0e3c1c9489f871e0a4a136c26d04d20cfa1c7c325071e0cf243fc26d04de1492112c4db079a0892111c4db04461204278455589b608440df82550aea1f242b587e90912076c43081f910da13cc278809d014206340a7839101d205742aa854090db085c320486b840e1b02431c1d3011e17aa42cc47d09dd089611284f2909f1fb4250418782ea061a420c2170f75203e23b84fc819b004c00880cc8fb317542c6473790f209f42d387c1082d1cce2ee84168e5f136c10b88408e5b116424a472b83d607bc08c872780e602e2392c131024e1a62368c6d1000a173a38ec32310fe0d54380c5ad0a611b2e41384a08d5b1734300464781120eac19e464389b62102320c4db0c6d18ee27787d906a118e61d183a90b3118de23e84f08c571014212461b878e0f34400461788da220229bc54f0a6d18562f686138396213a308c3031001183e00286e68c1b0014314460b800a1792284c1770a1118260d484a88c0f181c34282070d11181e104820d0d5117fe249842e8bfb099c14d8508840b073411c82048bdf080407782c6809f012402740078caa001a2f6c64d0bdd17ae32e85ec8bcb19642f545cf8c5e1b2a2e1c6350bc91706323880e8b73192c2e745b58ca6170a2b9c6510b810bde31585b882970bdc0a542cd8c860b3214dc6410b69003e007857284e7007c13942678c72099a14cc2f705350a5e17b829685230bdc14c401785de005a147c2ef052109ae177828e802f09ac00b429184d60a42147c26b051d0b3631d82cc800b001416640078e5e001a2f7c727000d17b639b80068bd71ccc00345e58e02001a2e7c725000d170e39680068b831cac00345b98d5a001a2dac71d000d15ce31b8006858f0b1c003427384e6001a133c267000d09d613a800684e309c4003427784ee001a000c5730001150e2b985428a5f15cc297459b8b8617022c3c5c30b0d154e30785528b07183c2c145818c2a2162282c6150a09146e30a851a8083184c02040718b0201c2006c5810019156e2c0855a8a531844294458f8c22163a293c6170a4d144e30b85128adb185c2b645938b9e16d22c8c5cf0b25063e2ff818e82a717fc0a9455d8bfe17f22a8c5ff0bc9153e2ff85908727186c1c944c78c16131a2a6c60d098d14a630484c68a4f181c26344578bd6115a290c5ed08ad14762f78456872716e41c942dd8b360b720c7c55d031d054e2a881528a27153c0a941098a9a0422038c52900e10186293806080831474020450b8a420102006c5130019000628580008f87082c3e148318026) (ReplayFast.packedGroup 6 0x1782088c3570b26131a062c47902f6115a061c0c30ca21d5c3cb896d01861e5c492849b049e20d438681f50e4e1b62061c4d1099e10e4492824f106a044443588d112c6030c06382a70e1e1b1c14680a5023a1c2c1ba891104fa127446180c511690476387828d080a126c1f283850bbe047427d8477084217842ea870f118a1aaa08ec3c507c213bc08e880e854f249406180c7099e10e4268849b03ea1b6c4ab8405051a0fdc369837512360c1c2fd849b11062472063c70903ea1b52061c4d1099e10e424d836d06d20be41e289111236255418380c3018a031c3f8887881870c1c13e8811054e030c2c785c907d5246e36b81f50e15204613e8307102221e2488c6d303ea1c1a17cc4ff033b13ec0ce82f891a3249424d88350e4f071c393896111a20be427d48d189a2071c267835b02da07ba393c1c703a6071c49284d111a2090439381ef003a22940488079070a132c208845f08b613ec1f984e091a31f8c27f811b0e4d21ae08884cf124a134412788350e961e7c38a8965038e21ac0b681ea90d7083c11c85cb10d623444888780922b11b417d4911838e05b40f7890f816a17aa468c1c7087205b40f786c101360a340d4846d05f61e341ba8773101a230c403c5930bb50bee0988307121d0446267824f106a044411a823705f619743b0880712421a8c2a787730c9b1f542f542fb89a2133c21c892509360bec4b684e509c6010c31f86530742119417484750596116427d83c507e60f843268369060e1d4413e880d11ea176c2e4859107d6031c15348c588da1052338c42106b212a623b884487ef022424e411189360444127883507ee06bc12e43f7893624941fb84d1099e10e417d84ff09fa0f1423b84a90e961e7c370840509de1e041b483df0ee601442a781b50d46234413144ef851a029448a842089530bec4b643f78096197427e82f992221252088c233022205be00d801d03e1044611984d1095213fc17c84cf07ee0444468816f04c512a6119804d105a25840e784ff06b602e21fbc4d111320fdc026882d12c2073c05c43f7846613fc17c83f707b623142dd4111846612a427f82f9022112a6023804d035e13ba088c233099e13fc088816f836a05bc028811b03e104461198263022213fc49284d11066125416583e106b61f8a127c9250cf613443e3867d099e10e433c88350cda1a04338866909ca138c232824f0cee0fcc27f891b09f5093e20283e5060e093c406867310120ecc33a828d095211dc4b545fb88ee13f427d811d07c2177e16182cb076611d427044a98bbe127a127c3070bb6175c2e685fb0952127c1278477108a0fba338c6710c4e25b626887c71206138c272826504ba0ba41fc810f100e248423a82e9059611641e184fb10120f824b5c4fd09f604741f04969865e09d2172c2e50691259e00d801d03dd259637081f50e29258e38181f50d9925860af823f03d5121e04880068227058c0f7407b80f6044a10ec21d090e13c2318c12d075618c2477c8ef03a5257e3ea889a92bb2494083495b8ae6023c34d4959839208024abc6870c26173a4aac3a109c908160cb820485cf0b9c14447db8e1206a435a435586460f241aa847d02aa1f6a4a9c70703521aca4a8c70f03521aea433c70d03521ae21aac47d08460d542f1809b0c3e07b41078866910707d444147178e2e07d4371494f88c625360ca817c90cb16b4432494b88ba05f220ac40508761052318c63107d925263dc88ce85f70bec17c84fa89df05241314355879211f421185e70bc6164c30f84ef06a9078e0df822103c5108e202843b0845220e35381a90db9044e08980b88d270f5c27f4689839e220a306c6930c1918ee14683c90d1212ec260863a928f1d7c23984710c15251610581f888130cfc2608412880f101c2044943836a06bc1178051015a07c206bc3c101ad234609e88d08df3172c37c48d1826a0142434c8d1127a21a24a0c23304be09740888192927f0f6427d493d891a13ec08e84fc85fb0bf425b493b80560ac249cc32d06d20d1a49bc13104b5240e0da81af100e097c18f84fe83bf0294146893706ae131426081df1206109249bc5b70b6615a42a881df0986109249ac4c506ad202e279880b07d924ce19683690fa61fbc1b1811b068e0e541f14931814a0a34461492f8c3a1754209484f8c6e11f442747d988261f64150492d8f720cea213c47d084d24ae2a885a691ff0f1447f4111822213fa240c48108f6200245ac8b5054523de183843f10b9204647b82a68c6318c42e3436f86de2042213c6370fca109a2e5c5cb0df524a621f828d0549223e21d847d111d1ffe21d87fe912311f44484915922a0d621f7c30707dd0d8e1b1835f023601cc05b49278c6e12ec21049198fea0fba3edc1eb03de083c04d87db09e9234e22484d2894b096448684a4913b06f444e46ef89ae1bba3ebc32306a11bd615084210f9a162a1a2c32d06891bc623e863709ea135c30d46ef89b22002374c4c108411b9620784ca8d53073c1394611861a184220cc4c10831183e3e684208b97172c3e386f68b97183c37285cb03521aa22e5c8350dd2249437a843f12321bc4183860f0dca126c37986ef0cce04c42e584a70bf218042ea85cd07de0fc41e283a1124e13ac46988090dda1f5c40649278dfa13ec27f84e11237116448d45cb8c1e))) (q (ReplayFast.packedGroup 6 0x1f1c33588350cfa1984336812d075622142e387b910fa19e22ebc95900ea21322c6c47b0b2d0d16278834509e5134e27288f308d723541e143e785020d021f1c3a906060fc21a3c4810dde0d1c4c743b388fa1bc427a8347834a0f9c2524345879a1202197c0d709ca138c1da847112f10bd60e585ec856b11f43e687e9124d0a16142884a856725a41a342858b1a2604423837d08d61ebc269828501b702544b580db065e0b92142c37d005a114c15982b5050a0bd2143c4d306de1f4c3f7811b07c60b0c1d98287068910662eb85a508320cea40fc81d0bd516362c6872089a725d4269458d8b1a207a17ac2f5008e059c032499188da213a304c44108da0c1c304458d908e20741398991070616324c8c81d0ff61f1c17b85730a1e001a091c3cd0245017e099825900be0fc24c6c1a90feb22142fec7f504ad17d630985e48b2b0bcc17884f48a1f11b40d4850f0c2d14360e4898c87ab04b41068254860b17f41ea85950bea0c14286498b875604b440584bd13150a96220827d054a0a82377c4810dde13c24c7c4f509e61364240498d83a602342e748b5916a139202ec05d07e1262e26d86310b96020447049898392132a4c3c47702aa10d2362c21b042e1b124b5c02d003202544b54271810221ea06dc09501b6006c13a8271069124862278920930b139427188bf06c524860d88172848b11444c2401d80360074024804b02de15a412246bd8d7a1aea1a8c5ad12420d424c2c31b05691af635a86af0c761af246fc3c711bd260e294856e8a27101421e85128ffb0c8c13e87fd101924663e3876e898318ec3b743518fd216b43e68351097a13042798919084906460c88172843b13c410e84830c3526060e3896710aa023445245878b0e155a091c12307d9238e05585e4867f02342f240f988da185c2ee85db0afe156c2888257031203e419f461991c61864397497f81222292464c163119125f60a0813700a125ee1ee84fa92f300144264977800a15ca415c20f08ee20aa281c3e10a0525d6224845305211c5e38b88dd0bc925ce22a88008f671a4c2c444378f66209a0a5c437029610c2354c493081e10da2ccc3b507821b421b1c3b5078216221afc4c902c61aa4219406986be0d8c2cc83dd00d20d1a4b8c333099525be00285b892db0ef4272493f891a24fa3f0c1cd0fc1250e1dc83b10b110f7e41384ff09fa0f7c4a0c49100a120ce4a088329273114c3a6491982aa083c0f84903835224da465c13112320952160c2c111952326160894290d30b04481482f858221a20b2c2c102c906c616081b0800b0b04002422f858208ba033c2c100cd209e16088c884770b0411d41b3858206ca3f9c2c1105d1f7616087dc80a30b0402847618582235400282cd11490ef61d98069877a1622032c06500d205ca29ec06f01d214f4054475b8f521e341b687808b671e0449c87728ad307340f744c38f3a113c3cd449f926216dc2d985690aa2225c261842088d711243f944678182209c24f42c18ec20b0427142c5835a0694233846b0c3504ae186812a85831d6c24d82c5058211d24b5c96905c92596202843b0825258e14683508a5f14bc31c494d88ca0612496c323079218c2495c1c91119248604d8358923702ac0f748e7837e239a3afc5d501811d6e3ad87c70ebd143e22083070a1d1c9e3c887270f09245e1bf836d018d1b2e365841492230fcc27d48f389c60ba427248e78442076a470c1c903a51b2e23e86ca91a30eec27248c5891612d245fc45d03fd08a61148200916b138c06b83b508e21b4244ac47109c514b6291852d015122463cc821b0db1220e30985ea8abf083c27f40cf819e157c0f04881865a0d8c172487987661382401c02901b115560fa8554825f009409740ef800603ba308c8bf1005178613485e089030bcc24045fd85da18421e7c2f1079d0e4e26f8392801f003c2fe461b85e2186a1fbc43b07ed127621f849c901b10ec44840c1887a2032027c0bd01810116022804e8c17025c47945ff812623822ccc40f0bfd16263af860a8297007c0a54299803e0a62148c01f052100061928327000216242cc826b11cd153644b85690a9921ae1d0833a90231014191828d04fa10943fec92b067d1636229802d05bd14de2e98416854b24b42c6412f861204bc1528537019d1f1605289168ecb1f1406540bb808a00a405d80dc8eaf1d94002889a8e4f1d0c31d87788bdf184c44d41d18ee20cb43bf40ef81de074416585ef129a080a114c203045205f2374c5ad0f9a1ba41ab4717839e1792156c27d067d0a9e1b282ad06c10a5e2f1861f0c81093e4b387fc818f007c14b40c18f8e030c41a89630e2e1d5c49282a7049e030448d83070c76031c40489111032255c39381f50c26170a060c43f1132031c448828d0182224c48840c184fa030231dc43f08fa18ea407c08910f91fc62ec88808eaf1b740fa87108e4f1a1c0fa868a8c5710f4315470f8822132a385c11504891aae19980b506c917ee21e84051129178613d827f0f6d177e202843d04fa24c440384168a2709f420b44c7851a09f421e84050182109222bc1ef023207aa060c5e10bce1ee42c988250182230a127c70d03ea1b62061c7c7018619543ad87a512da030c3d28925049e20d438881f50e4e1b72153c70f03ea1b6a08ec1bf080a05640bc84250a26) (q (ReplayFast.packedGroup 6 0x7dc0a7815c86130044184830f053e0d421eac83f05110ece25b84b908e212621a8c309009a07d436f81c70f460d441d1c79d02c60ce40e943518d7e06a43ca846d068f10ec3654345853e1e8a006c033004600343994339838e07bc03985e4861f1ea4184c24b009a013c0e381d30496013402780bd0022226426781c705a305b439542c7928e162415ac3b909c10a7e27283b1128e138a0fdc7c70cf9013602681fb108e004402681fb0702234a0fdc9250cfd013602681fb108d09a61c987b683f707ec0264267903a15ca0c8c25b08da1d7c2fc404d809a004433d867f09a220d433687c70cfa10fc1b68675051a0ad42e981910cc5096e0d486ea844b12ec3e6822506a1091e3e684050c562274292422589da10820fdc87500210666191896282fb06a40cc40f38892234c48b87dc813301cc04c40799312238403c8274812710f4408404d84360134362850d0cc9013610b820f03f62074373881d02de071c0e9809304320b1c4ac81ff01e601340be41fb8cce175c470419988da1b2a0c8c6170cf100462758337049603a4008878c82a704c404483ab02a5061610d86e081d313ac125833700220614074418d8392218a0c2c8350f8e1d2c3d287970a1e1b02009c0130a5905462ff8854820f0ccc05a836081d300443d440c9838e243c0f640598a8e14ca008c6ef00220164064812701d21f1c49287890d6e1e1c0d4820d04ae15d42bb87e90ab2190408385ca8247029402e41158526166c2ab4107839223842f680750f0a080c2368175030503a6107821b042e1b5c067c5cb00bf071c02f89588193004403fc6150d3101763b2825880b300443c54041838e179438b80b506661a2403f81990e15004637782850082004402788550102016407a809900e61f8c107898b078a0bc41e383c900ba172c07480c90f8e20d449280cf0ef9032610484db02620eac09181a9131a095c2ba85770af215f43f485470f7214d42e6822301fe0d041f18033006209a41a2851700260322074c835124a1ad4067c2910d55017642a80730fc6071c0f7819900f201d4101829f13110166027885511f601642e582d3040e085c0278855026206a412b85750fd221b44ae405990aa0b4c47081c9003a20d4452895b011e143c348401180821bbc02c8011041e086c10b805d0b95017e42a807505a101760e4895911c201d416885ce802304c4008808907560f5402e80ce802304c400885cb09b6081c12a85750aee15e42be856b0fd21ee429a85cd0b2a089432188df00be075442a8081019614f40fc81fb098a07140bd8267067a14bc054405f8262081c12a857d0b9a237c2bc85351182136c2ba87e909e2190c11285950ad61f240838151037e1224473886103f206340bd805f013a03a406885410a86148c02e8025022a18e202fc131040e09542ba856b020e05440df886102f61f24473814f09b61fa4278818d03f215f42e688df0af214d44608643044a1654045808501d2017c29f854107e2141c2918309022b1c8c1b78718820f04c4103855512ad004647082d311c2020408381d5039204c40d482590aee15e42bd85590a6a157406880210022118c02a83a104b6139c232814d030a10e40ba8203022a091c0cc8190802304c404085790a6a032c050857d0b9a0f8c46f85750fd2165400880cf0742139c2328267068d041e470810705a71f1c2428006820f238404081c9026206a412c85770af2156429a80d10196026c1698463061a01541d084e708ca12940c2847d02ea080c03a81070b9e058c2b442d3826202042bc85350196026c2be85cd07c623042ba87e90b2a072406783a109ce11941338957076607bc0b18106819f15f42e681310246033a0a8c6dd116a1a1a02cc04100b2083c10d82170b9607244ac815100ea1a9c168c01d1149054642a86a680bf15ac1d183a90756020404580850672215443f86390b2e141c2a181c301d2054202cc6ef0082017c02c42678d1a023c133405f875623ea02cc13105a20c3c02e805905a6017a02ec5790afa14d42e6805d01a1118e0d6830d110e0962168c2d10b9604c4231884111f51216047869e88c7136c40583cd0afa1734067830f81020b560e981cb05ed0b4e48080d082470f34091880b0b8e1ee445042d18392074c17b807500f22564101894f13110a7e231817c819f0fc446f85750aee15e43f487b90a6a0a7a008c01300220054067429f91821654068834111420b4c134829e84b707240ff84e702ea2532020c041043b085c10786f912b2238403a85e482a7083412d881301f9010637781310bea1d7439886570d4202241d582d503ea1b7c2f286bf00da08343ca892d0efe1a240aa81630f3a101402086250c3a188c310857f0a961ee42e6825701fe0cf409181a1034e00cc0bf84c50a3e054c2824041841a0eac02082570aee15f42a387b90b9a03fc1a088a10fd60b6c018821c808308341d581a7008217442e3854b0f7203fc1a088a105b608744054041834e06a410683ab11be1fac09183f1078a1aac148829d008200d4168881485ab17d435083ab0dde022432b87310eba04c435f820d07aa15d42bb85790afa1fa42a387b90a6a173407f83411142034446f812307e20b6c018829f853e0d1402042d185a20b5420c4041861e167c2ce85810082135c24246ef850a19dc33f88ef0102) (ReplayFast.packedGroup 6 0x1d0439781310c4a15fc35782070352095a00bc893018e092c142804f030a107403f809d05a2005c3bc409d8262092c02789570aaa1f7c1038697012e0b5200bc3070262136c16882090f761d4c39186490daa232c2ba857d013a0f1c3f485cd002e13c41d685830b1901fe224824b009e1ddc36b816f0aea1eec03f4285818e13ac0c284490fb9061626d8727030a1104103846d0352264417d878684b3224c275824b039224ac12c87d5009e17b42dc862905ee1fec1e48307041a232a045c0cf010a0a143e382bf06721be426d808b0ed6191438f87690ede04c416289250ed9053e30985c0813b06fc220830709b61eec10485750af2232c3e4856b0fd2163c1e388e70912218427882a1013a053c23d85e0858b1104183847d0c6e188c31085cd0aba0fbc47b82c5094d0ce612588e101161dac3b4876f0d66182c220895308da1a5410682fa850b033c0c38899124a0a1404587670ed61db418486f909b60fc448c43098392238427288f309c617041d88075000a080e22e8202857f1cf4020874685671df43c482d10fbe1a7c36e81c711190a16045873c84b3215400e897e830b1af435b40cf819e06120c3c1870f5108963ea85e4843f1c5c3bf421d8816108210dc1cd1119070605287c90b5a070210bc24b009d061e3268186838324d444b41ad8faa18a20cac3691101061e045877282df02943e48217130e0782042c085049605bc0c387710cb2025414283770f520edc159418782de1f3c0c34185873206120c3c0850e4205be04284eb0ce619fc1bc866d0d021f1c449867d124a19dc143867b0c7619d208ac0ab0b7103ee0e3811281d701041a24085811601043d18011053e1ea202ec10500de004a026c1ed02de02d4452404181160c3c0ca841d01d60d34020808b0dbe00441f2821b009a07d402e86f9037e136c3dd82090aea1f242b587e9043e07e411184f301ce04540c3405d809a049c020808b0dbe086c0fa80f304b215d43f48795044a138c04584650d7e0134020808b0dbe07d40938089043609642bc853501a215dc2ea87b90ab2151c02e80a1044a0724075834d00220f943ae87310cae083407d8031006a00cc4c7838f113e0214013c5bd0a32009a0cac225011600440ca86a107761e7427386bf035211941a38794832b010404580eb069a1b7c3ce875d0e6203cc0ca41a583ea20120cac04d0112049c23e801107ca086c0fa805d04b202842ba85770fd21ee431b84f5097a135c26c889f05b20afa075c04101161b7c008804d03ea1d7432b822509361dfc052821d083a069435083bb01d61be424487c90aea1ec2075c6a10392139c2f280eb120a080c0ca894a834b01340528323043607d4093808900ba048c38081ad034a14c41e881c0843b022c3bf82250082022c36f8011009a07d4052821b0f3a11f410b853102461a841dd85d309ce119420a8794842f1f243f4868f112d0106026808b0bea1a84093821d0d7e06a4275824b0612004410b82590efe15d43f4834f02c60ce44708040869f1e7423e84f5078a1794355810706d60a4210bc04d0116087435f81a9038e049c044820d00ba09642ba87cd0fd2085c445879c842f11f427a834f111e1e52067c4eb0496083c10b80ce8733083c10d839888c7058c34485e4881308241d5812d0fe90c3e2fa86a0830f06fc26d830f11cd03ee07f80fb07420384273820308ca061a203c8470cfd00061918000801b021c00641338266118a062c4690189003613f800c860b0bcc1824351887e119a143c369050d09be1378406818b137406242d1842e1862122c02b048905060a0880284db071c1364271867e2152112c08b0f51048e0938089019503e631b8405125d03ce0d486be8117022c492879101e61f1c3c940f388fa022c008830909d6226445687790e860a3421f88750cf2089436c8891093d022e00880f30116048c3e380f8848f049c04485a310f5048e49288ad0e8903e600880f902450176093808900b903e605e8011124a22643cd82250db6086c44c89250ef60c8c13e824b11a21a744a880f90d75089626781c705a2074a091c92510ea19ea07cc20d01f1022e0458122832314cc3dc8955119d022e3e3808a82fb16e423883b10009022e008889906120044045817d032222b43668747043611f421d8247097e225c112856484b7116c2084247843613c431082258aba096c3574191915a1cfa0bec08b0322177c36e895701121ff2045c011115a133c21c808b0e8e05f4357408b899e10e40c8828d0116136c11285cb0b4209c4470408b864609f4202808b0a6d06463be847d0321048e09180108323064435a41238f8e22b443a866d0cfa11f40c8866281e71f1c079408b851a16b445d8246810b09f4220840908260214045840681e71e9424283090022048c3cb85cb042e136c184801107ca13ac24c879f089203cc46986e1122e1d6c0df832306a2225a24cc5cb08fa21b421d86210aba096c360412389320f94275818d0d821e7c35181a901e6234c09380890dc2048c3ad4499915a1262091c21b0245121600888ad090a234c3d2879f09331d2c3cb847d0d82064621f8190890b0e0434043f18c6e1f9440643998d8a07244ac81ff09ca138c479839908ba1b421f1c3b10c190d462a685630806187c466842e8383142c3e48553112e07840e0815c861f)))) (q (q (ReplayFast.packedGroup 6 0xc3a0c5c239039a065a03dc23900f503b61d483e681af11dc45c407f831601fc02687250d4203b419b87c7099e09542be85cd0d3e1a6427288f307420f0c44283950d22111c17c407f831603b41bb80d7009a185426789250c26114c17c80070ff60f1403f41f38c2615ca06bc4e5074201343c580d7026209542be85cd108a0fb20c5c0ed009a234435087c70d3e1a14268837f0d2206a4492869b03161a720f5c0250046033a0f0c74b0c121e5a0c5c46d01821f4412940ed91061a8a063c1c712cd026618b838907f9017e0c581e0809b013400880c7116203b2026c04d0022031c107820500be09640e38925106a07ac3d0874d02aa131c3cc405f81da03d400880c70f5a083c19b80bd00be1e3c0f9809880bf03b407a80c7041e004419b80bd00be026637e82110dc61f8c04c885480bf03b40268011018e083c125895900be038437180a500b103b606380110d4a0824026834d0f5a0cdc10788d109ca23cc07683b50dfa1d5c108845b0dc6071c26586130669082600880c70f5a197c27383c1076a1d5c3098218840b031c00887aa82a70c842d440fd824e022407e405d8112145402e80d0809b031c008820f02a601343c1405d8112049c28a854b024603f407f805500b9054e00880c70dc6084437e87ad041e0cdc10280ed8392256426980ed11e6054c27142058022031c37182110dfa1eb410781f38392139447984e30762054e45f875680f713f43f0807b0409031e05e80c701f2096412681f5041e0afc0e381ed013602f444480b9043e0d6c27f85c5078a219205cc1530f1613fc27e83db017201f414f84ca81f3030c3d440c7818e08240e481c703e608240e381c9050a083c37c821101f1084e1a2878a8413083c0cb828483e71be410482110d0d03e607c84fc8193242435140c78192031c14241dd88a60e120cdc39b0995065e27e84e511b605f647984e308b205f20a3c3b109c9031e063820f057e0c8c27f84fd078a035c350812701121f8c04d8700822f23cc27184590b11035e27284e308b20d8a02cc1310112048c02c834e818f031c06b8323041e092c27f84fd022e065c37c8213042a0844364862d01f21a1c09381230a661ee432386d70d26051a0cbc1c912b207fc1ce88f308c205f616682fa822f083c36f82110df207244ac8985073a045a063c323041e029427e84ff078a03e4343817d018e1b5a0bec0a50dbe083c27e84ff01ae1a4c0be41478d4e03e434380890d9e151c0a383a1077203fc07e86d1006200d40738972828f03e42708459028e1b420bec17d08b213841f984d082fb03e412586d1077213840a3c6d905c624943438089093602f436d8495093a011c366837f028d045e4ac81ff022e23cc230800481f3139427184590b31035e10780f90fc6026c06b82bf0f45035e0e381f306460d3419b80bd0336035c27f86a1078a0b1207cc17d041e03e40cb872503ba1e2434f84ff01120f1438e41dd8646083c27f83c50e0202240ee4197841e0ddc36e82110df207240cb437789ca138c1da834b8f8e251a07cc20f064613fc46883c501f20b1609380890e0105f6052817c850b0a143d4820f057d0a1637082110df60724107819682a7214c36b82850f1503260a98211041e032436a877f057f071c16242b588e60ad20cdc4fd09fe066c26884cf07e612ac27040c98192054c1078211057d035e06b84e509fa236c24582fb800a229215fc85305f60afc14280f30f1624dc2bc853506950d6e27f83c512aa0fb21a5c1c703da026c2fa81230d410afe42986d7026213fc4aa83c507da17442bf82be85f705f4142871682fb0a8436f40c982a60844107878101921b820a9c6f902fa054c107834a82a70bec3c681c9041e0804070818d0d461b040d4815285f7083c42981c90f0223cc27184e503fe117417d434f875603f20bec20f02fa1e9437b834b839207fc27e88f309ca11843b0417d8f8e083c0be86f9041e0cdc0e483390f5213944c2846a867323cc3d4417d90a61e043be88f309c605f427242fb876225ba16ac0090a2d0b4639886570eba16241678800858b07ac0b684ce857f240c35342b389fe13f41ed894085431f1c36e42878fc6071c444828700fa02c426584110596117c281429f88be10420cdc1c703d61f8c27f84fd099e13440cd811b08560e141f0844d05961252143c1c703e62292026c1c700990a163f184ff06b613420b7c19f02dd045e1ce8116832f13f40cb81fe84b307d410b86de83bb1f1c35041c38d86030c35f4187810221520c2c1c302f221820b7c02b00d503e607c869e820f215c36040f989c623cc272847107c503ae34487fa81d3000c42640cf83b607740ad81591061010606786a0802f041c2f240118022005c1124011802e1dc400880170ee2005c02087a3053e061a067c20d0d7d031e0448630813b24dc4118182802f20d400b408b887603e2009c013015205dc29581f70386141200bc01701161e2c07480848117022c00b82248117061c00b80eb0ee10216112877080ff0c1c46540178116061c2758893050e1f1c00b401d91c20d0c2724017810a022c44980cf09d6092c00b87470efa1e4c3c483c9026201fc37c84db05661cbc40582170c3a0e8400e85d5090e25a41a58279124a1e6c202843d082d01fe24388e0802f022c44980cf010a096437c80170e7e) (q (ReplayFast.packedGroup 6 0x214a010c7c70011005e02681bf014a0692005c00900fe153c2674009801209640e3865900fe0224093804d066e02f4013878b0756002c0b188890226115c11c88270df2005c3d180f304ae10242bb87490f7200ac225834100ca09e42f282b7016a0e1a00bc48d088a06c403284b6801701fc00480270f160eac12c8127009a004405e80210386002c3d182f903520f142fe83ec80171e740e3865901120cdc05e800b08ca11c44a38795080a005c4138035070e1dfc14c82450e9210f44534035838e082200bc4ff04b6066a005c79d0f16196407a8337017a138401a8241104e06c400584fb08ee1e5420280370e92005c21e880f0efe1684146860e806f0c6c0dd40178716005a01ac1c711b607b427f811b0e2e0f82013c00904b2071c32c807f0112049c0268011017a009c3d1803502c622240898239104e026c37c805301f203cc0e180371286138423284630efe093c03e84cb0f2a11d420182c30626015403183ff09f20c8c04484fb086a0f1414583530b5e1ee446783a70071015621c844b114e1d2201cc5b70b62156c0c4818301ee05ec0bb810905a100de249840f0dca1aa427d835d029500d600480270f460f9412c81c712c219640fa807f01120cdc05e879d01f200dc41380350e5a13ec1ec83d70efe0a643ca825b093a132c3a48335063200ac03e83d503de05b415840358012096432c80bd03ea0f9403f81c7004e03e40088037104e014c11c86f903861e8c079879d0e621d7432b808909c20e841dc83b10b12115401c8089024e01342d585a70a9603f407f811f01ca039c019803510021edc23f815680730ec41dc85890742233c19e877f06420f64265845f09f500de0e380b903d9009e0048259038e1964013848d1112111421b40278012196412c807f01ea00841098099063a06e44a388c5058d008600480bd01f1004e2028736801713e41ca88d70785002603f8067024e01343c587a90012002c24d82550af215f429a85cd02461fac0e3809b078a044c17c400b801201fc033878b0cb2049c3d1800b107a123449e823f09f60f140d8848d0756196441787490f2a203c2d285c9088a0bf41f5400b80fe019c3c583ab0112049c026800b0efe03c43d1879d00161dfc009800900fe019c3c58659049603d405e805b004e23c427f84fb0472209c23b86f9004216240e383970e1d009e1ca83e10482046c3f1401380fe019c3d4878b07561d74044812709c211943ca86bf119e06840d385ab0b4e14542a587c10246034407f80c101460b52005c7a30012075403f80670f160eac398875d0cb2195c0448127009a0d341ef8053004e09442ba85770af215ac2a387b90a6a0d3c07f88a10682048c070810500de0b6c00580a90a56146c01b80130df208e44ac402780fe03d403387a900121e8c272865907be0d340ea878b07561d7412580bd00b6049c01384fb00aa11cc25686bf0f2a068402e85ab101e00e43a44055801201fc03387a909fe08e437c84fb08ee23c40cf80f509ca19641ef80530f3a1e2c1d587310eba195c12580bd00b602240938337004216241c6833100d6026c0f2812300b223a4299853901c6100c2a387b901fe22841a082db00a901ae1b0836503220e2c15484b88043067c02983ab0e621d7432b8089024e0b3c17082eb00d6008406885330a72151c3dc834f01fe047c450834101ce0394005810b00ab1afc0d0818102fe14844004027833e01fc03387a3001203d419b83dd0786235c27c8716801301fc03387a90f160eac0448127009a00440a3834d00aa1e8c09982550aee15e42be85470a6a17341a780ff0246034444283ed020600241c8802707a5015603f80670f52051c32c80f5066e139402a848d127a25ec1e181b111ad015636f807f00ce1e2c1d587310eba0224093804d0f3a03bc12885750aee15e43e485470f7214d407f80d10012015406784c50c8d03be03f80670f52051c3ce811711e20ce42c4833109f6124423b84ff0dbe1e2c1d587310eba195c0448127009a092c0cf80ef0df2090c08c836503220d841458291055212e423286bf0f2a06840d3840502a615842b285470aa21f0c0ac842882a706fc04481db019e056414187c308321522077c07f00ce1ea40a3811711e20ce42c4833109f613fc12580f50cb202f402d823b047a054c25680ef016e0d941488039807205ba0a9c4e30f51045e03f8067078a1e2c1d581270fee049c026825480cf01fc08b8205009a049c0a986bf035209442bc853500ce048a0abc17702ae063a0a9c07f040a0224093804d02a61dfc10a83a101e603c210ac7a909c211943ce807f040a049c02687950d7e06a412881738aee175420a415380fe045c10287a909360224093804d07b2214c27d823f092a116422f84e107421afc0d481c704a2054c26540fb88b211d2033c09b01f5018e033806302e5084e41382b281e309444a48576813303c414c8659066e02f41d883d70d26138404c84fb104e12ac256806307f60e241ea82b081e30ad410983d910a623c412082c7076203c2109c8d904721eca104c41111d103c6198893f07b217c41cf82910d5603c20c8c365054e0a4208bc07f0f52045c0a3c0890dbe1dfc05281910245045e3d483d909f6051c08b41eb8f9214540f5420587ca084c3d441eb83d603420e6c033019d01fe03f80bd0186) (ReplayFast.packedGroup 6 0x244c32e40c9851e161c0ae40c7916e12a437a40a98c5e09b44b3409d805a02bc04e882d12f902864be80d3105902761b888c6806b1e4404e879d0d7602843c388fd018e1e6c44984d10eda0dfc3a280a90d3a022401a8616814302843cd80c78f8e1e72050c6bb08da1e7404e80a10eda02a434e80c7106a1d12063c7f1101d02e60e488e10456040410182288153184c2da40a7875614ea051c26504be08c4160409d813a19ea050c7d50b69027640e85b48133030c005408780c61c4a03fc44506be222203ec4db03f2218407180e50a1101ee1be80da80df11bc0c482db083501ae26d88ec80d30f2c07183590b620422033c8350e05019605285ad03821ba4415835880c71f1c388405f80ea080202dc4790439015616182cb08e900e604885c2806b176443d40218faa0bda00ec1cf11b9002e010804d001600744928035099e224c0e380c712d205b4265845704b6104443c845f07c213ea010c04d1012002e004800b009a007449280210ece1db434a81270d66083405e876b080a20a42678919115a10e40d4873d051a071c15f820f04a215d42d687cd0bf610840aa847703de13ec04d83c506b1008600580090d2a1acc106804d001200e448c401d801600d402f802100b6049c0318067124a133c449801d09a20de421c80550d4e1b3436a86db0dae1b640d48405051a0c1c06b891c80ab181c37c8211037e01543e586b480ab1be41088607001206a4032873f00aa24543bc406780c6049c004824b017a1b4c4a9876700ca133c268830903b9018e00480bd00c61acc106803980120dbc39e88990ed600e43b4405b804200d402f800b001202f434a86850d0e016c0d4813100c61a5c032801d803a1342032c6f90c0e228a031c36f00c5008601a802100bd018e1b484cd12ea0652010c00905421f1c49284cf09a21dbc32a84c30872114c1b48793005610143a3877d0df20084052828d037e225c2b285670aa2164c338405f806a002c35f86a100c60834032878b120615ec2ae85790a6a15dc2ac85750b5a1f240d481270dbe1d74033877f014a1f1445180a7115e021c37c81c90f2a11b4304809d031205d401881ff0a2e083c02f40678dbe01943c5806b041a240c2bd855d0aee17540048771017a0cb43ca846d0c121d241b380690f3a10ec03d806700dd01a61b3832d052a01a2037c20d120615e429a806e80cf00243b8820d120615ec2ae86090e920d9c236832d0aee151c2ba87cd0f9206a409387310eba195c04d80a10fde20e4145879d087610143088425029a0e94033406b841a240c2bc85350352049c035877f0f8a228c04088e10df101ae21c820d120615f42e6857b0aba15e429a85770baa06a409380090ee21cc432b832d0f2a11b4304874908960d9c3ce806b00de01ee040834904f2106a037c127019501ae1968439013602840c88611078a0e941f6406783b2075c0e680fe80cb0024489877080c700243b887a300bb22544b6403580161ea402c80350d461b0410689030af61574004877306f2078202dc69511261a6202cc7a90f8e1e9202ac76906d21dda020c4fd002e13fa005c0090082002c360403992062434304400b809a002c02987c7007204c444983790436031c04b896905ca041c1b48287041e09542bd855d03c21e92029c0090ee50136004808480170024005804189ca0efc0a7400b8dc21ea401c86c10012002c0988773031a025c3e386f9020e0de43d2874b0352263445183a10b65002e108800b0df100e63d480358f1a002444987728043083c2af84fd002f0f1423b84ee80170724309888d0b810026005800900220084459400b8016005c0108035106a0cdc05e84e309ca23cc3e384d108ea0e1422c8910806b002430384e309ca23cc19b89250392226412d88e90785008600b88350016002400b88d101ea008447d82070df1008607a81f30c2a07240e9861311f60b4c28787fa802f00242fa8040801700240838009031a0322004c01100121eac3e388350f4e1d342f786c30d4a24940d480890f4210fc3cc846d093a1ab43c188990f1d002605e8009018600240058017066e02f4414401780122494010800b00fe049c02680170f0e1e7c1d582f9078a009a00bc0210016002403f8127009a0dbc267854f05f20f1400b83ab004f1fdc12a40178e821e143c486b70352005a005c009124a002c00481c712ce133c21c84d106fe226403f80bd0042009c15f807b104e1be40298323038e0224093804d006a00e43a2873b0d5e1d0c0d4825110e215d42bb857902aa1f343dc853508460b641c9812308f211fc05180cc80730224093804d049600e424e887b12a21efa01cc3230112049c026824b0c9e1ca443387910eaa0944438828d0aea15dc2bc81550b5a1f343dc8535084a230c068840d0816027c01182d904d100d604487470f361e4c12388e50125009e010800909a20dfc44c807f024e01343be873f0ef6092c3bc86b50fb6005e23682510fa20302005c009124a0024456800900160084013807f011200d400b86db05421b3424e86d8802f029400b81230b9614c401585ad0ca624c431f40358012133c21c807f0112049c02686d50ea6192c391877d0e7e1dec3bc840504fa00ac37c81bf006a0e841a085a103d616aa01ac24b09c2119420987db0f7a1772015c07904b6138a013c3d9033a))) (q (q (ReplayFast.packedGroup 6 0x1ce434185ef0d4a02244aa8340811b046c421407f811a02ac09b4057846202c40f8403b8ee21f1c0f087070076076c376403b80ae078438387710ede00ec3b5405783c21c1c3b98771029e1dd40e784d109ca01fc0ca82648077048c21d86b308da015c0cf825d041e00ec0378307030500ee02b819f04ba083c35981ab029e1a54091843b08da191438f803f00061d9c36981bf0312174c20d81e90e7a09fc406803b0ae217a20c4c7cd101a060e41a873c80df21743f6864080af136c091847d0d66053c34a820b087611b4322871f00ae128c2fb86030bf21fa42ad85d503060624037817b02ee00c40f54057824611f421d86b308da015c30184a083d3114c0b184d480af136c091847d0d66053c34a820b08da191438f855b030606240bd817705ae015c0f487e903d707ac30d885883d7191438f803f03aa1d9c10783cf09ed07a623e843b08da17dc25041e18ee200443ba81e1013219ca0f0c76b0ee200443ba876f0d6613440b7837b0e7a182418386010b9a1dcc27284e311e60e8423a83e908b221120eec609121a095a0edc0450ee6076627180b909c901160e4825d04be011405440038096004c00141d781ca039c0dd41d584ba097c09c80a8839f1dcc0e6c4e509c623cc0e1c475059606820e0c16509a105862c285be80470a3418385910b2624a41ab835900460cac1e5850702c104360b784d0807700ec0864019807600620ddc03b0f6d06ce01d826e800300ec00041b180761bc20d7c03b1001058601d850a82af06dc12e404189c6097412f81b7035e01040a98500807700ec0b0403f82ce134201ec18d09d100ee01e866f036200ec17982ed0eba1f1c1b788090eb21cec3aa874f06a2206423688fa807b207414d403b8ea606c40b0803b0eaa10140ab85e70b2600f43a787cd0bee00fc0d987590eba0bc417984530e7618ec3b187cf0d6219bc30484ef0e0a031c36741b38eba113c01fc4cf0eb900f617882ef0fad00ee3ae803b0f8e1d6201dc1b1057a0aec15c803f007a00ec21d88ea82c31d740d882bd05760ae401f803d007613440b181650e761d3c0b088ea8363048c3ae417582ea1392086c20b021900ae015812282bb11440ae4099817a02620d3c3e5071506961f2838682930f940a441a187ca0f0a0cec3e5070905161f283e08027051400941398272004a0cdc3b1002506561fc801283270dac009419187ea004a0c7c3db002506361dc801283030eec009417f87e6004a0bac3b7002505be1c0801282cf0db4009416586ea004a09fc13f002503ce08980f282c70dfc009416185e60bbc1768405087a09f437a415d836e22f20abc2ef05e61082097c12f01ad05060e7891a826f071c41681410196012c0f480d8806b042442f804b0069004e425878b09a21e2c41a80128233138c47984748027185434c867702321da4044813707421e2c3a084cf087204140098784823304dc1a18118826f13943c64133826e010a08cc2f503a504360c28018816f02dc08c810d04c104be01a80290095047e14688c3100e0302069c0251151001e309800681471f5400340038006028a04ec0030139028600180a08057000c0154079800601e2068c00312d1033e0018920819b000c09940cb800625f2063c003106502a600182c080ff000c434407d8006047a034c00311490196001827680a3000c10c404b800608ba024c0030325010e00181b28083000c18f401f80061fca00dc00300a10066105807c8017002c001827504ee07d413684ca80170044005889a801f114418d893a8007196400180c7003217b406680cb08a61fec183857300fe02a40ea804b0092010c00f800f09d611f431d85b912661d440688350801f032c32c8003018e213406985c3003217b422987fb019a0c1c03f8573080a10e4054889b0186033c00d85b9014a077c1468041025e056c0ac80650bd6083c11685310b161fe437c89290c52008c09487c500d2020c00740cf800615cc06680d10006226c06786590196114c00c8043009601243a885ed0ff60334183857306a201fa067c0030cb2032c22987fb0ae6010c02580490ea209f400c80c70186213406985c30bda0334183807f080a10e40548477019e1be40df84fd041e055c06087d90ba6107c4854157800615cc06680d188da0bda063c003003217b406686590196114c3fd830700fe15cc20284390096012402180d106e60df42dc87510c760a3413e8323018e226a03fc659020a032a00dc659003e006c1b487ee806b01fc01a4153883a1cb2015c41d0055053620e83b28297107412d4147911200d20a1c6e5006904ce46480348263052c01a412790b600d2091c9250069047e0b280348237058401a4117885a00d2089c2950069042e24780348213058c01a4107888a00d2082c4490069040e22580348203110c01a40fd883a059a07cc435006903de218803481e710cc01a40f1885e00d2077c48d006903a620e841081c3103c01a40db883a0a6206bc2c900690336066865481a7000c008889b0cb202a40ea82170015032e26786588033196444c864b0196196400185c100320dfc1c080e9015218fc32c892501ad006600185c10cb202a400c801b01a618d40a188ad09aa03a431f844901af00d42ef865081a7000c2e08659001221d431340d189a21962067c22d09f903363e386588197) (ReplayFast.packedGroup 6 0x1c0c03186ff0c661b1c02780170046083c2b38897037a00e200bc137002e04c2040c123106a1c0c01080630e1a11b413e80c10bb6144404083410742139438a4081810202140e940bf88da03042ed859104fa10fc146849d023e02fc151411f88da047a078c10701e103d607a8148828f03d40d04033830200ca09ac135006504f609e8032827704ec019408f811e00ca09fc4eb049102c627d80b0826f13fc058413189fa02c2097c501016104660c780b0822b08dc0584111846a02c207fc22d016103be11980b0814303bc058409f8416028201bc1b9006d00661058018809713740254071813e01c2070c3ab01c10236083808c80bb1f1c02e404f84b2013c38940f7807a001a072c1fb0cfd0386044812901fd037e0df852881bb0ed401940db80a61c52069c17902f606ea050c1f7128a05dc050403d81a600f444a80db0f8e162206dc0d303361382069c7c701b2251a066c10b0992046c08380f6812f025c01940bb87aa0aba007c00f003501ce23e8350805300a403980ba81331f1c0034091827e00ca026c095012100ce3508123009a1a2c00886a5013219843e7869b009a1a2c06680110d4a026433086950066206c34840338f8e1a7c18386a310ee00cc34b40cd809a1a2c00886a501320434330404d8f8e013434f40c78d021e04370808910f616842d689310245014e0298680818719b4004873c806f00dc173800e8147028c3b5400185060002048c0910017002c42640a3819a1c32041c1cb0ae5001e3d180070e22034c04c867d0f4a133c3e78123103621dc21c876f0e8e1df43c9832301b609f42028465018e13842d0886a800f001c410867c800f1e4c05180070d3e048c04185a10b5a030c02b88350e8d030e0518123007e07a4001877d0e8e24c436e40838146001c34f81230112020c01f81e90efa21ec3a3408381120eac02b88cf0e8e0dbc3be4071838a0394041832b00e216dc1ab40a38146246205ac2970ffd01fe26b81fc80e7037403980de804f19fc3f3802709a2133c03f80b50cf901fe27184e501aa0cbc258844d095601fc12e8265033a043c05c897b026d02d606a849b0cd6073203fc4e511e6068203ac0e100ea08a2020c2ff00fd009e33f87c7016a1a0c0918111047e009c27d815309c5009e05a86830222083c33f818b078a035434180c302460104334815112aa181c330812d004d044605a8110808308cc02040b58cfe1f1c33e80d509a2133c09184530cf211f433683070c7619d41b48673016a0d42088c683038e065a06ac0d50cfd039e0df852481b7101406d40d58cf2139426881650ce6058c336827d02ce19d419180d50cfa0e8419d80b50b4e1f04060812281b7030406385d281ab139444a819b01a903660cd84e481ab06344bc40398072074a069c7a70022018a067c00504e503360048678818b102c06240cb837e088443040c7851a16b43e688ff0331008e146859101a6077c052815902b6008a026c6a30d4206b401d84e310921984091869b08ca01340f4803f00061a4434b8687014a047a026c49b09ca06b402640b588da0082019c28d0876101413e803303050006202827d05020002057c0c7016102b610584db128a06140eb40ab864a0e9c19d409b83960142049c01d0dbd02160e585c28063038408c40218d7e00c440b86b911f21a1409180210d66015c41a86ae80af203c2d387c10a2500c601886c109c6119435f805702ce1ad40b286b302c61abc04286a7099e10e435c8405030e229a042c4650d7e015c0b286b302c61abc0b386b5102e029408f86b880af134435f404d85d2070a019c4010fb100c609186be803300cc01881bf0031012e241817b0a3a15c4430401d809a000c02580ab04e2007406d877f02aa1e540b5816d044a21543b881a501020b7c0498748803b02143d5804b02be055402b80ab04e219fc04d86f909b61ea418785e502521e540b68225003a1dc410783ab016a0ccc3d5880b078a0d8435581a705520a2c0a687a30876109a04dc04d044e1c5a042c04d015608cc02087a88097021402685e50d121dfc3ca80ab038e241c0f7809b039e1d24025800280af0134054816900ae1792026c71304e2013433f40ab838e0e8a050c0e701c606ba04ec7d50ff501fe13d846f0fb101de26f8329022100b6055802d014201fc3fd402d80ee00b404e845306f20e0c06d82de8097012c11981e503ce217c3d583550f4502ae03f85e481430284057882d025e032c06e80d906e60cfa050c0cd0156179406680ad028e028406a80cf00ee02a42dd816f06fa026c08a81710262073e14688c3100e144a067c0a9019e079c1314115822a03320a3c4d1028d05c63cc863b0f25051e47180cd905a032c09780dd105a032c09780d9067e04bc1be80cd02dd04be0b58029009607c2066c82d019603643e3882d019604bc41d8155019904c62608774825f16ec084c171099d03360588077053a0204084863b0199042603f85b88033061400c40cd8e8e1dbc049879280fb0e540a24077819a04bc0848077008e071c0a3807f10de08cc0288065092e04c203bc1c700f9017e03b805e83131f542b9418386460a34152414f839625c2001c00303a902c6058895f0ee902c63cc80b104fa1eac49c84ce81631eb405885a70f82138c23287ab099e048c0608938826f17cc0a440b18f5a)) (q (ReplayFast.packedGroup 6 0x82c04981bf000a136c04486570e62014c003846d080a012c005877f0646037c302856f003b0a0c14080ac8017014c105800708da0a741a6800b0ba61052005c053080a001423e81bf09b615ac3e687e9001607e444784f7064a038c1358161052500060298007087610140df800509b611b432080b50116187431081590a4e1544000401b8112001404986570e62004400b800700a60eac094801b003a1be426d82210416019c40583c7004615142d085c501c203b40958019090215b430e806a804704a426d83ab0442202c1e38067041615ac3f4801900d6088c03f80e1060a151c2e380a6803b23840e4807900ea179200dc3ab000a001c04986570e62014c236801b0df223842f28347082a017c0d181ab0ba6176c10787e90a2203b40d8401b80a6001c21d8405000a11b426d8221037e082c025806f016a202c186830302b6186a009c1030326044c079816b05bd003e41a830e800f001c07b80588017136c07340098416034c0654007800e00a400280590022021c01787c7003a06dc132825d03b2043c09f804701e9001601080050016048c3d440058016002400984e309ca00141748031003611d409880b1022a01f40a780508017009c01180090026014c01c8007007a003c34087a9099e1cd400586e101de05b4483400b906a153c01d8809037e10ec202865b0e961e04052828d023a00ac038800d0082002a015c0c50bc6016a007c02b036a02a4007813504bd00f637c80ff008900e63e380270f5100ae132825d027a003a013c8f309c6004c01c802b001200e40118027015e004c02987c700ba06dc01d825d001e044407e885f00ae1d2201cc8f309c600bc23a80390136074a01cc08f00a100be27184e501ba0d2a011c053002600244288039005e001c3a58023060e1ea43e7887700761e041d581828073002401e8039004500f601e825d0266097a01ec1150086003a01cc01309c61394174802b80aa1f540288474804704ec12f8063009d002e03b81ba8013005c00580210026014c004802300b21ea401581a908da00f401d820d0d021d2c30486030afe24dc04f8258805700ac03d803a805706a423680390e95008e0048023005600ec1bc87a880570cdc06d40238012206c3d440098016008400980530056008c23681a9001200f401d804d010900f619b80c30073110435640098042004c005802b0046014c41a867f001200ec01c86f911c200ac41a867f0012013401d40398cfe024c0fa820d120615dc2ea8039001206a4236812d114607443bf8367009a22ac1a483bd04f225940a14023800e008c02e803a8057002c010820d002604b4029802903522144015803b012a1f3c47080930e921be410881dc8057214401080290352014c236800b0026012409184cf005610ec37c86ad007a1b340e3816d028201a2024c49b006e1ab43a4403d835204b41068211011a095a014c099108d002e01e80210026005c014804900160024048803a8017002c4774049802e014c04088470076143c024403d8e2a207c01e4091812e0216477803903a502063e788468093206c38d402989ca138c06e834b000d002e047800a802702140098065001e097c024812f0322139200dc4e311e603ea009c053010a1ea404c81c103d21dcc01f874b0f02004c040802d02460fdc340401380261ea401f81e90e9607043b98029021a031a009c7a9007e07a43a581c10ee603bc08a800f002602a4063801a8093097c12e8139009100a6048825e8027004c0b78028813f013442a4085810a05d404281c10f51021604280170076002406a810d080d02362368172810b005c01d8009010604343d4408381aa1a02019c03309c9005e00b87128103024407782630152046409b406782420f34405405380a61e52021c0430f690196009891e80c706d400740538f2e062403180530f8e015627284e311e601540a340638106256c0e9405380a61c3403181090035018e029870d007e1de40ba803b021a19e406c808903aa083c032812303d2000c3a186d9126216bc2d887b90c3e13943e387930742228431b817d00c50196029870d03aa083c06c87c70f26072426784d109ca138c47986f308720654232897704ca11640cf806309b6213c0824063816205fc26840538496062413380a2807b19340294039817a072c0054037800e1e542208748806b088404f402f8f8e1ea2011c7c709360394004871280370244132400f822a044400d4005801e028409880b1022a0444021801b00461394271839508e2033c002806501e1008e23983150969003e271800f005e06dc132825d021e040401a84b70556023401140358216045c42f801a80470c6c25988370035003e007805d005e046c01180370035008e0db8157021e0992007c02309ca0e541cb84e3058601740178101007a1f1c07c810b095e12b405d803502ba069409380b701660a240074023807200bc44a8005062211cc01140398f8e1792017c1b709ca138c132803904ba00bc08780b901ae023409f404f8276099201cc1b710aa238413281d304ba0334087813e8047041c43940178e2a019c00b80810076018c09188090e1218ec0e04017899e020401d84d102ca2024082801701a2071c265814b01d205b443c845f08ae05140584017820a1c3420284d10872020401d81650f9e19a4404870906f2) (ReplayFast.packedGroup 4 0x10800f000207040298007001e001400880170002048c21d8405021a020c01f846d0076002c13e80c1017e174c2ed87810c921c8c2b58511006602ac0ea8089001a000c0ec82ad06821b5437c8327075e0022005c00f0076014c0028011002e00040918405021a020c01f800b000e1d2c31e87190e7e00cc19181d50112000c10781d90d9a1be426d81bf01be18142b780c5003900060078123000a002c0078001000e202404e863b0faa16e2000c005001e004400b800b0076004c00084cf0d9a00b4268816d01d60672009c007001e0c1c0918053000e11b403980048003003c0028011002e002c3a587190e7a048c00086f903b20112007c22500a6002c3a4877104fa001c24d80370cae1cc40028011002e11b4049800f061e101c03281d5003e083c47a86f90ade136c0df820b003207dc0bd8013006a04940d5802506160182009c3af06020b72007c77100161d240038053061e248c203400b906a002a000c053000e001411080b5002a0002005c225000a024c3d486570e62003c14e8011002e001c24d80530ee2101c044801b03aa083c0ec86f909b606fc105800b0062004c3bf8323014a008c2d088cf104a0b641d382830bca01b40d989830011008e3e4856b0b5a078c065818506ae05dc064400b801e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h62 h64 h82 h84 h90 h92 h94 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1496 u94 94) u125 125),(R Z2487 u128 128),Z3831⟩,⟨Z440,Z1729,Z2815,(R Z3958 u62 62)⟩,⟨Z685,Z2023,(R (R Z3262 u123 123) u128 128),Z4066⟩,⟨Z1092,Z2268,Z3620,(R Z4145 u62 62)⟩⟩,⟨⟨Z141,Z1566,(R Z2615 u59 59),Z3884⟩,⟨Z499,(R Z1839 u44 44),(R Z2881 u64 64),(R Z3977 u60 60)⟩,⟨Z765,Z2064,Z3385,Z4086⟩,⟨Z1184,Z2329,Z3707,Z4161⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1598,Z2659,Z3919⟩,⟨Z549,(R u101 Z1889 101),(R u57 Z2926 57),(R (R Z4015 u62 62) u86 86)⟩,⟨Z801,(R (R Z2143 u44 44) u58 58),Z3446,Z4107⟩,⟨(R u57 Z1250 57),Z2375,Z3755,(R u57 Z1250 57)⟩⟩,⟨⟨Z360,(R (R Z1656 u94 94) u128 128),(R u101 Z2742 101),Z3939⟩,⟨Z599,(R u101 Z1933 101),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4048 u62 62)⟩,⟨(R u84 Z950 84),(R Z2219 u123 123),Z3574,(R Z4129 u62 62)⟩,⟨(R Z1366 u59 59),Z2430,Z3786,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1503,(R u57 Z2497 57),Z3837⟩,⟨Z453,(R (R Z1763 u66 66) u114 114),Z2829,Z3964⟩,⟨Z728,Z2029,Z3322,Z4071⟩,⟨(R Z1102 u18 18),Z2273,Z3651,Z4149⟩⟩,⟨⟨(R u84 Z184 84),Z1581,(R Z2620 u59 59),Z3898⟩,⟨Z519,Z1849,(R Z2885 u64 64),(R Z4001 u86 86)⟩,⟨Z771,(R u57 Z2076 57),Z3410,(R Z4091 u114 114)⟩,⟨Z1197,Z2340,Z3713,(R (R Z4165 u60 60) u62 62)⟩⟩,⟨⟨(R u71 Z327 71),Z1605,(R u84 Z2682 84),Z3923⟩,⟨(R Z568 u44 44),(R u101 Z1899 101),(R u121 Z2943 121),Z4036⟩,⟨Z806,(R Z2167 u122 122),Z3454,(R Z4111 u60 60)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2388,Z3760,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u1 Z1666 1) 37),Z2757,Z3945⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4053⟩,⟨(R u84 (R u82 Z997 82) 84),Z2252,Z3579,Z4133⟩,⟨(R Z1388 u92 92),(R (R Z2456 u44 44) u64 64),Z3792,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1554,(R (R Z2537 u81 81) u114 114),Z3861⟩,⟨(R u90 Z476 90),Z1788,Z2841,Z3968⟩,⟨(R u71 Z740 71),Z2049,Z3337,Z4075⟩,⟨(R u71 Z1163 71),(R u37 Z2291 37),Z3656,(R Z4153 u114 114)⟩⟩,⟨⟨Z261,Z1585,(R Z2642 u123 123),Z3908⟩,⟨Z531,Z1867,Z2898,(R Z4006 u86 86)⟩,⟨Z777,(R u121 Z2102 121),Z3432,(R Z4097 u60 60)⟩,⟨(R u84 Z1215 84),Z2358,Z3719,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1627,(R u84 Z2692 84),(R Z3928 u114 114)⟩,⟨(R Z572 u44 44),(R u37 Z1906 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4040⟩,⟨(R u1 Z830 1),(R (R Z2191 u44 44) u59 59),Z3483,Z4115⟩,⟨(R u121 Z1280 121),Z2401,Z3764,(R u121 Z1280 121)⟩⟩,⟨⟨Z410,(R u101 (R u65 Z1692 65) 101),Z2781,Z3950⟩,⟨(R Z646 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z3233 u59 59) u64 64),Z4058⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2258,Z3596,(R Z4137 u60 60)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3820,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1559,(R (R Z2566 u18 18) u58 58),Z3880⟩,⟨(R Z488 u66 66),Z1814,Z2858,Z3973⟩,⟨(R u71 Z748 71),Z2055,Z3353,Z4079⟩,⟨(R u71 Z1172 71),(R u101 Z2311 101),Z3670,(R Z4157 u114 114)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1592,Z2647,Z3913⟩,⟨Z541,(R u37 Z1873 37),(R Z2911 u128 128),(R (R Z4011 u86 86) u114 114)⟩,⟨Z794,Z2124,Z3437,Z4102⟩,⟨(R u84 Z1227 84),Z2369,Z3733,(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1631 u64 64),(R u101 Z2729 101),(R Z3934 u60 60)⟩,⟨(R Z593 u92 92),(R u37 Z1910 37),(R u57 Z3117 57),(R Z4044 u114 114)⟩,⟨Z932,(R (R Z2195 u44 44) u59 59),Z3528,Z4124⟩,⟨Z1358,Z2414,Z3780,Z1358⟩⟩,⟨⟨(R u65 Z422 65),Z1712,Z2807,(R Z3954 u114 114)⟩,⟨Z663,(R u101 (R u71 Z1999 71) 101),Z3257,(R Z4062 u60 60)⟩,⟨Z1028,Z2263,Z3616,(R Z4141 u114 114)⟩,⟨Z1470,Z2474,Z3827,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1498 u94 94) u125 125),Z2488,Z3832⟩,⟨Z441,Z1732,Z2817,Z3959⟩,⟨(R u7 Z710 7),Z2025,(R (R Z3263 u123 123) u125 125),Z4067⟩,⟨(R Z1098 u18 18),Z2269,Z3645,Z4146⟩⟩,⟨⟨Z156,Z1568,(R Z2616 u59 59),Z3885⟩,⟨Z500,(R Z1842 u44 44),Z2882,(R Z3978 u62 62)⟩,⟨Z768,(R u57 Z2067 57),Z3386,Z4087⟩,⟨Z1186,Z2330,Z3708,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1600,Z2679,Z3920⟩,⟨Z558,(R u101 Z1891 101),(R u57 Z2927 57),(R Z4016 u86 86)⟩,⟨Z803,Z2156,Z3449,(R Z4108 u114 114)⟩,⟨(R u57 Z1253 57),Z2377,Z3756,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1657 u92 92) u128 128),(R u101 Z2745 101),(R Z3941 u86 86)⟩,⟨Z602,(R u101 Z1934 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4049⟩,⟨(R u84 Z952 84),(R Z2220 u123 123),Z3575,Z4130⟩,⟨(R Z1367 u59 59),Z2432,Z3787,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1508,(R u57 Z2499 57),Z3840⟩,⟨Z455,Z1765,Z2834,Z3965⟩,⟨(R u71 Z733 71),Z2030,Z3327,Z4072⟩,⟨(R u7 Z1141 7),Z2275,Z3652,(R Z4150 u60 60)⟩⟩,⟨⟨(R u84 Z186 84),Z1582,Z2627,(R Z3902 u86 86)⟩,⟨Z522,Z1851,Z2886,(R Z4002 u86 86)⟩,⟨Z773,(R u57 Z2080 57),Z3424,(R Z4092 u114 114)⟩,⟨Z1198,Z2342,Z3715,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),Z1606,(R u84 Z2683 84),Z3924⟩,⟨(R Z569 u44 44),(R u101 Z1901 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4037⟩,⟨Z807,(R Z2168 u122 122),Z3458,(R Z4112 u62 62)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2389,Z3761,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1672 1) 37),Z2765,Z3947⟩,⟨Z631,(R u101 Z1940 101),Z3211,Z4055⟩,⟨(R u84 (R u82 Z999 82) 84),Z2254,Z3589,(R Z4134 u114 114)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z2457 u44 44),Z3805,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1555,(R Z2562 u58 58),Z3866⟩,⟨(R u90 Z478 90),Z1791,Z2843,Z3970⟩,⟨(R u71 Z742 71),Z2052,Z3338,(R Z4076 u60 60)⟩,⟨(R u71 Z1165 71),Z2299,Z3658,(R Z4154 u114 114)⟩⟩,⟨⟨Z264,Z1586,(R Z2644 u123 123),Z3909⟩,⟨Z532,Z1868,Z2901,(R Z4008 u86 86)⟩,⟨Z778,(R u121 Z2106 121),Z3433,(R Z4098 u60 60)⟩,⟨Z1217,Z2361,Z3721,Z1217⟩⟩,⟨⟨Z334,(R Z1628 u64 64),(R u84 Z2693 84),Z3930⟩,⟨Z579,(R u37 Z1907 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4041⟩,⟨(R Z833 u18 18),(R Z2192 u44 44),Z3501,Z4116⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2404,Z3775,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u65 Z1698 65) 101),Z2793,Z3951⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1974 7) 37),(R (R Z3234 u59 59) u64 64),(R Z4059 u114 114)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2259,Z3613,(R Z4138 u62 62)⟩,⟨(R Z1393 u123 123),Z2462,Z3823,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1560,(R (R Z2567 u18 18) u58 58),Z3881⟩,⟨Z493,Z1817,Z2859,(R Z3974 u114 114)⟩,⟨(R u71 Z749 71),Z2056,Z3373,Z4080⟩,⟨(R u71 Z1174 71),(R u101 Z2313 101),Z3674,Z4158⟩⟩,⟨⟨(R u7 Z306 7),Z1594,Z2648,Z3914⟩,⟨Z545,(R u37 Z1879 37),(R u57 Z2923 57),(R Z4012 u86 86)⟩,⟨Z796,(R (R Z2138 u44 44) u58 58),Z3439,Z4103⟩,⟨Z1228,Z2371,Z3752,Z1228⟩⟩,⟨⟨(R u7 Z340 7),(R Z1632 u64 64),(R u101 Z2732 101),(R Z3935 u62 62)⟩,⟨(R Z596 u92 92),(R u37 Z1912 37),(R u57 Z3118 57),Z4045⟩,⟨Z935,Z2203,Z3534,Z4125⟩,⟨(R Z1363 u59 59),Z2418,Z3782,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z424 65),Z1724,Z2808,Z3955⟩,⟨Z673,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4063 u62 62)⟩,⟨Z1032,Z2264,Z3617,Z4142⟩,⟨Z1471,(R Z2482 u128 128),Z3828,Z1471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1499 u125 125),(R u57 Z2490 57),Z3833⟩,⟨Z444,Z1749,Z2821,(R Z3961 u86 86)⟩,⟨(R u7 Z716 7),Z2026,Z3319,Z4068⟩,⟨(R Z1099 u18 18),Z2271,Z3647,(R Z4147 u114 114)⟩⟩,⟨⟨Z159,Z1569,(R Z2618 u59 59),Z3886⟩,⟨Z503,(R Z1843 u44 44),(R Z2883 u64 64),Z3979⟩,⟨Z769,(R u57 Z2070 57),Z3390,Z4088⟩,⟨Z1191,Z2333,Z3710,(R Z4163 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),Z1603,(R u84 Z2680 84),Z3921⟩,⟨Z560,(R u101 Z1896 101),(R u57 Z2928 57),Z4034⟩,⟨Z804,(R Z2164 u122 122),Z3451,Z4109⟩,⟨(R u57 Z1254 57),Z2382,Z3758,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2753,Z3943⟩,⟨Z605,(R u101 Z1936 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4050⟩,⟨Z961,(R Z2222 u123 123),Z3577,Z4131⟩,⟨Z1379,Z2435,Z3789,Z1379⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),Z1514,(R u57 Z2503 57),Z3841⟩,⟨(R u90 Z469 90),Z1773,Z2837,Z3966⟩,⟨(R u71 Z736 71),Z2031,Z3328,(R Z4073 u114 114)⟩,⟨(R u7 Z1148 7),Z2276,Z3653,(R Z4151 u62 62)⟩⟩,⟨⟨(R u84 Z187 84),Z1583,Z2639,Z3905⟩,⟨Z525,Z1852,Z2888,(R Z4004 u86 86)⟩,⟨Z774,(R u121 Z2093 121),Z3427,Z4094⟩,⟨Z1202,Z2344,Z3716,(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 Z330 71),Z1612,Z2690,Z3926⟩,⟨(R Z570 u44 44),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4038⟩,⟨Z810,Z2170,Z3463,Z4113⟩,⟨(R u121 Z1274 121),Z2392,Z3762,(R u121 Z1274 121)⟩⟩,⟨⟨Z387,(R u37 (R u1 Z1677 1) 37),Z2766,Z3948⟩,⟨Z635,(R u37 (R u7 Z1962 7) 37),Z3225,Z4056⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2255,Z3591,Z4135⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3808,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1556,(R (R Z2563 u18 18) u58 58),Z3868⟩,⟨(R u90 Z482 90),Z1799,Z2855,Z3971⟩,⟨(R u71 Z745 71),Z2053,Z3339,(R Z4077 u62 62)⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),Z3663,(R (R Z4155 u60 60) u114 114)⟩⟩,⟨⟨Z267,Z1588,(R Z2645 u123 123),Z3910⟩,⟨Z535,Z1869,(R Z2909 u128 128),(R Z4009 u86 86)⟩,⟨Z787,Z2112,Z3434,(R Z4099 u62 62)⟩,⟨(R u84 Z1225 84),Z2365,Z3722,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1629 u64 64),Z2700,Z3932⟩,⟨Z581,(R u37 Z1908 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4042⟩,⟨Z917,(R (R Z2193 u44 44) u59 59),Z3503,(R Z4120 u114 114)⟩,⟨Z1341,Z2408,Z3776,Z1341⟩⟩,⟨⟨(R u65 Z418 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2802 u86 86) u114 114),Z3952⟩,⟨Z652,(R u101 (R u71 Z1988 71) 101),(R (R Z3236 u59 59) u64 64),Z4060⟩,⟨Z1023,Z2261,Z3614,Z4139⟩,⟨Z1400,Z2465,Z3825,Z1400⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1562,Z2594,Z3882⟩,⟨Z496,Z1818,Z2862,Z3975⟩,⟨(R u71 Z751 71),Z2057,Z3382,Z4083⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3689,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 Z315 7),Z1595,Z2650,Z3915⟩,⟨Z546,(R u37 Z1880 37),(R u57 Z2924 57),(R Z4013 u86 86)⟩,⟨Z798,(R (R Z2140 u44 44) u58 58),Z3443,Z4105⟩,⟨Z1235,Z2372,Z3753,Z1235⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u101 Z2736 101),(R Z3936 u62 62)⟩,⟨(R Z597 u92 92),Z1931,(R u57 Z3123 57),Z4046⟩,⟨(R Z940 u20 20),Z2207,Z3540,(R Z4126 u60 60)⟩,⟨(R Z1364 u59 59),Z2420,Z3783,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z428 65),Z1726,Z2811,Z3956⟩,⟨Z675,Z2011,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4064⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2265,Z3618,Z4143⟩,⟨Z1473,(R Z2484 u128 128),Z3829,Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1502,(R u57 Z2493 57),Z3835⟩,⟨Z451,(R (R Z1761 u66 66) u114 114),Z2824,Z3963⟩,⟨(R u7 Z723 7),Z2028,Z3321,Z4070⟩,⟨Z1100,Z2272,Z3649,Z4148⟩⟩,⟨⟨(R Z164 u20 20),Z1580,(R Z2619 u59 59),Z3896⟩,⟨Z512,(R Z1844 u44 44),(R Z2884 u64 64),(R Z4000 u86 86)⟩,⟨Z770,(R u57 Z2074 57),Z3394,Z4090⟩,⟨Z1196,Z2336,Z3712,Z4164⟩⟩,⟨⟨(R u71 Z321 71),Z1604,Z2681,Z3922⟩,⟨Z563,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4035⟩,⟨Z805,(R Z2166 u122 122),Z3452,Z4110⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2385,Z3759,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1659,Z2754,Z3944⟩,⟨Z609,(R u101 Z1937 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4052⟩,⟨(R Z969 u81 81),Z2251,Z3578,Z4132⟩,⟨Z1384,Z2437,Z3791,Z1384⟩⟩⟩,⟨⟨⟨Z88,Z1553,(R u121 Z2525 121),Z3854⟩,⟨(R u90 Z472 90),Z1787,Z2839,Z3967⟩,⟨(R u71 Z739 71),Z2034,Z3331,Z4074⟩,⟨Z1151,(R u37 Z2278 37),Z3654,Z4152⟩⟩,⟨⟨(R Z189 u66 66),Z1584,(R Z2641 u123 123),Z3906⟩,⟨Z529,Z1865,Z2889,(R Z4005 u86 86)⟩,⟨Z776,(R u121 Z2100 121),Z3430,Z4096⟩,⟨(R u84 Z1213 84),Z2347,Z3718,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1623,(R u84 Z2691 84),(R Z3927 u114 114)⟩,⟨(R Z571 u44 44),Z1905,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4039⟩,⟨(R u1 Z823 1),Z2188,Z3479,Z4114⟩,⟨(R u121 Z1277 121),Z2394,Z3763,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u1 Z1678 1) 37),Z2772,Z3949⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),(R (R Z3232 u59 59) u64 64),Z4057⟩,⟨(R u84 Z1003 84),Z2257,Z3593,Z4136⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3809,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1557,(R (R Z2565 u18 18) u58 58),Z3875⟩,⟨(R u90 Z485 90),Z1813,Z2856,Z3972⟩,⟨(R u71 Z746 71),Z2054,Z3351,Z4078⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),Z3665,(R (R Z4156 u62 62) u114 114)⟩⟩,⟨⟨(R Z270 u5 5),Z1589,(R Z2646 u123 123),Z3912⟩,⟨Z540,Z1870,(R Z2910 u128 128),(R Z4010 u86 86)⟩,⟨Z790,Z2117,Z3436,(R Z4100 u62 62)⟩,⟨(R u84 Z1226 84),Z2367,Z3724,(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1630 u64 64),Z2722,(R Z3933 u60 60)⟩,⟨Z583,(R u37 Z1909 37),(R u57 Z3116 57),Z4043⟩,⟨Z930,(R (R Z2194 u44 44) u59 59),Z3505,(R Z4121 u114 114)⟩,⟨Z1355,Z2411,Z3778,Z1355⟩⟩,⟨⟨(R u65 Z421 65),(R u101 (R u65 Z1704 65) 101),Z2806,Z3953⟩,⟨Z661,(R u101 (R u71 Z1997 71) 101),(R Z3237 u59 59),Z4061⟩,⟨Z1025,Z2262,Z3615,Z4140⟩,⟨Z1469,Z2468,Z3826,Z1469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1565,Z2613,Z3883⟩,⟨Z497,Z1831,(R Z2880 u64 64),Z3976⟩,⟨Z759,Z2061,Z3384,Z4085⟩,⟨Z1182,(R Z2325 u125 125),Z3690,(R Z4160 u62 62)⟩⟩,⟨⟨(R u7 Z316 7),Z1597,Z2653,Z3916⟩,⟨Z548,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),(R (R Z4014 u60 60) u86 86)⟩,⟨Z800,(R (R Z2141 u44 44) u58 58),Z3445,Z4106⟩,⟨(R u57 Z1248 57),Z2374,Z3754,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u101 Z2738 101),Z3938⟩,⟨(R Z598 u92 92),(R u101 Z1932 101),(R u57 Z3124 57),(R Z4047 u60 60)⟩,⟨(R u84 Z948 84),(R Z2217 u123 123),Z3572,(R Z4127 u60 60)⟩,⟨(R Z1365 u59 59),Z2427,Z3784,(R Z1365 u59 59)⟩⟩,⟨⟨Z436,Z1728,Z2813,(R Z3957 u60 60)⟩,⟨Z678,Z2022,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4065⟩,⟨Z1079,Z2266,Z3619,(R Z4144 u60 60)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z2485 u128 128),Z3830,(R (R Z1495 u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
