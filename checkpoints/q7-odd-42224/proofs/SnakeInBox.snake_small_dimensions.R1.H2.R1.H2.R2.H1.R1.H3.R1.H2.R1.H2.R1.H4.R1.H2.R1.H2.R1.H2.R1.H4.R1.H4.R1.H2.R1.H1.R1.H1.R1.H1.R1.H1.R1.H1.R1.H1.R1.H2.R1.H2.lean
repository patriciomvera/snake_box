import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 2080894) (lf 123705863938193) (lf 123705863938193)) (lf 103916399599773) (lf 123709890928845)) (node (node (lf 148437157003280) (lf 3473719) (lf 148437157003280) (lf 148437157003280)) (lf 127004935774371) (lf 7121298999747529801888) (lf 13134550210374361710628)) (node (node (lf 17044108140563) (lf 3359079) (lf 17044108140563) (lf 17044108140563)) (lf 11068532859376786243596) (lf 6241787981) (lf 68726792478821)) (node (node (lf 88521223397517) (lf 125355600674856) (lf 88521223397517) (lf 88521223397517)) (lf 3691405347) (lf 6376022039) (lf 15571026104))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 35738356211759) (lf 53332690034719)) (node (node (lf 10805715085) (lf 3227973) (lf 10805715085) (lf 10805715085)) (lf 57727112224777) (lf 11953940565911115702276) (lf 61029942616103)) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 1135037413930598604)) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (lf 34638307581975) (lf 53332287234073) (lf 17114816731))) (node (node (node (lf 40134926016521) (lf 3490077) (lf 40134926016521) (lf 40134926016521)) (lf 55528357437477) (lf 106115691405471) (lf 106389051217826615441096736)) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (lf 128104447385737) (lf 179227241021511) (lf 1071983720075411622)) (node (node (lf 119309428072601) (lf 3506559) (lf 119309428072601) (lf 119309428072601)) (lf 11745452199) (lf 6107603027) (lf 139654017663150)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 855784546461073558) (lf 14967087323) (lf 139104999932092))) (node (node (node (lf 24740957888517) (lf 3244331) (lf 24740957888517) (lf 24740957888517)) (lf 1026915284316102818) (lf 9371810785588483047582) (lf 7181475939)) (node (node (lf 5704458261) (lf 3244383) (lf 5704458261) (lf 5704458261)) (lf 102816082665643) (lf 128107132035271) (lf 7449976939)) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (lf 11215908654132681342992) (lf 12544200349672429731908) (lf 1859795)) (node (node (lf 53328528744465) (lf 126458065109076) (lf 53328528744465) (lf 53328528744465)) (lf 105016045559987) (lf 68725987057749) (lf 1148555359906676926)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 139101174472877) (lf 123709890863261)) (node (node (lf 11678236816) (lf 3391803) (lf 11678236816) (lf 11678236816)) (lf 127005338427555) (lf 869299194036617376) (lf 128108474425541)) (node (node (lf 2080579607) (lf 3506535) (lf 2080579607) (lf 2080579607)) (lf 130304007577771) (lf 5167947789) (lf 68726792429613)) (node (node (lf 103914654638229) (lf 139649252048936) (lf 103914654638229) (lf 103914654638229)) (lf 12282388643) (lf 12618104422856315682838) (lf 8389615707))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 69823350956063) (lf 8523604059)) (node (node (lf 14026940553) (lf 3408201) (lf 14026940553) (lf 14026940553)) (lf 10920940888539839889416) (lf 117111478853765) (lf 108203214782563847118798886)) (node (node (lf 10330573015638421454868) (lf 3375485) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4228259887) (lf 53331750395921) (lf 1135037413527748780)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (lf 11437512784544503480342) (lf 14564368585) (lf 2072701))) (node (node (node (lf 84122371432581) (lf 3359011) (lf 84122371432581) (lf 84122371432581)) (lf 3020201989) (lf 140200686117047) (lf 12986944727638820388896)) (node (node (lf 12013756563) (lf 3473749) (lf 12013756563) (lf 12013756563)) (lf 8560118009301034123428) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16040452263) (lf 6107586579) (lf 974931)) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (lf 101717107875993) (lf 14967070931) (lf 69827243663455))) (node (node (node (lf 9887797121271134789636) (lf 3522861) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 30239321546787) (lf 1441187619047604256) (lf 15504023779)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102816082649251) (lf 8560262142083443769540) (lf 7181459499)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (lf 106114751766697) (lf 12544200349672429617172) (lf 8523800679)) (node (node (lf 87046200935750735069642768) (lf 125359358771296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 138001528610971) (lf 68725987057693) (lf 3227907)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624741008) (lf 1135012671898730668) (lf 139103053717661)) (node (node (lf 2214731785) (lf 3375425) (lf 2214731785) (lf 2214731785)) (lf 1035923583082487970) (lf 55530505183301) (lf 128108474179749)) (node (node (lf 10256632915856673923090) (lf 3211631) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 130303739125901) (lf 14832771277) (lf 13429788191944845393964)) (node (node (lf 8117288054694580748428) (lf 109962706092076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 837769598262853778) (lf 5973385289) (lf 8523833403))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 69823216705583) (lf 140202833862815)) (node (node (lf 7674638256168252833928) (lf 3539273) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447402149) (lf 125908377182341) (lf 131407277777123)) (node (node (lf 84122774184073) (lf 3473789) (lf 84122774184073) (lf 84122774184073)) (lf 7449468971) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 10805829787) (lf 138550679928886) (lf 10805829787) (lf 10805829787)) (lf 101717107859607) (lf 15101272217) (lf 1711436586065690716))) (node (node (node (lf 92919001391241) (lf 3227943) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552483) (lf 105015911309471) (lf 1013431976714764496)) (node (node (lf 15944596496403) (lf 3408215) (lf 15944596496403) (lf 15944596496403)) (lf 8560118009301034107016) (lf 57729259986953) (lf 128108608659625)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 26941189365801) (lf 119860996235410) (lf 1007667)) (node (node (lf 53330676293663) (lf 123158724870216) (lf 53330676293663) (lf 53330676293663)) (lf 12953526441) (lf 1810525) (lf 14093884496544902398014))) (node (node (node (lf 112710479126669) (lf 3391797) (lf 112710479126669) (lf 112710479126669)) (lf 56628540153895) (lf 1441187619047604256) (lf 15504007331)) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 16846266603)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 797232803100295312) (lf 117112149942421) (lf 7986798647)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (lf 9224227824150620029098) (lf 105180088500219139439820828) (lf 3326211)))) (node (node (node (node (lf 2483200005) (lf 3457297) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 35738356244535) (lf 9298167940976811278492)) (node (node (lf 5436088337) (lf 3506497) (lf 5436088337) (lf 5436088337)) (lf 57727112241189) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 86871620378770) (lf 3482023) (lf 86871620378770) (lf 86871620378770)) (lf 8707709976289488486564) (lf 13758931085) (lf 139104127590605)) (node (node (lf 8117414157133615890572) (lf 126455380754476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 169328146415636) (lf 5973286937) (lf 16980599019))) (node (node (node (lf 40133852209157) (lf 3277083) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969251) (lf 96111964126363120197550110) (lf 1843297)) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (lf 128105521160359) (lf 1026937276696404100) (lf 1071984270166999238)) (node (node (lf 101715631349911) (lf 3383707) (lf 101715631349911) (lf 101715631349911)) (lf 11879702699) (lf 114912656949392) (lf 140203773485231)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 855785096552530086) (lf 6241869907) (lf 139105067049149))) (node (node (node (lf 900803498022609028) (lf 3424553) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692598437) (lf 140200551833775) (lf 1013431976446263456)) (node (node (lf 1946361877) (lf 3539287) (lf 1946361877) (lf 1946361877)) (lf 58827831861283) (lf 99135754527527676485877828) (lf 15638241449)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 26941055115281) (lf 51132995624981) (lf 13651140118577370775602)) (node (node (lf 35736342732817) (lf 138551887888456) (lf 35736342732817) (lf 35736342732817)) (lf 1531963) (lf 68725718605909) (lf 140204511707358))) (node (node (node (lf 112711552966797) (lf 3522869) (lf 112711552966797) (lf 112711552966797)) (lf 10847144907794660253730) (lf 106115691389105) (lf 59930162520133)) (node (node (lf 702645114753925252) (lf 3424613) (lf 702645114753925252) (lf 702645114753925252)) (lf 11068262641749675245580) (lf 1925339) (lf 16040943787)) (node (node (lf 10478164982626875818004) (lf 105564391079976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 483379) (lf 990910679573217428) (lf 1900728)) (node (node (lf 88521223381137) (lf 1884262) (lf 88521223381137) (lf 88521223381137)) (lf 9224227823600260169882) (lf 139103322218715) (lf 3482023))))) (node (node (node (node (node (lf 141839281831940) (lf 3227913) (lf 141839281831940) (lf 141839281831940)) (node (lf 123708011454621) (lf 139654889193596) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 139103322218709)) (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 869299194305118384) (lf 13134568224772871192612)) (node (node (lf 30238247673875) (lf 3408231) (lf 30238247673875) (lf 30238247673875)) (lf 97318390292645) (lf 5436448781) (lf 59930565189677)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 3691405331) (lf 12618104422856315781190) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 35738356211743) (lf 8523620447)) (node (node (lf 11879456909) (lf 3342661) (lf 11879456909) (lf 11879456909)) (lf 57727649128457) (lf 117111747322053) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (lf 1433647) (lf 1712209) (lf 1135037413930598572)) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (lf 11437512784544503578662) (lf 123709622493385) (lf 17114816699))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 40134926082057) (lf 40134926082057)) (lf 2751766533) (lf 140200686117051) (lf 12986944728738600517664)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 128105521225897) (lf 1638599) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819226795) (lf 5704933395) (lf 139654017630382)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 14832853203) (lf 1139548160517701820))) (node (node (node (lf 42334217805837) (lf 3309867) (lf 42334217805837) (lf 42334217805837)) (lf 1026913085091496068) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 1946329093) (lf 3277151) (lf 1946329093) (lf 1946329093)) (lf 102815948431523) (lf 128107132035269) (lf 7315742819)) (node (node (lf 120407194837147) (lf 105563585773596) (lf 120407194837147) (lf 120407194837147)) (lf 97318524526761) (lf 12544200349672429731860) (lf 1859763)) (node (node (lf 53330676293657) (lf 1736788) (lf 53330676293657) (lf 53330676293657)) (lf 103916399648923) (lf 53332555767837) (lf 3162371)))) (node (node (node (node (lf 10872832132) (lf 3326221) (lf 10872832132) (lf 10872832132)) (lf 7084274890716363292816) (lf 139101174472861) (lf 139103322218653)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (lf 127005875298467) (lf 869298094524989600) (lf 130307497681093)) (node (node (lf 3691192343) (lf 3539303) (lf 3691192343) (lf 3691192343)) (lf 103915460059301) (lf 7315628109) (lf 59930162339885)) (node (node (lf 121508719763613) (lf 100067101294636) (lf 121508719763613) (lf 121508719763613)) (lf 12282388627) (lf 12618104422855913029654) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 34638576148527) (lf 8523603999)) (node (node (lf 11879587985) (lf 3424585) (lf 11879587985) (lf 11879587985)) (lf 10920940892388331929608) (lf 125907571875973) (lf 108203214755541699262988326)) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7449485359) (lf 53331750363153) (lf 1957999)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (lf 101717107957927) (lf 119311307448473) (lf 1711436586065690716))) (node (node (node (lf 92918464454789) (lf 3457315) (lf 92918464454789) (lf 92918464454789)) (lf 6778363941) (lf 140200686117039) (lf 123710025212121)) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (lf 8560081976655523119240) (lf 40136939708425) (lf 57731139051561)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16040583343) (lf 14698586323) (lf 974899)) (node (node (lf 53328528793629) (lf 126456722931776) (lf 53328528793629) (lf 53328528793629)) (lf 12416639145) (lf 14967070875) (lf 69826438225983))) (node (node (node (lf 86321394720901) (lf 3178801) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613411) (lf 175926223028272) (lf 15772459235)) (node (node (lf 86321931657363) (lf 3408225) (lf 86321931657363) (lf 86321931657363)) (lf 129205167022243) (lf 7969930299079227113608) (lf 109412288176133265261609002)) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (lf 97318390276241) (lf 121510599237843) (lf 1040503)) (node (node (lf 87046201075363972919820304) (lf 126458870415456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 102816351084699) (lf 68725718556749) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (lf 8265006124671490523280) (lf 1135012671898730652) (lf 139103053652125)) (node (node (lf 3288473609) (lf 3408193) (lf 3288473609) (lf 3288473609)) (lf 1384489) (lf 55531042054213) (lf 130307497435301)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (lf 130304007577765) (lf 15906513101) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 116559775957036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 169328146415636) (lf 5973385241) (lf 8255266875))) (node (node (node (lf 7231862348606289805445) (lf 3522841) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 69823216705567) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 101716705222823) (lf 1026937276964864197) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 4228243495) (lf 123709085556881) (lf 1648378493627318318)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 105015642841255) (lf 14564270233) (lf 208915598770268))) (node (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130211) (lf 140200551866551) (lf 8302034753247350751392)) (node (node (lf 1677893651) (lf 3424599) (lf 1677893651) (lf 1677893651)) (lf 32438747504683) (lf 44535120437257) (lf 15638257865)) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (lf 35737416622125) (lf 1744981) (lf 811091)) (node (node (lf 18143888220177) (lf 125357748158536) (lf 18143888220177) (lf 18143888220177)) (lf 12953526425) (lf 53332555817045) (lf 14093884496544365527102))) (node (node (node (lf 95118293049477) (lf 3424565) (lf 95118293049477) (lf 95118293049477)) (lf 56628540137507) (lf 175926222913568) (lf 15772442787)) (node (node (lf 117108525703317) (lf 3539297) (lf 117108525703317) (lf 117108525703317)) (lf 1417261) (lf 181426532859980) (lf 15906726059)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (lf 864788446912512144) (lf 121510599237829) (lf 974903)) (node (node (lf 106113677910169) (lf 1867876) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3350935)))) (node (node (node (node (lf 4630683653) (lf 3358995) (lf 4630683653) (lf 4630683653)) (lf 3422855203) (lf 35738356244527) (lf 1826911)) (node (node (lf 5436219409) (lf 3522881) (lf 5436219409) (lf 5436219409)) (lf 26940786663433) (lf 55531042021381) (lf 1062975421309026468)) (node (node (lf 100066162565266) (lf 3359091) (lf 100066162565266) (lf 100066162565266)) (lf 8707655931444491223180) (lf 15906611405) (lf 139104127590573)) (node (node (lf 2214846491) (lf 1409068) (lf 2214846491) (lf 2214846491)) (lf 169328146415636) (lf 53332287332425) (lf 16980599003))) (node (node (node (lf 40134925950981) (lf 3326235) (lf 40134925950981) (lf 40134925950981)) (lf 3020202019) (lf 96114251522628260181950494) (lf 53332690051153)) (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128104447402121) (lf 1026937276964839556) (lf 1071984270166999206)) (node (node (lf 119307817394327) (lf 3408255) (lf 119307817394327) (lf 119307817394327)) (lf 11879702695) (lf 123159329734800) (lf 140203773452463)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 855785096552530070) (lf 6241869851) (lf 139104127525053))) (node (node (node (lf 900812294115631236) (lf 3457321) (lf 900812294115631236) (lf 900812294115631236)) (lf 125905424130181) (lf 140200551833759) (lf 1013430876934635680)) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (lf 10994736874783114616866) (lf 99135164195684672269221896) (lf 15638012073)) (node (node (lf 10404368998033204142098) (lf 92369446043676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416605713) (lf 46734814781461) (lf 2056419)) (node (node (lf 53328528777233) (lf 139651399532616) (lf 53328528777233) (lf 53328528777233)) (lf 11585104751532957909034) (lf 51133398294557) (lf 140204511707326))) (node (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (lf 10847144912193109418018) (lf 106115691389089) (lf 59930162520101)) (node (node (lf 954846693886673028) (lf 3457381) (lf 954846693886673028) (lf 954846693886673028)) (lf 11068532859376786292772) (lf 15705260236) (lf 15772442795)) (node (node (lf 10478164982626875817996) (lf 109962437656616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 417827) (lf 972894631594852500) (lf 1769656)) (node (node (lf 106113677893785) (lf 138553901154406) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 139103053766869) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 139100906021021) (lf 123709890928797)) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (lf 127005875314855) (lf 869299194305118368) (lf 13134568226422339960868)) (node (node (lf 1677910035) (lf 3424615) (lf 1677910035) (lf 1677910035)) (lf 103915728511147) (lf 6241755205) (lf 68726792478765)) (node (node (lf 103914386186389) (lf 1376296) (lf 103914386186389) (lf 103914386186389)) (lf 3959840803) (lf 12618104422856315781142) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 69823350956087) (lf 6510338079)) (node (node (lf 10805715081) (lf 3227975) (lf 10805715081) (lf 10805715081)) (lf 10920688686960707141640) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 48930482233353) (lf 3187075) (lf 48930482233353) (lf 48930482233353)) (lf 3288719403) (lf 53331750395977) (lf 1067481769849749676)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 11437512784544503578646) (lf 15101272277) (lf 16846250171))) (node (node (node (lf 9740205143287027277828) (lf 3178785) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 6778331173) (lf 106115691372719) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 128105521160329) (lf 1884359) (lf 57731273498697)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040452267) (lf 745555) (lf 1007735)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 16846135515) (lf 139104060407996))) (node (node (node (lf 9887797112474236461060) (lf 3440941) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1026915284316102788) (lf 1581121) (lf 7181492323)) (node (node (lf 5704491029) (lf 3318163) (lf 5704491029) (lf 5704491029)) (lf 129204227498147) (lf 114912455598217) (lf 7315742763)) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (lf 106114751783085) (lf 12544182333624451366932) (lf 1728691)) (node (node (lf 53330676293649) (lf 138552693194836) (lf 53330676293649) (lf 53330676293649)) (lf 105015911276699) (lf 68725987057741) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (lf 8265006124671624773784) (lf 139100905906333) (lf 139103053717709)) (node (node (lf 1140957193) (lf 3277119) (lf 1140957193) (lf 1140957193)) (lf 127005875364007) (lf 1613893) (lf 130307766132933)) (node (node (lf 3691175955) (lf 3359083) (lf 3691175955) (lf 3691175955)) (lf 130303739125925) (lf 7315496973) (lf 68726792233005)) (node (node (lf 121508719730829) (lf 102266124582956) (lf 121508719730829) (lf 121508719730829)) (lf 12550824099) (lf 1777753) (lf 8523833451))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 34638576148511) (lf 12913288357932669026334)) (node (node (lf 14027071633) (lf 3457353) (lf 14027071633) (lf 14027071633)) (lf 10920940892388331913224) (lf 125908377247941) (lf 108203214782563847118569510)) (node (node (lf 10330573015638421454856) (lf 3416479) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3154468903) (lf 1513254010118275088) (lf 69826438324327)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 105015777091751) (lf 14564368537) (lf 208915598884972))) (node (node (node (lf 92919001325701) (lf 3178789) (lf 92919001325701) (lf 92919001325701)) (lf 6778298373) (lf 140200686117023) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560118005452542083208) (lf 44535120453641) (lf 15638257893)) (node (node (lf 7969822190145161560200) (lf 109961363914776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8781505959783715651750) (lf 14295916691) (lf 1007715)) (node (node (lf 35736342749209) (lf 1572928) (lf 35736342749209) (lf 35736342749209)) (lf 12416639129) (lf 14698569883) (lf 14093884496544902529118))) (node (node (node (lf 95117487743109) (lf 3309873) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 175926223028256) (lf 15369789603)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (lf 106114751766673) (lf 119311307530437) (lf 8523800631)) (node (node (lf 88521357631641) (lf 1835104) (lf 88521357631641) (lf 88521357631641)) (lf 138001260044443) (lf 68725718556701) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 1135011022429847708) (lf 9298167940976811344076)) (node (node (lf 5435957257) (lf 3440961) (lf 5435957257) (lf 5435957257)) (lf 26940786663461) (lf 46734143692805) (lf 1062977070778040516)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 130303739076749) (lf 14832738501) (lf 130307900350637)) (node (node (lf 8117414157133615939724) (lf 123156845821996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 20669939748) (lf 6510288969) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (lf 24741763391523) (lf 69823216672815) (lf 123160269373598)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 128104984289447) (lf 954875284611965060) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 7449468967) (lf 123709085524113) (lf 1648386740300103726)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 105015642742935) (lf 1008925627771322520) (lf 139105067180253))) (node (node (node (lf 110512261243017) (lf 3375401) (lf 110512261243017) (lf 110512261243017)) (lf 125905692565667) (lf 140200551866543) (lf 1013431976714764448)) (node (node (lf 1946329107) (lf 3473751) (lf 1946329107) (lf 1946329107)) (lf 32438613270563) (lf 57729259970569) (lf 15638257833)) (node (node (lf 50029725442067) (lf 1245208) (lf 50029725442067) (lf 50029725442067)) (lf 35737416622121) (lf 48933972369429) (lf 811059)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 12416524441) (lf 68725987057755) (lf 14093884494345342271550))) (node (node (node (lf 112710479093893) (lf 3473717) (lf 112710479093893) (lf 112710479093893)) (lf 56628540203047) (lf 106115691421881) (lf 1053968771944571042)) (node (node (lf 117108257235077) (lf 3375461) (lf 117108257235077) (lf 117108257235077)) (lf 26941055131685) (lf 1794253) (lf 16040943843)) (node (node (lf 51129505521685) (lf 94569274638376) (lf 51129505521685) (lf 51129505521685)) (lf 1466419) (lf 119311307415701) (lf 15638143161)) (node (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150619963546) (lf 105181121517887267174711324) (lf 3416479)))) (node (node (node (node (lf 4630814725) (lf 3490067) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 35738356244511) (lf 6510338139)) (node (node (lf 82209907429036952849055752) (lf 3547567) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727112241161) (lf 11953868503918762827780) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 8707709976289488486540) (lf 14832738445) (lf 130307497500845)) (node (node (lf 2214846487) (lf 138550008840236) (lf 2214846487) (lf 2214846487)) (lf 20669825044) (lf 53332287332377) (lf 16980598971))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 22541666230281) (lf 22541666230281)) (lf 6778298403) (lf 106115691405495) (lf 53332690051105)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 128104984289445) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 12819243183) (lf 1728595) (lf 139654017663206)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 828762948696850582) (lf 6376087579) (lf 139105000063196))) (node (node (node (lf 900812294652502148) (lf 3522857) (lf 900812294652502148) (lf 900812294652502148)) (lf 125905692565637) (lf 7084410014100092207262) (lf 1859683)) (node (node (lf 1677893637) (lf 3277149) (lf 1677893637) (lf 1677893637)) (lf 10994736881380318609451) (lf 99135754527523827993837576) (lf 1049465172316979368)) (node (node (lf 10404369013426501148690) (lf 94568469331996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737416572945) (lf 51133264076869) (lf 2056403)) (node (node (lf 53330676293661) (lf 123159530176596) (lf 53330676293661) (lf 53330676293661)) (lf 11585104751532957909018) (lf 68725718605853) (lf 140204511576254))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (lf 96218610196643) (lf 106115557171361) (lf 13134568226422340206660)) (node (node (lf 954848892909928580) (lf 3506533) (lf 954848892909928580) (lf 954848892909928580)) (lf 11068532859376786292748) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 10478164982626875768844) (lf 116559507521576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 417811) (lf 990909030104334484) (lf 15571026104)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 121510733455517) (lf 3547567))))) (node (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (lf 123705863905425) (lf 106115557073053) (lf 139103322218701)) (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (lf 100617059360931) (lf 869299194305052832) (lf 130307766132963)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 97318390292621) (lf 7315497029) (lf 68726792429645)) (node (node (lf 121506572230805) (lf 138549740404776) (lf 121506572230805) (lf 121506572230805)) (lf 12550856883) (lf 12618104419557378146326) (lf 8389615723))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (lf 15235063971) (lf 69823350956079) (lf 69825498701855)) (node (node (lf 11879456905) (lf 3375433) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331929636) (lf 125908377215173) (lf 108203214782563847118798918)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3288719399) (lf 44535388905489) (lf 1135037413930401964)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 11437512780695877238806) (lf 123709622493337) (lf 16846119099))) (node (node (node (lf 9740205152083120300036) (lf 3244321) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 55528088969221) (lf 106115691372703) (lf 12986944728738332016672)) (node (node (lf 12013723795) (lf 3424597) (lf 12013723795) (lf 12013723795)) (lf 6789194545579406164104) (lf 1646665) (lf 57731273498665)) (node (node (lf 7969822190145161576596) (lf 94568200896536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819226791) (lf 679955) (lf 974947)) (node (node (lf 18144022470681) (lf 123158187999296) (lf 18144022470681) (lf 18144022470681)) (lf 12953526455) (lf 14832853147) (lf 2089087))) (node (node (node (lf 9887797121270329483268) (lf 3457325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368103) (lf 35738356162593) (lf 6913024035)) (node (node (lf 5704425477) (lf 3342687) (lf 5704425477) (lf 5704425477)) (lf 129205167038635) (lf 128107132035209) (lf 7449960491)) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (lf 106114751783081) (lf 12544200348022960848916) (lf 137454121795762)) (node (node (lf 87045020344130017658339344) (lf 139652204838996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 53332555702301) (lf 3195139)))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (lf 8265006124671624773776) (lf 864795044787617948) (lf 121510330736797)) (node (node (lf 2214731789) (lf 3350935) (lf 2214731789) (lf 2214731789)) (lf 819750800968704162) (lf 46734412161093) (lf 130307766132901)) (node (node (lf 3691241495) (lf 3309933) (lf 3691241495) (lf 3691241495)) (lf 103915460059277) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 6936696433977169445004) (lf 105564659515436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824083) (lf 6510288981) (lf 8523833435))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 69823216705591) (lf 140202833862875)) (node (node (lf 14027202705) (lf 3490121) (lf 14027202705) (lf 14027202705)) (lf 92919941079177) (lf 117111747289221) (lf 108203214782563297027211302)) (node (node (lf 10330573015638421438472) (lf 3441021) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4228243499) (lf 1513262256791060496) (lf 69826438324271)) (node (node (lf 86441664369572614550798358) (lf 1490998) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015777091735) (lf 15101272265) (lf 208915598884956))) (node (node (node (lf 110511187370117) (lf 3211559) (lf 110511187370117) (lf 110511187370117)) (lf 88255274378863047984037892) (lf 105015911309487) (lf 123710025179297)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 8560118009301034123400) (lf 48933166964745) (lf 128108608659657)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 1450033) (lf 14698569875) (lf 1007699)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 106115288604825) (lf 9224371956933029675162) (lf 14093884496544902529086))) (node (node (node (lf 95118293082253) (lf 3375413) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 1441187619047604256) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 1053944579064430763) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 981871590655615122) (lf 1277980) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751733905) (lf 121510330785989) (lf 974951)) (node (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 7010609527555859234970) (lf 68725718491165) (lf 3293443)))) (node (node (node (node (lf 4630618117) (lf 3326223) (lf 4630618117) (lf 4630618117)) (lf 2617548835) (lf 1564735) (lf 8265136760400524181660)) (node (node (lf 3288604689) (lf 3473729) (lf 3288604689) (lf 3288604689)) (lf 22542605918217) (lf 55530236715013) (lf 1062977070778040484)) (node (node (lf 100615985488019) (lf 3342703) (lf 100615985488019) (lf 100615985488019)) (lf 6936768500368374268044) (lf 15906480325) (lf 139104127639725)) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 20669939732) (lf 6510288921) (lf 17114833147))) (node (node (node (lf 22541666164741) (lf 3244315) (lf 22541666164741) (lf 22541666164741)) (lf 2751766563) (lf 69823216672799) (lf 139652943790238)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 101716168335497) (lf 1026932878649892996) (lf 131407143526567)) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (lf 7449600047) (lf 123159329734856) (lf 140203773485287)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 7010591510958326464662) (lf 6376104027) (lf 139105067180221))) (node (node (node (lf 756688309946753156) (lf 3408169) (lf 756688309946753156) (lf 756688309946753156)) (lf 95119098552453) (lf 140200551866527) (lf 1013431976714698912)) (node (node (lf 5704425491) (lf 3490135) (lf 5704425491) (lf 5704425491)) (lf 58827831877675) (lf 57729796874249) (lf 15638241481)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 35737416605737) (lf 51132995625029) (lf 679987)) (node (node (lf 53328528777241) (lf 1638472) (lf 53328528777241) (lf 53328528777241)) (lf 864792845495894168) (lf 53332555816989) (lf 115457101795695841518534718))) (node (node (node (lf 112711552835717) (lf 3506485) (lf 112711552835717) (lf 112711552835717)) (lf 10846928735012546469922) (lf 106115691421873) (lf 1876069)) (node (node (lf 117108525670533) (lf 3391845) (lf 117108525670533) (lf 117108525670533)) (lf 59926672416811) (lf 1925325) (lf 16846282987)) (node (node (lf 51129505521677) (lf 100066832859176) (lf 51129505521677) (lf 51129505521677)) (lf 450611) (lf 990910679573217476) (lf 1900760)) (node (node (lf 123708011454623) (lf 139653278580836) (lf 123708011454623) (lf 123708011454623)) (lf 9224218816401005428890) (lf 123709890978005) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 3522835) (lf 9463472261) (lf 9463472261)) (lf 6644129827) (lf 69823350956091) (lf 69825498701915)) (node (node (lf 9731940489) (lf 3178821) (lf 9731940489) (lf 9731940489)) (lf 26940786647049) (lf 11953940561512800755716) (lf 1892455)) (node (node (lf 18143619768341) (lf 3539315) (lf 18143619768341) (lf 18143619768341)) (lf 8707709974640019669132) (lf 15906480269) (lf 139104127393965)) (node (node (lf 4228128799) (lf 139649520484396) (lf 4228128799) (lf 4228128799)) (lf 1499191) (lf 48933972287513) (lf 17114816747))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 40133852274697) (lf 40133852274697)) (lf 3020234789) (lf 106115691405487) (lf 12986944728738600517712)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (lf 128105521160357) (lf 6912811079) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3473791) (lf 101715094446217) (lf 101715094446217)) (lf 16040468655) (lf 696403) (lf 131407344877742)) (node (node (lf 12819095703) (lf 1523770) (lf 12819095703) (lf 12819095703)) (lf 855785096552431766) (lf 104576584825608357357961242) (lf 139105000063164))) (node (node (node (lf 24740957921293) (lf 3195179) (lf 24740957921293) (lf 24740957921293)) (lf 774711505958748292) (lf 9371810785588751483038) (lf 6913040483)) (node (node (lf 46730922074117) (lf 3211615) (lf 46730922074117) (lf 46730922074117)) (lf 10994736881380318601250) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 87421711769747) (lf 100066027552796) (lf 87421711769747) (lf 87421711769747)) (lf 11215841098488869093392) (lf 51132995510293) (lf 2056371)) (node (node (lf 35736342700049) (lf 125358553464916) (lf 35736342700049) (lf 35736342700049)) (lf 11585104749883086422042) (lf 53332555767885) (lf 140203706269886))) (node (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (lf 100616656707747) (lf 106115288670369) (lf 13134568226422340206628)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 11068532857727317475340) (lf 5436448837) (lf 1941613)) (node (node (lf 88521223397525) (lf 123156577386536) (lf 88521223397525) (lf 88521223397525)) (lf 3959873587) (lf 990910679573102740) (lf 15571026104)) (node (node (lf 106113677893777) (lf 2064508) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 139103053766813) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28dc1564859924621625ebc417077528de51b885897ab28dc4554bd38ba215a245bc8b709e52f460ea846c979f29d44624bcd91ee215a5e5c65f0cf92f2631e8128978f099c1534bc581c22f0e2ce81e302512f0607285e317752efe34087530ac92eee2cd8bba977b124c5674bbb892615a25d8c1d717612ee62d78bb78dae1dda5dac79714012ece2cf8bb1808604ba5d7c3cd0b621dea5d6c4090f892eae1e483ba97531b4434b4ba781c2159209bc137058d2e9638f87c497471c6434b4ba184fe0ee25cfc4ad0d3522e646e87ed89e61fb445c4b9d80f20c825cdc26d08560e8a5ccc34104520bc25cbc8f110612e5651b882c8fef21cc43a87f70ff224bc47d87b10e9a19fa5c9c40305ce0c7a103c37914bd07d60fa820697231dc413883a2971f1b0c33e86850cbe092c12289990daa25d25c6c67f17171d343d64b898d8e09c41534a998ea21d2c54c4b878ece0fe42a581b902dd2e1613886c905512e0e0f18aa50f592dce2fd8b729703180c2d2857e96ff03841ce48cf9272233a132c387087a0fca130c261000e09925bec51b0de613ea5bdc5c702dd2de6102836f079e122221dc08108762236409891311192dde0db882181560222074c00301d21f8c492882096eb097412a800a96e7152c2be4b718cd2129c367869896df096c258869896db04540444b6b84660e525b4ca5116bd2d9e2a58576926f24dc49c886e96cb03d42bd48b381560cfc04447e58fca22cc2794b638cbe19fa5b0c9270fcd2d7e3c287ac96bb248c49742138dda1d041a5834507e10836106808304252d6e29f858496b3137404a84d88fab03842cf83970eae15923e9c7d50e8a1f4a5abc79107b52d563a587510fa12d4e3a6875116a31a0457eca3107291fee2f087fb07361d443ab87af0ace232e49788c79246231a3fdc87310ee1fdc3fd892f11962bf25a7c76d085e0e925a6c7510f5d2d2e59f80891693058422883f2967f0b8459f4b47907e1fdc439839c968b0f4c3bd4b43894e1a525a0c8b509e52cfe22783f090831fec4204b3d88aa115c0444b3b85c60fda59cc79d0f46280a220c43f08812cde31187d0966b06c4599c3f307ee2c560da8b1496630d8c0444b2f880a1f02596c45307750ede141844f076d2bce1ea8af2965716ac079814485bf0be418086e505bd2ca63cb87c0964f1d842bc4b258f322c8e3cd84fa9643184420587c0963f112c2268088963b10f41dd4b1b94e2159258cca7107352c5e1c7838d00152c561a1808896271a0447d87f910ea0e72588c6690d292c3e2398a9b95820e723fac8710fea2a6a586c45b07752c2e28b85150f792c262d787768f0316c43c04b0793fe28043cb871b0f792c163cb87bc96071e8c1fc4b018f0a1c243d64aff8f161eba57ec5670e9e1eba57dc8eb0c8d2be62d4877c95bb0c0456e87ac95ef2464498427d84a20d8c13e82ca95eb09fc1c483bc95e716cc36d877c95e311243ed4aef87322bb65188680888311040444aeb91f624644644ae9850611141df4ae791e224ca572c33d15c706d40444ae18ff221d256fc5b30f012b7649888679232219a56dc367011123de49688f695b3110c1f94ad78a9615e256ac4ef09da143c25d4ad38fee23b2568c5b315952b3e29f8564958b16cc5624acd8bda1ec241ac92710692a7654e88c495970f4c3c04ac993360da44e64ac78e361efa562c6d70ef92b0e234839315832854449485f924e217a55fc54d019923e649188f88d471a8c3e74a99953211aa55ec6cd0eed2aee54888e8957328e442a4ab7837a05ba55ac129156721ec49c882895630204279880f124e22d230cc4f90c312abe1dc83bd037e0462556c7610ada1a62555c6050af12aa630887c0954f1b343bc4aa5948a11ca551c89911df23c44774aa18b5a1df254fc643125724ac54ec92d11d52a6e449847295331f3c53dca7b126d24164918904952f12c42be48858ffa221254ac6d90d2d2a4e2f181dd0c852a4649c8936951f2414491893c951b188c3ff88cf0b092a2e3118642951318443e1487f924621fa543c585150b24f4541c92311a52a062a5876694ff1bfc3df4a7d84e21aa253dc939112121e63fe887894f304ac53bc87114eb24b44154a738dfe1eb248dc7590f5e246c49c892894e3293c43b4a6f81da15342bc4a6d8bda1eba103c207011129ae1e9877894d3246c3ac4a6784661a5a532c081008e20344928800902f17443d547f381021fcc40b4a6380de0222530c5e90c85297e11f839494bb092c1ca4a5b83ee08240444a5986ee0e8a52bc37914ab09141ca4a5383c611b2528ca19125d293e3fd88ca949b0de41cb4a4b86420c7411282f0949329142364a478f5e29164498a43925a24aa520c3cd147f16b43bd4a3d91ea240649c89009477224451cc93910f528de4918894946b000c04087e7124e203a3f5c0030fd31fac3f44a338cfe28c643a8a2f923223ea512ca25072d28b61bc839494570ddc1ca4a2986ee0e5a44dc7fd1135289e2fd860d09f5289643b87fb1196288e29f85629443224c50fc92d1189287600184f30fd2248445b4a1b8c061ef250cc7f710e5285e3c587ac942b24b44384a1388020f9c18e4a11840207c40444a0f880e080c2434a0d8ee6042c2cb85869417184c27d4a09821e189421185850eae0e92503c5d70c3a190a502c4a70aed) (ReplayFast.packedGroup 6 0x53c0ca851f09f5330e2048cc2999f0ddc66789e512ae2704070841919ae2932667cccf137d33863ee8cd98c36223a667c3770832333c6708cd919b6297c4c94ce1928e337e6648cdd9126285452f4ccf86ee25546678cd919b6259c06c839699b703841cb4cd98832335e663886e99ab078c4f64cd3810224543994cd1903a20ba667c40d19851b9e3738ccd8006218c16d4ccb85ae2872664c35708d5331e51c8bf0998b0f5c3bd4cc38f821f14660c7990f3632fe38f84fa997b2fc444784170c361f7265dc6ff0cfd32e636686690d321a5c28b84b4996f2e540974cb581060dc2659c241055932c63b683a2995f1cdc35c4cad8bd207740bc4cab8372031408d4ca9880201bc18b4ca78eba15e2652c7f311cd328e39b866f0df932861c3825104fe0ef41dc8115089e0224028836b058d327e21e83fb078a120457b81151925327625880310e420c8264dc2e318f213ea64cc38f18aa183c0b284fb0f4a0fca64bc535016132561bb88d7072e322650a887c96971e9c2e74b418cd61d9a581c38708a62c0a56cc311061a00ca49cc37b06fa1faa496c92718e60c7428c857c924f146c28b857c924b058422883ee92470e1c22989218f460fc248fc7a315b124761fd836506da2466220890d811205841f748bb8b8e1e9c45d8907871a0fda478c75d0af523963b2857c91b7256c122896a91af0ddc1d248bb8f4e002c0b6838f07ed05b60b6800a915f1f8c3f5884d116e1c1c12748ad85ce13ea455c4011695223e3b98c888fe3223c3f8483b911e20ea405c88f101513ce47284f281032394040400391ca000a428c92110a120964908824914b2484452489d924e2d023f3c9270fcd201e4938806901b249440640bb913a02ea42ec89d10b921a644e88689113248c455481b925a206a2dfc92d0b7d212e4968888902323c4408484991e2235a421c8f1115d206648c8818813b246404e481f9232241a40ec91911591bae49c86ea844324e41104815927220523acc91f0eb1206e48e87588dd7243437545bf91b616fa279c8bb09e5088642482209033212c11041af908606ba05dc81f0175205640d80ba9023207405d409d90320272040c8150101203640680808fdf204404040038fde000a3f8c7f1000531762ca8c5c96970e1c5a54a098ee62822644c59319112c3622d8b0c99270e1c1dd4b938e2e2e4a59fc387167d0ede1c383b6969f0dfc5a747e188a61f8261cc3451871324629a8088991f11242444c8d8cbe1aa2645cc010f5d322629f810b0b090fd61fa808096c3000c5b08822922717b448947e18f461f82409c37d06f6090c3f54439902610e23f3c7e70005321e13882a8990b0b9418c4c83945e1a12445c89d1115221e49c888695cb02ac5724c818eaa19fa534c93914d131fe0ad83de98fb035c51a4c7b85c60fc263cc7a507e120de17282308fd3056c00187e9106d22d62798733116a249c4884b0d8c622c3463bc75f0fb931d62e285c10fb92fe65fc839698e7146c28e831c98e329441ce4c6f8ebe0ee2636c38718d310046344c6b870e31a63d282e707e1319e12289f298cb1e9437687da98c708ac3b34c618c5618a45584c5f8926156c2b04845908a020262ec63f0992160a0f3c08103ce211640689251089118e042808308c52d7639b87da922703945ae488d8f0a1eba409c88d01010fd6489881287df0fd43af83ee98b71cac35f4c59848a265a62bc377172131562e285c707e5314e037818e98a30fec2218486989f0f3c2454c4d90b60a9a2adc7530ab61a02439c78510e52a365468928989703fc1df4c49890a122c0df8ada888b111c2228088988f092c11f8980988b0ddc52f4c4386de2b6a37bc7df0fba1d7c37b83b9050a1cfa620c45908b6022261fc7af0e9e158261ec53f0b0d30ee38489f296bb0e5c439c87316ba1eba61cc6f905d930de12882e3062d30d6171823098670de41cd4c318a8a18742c14c2f8f0a1f42616c06f03f206623f1c9250fc6000a450c921114130ae085812a96fb03fc2c348039242200a569c6710ecd136626c8583119e229a469cad311a5170e3ae87c10f7e170c5be4c298326063c2e1851d0c292ba61e18ae8984f1dcc4d94c2586d2120a611c397184329c42b14c1f8f1630762f487ae917b22f42794a758b3a038460c48718b3a03842f0812f14ea21c260dc26707812f3632f86c717122f3433f4c19825e305e53b8396982b0ddc1d342b787760adc1e04c138a56137a571c3bd07760d1c57148cb980e232c3d74c118f4a0992607c7510eaa1ec4606c8fb0cfd302e2d986db00aa13b2604c6650cce2872603c5e10ac5301620c837f08d228ec5f84c038b5e1dfa600c74f0ac52ffe1228bfd86ee0e625e5c267077923162498bca90e321c44628bfb87322fe63ab856295c3233c42a485b95c2216a5fbc7b11196158a5fac8f90cf92fce13f8aae97e3042c3b983a497df12fc3554af786da0d9404448fb95ee23ea5d8c5a50ef52b9e2d08bb090632b9c418482d924620b2419c5a50aed1ff63fe8832901f203c0404bed94ee04ba43dc37f0832042c3b983a50fff21ec3ff889108d92fae1e98a3e97d30f5451f4be7882e12225f2c1bd02e12f8e369877697c301e418f4bdf8b661dea3fcc7f910b52f762968081117e249440643398e3e2e72177c33905dd2f6e14283b897b3)) (q (ReplayFast.packedGroup 6 0x1d4c3554d91916e198c3f54d8f86aa109c2354d8d90be203a6c5c67105161aea6c4c3dd065e0b6a6c3c80f046e1f9a6c2c37f17210d86040886d06c11c3e38784f3121d22e61ae81df08e517c645c85f09b07068c1ee42398cc608e26c0c26d074535fe0ef87ee9afb00dc12382ac9af71d3c3c987950a0a22f26bcc1cd08d935de21683a49aeb2a4432a861b0fa135ce3cc879b1ae335b44f94d6f86b20ab20e9c03d03a604ba6b6c71909f535ae20b87da9ad310dc21a880e9acf24e445b4239847219fa6b2c37b06fa090c6b14c1b882e306a6b1c7eb1a31358601e81df025d357e0ee846c9abb14146ab4d5b883e33226acc71b13e514162b185050ac9355e3f688dd0be535560e6841d08d9354e1aa841b08d5354638d87c29a9f07340d581289a9b15042db85629a97067c0d087d083d721140f54d318f22189c6984d498472198c2ad8a68820304044c24d47891a00ca65ec86f1472233c65e4d4581c2042c64a4d438e561aea6a0c93f103e1a9a69fc0e1164534f637f87bc820304044ff4d3b8b5e33aa69cc37919b534de428827a9a6b02fc07d4d338a82174c2b14d3188661f42693c48d0a412d8e25286cf0d29040608089e287272b041ca412581b207543fa4101872625540928b631a4e27340808d2f847e266a080c101137d26ee34088ff11fa21e452783990eae2e9a080c6c306f2336c437887710ea21e44438b970ff228bc08089bb0da627cc4fc865f0d0219fc29f8d2e93770de466d886f110e21dc5cb88750ff204045178a4f01c2275c4dd89f282030de436180e10dae1b344d7899b13ae27e41e380430b3e2ecc15682a90256025c1a7835104ce09ac07f819d091612241de880f0816105c224838b071225bc500800b0f2200341ee81530fcd018e11f8b7f10ea219c43b805f06020bec0318061020134be37f86790f7a1e0c5da876b0eb134b618082fb00ca0b5c695c7e51009349e4e68d2592c226ba5b1c9cd081226bc533c3c7131b122c242844715ed0406070837905aa0b4c16b88b7117a1fac3f9854302a604044084961878e1de2092c961131a04941ab899a9377167c5df412581c226ec62c8b7f142a224c43a87f90d8634ac15682a708d607340ef81d5024a0ccc533841f137d299e62c8b7f10ea1fe436182ad008628bc5da87bd0dfe299c36989f316c627e2533cc5916fe21d44338877149e349a4ddc6c30dae26fc4cd89d7149a0d5c11f80431a512636070898d1376299c3de8bb5164626fa5e1cb7f14ee2eca591ca4d083e348a533c6c301c21bfc4df89f3149a091443b8875172e28bc5d9867f13ae197c4dcc6d313f1263607086d70e3626fc4eb87c506f2010c2cf840d131a30624dacac108d526360ea896e92c3038453389b506ba0d5c1aa8961131a31644cb8379149a21bc43b88750eee2a445cb8a4f145e16345df89910b5e26540f18a751786344c01b82a3021204145da880f0fce1ef43318cba92c3299c4dd8961137e03845268877172e293c5d9877713ae16bc4f6853f1a0125864dc87c50f7a10345da88db12c2107c6918b7e937707544dc8bd10f8926e65e887170e3e2c8c3e049b594ce038469581e3039a077c0ea8d25137626e412287770b5e2dfc4da887500861b2c3fc82ac9a4b0384526887710ea285452787f910ce224c235841f08362ed43e087bd0dfe2f4462c87770b1a34b42d78995101e0c0429f8d249a5b1bfc62c87770b1a349c0218d2d0559316611f8c589a5b1b2c4f94bd1881a25ba533ca6706ae266c38d87bd0eb61a5c1198b7f142a224c4df871b0f8a1ef42068bb5083e2f444b74a6781c2299c0e681df03aa26fc0708a4d10ee21d450a8a4f10ce224c235841f08362ed43de86ff0e36266c407823f06021ddc403858d0a7e3472695c7f5137609145874d2990b60ab2693c991101e14fc11f83011a4b201c68ecba7002e14240324a678fea347438d87bd161e1d6c53347f58fea2932691cac108d9312e20b82671895348625e872b0d71347e40f88749a3b263468dc23f161d346621384290fdd345e32f86c70cfd345629687e5117d344e3c8841f166d3446120867e9a1f03fc0954d0d8dda1cfa685c0bd023134260f181d512d1341e29f859d178634162c28d03919e20a2680c59d01b6178c2b14cff868e0a4267ec791166d33ee33486cd0d2d33e62f1856899ef1ae435e83490e8133d63e68cf3950a160a678c33f0e7d33be249868099db174c2ef88bc98fb079411b824318f92cde3b58b3699d71b4c3be4393872627944ab89c106fe03842c9853f19b62296085877306fe21bc43b8a39119e2e5c5f883a70b0e04ac216842b04e2010c01e84c18fde22942604bc9821614fc2ce886f10ee233c5cb8a4f179133a632f86aa9793223c5e48562977f1b2c2498bbe87270e4c4df4cd78da61aea667cc890731330e30f862715610e4e66789550726278c2178bb50f7a1bfc3e0841706fe038466d886f10ee21d451c88cf172e293c43389cd0812330c11f8ce10ee6164c0858cd7074e04ac14d830099c70b54333822099c3102c4b74cd78b2614fc085856302ee04a2661cce1133d0e4e1c989cc80bf0d6402f830087270dfc66b8cc3132608fc1c9887d17e10e4e50a884b0726338c06c896699af0dfc66b8cda99cf1c7c672c71709f5338e20587c50f821e0c3cc879b07ba) (ReplayFast.packedGroup 6 0x21fc06c8a43127a2d7c3d78c2f0f9e16dc28586e10be13b662128ed7985e29ee53d8a529a0b073c3128d0502593b5636d87769da712fc2c448df91be18b2768ca7917fd3b3e2ea85e511393b36136826914693b2e14b812a9d931eac5288bfe9d2b0e5c74a87ae9d8f1b246f1c7710216166425f8ec70b0e1d5c3a983a71bc61aaa763c77111b22354442881f074e1d543554abb8fa22aec3214ec58ee2042c25f8c3c9d87042c0964ec18bb22ac275fc5a519890e061c083a69d7b09c4212876d0f0a0ddc52c8eab10fa24d44a18a150f5a1ebc3e78c2f1c6a297c285872d0b6e1c3a755c377113621e44428eab08d53aee079857e9d7309145e64e9d8f1230c474e87ae9d6f1b643be4eb58daa1df2759c3d51d113ac62ea8eaf8f121eba756c7af0f5a142c2ea88b69d570e8c14a83948c7b1db43c283771d560e8c14a839510de2864548892f0c793aae3c2887d10fe290c49e863d8f5e18f46174ea98dfe33ea6a4c6cb048a124c5a98d489d4f105c0e284809d4b11ac2398e01084207945584ea38d9a1df2750c35d03ca11ca74fc1c102353a7652188d091a7234c31f4e9b903e23226e7c61b1b9d3a6606c81d517db2fb41ce4e97942a3a443f74e95819e17442bc4e93942a3a461ce83951d1f037449c4e8d901e1fbc3f3893901a60e5a640cc81072931de0d981b718ed399e0ff81ef088a399a745c3cb1d131b643bc4e87879638fa610c0e1184224d44978879118e2fe2610c0e1169a1ebc66d874f18413a1638088b69d0709143428b531b913a0658d839c9cff109c2148ab09cfb1b6c57c48cb8a7e17844654c078a7e03846034a9f953e1eba73dca91185d39e62368b95025929860eb8a608d7f1b5435f4e2f9c5e23aa409c39710260e7273bc8930ea228541ca4e7594862d7a547ca8f0d5939ce05981109ce323bc62e856092571eac495863e91a7234c2c14e6f8ba21eba736c6230c4a10ea63bcc77077539ae1c4828b078139a670485889ccf2bdc24144b5896a1c6428a87c30eb61a5a732c66d0d321a5c38c84b4956b2ad446b4e4b910621fc424893d1c952a8e5518646950f0ee41de841701fe2a1c3e94e638cd213dc3898e4799f6391c34a4e61901a20140324a9d953a15825e5c375179539763c68e5c9cbf14fc2c14e5d8f1e2ac272dc5830ea61a9a72cc66f0ecd395e2548b649cab042c2cb8bf10eae16126d3c0d91b4d394e3a986829ca30424197843a978703845e14ae781b22b9a727c6ff1a2f091468b4e4d8b2e294c44888cf1522392e2c2874f166d392635e82231b81391e01884b49c8b09145768e349c87305c0944e41897e1a9a71fc6d50ef138f630d87d89c77127c3f888a29c7316cc5db4e3783ba03942398ac1072d38d61bb8a549c671e6c2fd87c09c6316a45f14e2f943e158a716c4931375369e1ce8a7715cd242643c839c920b1a9c4848905109224f42c1874f1b7d2b6e1e88e2b1b4e11140f78adb090538ae0ff836f091538a61d38ab30255389e2f18e258a7e158c2c18e23943e2342710c0e117922ffa70fc84910ed38762d78be29c3732241d34e198b4a1dda70bc0e119292bae57585609c2b092c1ce4c83990621d25e3c7f9178d26ee07089ba9c2729a44374ded821603846f64e118dae1a52707c5851a0604a2706c7970ecd382e0eb81289b6712fc6d94e0990922422703c6030f81373e6e787d89c0b1c4c6b64e038cd21af25eccbd908e538062118dff83a211b26feca71072d29d60f18a749bf729143d64df988da2b0469c4df7868e0d243ed4cb781ba2c3c2398013196d37c61a08df09bd303746f4812f1056285450f8399003a2e9a6fac24d073137a600980151bd131ee1c68c7a9be70e3c0b283f29be308a41764def878e1dea6f6c425192937ae1bb842507491f5650a8a1f0fa92c761c38b1c9b0f090c6c349bb848a26ec3aa87531bd32c6c1cc4de78c36071432a480782f205f40d28067100e203a4ddc245137537961388b910d5a378e40f88809bc315dc2bc8ddf805e12da063c0c70235324632a865b0c623242478c8f10a2a329a5b6c3c5088a0ee41dd828d16d9367e3818d9e9bbb15142a38a1c9bb70bac1184dd987120e2c0054dd78212041451a438187020e0c3f34db38ee21b246eb87550ea62e446d985829baf1dc413886ab12162424442884917221d5c2c14dd5894e1a643b0857a954b2a943d94dd38e721f6a6e8c2710555373e39586a69b9b297c11f88750ff22e126e5cdc30e12372651789310f5936fe3b586230f99368e52883949a431dac4678a910b0634843e64d498b3617843d7892f11f2231c49484930d962eec6df8da30ac21c1c38087570e92150c2ad88bd1a92091c3f84dc79a7237165288afe9b871c246884dc18d7a1ae41a4828e9b7f124c3658dbd8cfa1d4c2b04dbb87ba02e46dcc3db07ba1b940ad883b117936de06d81d51765368e2a085d91b461eba6dac6d7180536ce42488829b6314fc2c985e10f5624bc4638daf81c2158a6d6c593159d36962ce85e11b4a1eaa6d5c593144536a6444892e9b4f0f1c2228484885b10b421587ee9b4b24bc46385689b4724bc46385609b430d5c5c14d9f8cc234420cdc41d033611b26cec9110e65366e19a832b054d066e0cd83dc9b3306740954d97865622d26cac27b05512e6e1bf8b9a9aef0dfc0838d769b27))) (q (q (ReplayFast.packedGroup 6 0x3f4638484931b793f3e3c28b369f9b1d8c37e4fcb943e2fea483c7a5120d3f2652887b09f8f0b8418b4fc58f4e05a41f94c798de631e27e1c1ff00d606627e0c5ff0f8128162d48a049f7f27dc21289aa9f7b21e47484fbb8e0e3ee62f287b29f6f1e147828b5f0f5e1c1c7dac5d515613ece50a8a43073a0e547478f629f6311b44488893152228543e7874b07293ebe7ae83b904620d0c22f4fad848608dc3f543c5878a0eea422c84503d13eae20b84190fba1e8c4df4fa996aa2e427d3c38d0ce2094461a4cb39e9e15e2559c6cb19650ea60968ab30751347e3638d1e9f4b221447f4deb8eda37aa68fc65f0ee209c45ff8d1f0d55350e1338d429f4705a40cb4fa18bc6039429f858f18453e7e3d286f307f13e763b086949f372ed47ccc5fb0f793e261e78051028539363b58e4c993b12bc64e4f5f807e3d7a6edc6731bb531762f087850f5e24a45488dbf0b1e233c29f876b0c4624bc4638561126623bc62e8b37066e2d6c0d486430c7e026427f8bdc8e5322fc29647238e4613dc3944a878ed62a1a780c5451e0139363118e4c9b9b0ddc6e64c9d8056327247ec76f11f93d7e2d08f889cd3166473444b98ed63d7a25ac4b50971399e2038e669cab1dcc72a4de58ee2379267ac76b19e909fe1e1827e9197163c4654e65800e3992650c3c9194124661fe891899370e3464d4ec58b223b12603c59d180d338e1c28ce2990b1c5464248c58d8a23127cbc3cb1d69376e1c68dda96c719a45b14f9599ce266a59ac083166935666ac899a99471e7c6514caf8cde32ba785c7a51e15321612a8c849f2706640c9807302ca002a64bc06f192d3e461148290999f0ddc0708ccf074d3e3e2e885609f1b170431b485b90b60e5274dc65f0a7e12fc2c884930d563a6c2b248fd8b2212fc29f865f0d8a124c34088f511fa233c4218a4f0b0e13742b280ff006a033c0a44f8b94d223d27c4c52b03c2137c668ccd102593916363865f1c893e1e17383f684c726244fb823304c60ddc10a83a710fa285447b8bff1e0e1a0433f80dd113d3e1620c8c949f071c5c3df4f818216165c70547ff8ffe29627bfc8fb0f613b1e1388ec69efb29443d94f7b810601447bcc11b02953dde24b824d0d013dd62cc8e428617197c362867e860701b4002803100460c2c181830d07e602c4290818302dd1b4614286d09c0710f41c383b88da31b447014f718f321c4c3df4f21887a1e747b84e478cd21ae467b84f70dda391a166cf2100b20b327b9c3870506113c1dc4f7187fe0e1c132836f07753dbe20586130f893db62058ada984b10246124f6b890612141b38eee99d31b146744bf380122fca7b4c6c50cbe33ba7b3c52b0c8d3d962008165032d2fbe362865f17dd3d8e7828eac9ec3124424b8a1c9ebf188c59b874f0b053d761de81bf07713d6e3d184530fb53d66245848308963bba7abc84911f938f63958e3c9cd31dc425f810b1cd21a9a7aac38b023136f63d8892f118e23e46de4f5384960e6a7a8c06b031d3cbe3a287ac9c13160c70486a6987f287c5218c3e96df2dbc2588f2f0cd63d3e3078f4d8bfa13ea7a5c57b0af2145425b4f4986de2c0a7a3c28308b20ee279fc2c900460b3a5f9c38917e52e861c48ba09e5f2dbc07b87610af9364e6c9858698231be41fc46eb85b21baa1b7c0c51e5d09fe1c3843d07fa0eec1dc828304fe3cfc1b4836f011224640dc8c1105d93d163b484270e621f3a7a1c5130a7538be0ee85e31c5d3d062e887c08977145c25d4f3f87fa3bbc2404c8b99160e6a79ec481069a3bba79dc70711793ce64678b5a9e6f10f42414f358c4e1f42717ce2f0c852c7e0448b1f091206dc3ee432583ca119c1ed8219064a28d2799c3f510722ac40ad879307b93cc60f18f0c9e5f06e408c4f2d81ba00e40974f2b8c5e1e843ee4f2980b6052a793c1470042052a645c8771432293c4978c8a9a47348c1ce4f258bda36aa716c59f0d9638b2791c0050012098a790c2c9014e0b3278fc0e501b2253a78ec1dd0c463c6278dc1dd1e331e1478bc5e9153d30763c28c1c9e2b2a7431f4f13870e19a436686bd19ee1ae414587a50dda1be43b38cfb0d2a0fe40658f118062002a482c4bf0ed6165431189050e9a1d4c67a4f0f83622082786c0430b4204ba785c7a709f50d1e1a1834704613b2e76583a69e1330043d54f07848a0df406983989e0b1e1c38087ac9e07175c30f86429b2319846c84eaf879e0dbc1b3844501123a1608a83be981b303458045dd8bba3aba2f7c39d072a0354071875106f62d343f587ad0bba17bc7424f018c3a317244fc5070fc6227c24e4eff8e76112c3ed4efd838218d277dc14d03660522589c5790aee033c2468b1290a321443f74ef986560c9c3544ef781aa0e5a77ac3950eaa1a02779c23d0fd53bc612286849ddf07fc0f780888a3b064c0c7851d00f5313e0fd8c4e98ef1124242848318ee22ca776cd930b05058e0b185ce9dd32244529486b8842108c3f9880d10d63ba42ea85e5117a0d7c775c7870e0a1eb2774c80d10d61ebc3d987870f122ac4386835e9dcf078c2394ee586de0d9c1e88b1f090a2ddc3ee87df0f3e38fc39f4ee38406122a770c5e10b3a308276fc8fb16bd29e62c9810b06ee038453c8cda9dbb042c1bb8bf1192a21f406e8a151d193b6e1bb876d0f0a042c5f88c9510fa) (ReplayFast.packedGroup 6 0x3b7480486ff082e131c2a98b2b087a110402982629dbb18143294c9781523b72595c417202e29044ff86bb940232a44e643af880201642d48fff071a0b8c3ae83f1062a0ebc1fb81bb11e20c7437f83a904461d8415980071676328420b90110ae2144c27d86ed0d7613b436086c31dba325c5958923087a290480b4b2b882e131c2a98cab1656098c2218959930a27e44e689f3135e345c3b78eab11fd098e4c282631e8627fa131c9b313ee25644fe877304e2197c08582629e8727b43c28b37128624ec43c88f714861eac2e88199019e3d0c68b89f29e8727c45ff89ac9dbb16a459e8f430c6e181432a4ca993f224b675e89ae8d77138435d84c491e316a4572833d0112029c05783af0ae313c427586d309890ea620080590b523ffc3b0838d05c61d741f8831505660fdc0dd8317068e08c4572891d0112029c05783a915f21b4c26284eb075f15c42b7819887530eb46558b2b07ad0ace171838d1cfa094461b82b3046101661718401071a01642d288f10ec21d741f883f7062a06ec1d48251186e0dac1a38088875310040038b3b05c60e3402c85a511e21d741f8831519421d84302892d075e0ea2650c2550d1e0c7a496c6050b4a1154229877b14220664079844307ad0ebe1c682e307e20fdc0dd8637075e2b9419e8653015e02221d7c2e3071a0c7418b822319510ea62d2892c80b340441c682e3000e2cec200805901e616b447887610eba0fc41fb831503760ea41d7831d062e1bfc3478233044629046508b3d185a174430784fb201e40244ff8d058f6624d443c839506ee303c4d54ca18b5a32a4496c6dd0eed0ebe0dd8ae5067a02240538145029a0ebc65543a9862a0b8c2008c3719420dac59e900080b310040038b3b00b2326c63d838d05c60fbc1b7875d02c20ea403c87a30f0640444e6892d1a0a3b725cfc2550e3a2e7a76ec9ed14023b747f2c425135d3b762358fe5112134161e08223063e1bfc4f689ff17062552496d01100b2100463d82e307de1d740038b3b193605841d489cd00f21e0c1a7892d186e0c7418b80cf0d1e08cc4f689ff12aa27cc8068fb310550ea657b892d02fe121a02cc2e300b224744e68401062a0b8c1d4831f046601641a7841720223414229846b112628541ca8ddb86ee26ba682c41713da11ac4488a910ad728047e789fe8753016418a8ae51a0a06ec19e808906d60fa4171891d069e105c808838d000e2cec20086ff06261a3c1d489231dba1b743bc89cd075a15ac1188ddb019e1d84798c92709f53b761c68671051632a22b5c9ed08d6224c44a8a43105a15ac5af898713b23cc44ab456b93b6262479889588753001c59d868f00b20c545728d0503760cf4044836b05c624741a784170ad6033c76e901907513b7676e89c6a03311ac44a882d201b26144aa8f3113ad3b764aa89af139a042c2cb81e3156b1dcc55a4d0585c6001c59d8401032a241c30784fa8d1f1c54806456b85c6016448e833d15ca0c541c68007167610040cc818f0c1e0fa40dd84fb011219cc1b5876707ae15ac3bd43a993d225fc4d48ff7138d09f61bb8bf080b30c5420b838d05c6001c59d8401042a016413e805d063a0c5c3478223044e1b7480784fb0c1e145c80c8513010a020c0588eef20360fdc3b38ca902fe14f4229857f0b1a0714045898513da25544eb89af0216010c3b983a91a0a09b476e501b871a1d743d18fff0afa11843ba8d0b077940662208b3d19520fa40ca81b5042132a61098ca8a01f1bb4654c4c30d810c561718007167610041c6807900de13ec2208b3d0ce6241c3d281bb115611841a3834b062a1bf213ec2e3000e2cec200838d04a230dc654807909f619cc4838347203101661718007167610048078251186e32a403c805909f609f4483901983760222807c41720220b8c200900f1246249421e844f011232a4111822709861af480bc9ff139a27e44f690158ede28044aa90138c463b5a807c00700ba0b8c200877907ae11ec220806f063a403c0585011800e2cec200879d0c22339c3e1500f8a2614da806c71d09f53ffe0038b3b071a23c47ff84fb201719cc3d287669f4b40244c28fa520163b7c342500b935627c475e89c8a0030cf48005009930a27cc803c6c713f13e964fa89b113f61a141bb8fa51721400648e846094c715dc0c3857a91e30b8c0038b3b08020e34478900104aa19b41a39007095a13ec38a8907063e06ec53150078cda09542bb869b0c1e1c5427d500191e20b8c0038b3b08023d2c80085770c1e061c802c90709f540061718401071a001c25b85170a2a14645f0831d044e2b940ca83e90ecd23c617180071676100463d8c9b11e2183c03c80cf01e615dc28b84ad17c20c741198251069e2614800900393e61b2c4eb500192aa275c0218d2907393ffe251860f0aed0a261118229051232a448c4ffd895203dc2bd4ffb81b207545874ff98b66130a7fbc46b158238d27fac7971fe71efc28d87c09fe301046094fef885e32c27f6ca1514862d341cb461989ee18627f5c0e312713fa653b839c967710040b487a7162e2cea490c44312413f9e21f83ee9fcb2a4459b4dc78bc2371a7f1c02b00f53f86124893885d70bac4834fdf943224bc5804fdd9292269471689a69fb724bc5af4fd986f23d4a7ebc7d1066e1f327eac1e1007a04b27e9c0811229)) (q (ReplayFast.packedGroup 6 0x224c0cc87eb148607f47b189ec8d7707140cc80cf073a21d450c83130ff224bc38082ad0f5e0244760455f800e002407d855f038a06622afc9cd161e11cc4498a1511ee290c1ca87af0eaa0d34340855f13c50d364ef80e112a504ce20082e3062a04c41288925075e105c27b89230e7a2d8402c838d062e31cc11183b907820d340448133033230b450884e193c625541f4cee113d904ce0038009026603ea1d7c401062a0b8c128892512b2248c09884fd09ee2d8402c80071676328439e813f08020ea41d786ff063a0d3c4e689f313c6291c38085d9116e11ac4498a15072a0e740738938875f26144f989f914020a2676f8d16827f10f409f4251826213dc02c8401000e2cec171831519420e340048251123a248461b831d062e31cc37f851304661cf409f8417088207fc0588199019e03ec02989af130a40244f98bff10de21d451c8a2f18ae1a144f0849313a904fe1718401062a247418b822302620c742898c7300b2001c0048f3d069a246477780b1033204fc07d4251826210041718315075e0a241f48ae509c209444ac831f02c23d0a270c3af130910fe5608a2887d330dc4c24289875e1004171831507de058414443af96c210041f483af18f61e8c35d43e985262d8402c8401000e2cec171831519420c7418b86ff046640241f489f2875f0a4c200800716760b8c18a8ca1069e0ebc18f86ff13e627e44d783a917990ebe1a784170802001c59d82e3062a3284119843e844f3b1c4eb41318802001c59d82e3062a328427d8c9b0ce61e9420b8227063e0c7437e8233069e0cf41d781310e86248c21fc9f9135e2cc44f94131844e0b8c2008007167613ec483816102623ffa1d7c2e30802001c59d84fb120e058418a828992b22612113c007167613ec200831505c6241c0b08959130a089c5b08ca113e61bfc02c8139201227e41f48d17124623e47ed8a00844f001c59d84fb08020c54171890702c2256465083a884270c5c118833b06e504e609882890ce22d84200800716760b8c18a8ca1071a084c1138233048a0c7c4e489ab0dfe0ddc1d78138844f10040038b3b05c60c54650822713e50ebe20b8fbf0f4631ea113c38d08020b8c0038b3b062a328402c8b61051204c44d98213044e1bfc1f486c32006278c4d78e35143224bc3d687b316be1e0c2e885e114020fc44f68c0308aa16bc1d78c9087d3341474183131c6a0e742af89a6862721d450c8a2f125e2e32113c31505c6100418f8223044d084e4d9898482730c5c118834f04ce11ac44888931472290c79783a2826310041718131071a19c414582310626001c59d8315194226cc4c2822713e504c60988213071a0b8c3388401124a016418a8007167600242a887670272113c1f48089032e07e407d41398516002473583b902720462109c2e3000e2cec2008c7303064012098c401000e2cec1718315063a04c463984fb0dda19c414590008263100400382e3071a19c41458315063a24944918059001206540cc80fb087e113c1f480890426362c36083cd077a04c426184e1016110fe1458e6b02660ee2144c059062a0b8c0038b3b0802002448e843f051210f464f8c9b01f631cc0cc4289871a0b8c18a8401000e01645b089b3123a0c5c53b8db1087e08cc18e86ff00123b2414489771dc60f4c5fe80fb14320664497881685133b241c682e3062a10040038b3b194201645b0891d062e29dc6d8843f04660c7437f8289124219c40048ee3141e0f4c07d8199031e17441f4821319ae3f245fe8fdd13553e9e71689a49d930b8c2008059123a29dc4f180e11d9225526d8c401124236c2764c3d31dc529de20082e3071a24845b08a771b631e145004a77887e0164003800905c6100418a891d16762d843d48a77033203ec64f80cf1366328418e86ff135e27cc4f1898513da17847644a7798e6185221fc40105c6247418a8059063a1bfc5b0820303f63bbc21f8c7b0f0629da5fdc0e10bc216743d58935125e21e44638bfa94ef278c4f68db112a91d0653b8128844f10041718315044e08cc18e891d1f4e0b8c491834f139a2804800872b0e8231ac20b846b15320e4a800cd8b0d821b4c2614fa785c60c54200831d123a0d3c1c689cd135e3e9c3d183f1082e3fda7ffc2e3062a100418e8007167613ec64d8ca320013e9e4e689af140210947fb4b61800e2cec5b08ce713fd3e961e38e029e87146c0ca4c978eaa1d1c1d14b6196c227fa633c56514e22ffa3a0c33f0e812d86200879d0f7d2cc65c48ab918ad2cae07380d716c239ca523ca010f0a291c2354315800e2cec2008079062a326a4d9c2811f4d256661b88f186d62cc21d4cc6713090ace307852084c71e745544059871a0b8c0038b3b0802404402c85a91ffe1d843ae83f107ee105c18a81bb19420acc1d4823311e20c7437f8e312012098c0c1817f0afe12343bd877708f60ebc27186370ca227b44d98a41130a27fc4ac9015139926ce7d289b313ee262472289fc92b33a0c4f843af967a114c0fc83d684c70b8c1c6840100b216a47ff875d07e20c541fb81bb11e20c7437f87610566001c59d8ca1082e098c221845312b1098e1c680590b523ffc3ae82e308020fc418a87610566261402c85a9000e2cec1c690111ffe1d74171840107e20fdc0dd831519421d8415983a911e20c741d78c970c6e) (ReplayFast.packedGroup 6 0x1bfc58242a3930a0f1c4e68fb5114615cc151811d1a021382151c8a31f6a15cc1518d018b5e3f22151d02b1f6a228c80289ed01c21d2c66d8877172e16346b08749149e141443a8a2f10ce308c2e881e314ea34046998de90e8e27cc4ff83a912de1e5c58287c10dfe1034202867f133626fc1518d2c9147228c5834ac38b5e40c2451c9850cd23ed43ba858d0e921d2c8158cdb10ee293c5d3848d0d2a228c3a58cdb143224bc37f8f2e91470f1c1cf89cd0cd21dd43a4858d0e96336c43b8a4f174e123434a86ff0d3208cc070850510ea219c3fc8b970d3e19dc6b088a31eba0d5c17d8301002e275c0218db7054a0194196821d1a6e2022451c58d0dfe19dc2638f5d06ae03843a58cdb10ee2e5c6b08749149e14145d3887510ce308c3b582fb0602005c24f88a3101634740ea85db158604a40318e50a05715cc4f14fb59f6a26126d8c59f1b613ed63bb8fb5160d40863b789e0a03710345634fb58ae61b343698fc89a7b34f433f4f3d878e26ba754c76f139515ce2b989cd078e403a418c603161515ce65d857290330c4c1ae8355172e225449787070e0204b423687af03523ed22b9c573204216343ba85a50b522c1c2618745130a27b44eb81e3008620644f983a92006406c7d98f3d14320c4c415835d06aa24bc3838701025a1ebc0848fb49033078c3a58c1901a619dc3348ea90d7a0d741ab835504ce20641198fad10621fba40cc74b183203743a38745072a21dc43a8a19172e24bc09687ad0f5e375c2f285d510321b943875021a0420f2c8155021a0422c1a81bc76f13a9408681087770d8615cc3a387450e961b4c4f989850752275c1ca804310ee21d450c885b172e28bc497835d06aa3ddc34087af091a17442bb857f0b3215340678e99025625bc6eb80f7042a002a754c74503c62e0c7548f3ca06b1dcc4d55025930a0ea44eb90030086216c74c835712de40944cd50338ede260a818c76f13d540be3b789f0a05b010c60c45738ae632ee1e5900e9547078c551846c8ae727fc2b98cbb204f16944f64cbba00a1d2c81090270f2e1ddc81086c310ea28bc3a389ed13e60ea465d8a1aa0432af4583c76f13f115ce0f190050e962c1c2c685a90ae64084813c397072a036481350218f2e21dc43a8a1911de28bc44a846d082e1f7430d86430ba21ef437f8747130a27cc1d490030cfd15ce2c681e308ca04741eb90050e9640841cb8395019e03642b950218cee1e5c43b8a1911de2254239846d082e1f7430d86430ba21ef44c283571ab12c1e232811d07ae40143a58777160e0e5c1ca80cf01b208cc8109026960f1dac3bb86c3200a1e5c0f1887710ea286442088ef145e2254239846d082e0ca43ee861b160e26141ab88b90f2e1d1c4f983a9133619fc34090250dfe141c4b787bd01b21744403801702f92c1e0f18bb7130a275c1ab85a11336190c2e88b06a0571ddc36a90298ee61dbc4d64573846615cc813d023204a236a2b9c5730eea4082812c797081a2aa2811cc4718b225d2810c7972042289c38990230cd62d0434d8389071612c400550238ec215bc34d50218afe1a343de45738eee2ab48108573144e1c4c34e50218f2e1ef42be84b10d1637647064c7f906a31fa80fc7610dfe1a5a80ecf051561406e3a5901987520e52418ccfb0dfe0424797883102593e762538f9d140929ce4978a72a02f1dbc4fe501594660e52808c7bf0f8217fc673500f8ee626ba639c079062e31cc0168198a01b03dc257857ea00b1dac500500198aa13ea7ffcc6b09f5377e3088a2705ce2572131c40504c500be2bb802f0af12c2e2bb85791616377a7f7ca2f0cf93fae095812f033a025c1b0487390e60e52754c2331d513f264f98fc913ad3f7605181989fb71b4c4eb4fc99c5a278a42dc74b10b60ab27aecd5913fd3d0e4c98ce70f7d3cf63a58393872611ca394c80d0a021ca43234f379ab21efa280c6430a02191a76fcedf1dc727947a789709dbf289c4f14ec98f3a1f02753c41f08d9392e1c383bc9b63124c5d34d8b8daa0f545504d058c46392a66ec3cb0ef9335e247856099630ffc3df4ca187fe3e9421e8779056a120a64dc0d301ba1fc261bc4bf0b052f36039819690a33fac1ce427b90a209ea110c66304410a3e114828e971b034c7d64a99953233742354b3b81fe1622401c23f07390aae13782aa808b011440187ee96630d5c7734a9583ca1fca53bc37f1fdd291e3118b371d4e190a507c245055126ce1ad8ab0856f00d475b858d025a03fc15b438386ee109465842c987960b22081c38302060e9a4acc3c71e6d24961228d17123328c45164907848a2bf468b44bb8cda12ea40bc60b0f811aee1a587428ae314dc058455f87fa38ac2208f6a8977094c54a43af95f2130a18acf5d1ee60222128c5af0985084e2f08aa4827f11ac5228b00826704e407d4131835204a207dcb6108020b8c1288923062a04c449284f70e7a04fc09983af082e31ec3c18007167632844ac84fd00b20e3407d855f0c12146c18f822307720f3427040fb85c610040038b3b062a32841288923124a2564098813300b213dc39e813f075e105c63d875b071a0024119831f042612ec28d8513014e02ac0cc80fb079a324c09a877d0ae21b722afc34f201226144e6821513e6278c50084270852157c35d8b0f08e62f64067801101ae)))) (q (q (q (ReplayFast.packedGroup 6 0x259c8368992a0df41bc83d507da0fa279283bc5ad1ff216cc72389e30b66163483d907720fb2f5c4b8507b97ae259283bc11d073e16342d985ad1ce639bc4df9071200641bc83d84170926091483b8b53166d41ee3ce83cd070e16b42d98c7b07760fc41f98113022a04d409e816f16f6002c27a87c509662b62838cbd712d541be4cd896f20db188c8374e7392fa256c5ebc6231ac52dae2d685b3079a163408e8b6b139a28044f68bd70f0a39cc62e9071132610044df8379083e344c4a1893b10f2222c521839520da2d5a739cc5d12f92f5e1cf89851ce60e1c202840117ae26725b5cb6b1401366e55389f696d72dac4f64a37916a363c51b8d9aa0f33f5c45a87cca0ef250c49d887911ee3bd283acaa713d141865608a2c96d72dac4e64e718a7e24ec4a08a1f109239c2723c6cd1c8d2dae4c285ad0b1a0e7c08e8b6b1ce726fc737c3790f22188c68989431282226c43c888b1092363c753819b03ca278c1fa8b5b104e39cc5264e59827641825b5c3cd0b5a16345b58e6f13fe266c3ce8387026622ac677806f03f230b40c785ff0c2605942a88e5909f539be311838705e60d5c5eb8e6f082e41ce235889120c7224c5488a1516aa297a5ebc62313ca3ce44488893119e2a4450a8b5b14be03fc5eb8b549e730d5c311846b08e6105c0f283bb016e03fc79c4e6f8f3a0e1c6f9902b07720fc40b48df10aa239625b5c3870b5a16cc1e687a90f0a31748388993026633bc6148b6b0016224444980731522290c7e787af082e17441dd813b033133be0758cee96d704cc2d687850f520e1c1e68c29001600340398e6f082e0eec1dc8115027604f414680890332022c2e88c551a321ebc30a8939126a145443c8b6b006539be3c28fcf08da24ec0e28a431cde0662614c387022605940669063185141c64e79069154e277a837c1dd06ae08fc2398b0f1122224c44c80e3152228544778a5f0c8e2d5449c852b1a31358e29f8e2e816f08fc1ab886f1122297c1ce846b016e0dec0738d62a0db2bfc5af82450dca1754835c5e50e1d41a611f86cb1b97372c384875518ed419e01d89389a370d5c68d4d5b847e28b45608d5aa0cb066401986130965418e0a0906183f22b8a6ddca2d137d360e6c18dba9cb31e6472c47478ce21d1a42dc00910b538be0728e2ea0bf02d4192505d88122b1a82dc79f0f4213ea024c0f1009207e40a24b6589622d9282cc2851d5d2d763cf8b5ca0af0a1475782cea0ab12c412e869aa0a708140f980889b93372433f505187aa38fa827c1f901110a8e151900ea08b100c3df4e0d92b638344ba503f8f2e1f6a75dc6111d7540163d0902899df03c4005474785161af2151c2a31d0e2c1a151c747175e0a8a3a3c747160d2d461e6877a841f0214107474b968240a23a3d0450da61b343a382a3148240fa3a3d0450da61b343619005054629043a5897f13d227744e8824509261d1a3a5c79719de26044bd897d092626043a58fa112b61d1c45190228e8f1d1c3a58b5099df1e5c3a5904f072a21d451789e313e633bc4eb504f848a408c4ef8fa1114625aa826c58f0b2a273a825c0f1209301240a6405380a64122192c1d1064941260fc814ca07f27b481f898513e6411e4f18d4913ad40fe81f8986a08b0a8c1e68778984f1dac61350438b620f2c3bd4c1b88d6306c15250418dc2365a677c74719dd316e13384bd18b533be3658ceea07f1d1c3a589e513ea276412284930d962d42151c2a312a940f60e68e8ca0771cdc33786c09e7f0a1479f8dd8a0731e7c5a0503788a60e1c1e0503585060222819c7a120521a62817c193032e06cc0508210a05710141f950178c0e405a296c52d0c7d40a625684faa043183480bc7191609403633687669dfb12b438e869c9d53183c8064b2d870e2cb263bc31307292b0e29184de90b70a2c55748198f460e1c3b34749881a35423a2cc7715e10a8e151877b0ed6216c40c90170e8a3aa4814902b204203842248ac30b1a1d243a58cdb10ee2e5c5278db1205e3a248198043025603fc1dd83bf0ebe3bf240cc2a30ef21b5455386d310320a8c42d8feb976227b242dc85b160d3bf61c48df70521399e7338a6690b70a8c3bc86d5154e1b4c40c82a30ef21dec2c687450daa2a9c81b90390c721b0c08e90051dfa26143a3874b008609141ca885b10ee21d41a78b970ff228bc154832713fe370c4e6900f13363fac22480d90906101c4b74efd939240d481d84490ebe1e841dd83b90d6a3bf43ef50398ed62ed4361811d200a40ec81e89790ee640e44bb503d8e8e1d2c122839510ee21d45cb8a2f0cfe1bfc582861115ce25ba81dc9c9206a40e62248af10fba1ad41df83b903823d5281bc2a31fb61de2554cbb5155140c65388db08e8b1d145834ac3958640da3a2c2a30ef21b544c282a30ef21d1455386d313da2ec47e4502b976240c2812c9dd0c16259a808c5ff09f53ed67d988928ae717442b94f2f8ed6405a3a2c745160d39464ec8ac7132138362ff8ce48e8b0a8c3bc86d5154e1b4c3a288199f9226123a2c2a30ef61de436a8aa70da640140f1858d0d861d143a58985075227cc4eb9025072a010c4ff8877143220645ec4d378daa27e268ec1a9025934061338417077d32ee1b783f2854732ec15140c98f2e1c6470684fb0192173a451c40d20210a8e151900e8ae7) (ReplayFast.packedGroup 6 0x363c8378c7d145904d654388928223418475340b7940227b42d685b3016e0f245b5858d022204d457a813d1396270c4e2862319de12fc1078962827b16b42c68cef0279087e075800a822327340888e6e827b30b44f1411196d627e408885ad016e278c31180ff0b660f242c68b5b11aa2a0c40f893d1a2626fc1c3813d0772099c3bc86c30db227cc32f86ab097e275a09ec1150792163407f862316b62a0c49e8d13137e3dcc044808b11a223dc46c889b0a7e04f42d98417076a2cdc3e9878d0f1e1cc410f82cf069e15ac4eb8405097e0c5423785d103a2234c2928ab0843f2cdc3a687830d861b644f9856b13ae124c33e840514fd044608889cc841f03947134111816e044410783c907160eec20b85ad0b1a278c311891b12dd083e1e4838b077a0a0c411814305761de2088c0b707922bd42d68b6b0b1a087c005804d022227845eb896c8223087c05b83c9073e050c168820f07760dd44df87910b5a16cc2c6811d1d12114432f8d131276206c29f89cf0222259a107c1b5041e117a168c0b70792050c10f8af516d60e1c72583bb15c62b94050800b0b5a16cc2c683b700660b4436c84b309ea13dc2a886750ece1e7454e89e288a341c44ef43b785621de210fc0b707922bd42d68b6b0b1a0edc4df8791083e11444f0800b06f214fc6cd86231a26003446589431276177c2e9888b10360f741ed86e9043e02e450e4451816e0f2457a8451109f01340054451816e0f2457a83b7137e26f42c68143038a39640f683750ebe262422f897307660cf436186d9058e27cc005865f0466107c3c882570052188c6898abb128624ec2e8888b11ee0f740a781971a7a10421dbc3c9137a0edc4ed84510111208e4de882284ef1f9c4278276927f2a4449f40e9803203a249fc8cf1202160c3a787530fa234043554827809a03c44de8143104707b4044411183ba188c25f8791083e344c1bc8abb1286250449f85e70bae226c445884911de207c23783dd0b12160c0ed815101721d4c0888823104e22741fa872d064e1aba4edc387175526f602881f90285267e0f6904e931340d41df4973870e0ecc22f833d059d246e2f181dd15761d3c71748cb937a002c0268791083e050c0e28aba816f273405b89ec904b384c51640b796d6163405b88251312280c4fe83cd0b6616b44ed89e70a7e12fc3648d490bc227dc74e8c3f12e6267c4df878b06f22bfc465891b125e039c06b88c719ae30224cfc9890b1a26dc614899e987f03947d08751119530a62c680fb15c203fc0898135027a30f400588d100e609746a38c3e95c30e1c7258cff077526de1c38357047e417c664841707760ee407f826715c230f2412d0630b6616341cf811d079a16b44be89e113ca273c31184bf0d923c6c48289670e5a1cc4412899320ce174461489bf1a26250c44d8879111626da614c3871cb230a2833c7850c46223454f8e9d126607440f288ef1562149431f48258c461e141ab823f089e10a483385830b121d5c2a38111072a209450c892f1d59419e11f88d911a221e442e8a4314be0ab48338eac95c32b84153506398ba27fa05bc0b71401417e4488895119e216461e82a701fe099c72540b7930a02dc737ce6f0b5a278a822c79d20893ce62d689669cdf1634616c62317f314fc717896e950f285450f8bf8816f2dac05b8a87137e344c4a1889b10f2222c2d6905e950f188c3ce8405079a30b48478417089d02de5b580b6889f0d5c83940b78b1a0e7c08e80b7137e154c73740b7879a0e1c202879d1692423c22780890116105c2c68a87211a188c79c9063016d2a1e1e684050f3a423c20b8a8706ae11ac44888931522285452f8751166d423e1c383f107723d0e1a08f90950f10145434c2d8b5a1e744c988ab01f633bc7a185ff185942362a983870f3a2d242c68999079a16cc07d8b3f0c4614fc4ea829101120ef407f8113026a2d6c61688d10ba217fc3098a1f0aa213ec2b08767092619ac4f8508b85ce1bf2543c79d079a266c29f8623070e163407d8b3f11560a4404583b9077a2a1c20b80ff026a1cc45ad8c2d11a2233c54185d1143e23a449e863f0c86158459b84ff03a23972844c46b08da0d744224c29880230a2843c1ed031d42160488844a1031e441bc8ea71aa6066c422841f012e11aa83ed08120f9420e4b684bf12c9345623885010c8e0d7468a4c5382ca314c0445081878208a41f8507f8bfe064a83ec3c107e20d041484f1783ba3c5a83dc35708e53f76235846d06ae07744ae4a238bc60394511431587920e1c7258e59062a04d47ee4aa9881a2aa283bc88714d20f741ef8661083636366c682da9ecf02cc07441db83b63d9a83ac35d1a3107660e481d90fdd21467d68850a0df10a46ff4e5f8c46397a428c8510729417e4db897c985304cc6778c29033201cc00549b7936e0de43c8841f1d4e28b452683dd08d6090c82f4c7d98fa2932192c32508d541b6309807503312a76311853f18ba25c44ec89f503ba178c2498a9d0c85366e3118cfd150a2d6a5b5cb6b079238fa5b5cb6b139a16b42d983cd0b1a41b44c489db13ce25cc29f80e51d02366a836c5ad0b660f342c6906d12fe27444ee89690a7e039483a8e81848a124c740506d8b5a1634836862318ba3c6c4b3506d8b1a16b473985b3073e047483e8e6f20ee26fc201906f139e)) (q (ReplayFast.packedGroup 6 0xd8c19c48d390de22445148a2b08d6039c11d835b06a628d2456c4051c4d19161ea8eb680a707e402980eb1ef518f6311858f1ac50a0614086bc82930f5402680f11df6046c0a445c386c63f1a03dc07b13d914a65288a28827b0e3c3b3409f8b2a1b2425f8eec80f701ec4e6409b8dfe1a1203dc0b7013e25dc212807b130e026c504895a813702dc04f8977084a01ec4c3809b0aa604740b98fcf128621e44428377072a37ac1c18a2901d3085c08680e8813f01ec05b809f0b86109405b807b013e170c04d8553027a04742948891112628e450a8deb070638d41348c5713fa18f455e88d28a53357c29489708b8726c4465895e813f02dc7f2809e80b3016420087650eba152c2a6800b07e23aa4456409f813603cc0b9807b0aa604f405b811d013e170c4488893147228546f5838304d218f61bb83951452090c7b345c393fe14a6235863d08d9027e4d887851f9e188c4a1893b089e226c521846b20de363c3d787ad06ba17442f285d51f6e15e42bf870f1356152c36f902880f702dc2e1809b027a188c4bb842500f6256c0ee8d5f0ffe2244449889914722a4450a88ef1bd62cdc3e9810d021e1e343c78335145628a410b80190fd628d445b85e70a52191203dc97706ee10940798ebb0c22098c4df87911a26250c44d888511163a9c6f583dd038a03fc0a7814503260644012809f081a146403d45c3813604f405b89791b36098c212891712de07746af87ff1d562244449826d04e223cc4a18a39142a37ac51480cf0b8615e42e886230fa21f4c322878d0f1e043c45a45c388061e743b2854b0a9a170c4ee49e188061e743b2854b0a9a27746ef82e7197e1f0a4eec3f113ba0fda48bc377084a337c4ae8fdd03ba22443118c7d13ce2664119902316e2130c4f048b58e6622d448b85290fe528260ee85e91c5d026e04d89cc93c31b343348e4919ee1c4c67d443f9a0a235a14ac1dd087d026e4c2809b12f2188c4f1842503ba0ddc71b89e7052a1ffa4eec1bb02dd026e4b78623013625e44b189fe93b721f44e5ca151c692726073849b18cd258e2128eab128630ba04dc9e30c4625e4212809b137e1e446c387d08137026c4bc41db898632e204dc0b71392163c3ce8405084a026c09984610016272c263896303b623a44fc8a39119e2a447ed8a591cbe316c3e949cb93e610948018d3d13ad11863ce840501d60e3c0b28df307ee0b9c1708461031e064c03c9010939310143ce809b026635444e186130bfe002c4e3c38f02ca3e1c27d49638f3a10144b185d10f86079438f871702d213ea4b1c07301e2101432181c50332184c2ff896309f5270e3ce84051aa217fc309807304ba2e4c27d409b884a026a4bcc0b7135d258e38b904490db09c464644c984e229da1afc08110da0d7a21fc0e5087e11b2238cad5006213b2123c24719ad083e2ef88b483b7109462b887d110628e443f8a1f11de224449e862303b507960788bcc812b025432441db8fa21f4c3a7878d0f1e1cc468a81d103c904f62d6813d0b1a02dc0ed89a9138e27744b484250b663fe429f89d112fe26a44ee80e514523a0443789e9147232e462b89ea83b704f42c680b703b6258c2d98ff90c46270c4e289791346288c072820f119a12fc43c89cb17fe32e44e441db827a1634739813d016e3fe42d9858d13b6076c2128bd7134d076e23881dd1526273c3118db313c232e44ef86cb1abe224444988991472233c54888f711de282459b84b916aa076c3238cfd0e9a132412386809527357c44c88ef0c462a4a55dc0e5145111c60ee89a7134a178c311853f0c862aec47488f311d61e343c788cf1522226c50f8e5f0fa611c42b084bf091e365a4edc5b313b63ce254ac1d1152938be524888c827b16b409e4dc3a05215f2680c02b096d04f64f68985016e27344d7813d20c6370a65cc6cd197104f64d78ff90b66278c09e84251a021e0c6c38b369a03163468089d7200610942c68d3d13e53406212837719be1ea47238e51084a3402230c1b508c107960f287f31cba33b431f84ff0ac12bae3df87c10dfe17445758ef09c4f05a483f4dc3884a279475589431f9d366e21289bf1a26361e755894299cb33944c8413d827a351e20289be9a7b124c29f86230f821efc2e886ff1ce2158459b88c90e9a3fba65cc6691b821af40038223197134063118db313f133fe38d90448137113c4cd4097812e026a67ec3a3074a04347664cef80e6419266bc49b0d0131f651c8a911f5130a6212841f13412fe67a580310af52dae767880e95cb0b847c84ae38f16209256ecd531b0d2a7607680f5001529fe516886f1432221c44a9080811f1e141ab8b010e122b7409f89350852109c44d8473011e2112503c5ed0cfa24d4446482586f22092501c7510e9a405249fc8cf167624fa4fec9f5119625aa4f3c46d1122224c5488a1516aa0e5218ac41f062a33f205bc3cd016e1dea4edc623209a2fe24dec1a90b0917362e6855092e719f449a491b847e2a6c66448d393f6232e33e8935183919f643c889b0cf921460b090868cfb0764237c85106fa3bda0eccd8f03b211b483a847288bf17a47f644518a02281c55843b78cbe1b1c6e14315926e28b2168d06f1b1e1e1444687ad0bca17543878ab103ca41ea04dc09b0c8d0b3e1ae87ee85770e1c83e413d9a26250c44d88791d4e) (ReplayFast.packedGroup 6 0x57e0708985084e10a447e85eb0bb204e4366815f119a24d45af86ff162212346d6415f913612ca09cc98513e60ea45bf8a19112a24bc45c901c822f26143c28a870c7225542d88a0712de07f43ac87ed16be1ebc37f85d1011e33ec5768233079a26bc4b18a2b1582057a047c96f130a27cc1d4808f1336045c53f89bf080204e47c947ed925224d4548889b02be30ba3acc417083e10944df89af070e0f341dc83bb051a0a2c08a81130112412c005449f9a7226fa128c2511c8d00de4ff8037130903ee00e8938806f03ec4fc8ebd135e0f344aa89b701c219dc01b88231236336c5bf837b04861fb406fc46d1b1e22e481e40378f0a107c2138429137e0e1c47e85eb0bb200dc1ae84671a3239fc45086650eb203841ce8bc310ee2e5c52785931b5a037c24f403791fa17642f58429084e1e144e381df1a3239fc33280370eb3090c11b8fad12723a342a18e12806f03843c2839d10ee21d450c8879172e1fe444a853f0b261d6449c80371a1e306a4e3c429084e03842398b0f112622541218237142a20b474685931ac123f607087850f5e3fb449a8893096721e445c8cdb1aca2dfa1b9c2e106e506864e387a509f503ee4ff898501f632a20afcd8f08da068484440fb930a27e40af8a8713fe26dc33b8db513ae1b2407d89bf1a72107c41140fb8b3e30842ec85eb0086281c4b780e10f0a0e1c47e899b01f62b8407f812b105220ac4168a91142a290c3ea8895072e2d7c24a88b90e1e24e425949b781c21e1480489f307520e7450c83131046225449787010e0e109c21488b91d821eba329ca4514d9057e4c289ff13f21e140af8677150e18e44aa85b1140e1df44b786c30dae07f44eb8ae3028e053407f80350a7e164425f8c3d11b2234446a889b1116290c40e908116be1ebc26f89bf0ba217ac2ec8523136e1c3c32986e10c3633d2571ca0712de25545438639019e03c4075800b071223f44cd8117026626fc526841f10de1fb4443908091fb0d5c48d823f082e0e741dc8bc710e9057e4c289ff13f21e148048a870c7225544f983a90b62281c6e5896f133607f408b8147029a044c32f853f11fa2b8c4eb89bf009e04cc005411792de255406780f101d60e74005886f143204cc4438895210226fa066c11702be03323e4c74d12021f2449f4b1b9202197c6748bcb14d12bb62d88ea28f931f243534ad58a7e164461b4a9b8bb21eba549c6c51d352a2e32f86c71a212a1e3e3855308ca18ea542c1df101d28d651c8a9114ee350c3e7454f82ca40bc7b280cd00f21d742a789c6905f2a145aa40df81be20ba0a0c49302821eaa504c3451495270e61e8d03025526ce6ae8c0092f30c9c1af4951943e3002460c00f1cc121c60088a64812b03842ce85e10a7623ac0f0809510e114b63f98cc3118214b244bc3330d5118ee31d89cc8c7b1e74597463b8c7a278a04eceeb136501a63c281e31d220e744048d1901ba22e41ae803d1122224c44b8b831522290c4468ead0bca3bac37080690f9a18ec04e4917943224bc7db48d3848a08fc387463d8c7a27b23f6c7851122224c5488a431fda1f3c5af85d90bd61cb4387824d0fd9208e3c2886f14322a4444a892f0f9e11b46c788b916be22340e6880f0a161b842ec889c8c7b18f44118ee113fd20be01b812e9047014c4a88c5d12ad1fb650a8fed072e17646b347d3903e20ba31ec63d13c510fe085843e89df226447788911522140427786428f1f0d5c11f8a9b08d11e362a0854302b518f631e89ec8be714142dd85f28e5f336c7f08b7e8d471b6c66e463d8d46078c69f89bf0e5e101431e896e8e5f1a8c0f18d3f137e1e742ce80e11e822a1c4758a8a8d7f26bc4cd86a58f3a17d41c3902b02d23ffa164c6d5050a0b22351c05312a91a7633586968beb184c2c0c71f0f8514ee50a8fca89df13bc2fa88dd0fda1e343e887cf0c4e1cbc1fa44ef8f1e187c3e844b39a321b843e744618eba1e9c3d28dc2864b0d54558405380a62802167caed14550a0636a867105010a560208ecc8293226c43c847308de0b3a074c785084a28e454880e911ae160461740e986ee109451c8a9114d21a8c1c1405380a627b203dcfdf14b9014e03d8be900a502de11d87e680a705244e280b7134e109402989e5023a0ddc5048fcf128621e44428a29072a0e8c0748dea841f0f543bd4141828224ba0a4c05320c5050647c88c71ca61582029c9e3139a163c02989790282351c6164141884a0ddc19240538b1e25e4212829512f201ec05b814112f210941bb8c2d096601ec1ea8eb5098a25e405b814900aa1b6c60584ef0a1e014c29d41498292130c10741498f52266c5b084610292002a25aca2b049627ca0a0c42506ee0504259c9bf064b10fc689810d1286226c43c888b149a039c19241419ff216cc107814112dd083e212843f021e043425988d3084a10fc08786230a7e28e44678a910706397c59b87d304ce1e343c7872b066a1a9435f88b513aa27c4249820f1e2912ce212843f021e043472388d3084a188c51c88cf15220e0c72f87d30d4a27e20a0c425087e03fc2d987a913362d8423084b30282002a259c6d90e3609644e184b50d390506078814086c705a42ff81e484f3085c13c433981ce126c58d8338864b1e44753832514590ce60738df48283095c0268073006633bc0a088230966))) (q (q (ReplayFast.packedGroup 6 0x15dc3448766895b1d743d287a7052b40a42bb428d86ae332411f844f1532224c44a86290c561cb43988a4310b22d7c156870d00822ac2107c6c30f8e119434f82a300a6105c20f89bf070e0eec1dc81150226099c7a1827713362f545bd820e84ef0a8c1ab823f054e215442b8901142a1aac3aa8394841f15e42bb80f3095a1a247858b8682eb2a3c3e7408f811e27ca074c3770c06297c5148d59019e2ef2047c9550f8e11945e6820f12aa2c6c04780e9148205d44c241a390de07146ba417588ca1f1c5e682a30f8e11940298175137e30a43c88379048a28b4437888707b60f741518a3910ea1fe44ff89af13f2180c4e488d7173638c413480b90346275c80181470cc200ec156835706ba363201dc03b052905d615187c708ca014c12289ff135e27e4301879d04c610941bb8e351c62286c3e0896f10de21d44eb90030dfe100c51c8867145e266c46b805f1de2043c24b8b6081d3255458d8a4101d226120a3c8250a7a2c4a074cfe5070626ba047c9551636023c6c589f90f8e11941ea8bcd04ee26bc21280e910de22444948a2908da223406781c502ea17442bf8e7d028e25bc1a08cab032109de15187c708ca410c02941f586f2197c1518929125e221c4808a9114d223e41ed8a6d1e8a151c7bb821d04ed023e4f9895516362fbc4c282a30f8e11940298bcd13f21fb44d783cd1a76400c0fa828d12de1814047428d848a1e14151867d126a250c5af85dd0f9e1c1c7828a36811f18e44b781fd011d07d620b841f137e0e1c1dd83b9022a044c145828d001607d40448c0b81ea41225f7c9550f8e11945e689851d7a2f5e5a889ae92e7174430287af12e625ba5bdc5f70c0218145bd84fb0f4a0fe25eac7610eba01645c34b1b854600dc4f147ed8f0a10941518e35163621bc49a894314723c143f688d6979b16c4151805297870ddc3c2886f125228ac74a8b5f0466407a5c8c595084e1b2425f890517861cb42f28b9097973f1427d4bc781de03dc0054bc3897e24145a4872d1cfe3fc45ea8ea0977b329c50d454f8a9e2ebe30785fd03412e962858db88b9b032c2e64a11942206625c8c595172102761a9809c860713d4181486d8ee221b2511c58f14452b962c78ae4973f1e5c5904b918ed6419a5becae11db52d863b98cfc8607020c18142b787960ada064c71301912d561c48fae9693175474e409f8ede027a412c2a310492cbe1e190568fff0a8c3ff4b1b85463aaa35fc4050d7d230604688c081d31dac0744b098802314a54cc35715312bb61518c948d4b1014352436388020d8a436c6c710d92b963b58e5e90b70e2442d4ae38a363832570c7731a892b561518f8495271dbc5494ab38546333a543c6cd1cc52a161518e16819b0e2c06645f5881a17d253fc76f15a929c61c38b488b5716ac72b4a6d8ede2fba0d0c401034129663ce902a948b1b5c7ce4a07840a3e224edc66d173d235e15188d693930a8c52c49c78cee3d7228cc79d19610d0628c8d00851f0d0414749b781ae26ce1be839692c705bc60847c98e9e26ca3c0c5eb0e0e1eaa01bc0370f921b64543878112aa37b43e48037121f3a2c4d7478187aa1e023e4c7c913e521162c88a2914e22ef23e4c7c9006e23f4422803713f241444aa48fd9d0e27e23e4c7c9150e00dc47e8963121e1b6c584496392aa2bcc4eb48fd950e00dc35189d68f93124c47e87d511a21f2476289ae8f9323f4070859f0d8a00dc1e584bf0f922ef247eca87006e25542d8820e8f9323f43e488c2921f37b44d248fd8a7e2ef44618861897e233c5be8b1a908b37b44d746a38b5e1a8a411c1cd15091c461bb8cda8acf16445de4037806e2612128c79d080641142b387170f8217e427d4037950e09445dc8a8704a200dc41185af17c61ea48048845137e1e4420f83791a7227cc4378875048a221c5178b5713f2241c32f86e5104a091c34085410a86126445e84f30fe2243c16a8710908b2a1c01b882301c209442d78be30eb227cc4fc83a912de2dfc0ea8875145e345c37f90451a36266a411ca8704a22ee401b8a8704a216bc5f18823137e107c1bc89f3048a28b44aa89f910de2ebc51c8b91135d208e3ac89f3104625bc12280e5073a21d4517899b13f2393c822482392de08fc072839d10ea1fe411f835712aa27e45d78b89135d09464eb8251150e00dc021859f01c204743d48553104621144df8379183207140ea896f0c160402422c75919fe25bc021859f1a5e3a62411c5531f91159e3038ba48707276c62b4251950e00dc3e38553070619dc1288955175e26bc4fc842506ee315c43e8a151452297c0728d59133625bc305840d0f8909461288abc8707275c4aa8baf200618e44d789f3075210941bb84931c6a0b3c5a9886f10ea1d4c33186611472221c5178deb07063bc413686ff0ace266c82289bf07b60f7416d80b910c21fac2c889c88acf09b471a8a19112a21d43fc8877149e124c1ab870b156611a401d8041033a3b344228ab101ae176c2b347ed9c6a21bc51c838304da10947fb87d10f9e0d740d58cd28eb3182c31e44b3925224d4548889b185e22e46c7862b0fdd057e3c288730f5e1d5449788f90d01045e1c383b9211e0fbc3d28ae51be100de01b89fe81bf07346bf4037806e261408b815f1046336c5bf837b04660ea41218cfb0dfe2d7c49a889b01bd) (ReplayFast.packedGroup 6 0x28d2399c2a30c751aee44d887911723464348ce911f5a034c40941d983aa036474c8c19025e090c0ec411786de045a21fc2a3087d12de06c8aec8007000c4ff428d81ee06620a3cb0106b624d47de87ee80072c6c02987c70006051c55089d300a616644c0878505460f2c25b89e903c6188c2dc8a9f082e107c21484270bca17544df838717b60eec4f880ff097e162446c88d1119e226c52188e91dce02740fac09706bd051e0298147153207d44d289d1084a16e20facb3f0b321e142128429084e26a40f18623153e17942ea81f5049a08f457d41f58d2207d4399414780061e1402982a31636051c146897b13a20f2c0f185970c4616e454f8417083e10a421385e5137e0e1c5ed83bb13aa03fc32f86bb14863ecc7b18f05049a08f449c8ddd10351aee0f18893105623ac773812d0252025c438428d80a60a34126823d0fa6014c2cc841f137e0e1c2138429082e1e145aa86bb03c6188c54f85e50baa2bee57d8f050e0224d44998b8310f223bc04b8e8c96ab1e1415184bf0d8a27b40f186231692241454f872d0bca2bee45b8e7f12721fac01f80d318310a36029828d0fa716e44f6428d80a6107c4df8387082e166414686bb0d221cca35dc97f13d60f2c5ed469183be1e147d986230a562bea146c6c50cbe0a3420b83870b32154c08e846503ea25fc4ca86bb07962e8474c8691077625a42e8836f08022f1c81741f58d8a12fc3c282a303c63ecc3118905169223ac28086470e5a14ac73f414780062c6c0a384b712f5051e0a387d300a6093411e8915097e197c12585990c720e7c3c282a30aa62d545b089bf06f207d45af87af1e0a1c1c6ee85f1103623443a14b55847a093412581d501b211b44498a1514860e5c5af8f050bba0df445747d38496014c20b841f137e24541c385990b4a261450883cb03aa03641dc83bb04ce03fc53687d30251051e2d2878500a6245432f86c5051a2d545478b61137e0de40a385d110e52d862d28a1096ab014c20f89bf0b322d5448ac5a5130a3e5c4fc4733884e10a43c282a31a320204748891510de2864548892f16be3c14383873318c21f325aac5a50c72154c32f86c5051a1aec74c8a11933625bc3028a108d771b1432f828d084e10a43c28039007e0d7c68c8ffb1d22191435d8312896f0f2c5d840039636014c3e384b700062a864d58fbf0b722df2001c55315422a640018b3f8b722df44d445b98546404a001c043048a166474c84ad054610942dc89a90d3e01a400185d514dd2a860af89a495333f9431c8b7d135d12de25b89f294df188c3c282a310de2864548892f13b736fc83c86e116bd149e3c284bf0d9208dc121859900860a8c2368e791122224c44a81091522285452188890f9e1f447a28e8d16be137c39686290a4e234a315c78508da279c7d88bd9112618ac398835d1d2d07664168939112a076248bcbd9055a037c7498856896f1e1402982a3048a12dc4ed89d11f66188c46588931dae22e46c7906f122d276e122878500a6276c4f68fb514a5276e0298043048a166474c86cb095a1e144f681e317b20d743118a9f0baa25ce12282a312e639fa2dcc043048a166474c87850b72078c3118a9f0baa1b2c122804303c62f641ae8427085212b41518ab112e701a43808312922f245c03445b98b3216e44f544b7896e275a331cffb0cfa0d7449a85dd1cfd12de58d85a50c7209141cf878500a60a8c2a984ad20d2010c3658a6f151e276c34f8973133625bc00184b7142226fc1bc8111028e28b40e681df0cc52846200813310c21d742a68b3f001603dc0398a1093b7276c02946638cc2198c43785f10b7641da4edc5530c72276a547c1d501b2348a537c05300861e1483485a5048a105c20f89bf12e6266c2cc8e9912de28de099805910c321842bc49db8b3216e44fc49b586ae2f62496c6051556218601780ef001521663e38c2712fe25dc3118ed8904b10940858e4c8fdb1da45c890128e8716dc2a285828e7b10945be46bb8e0e12da348c785054621cc446875710c224a2344c26714d9057e75e87ec80071b2c122887302be22341bd837d092e24d4001889b10ba214c6c78d948c8b0a8c74889391c2516e612286cb095a010c74c84b705121c0415184bf0b7217c42db858311b22a0c44d8879127a22e47488d19185d16e6365824502be0a8c439888d06f60df44948f61119e18a42c144b78eae31dc43987010b7217c2256c6cb09221c1c74142e58e123682146c70918190a1e1a084b70a2e0c6a0fac6c503e9083e3c282a30cfa24d44a18b5f0f5e17743e7850b0dc222dc2378a19112a3324387408f8f222092029c7c708ca25545e6808f0c8a023c4aa805308ca1f1c5e680e9957a27e2029c9551636023c15187c708ca014c5e6820f1482261433b89af084a315c43e8a1501d1083e4ff898512aa2c6c047892d0d3e0a8c3e3846500a62f341e68db515421b0c4eb84bf041e0a344cd897314de12b44df8689146e1d8442c8b750e2a1a6c258800b16aa0a1c17287430df91a2623284ad194e1a44067834f136a2932256ca6f070e12b44ed86890e7a1aec37c8bd5077525ce3c28972946f2d946ec86888d2329bc3ad875d194e2d942bb80f300161a34348841316aa3d0c18c49db94de0e1c25686890ec2216438a908a90b3152c814857f01ea002c4ed84fa8d13)) (q (ReplayFast.packedGroup 6 0x1dec1e5829509de26fa295c6d50eed13be30185a5135e0a8c277837f17e113be3c88a3910fe224449e87d11bce3a9a14ac5a50ef60f2c3ac89af13ae25bc2cc810b03aa036455a42518de60fda0ecc2a3006d068e08f800300a6068c0ec89bf04a2134c4f6425196361694301820f14361c4c33b8d710a9615dc3468776841f1d743cc879b052907664c2825113ae076429382a30f3a19dc4f68623041e08fc277420f8aa61e7433b87a9041e13be4cd84031e6d083e0f1907b15462a3c29584ee83b31e743ac8a1b0f5225bc10789c68347047c001805303b2068c4df44d394f6344a212c2450d9634a452b41a3834627b41d481e30221068e1518b1b0c0616943c883a90222068c516428181b22fb20ecc1d904c60ea4547896e841f075406c878e83b30a8c01b897d03b2273a08fc00300a6107c21289bf023e243c107425185460942107c0530006107c4df8425135e105c08f82a304a21e7408e838709a60a042938985041e275a140c5a514361ddc38c87130d0e2a0427d4251806e1f1c232897d0c761d6467f89671326075409ec0d91a35047e4eb8425027a2c6c1518251084a26bc08f89ec84a316943bd83cb135d047e1e583871d0e047c4fc41d993be09143e3846512fa18ec02185990eb23a644b3413d884a105c09e89d703b21afc12889850b42083e107896e84a31664128820f0501134e352852e84a325fc128897485031e744ae896913c2169441841d9854616640ec413d8f3a109409e89ab12ee269412586cb008616641408e9903c6257c4d48405102d04f617982a3006e105c08e813d12f6273c1ab8c590a5e3fec4b2413d823a105c17982a30b3207642978427085204f40f18623188e16dc4c0895b01b23fec74c839d06b600e443b8875172e23bc51781290a02191c7818451020a364426987030d0516de02183571d322f64365896a827b047420b82f3054616640ec852f027a27a44bf86cb00863424140452f870e1e74308840514b21f0c1f8836f18f237c41e0413d8f8e0a8c2cc81d9070e1e742d286030eb2286c3bb8b0b0d86152c09e896b12b6010c14081c50caa196c31b8513010614e209ecc470b32075406c8d1b073a2604437813d1229076601b87c708ca25f402181d90c761d644b344d796be223428585b7208112862ea8146889f332466f844f1236224c1bd837d0c52037452187f116be051e3868705117904fe580824b027e24d41a98147113635e2168c42708522c041258935028e226c43c84731d22037a140c241136907d6248870709ba36a43d64175901a22fc297413d882e12fc32f88cf120229b435382670f962cec1e04117870e045c1dd411f897e188c2d081e3082e0ee41dd826701fe162446c88d5119e1ff440f88e9025a04a47968647007e034c26b8d190d56199c3f5400393fe000c0298b1b023e05d409e89bf1d16107c59f413d9d16149c0d385b909861b6414985530cee1f1c2128429084e269478e895f16de07d44d68669027907d63c281e30c462a7c2ea85e5097e0b4439681f51b7d069e39e89a882eb047c58d800300a612840ba415b834e056a0bac5530a4e2af40ba828109b505d62938553050205d2293c5990b2e2742250c11f1636000c029858d094226fc20f84db083e130c3c285270d9a19a435c872b05461f3c4a1889b10f2363c2368a4d145a2e3406f4527883e05d2250c4c30b1a1284293885902ea17c421287431349149e36686690d7239246e086970d322ab41c685268be327444d48ec713d5149e37687670f4e40a2250c4c30b1a1e1415184a109b605d436686690d721cac3e78943113621e46c7846d0d22037a26dc5b912fd05d62dc82a30f0a27444f584bf0d92136c293873104de05d2293c1df039a010c06f880d117e1a4443b8a19108624bc26e84df16be141c29744db8d92010c293862a894316342a9828109861f1c20b8f128503109c21482a30f0a19dc140897b12fe260c0f18623097e2a7c5a485e505a21cb43e681f5928624ec4a0889b148623bc7738eeb03e90b4645b8ab1114200fc295864711e623b43fe88891e5a128426d428185460a043c286770be2078c3118a9f0bca17543a189d50d7624d44a18b5f1b7e1cb446982d1158201a23a1c78503c6188c54f85d50bca188c15187850d761fb449a894313b517c615189d113d61aec02186c9097e22c446c890b126a13745af888d0a0e1d0c2f887478dc2199435342819e3a27444bf820f8086076209ec28119ee002c3d2813c823f000c58d811f00a6169436c820f0e8e0ddc6638bc28e8f169436c8cdd135d083e2d286d919ba3f9208fcb1b0b4a000c029811d08ca21c44df8917034e1f1c08f898512de356c4cd84c30cd21b342d2874719ee24b438a854d16ea33ea0d3c1d501b22c8a08fc5a5083e19dc4c289f913ae083c4b7815b0d9212fc08f415b86f2107c15187851122224c4438a91142a290c1ee8c2f149a2d7c57f81a70b7a034c5d2411f8b32010c20f82a31b1e11b46aa81c5104620d40ad8c2f1286250443c8849149a047c2c4415b8b320de43c2861b0c523b7429184df114e22c4443887907ba2934069815a90e32c6c2d2800300a604742328871122f0f5c7518ca9130921c62d28abd0b4a014c4c289f913ae010c3648599097e0764508823f06ae09dc1378916827b153409e47d38eda) (q (ReplayFast.packedGroup 6 0x38450a8a1f1486336c3a887570f5a159437f8d268187030c3d189bf0836107404ec7830f4626fc69c8a19125e1eb43d785eb10ee293c15180e10a7e36b40d386e30cf234e450c892f052a0384558870f03be02743fa45018df21bd4276cb030b9a206220fc08507963d1c7aa898885373fb44494131833e04c2061c0e1054618e421384171e561f743ed861b0a7e164c2698c210ba217642f584ed130a0a6c06183ab13ae16bc5dc813907520c8c1948b0f038a32421d5c3ab16ba13ea1d5c0430b2627e420f8a7f0dbe236445b88790d21030e07084170b26109c3ee861b09da261414d8c210bda25bc2f585d90ba20a8c29f84d30fb63cac03889d70b5e2ee4298865b02720ea40e28329161d01c627b80e10c3613b44c285930c6218e42a984c70086130c7e4841f0e762af455386690d9a193c35e83ab01121d9c03885cd0aa2030c0c8441f93f21cfc25f8a7f0d920c8c20f44ed87963a2c4f984ed1d0e275c4fc84ef8ace388c53f44ed8db6300a274c377197a1c4207dc0e1126a24bc43c88c719b603ec6d644d3833e06a470744a390f21c42228c0e10e22164c227c10b0e81109e4d780e11f5628a430d842710dd10a6070888f1c3e28a2213c8cf111d107e46a8175103a137a1c2c5cb156d0b762f582dc862b30e43ed42dd8e1a1eca168c2951e0a2ac42f587070f650a6e6b08b951171088616e8220852b1e2454d40fb81f62dfa144c38505aa2d5a128c7a504a10766049835e83433d9403c81a0834f0de47098a4c81cf057c07382490739057e3f5893904760e520adc0e5073904fe3aa8682823f17ac387406988da11ac0e681df06a602743f7893510f21cba01bc10b0b2e01a2001cb1b000616a476a803680d3188c08f40378006056c2d48053023a119401b83d719d6000c0ad8053023a00dc09f84c500423f940d3403782b6000c718813f000600dc0ad805300d20474262802102be069e02989ed03c60ea431189e682bf014c08e8417083e26fc3ce838707e60dbc15d40218b521b5c010415b89a604fe01b806900062c6c2d786031c0e1d743cc879b027b15dc02bc4a309f500de09f805713de261c029800309a6136c4fa8245062a26fc311859703c616a4151803700d220944f389b1082e10a4213813d0da6056c4ce8c6b02be25c476f8a3682bf014c0f18003098e113c74c413d930e091418a89bf00a620944d883870c46078c4f38417000604744fd86c70cbe04f44b8815f1ffa2c4c64c8ee32016002a09ec4270852188c2cb81e31d323fec33e803d053623cc48586a90e5a114202bc003027e134c26d813c8043129c27684e90152015c01180211ba904f6001813f09a616a4029811d08ca331409f84d3000638c43c28003027e134c2d4805300d2047409e897f1302078c14a85970c4616e44df8f19153e105c168895b0ba225d40af813310c104f609f813d00a5057e3ae854d057629c408c413d8f0a27b44fc89f30752078c2dc85970c460a247d98429084e2a7c38387011126175445c8ab0811f15340054069811e000c03484d30b523b52034c15f00d2261402981e3027a0a544df413d880610144cd813d12dd057e04789ec80d3023c001805300d21b6c0af89ef03b216a466e88251361057e00180690db613bc2d48cdd00a6023c263852f02be069c49a893303c6226c477846d08e641bc21385970c46191c280809717b914be00180690db613bc2d48cdd0f8e309c029808f034e078c29785970c4620942dc8f1905a2257c4c58401185107660ec89e480d3000c277806909b716a45db406980d227fa227c67d007a23cc394415b8c46346c83d80cf1122224c44c8a1511de0e5432187510eae17445938d2080d3023c0344111983a0364638406980a6056c034898109b60a542cb82d1137e3c744ba840112b501a6029815b03c60a8c08889fd11960a542dc89bf0802408c4cb8069087f2b0483d411180a6078c3c28245022226fc2cb86231e3a2a7c2f285d50b72113c34f843e889f165c3c281e30c462a7c2ea85e505463c745378068887f09143c282e5089e100421f8998889f09143c2896d087f1b1c7d9897311263a820adc78500a625fc4f48245087e113c547899512d210040ad89be887f0914029841f05a21aec4df8995126a10045af8f05087e25a2297c7c71f7e404a277c08f09a71f1c2328732811f000c5dc80030b5e3b5404744b382162bb2047c0030b5e12cc5f182a3006e014c80483a9130a278c4f989f90c06197c589853d0eba023c50d89bf0dfe101468b896f11fe036448444b9819e28a2259c9ff000604fc3518a9900a504fe58d80530546000c09f89ff130a057c49a88790d761a44259415f96be223437f85d1148904fe0018053163616bc4ff898513e60ea43c2813f137e107c0adc37902b6295c43988b91b1e35544378a190fe6221c49783dd16be3c142dd8f3a827f057c4d784b9151e04fc50844b982be26bc35d82d1126a28445af8f05087f1c1c3314295883e134a0d1c53f206234e208fcd0517e220bc72a40038346047c0298295000612e4293843e8973149c26186d113ae27b44fc8a53097e22444678a9109710a560d1811f00a6000c29382951d0e10fa14ac527052a10fe4d7843f13d90a564f983cb0a4e0a8c4eb89ed13f2188c36284bf127e3ba2001cb1b0346047c00180530b4a) (ReplayFast.packedGroup 6 0x2a9222ec42308420d6c4358a510755113e384841f84960c2a1d5ca2b047628ac1248e8c85eb0bd41ed429b9fd6278a127c61b0e5639a20efc06908ca04740ef897d1d7e25fa0efc9af13360ddc0ef89ed1c3208b20b1c10b02c508b603489e283bf1b0c36c89ff13e630ec1258c76834f113c514416388da28ec46b4135849a3bca08fc63302c503ee0cb80a10325030e0858ab48097012c12b803280d30bf4001806901b607540618553023a03ec09a8593034e08b45da81df03aa047a116c0c3049e27ba09cc139137d04d607d806901b607540618593045a178c09a846c849f288c5108a52845b2b844d440fb8b2603ea0d1c29b08d903ee0348553098203ec7438e1d0346130c1278e1d150e19a455386cd202e1af41d68f2b09f503ee260806901b6000c2a9811d0a7e03ec11683ab176a077c4df89f9130a27cc16a857312490eae4ff806901b6075406181a6845b03ec26080690006154c08e8bb903462ed40ef89bf13ae036c0ea898506f240b20d1c0db03aa030c11681a3034e27620d1cdb713fe20ac50f834481f7130431c800300d2154c08e8e8b0d4603ec4ff8bb503be26fc4eb80db03aa030c00182a31a72068c4378877143227c44678b97112a29fc2348d4f08cd03ee260806901b617b409a80fa868b036c792432b93221c7c672424f81b6275c4f989851b6e2f3c2b3422d930e069e2f6846d034e254444941a78ca611b2034c06912dd04e61bc8a2480d301a40018bb50982086c0d387a90aa604744df85cd114634e443b8a4f0b2621bc50c8895172e221c1bc80e1018604e40f18bc514ea34cc23480930a7e041408485051e660d4c1aa8974827334e443b8a4f172e21bc44380e1018626544bf8d610f1e073409c421b880a114c2dc41df88a608b20d3c1a712dd04e61bc813907b60f7416983f5107223743c685f31845069e03487590c72038415187a90186127c4378877110e293c4df83790a7e164c6d58505027229a41ed83dd0dd216ec6ab41398f261e543e4412386ee0de44d0411f818637e44df40df9c0a27ca04ec1b508b901a64ff8553023a01a427040718f16069a034c4c100d23a1c0388893142a34e44df87a308a61f747958b5d0fb618c427d873b011214cc50a8cdb0ea22dfc1198a430f5a1bfc67d902311b601e42c9852e80e338744eb80c308da077c0e6846b0b3e30842e885d90bd6131c2618e870c72000c4b78985023e0d5455386cd0cd20fd435c86bd11c60eb43168f2b013a0eac03887dc80d313042a9811d00d2224c50a8d39137e1e8c22987db0fba1404318841f0e7e037c1a28f4880d3130407d80c308da11ac0e680690b2630842ec85eb13ae2ee408fc98506aa04e2034c0fb0c7201a207dc3cb0d461de43bd86c30b1a030c23689f913ae30842e88e8b01c20a8c07d8a1f0ace27ca07dc4bf0a7e071446888a914fe161c30d81231586195a06fc55319b634e41ba89bf0f461542034c0c308da077c0e6846b0b2630842f585d90a7e01a406f8a15143e1f544db8b7f19b636c424a821b0fc63a344268355049d037e41580c308da077c0e6846b0b2630842f585d901c214fc0018069023e010c1aa812b01be2ac4082881301f61e1c7d688770f5a293c3718ba7092a191208fc8d11206164c61085d90546260c1af84bf14fe0cac193862d0d5e238407d82950e9a197c33287af023e1eb2269c5af0eee1dec36d83d6898326bc0618ae088cf12fc29f859f01c221bc43b88cf12022e5c5278a7f187a3cb40978dad0a0a3534082803f09aa30243168ef91949109e66884dc867329243d640c381860bf60018a0085ab0de461140c3882e000c2a9811d054603842f88bb5207e1f74395861b0a7e164c26980c30c72078c6838105084e08b42e689bf083634e41bc886f10ee21d46118de918323e844678a4f10ce17442ef85d30b0636b43e08b0509961bfc16a82fd007a2f444ba42fd8b261fcc6eb8ab1098235ec33386ea8187164c29f8003082e17c45da87dd0c3640fc07082a30186154c08e82fd038a0ce411689bf1a720de44378c23119e17445ad8b05020203fc37683cb0b9a2c3420f422d8fba40fc11685b906de07042018b030232002461c4339800617c45da82fd09d2119c0ef81d501c214fc20b87dd0c36164c15184d308ca04744d4895f1e5618ec40b87590c16103427d89bf160a262c27e9017083634e41bc86ff135621d419c824b10ce18aa17ec5530b26000c20b85f1176a1f7430d853f01c20a8c2698e0f01fe0414327822d137e106c69c837910de21dc43a8c231bd230644678a4f10ce17442c18dad0a0a1f0458284cb0dfe0b544f68f2b1f290b5623282f3081e05cc46084ed05fa0c0416a824b1c7513b6049835714c908b63ee903f070e2cb481b85b9079608b4201855118721adc276464f81c214fc15185930006105c2f88bb50fba186c707810b135d18ee30d903f16ba1bb44d687bd0ba2192c712877b0eee12fc1eb86db134918ae73083008c532a4c4eb45f1818627fa2e6c3cb0ef21dec36d85b48aa31f742a883c0883f3a1c20f873e8b731f6c3e08c750b71172637c83450e7d16e67f985b68aa337dc148822d801208b43b385c90aa116de3df86ed09f508d611a826b84d6338a2b2c06d06350fa63cb87a31381030e0018a0101860fa2298c1bd0b9618d2297cc210ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec67340b191b2242c72d4077870e04cc2008c6d10c2183c800406d930a08b403680b100ee27fa066c379149a3dd443780ff12021a241df4077879639f45d88527137e011c17981a303b201dc02382f3079626fc73e8bb10a4e04745f981a3019a076406980dd019e078c3c584c306f2275c4f9824f082e106c20e82b103ea08ec4fc84bf0d8a04847af423b850a2f6c3b186bc83eb078c11d41218d8a197c25f80dd054603fc09083bf03ea099c1438ce885630f2c73e89d7137e1e2c1bc86c30daa27e425f82b90ebe1d743cf905b07722e6403c8927056a0ac418d423b8fde0d7c3f58473047a3ed20ecc1e3149a286444a81d908d9033624b80cc83470f2c7f540cd879639f412c86d91dfa2dbc75b8495096a0b34556838b019a13ec05b8b9905061d9c2fe80890afa0dac037868b063502c6116806d079639f45d882a3008e119408e87a3070e114c7b98b2d17b62e8407f852708220dbc1068d0916060fcc1738305061e1cfc3f0861b0382022431a84f5150214dc33a80b1056e20a441688cf11da27b4321823b0bd227fa036c06d137e068c4d78cd510f50ae632f81e305461f743ed861b0e562a7c35385e5050f240c5218fb310363c1411e8ddc8347119403689bf045a04742d2877709a61b644d781a300ee18140d180cf155615fc2a6854b06820a1c0e2887a850f06445f286548347042c56a406d858a01b44d7822d0b52169414385a505ea25a2036c2c5045a011c0d1806d13da01dc1c8428780ee1172036c465023a134c4d787770db22ec416182bf057214ac259806d050e01de06c896e80db1e8c79583f90fba1f6c03680770c6213ec39c808889673d2c2a6800b0eca1d8461a41a3819e068c4f68391872226ba22ec5270975068e162822d008e047422e80f90012068a22ec22d0eee2ec416182bf0a56033c1628047004e0fe44d782879452322414343f9800a1e8c79587dd0fb60e141fc84fb05ce1bb418d43f989ee180439f802f05c21d941fc4287882e09f20d1c7770db22ec416182bf023a119426980cf0f4603e42a6838f0ece117437a86fb0fb60a1c20b85770ba212cc4af81d5034626c2162c7a3045a011c232811d0266100416285a5178e13a4005825700e6170c26684ed09f60b9c18b836b167a2432276c40104ae01cc2e184af0c1e012c4728199166a0222274c401071e153a266c5fd1f450b16023822d026613345e3877b0eee0b1436d82bf058613a4200807300663274173831689d3023c7a544cd8db21dda25dc1e3034d12d638a869c892f1e2c36c80cf01de293424a8a1914e612ea24acb6f0015117670c85a50a561b6433a44118f460e1c2298b2d080232ea1c8c1e30b2e069a1adc2570ac9093e1bc878b08da22444498887142a290c1ed83dd149a28b457f87ad04321b9405a85bb01ba22ba0ecc41d08360de43fa81d91831032632f80c88073125c01c8426808f2614116824f008e0f2c3bc86c31cfa2ec42938d091d163a1c034829b13f22c1c4b7899b13e6275c32f84bf01b2092c1ce8bed10de21dc43a803f119e24045cb8a2f186229b4353812906160cd408487030e162ac2165caff14a22932127c04708ca0474165897712b607541eb824f0ef50bd60ea824e8597011c0b1c96f135e058c06c8377182e3e020b1c22d03aa058c270424f86ee0364085858d1c8508ee841858883bf146c3934163935e1b6c4eb810b06ee03647ba40c98fb6093c3ee40b78eb640ca023c0c9008e26143cb821b137e0f2c745899b0ef21b6c71f879700d2278c30887bd0dfe27cc4eb89f9049624641854047933626140648047016e30ec4ff40b78dfe0f2c36c84bb045a2dbc05b875b0f421e7c8148694816f1194005854d01de0e2c0668f47168202241768f4f02c5011e06487c7016e0e7c02340b781920f2c034829a808f27fc05b804682c715342be902902ce2c0c20880fa82bf24e40af40478b2e078c023845d1dcd011e2cb81e305460d6c1a98163008e21bc50c88cf112a24bc23687ad1cda10ec3a789bc82c7165c0f182a30ea21d5c3d68929126a233c44d846d1cda26f421d404785460e5c1ca80dd01a608ec6eb8e8d0fc61894400804703be1eb2023c597125224d449988cf0ffa23bc2c4812d0c8e133402340b786f21e2c3d68b83125224d41ad8353110e226c43c819b149a28b440780dd01a602da064c06902c61e5c0648993131625d430882630f7a26fc37f84190596265c085827d15aa21f451c80cf11ee224417a8a5313290bd670c8b81091a2e3a165c06913261b6470c8495132903264d78163045a184413189bf0192106413e887d142a12d2064c7970f7a408438984fb09d226140f182a320421e5c3de871309f6152c1bf84190db21ddc2c6810b04fa3014061887d11060d3c0678a1510962e5c4248b73025a1a2c349803515020b2c11583910192186c2c2874f05ea28aa274c54b0f2e1ef427086d90d1a20cc4bf44e19c3227b2233c4c108ce21ba26ac4050c7a3fcc3df85ff18ca13ea260c24b1455058e0b189ae83bf1e2477587ad0f661d442f281de88bb224c5528b83196e28542f285d50ea21e1c0efc8b702bf0e5c069815e82c7266c0ef89ff03c611740b1449583c6058a233ca3904f9117622e81e31dce224c50a8a43145628a4775823b0492034c3f587f11d5a1e240a38a1d0bca) (ReplayFast.packedGroup 6 0x31943d187db10361f7448f8921092e172c27d8517044912ae4e684430f461f743ed8c65103612ac27a85170a6e247c4908497044b0894289863a844b1c8c61c8225102514de4e684430f461f6c3ee89e3018a0e3429b86a318720fbc0de85b51eb222cc24245b5939a1e8c22187dd0c3603144d783d30852255229bc38f09561e8c22187dd13c626bc37f871d13e616d41f781bd070a2bdc241848707a60f447778955130a1ce4070853717fd16d625584f508861e8c3ee83090a26121c0db86348957110c632881b0f461f6c3ee87210e4e13ec31785cb0c660fcc1f78af7162e1724186848301d2204c1e984ab0b69206628d881890372ca47fa881998ea13ea40bc51b2001144e18482e110350a6e4df89cd088603144d783ff07fa27fc4b7829b13c603942f689ff0dfe3df4514429b939a26fc1ff83fd12de0fec22180c5135e1e8c2a98beb0fb6255437680d903be1c9c514851310ee2e5c0d789ed0536169423e865a818b27341c38819102e03147cf481787f6031440b8b02818b0ff43d180c5070a1f72062c0c5078e2cb240cc9cd1246206418489589037296c628481992460e1c63c88179be23e92409c6690d821a621f6c40b0c222c846b987c486071004288851b00e605840c18af718e60c8450982e107da0fac1818088856712bc15946278c4e352c321480d8b5215ea400c0d91c151fd606c8a288fe317b407287ed073621dc50c8a4f125e3c223f6c7510eae2fda34fc69f19e1172634f85c884f309e44fc430f8d3e0c3a280c50113f1125e34f84968fc71a7c68641178d3e045a3e9c7d313f11f865f189f885930b244fc47d58d3e423a15dc69f05751f4672489f883b7076c4fc47cd9c8e27e23e5ccb913f11f2682c89f88f87216c4fc478f9e7e27e23acc69f1e5d1d1e5ae89f88e8740ec4fc4741965e27e239fc69f1e851cf634f90068e771a7c80447399dfe27e239bccf713f11cce58889f88e5f39ac4fc47299c6227e2386ce3f13f11bee75189f88df337044fc46f596da27e2375cb6313f11ba667d89f88dc7328c4fc46dd995e27e236acad313f11b4e5b889f885170a2c4fc46b58d6a27e2368c73b13f11b3e39b89f88ce319c44fc4285850a27e2366c69f0db91ace35989f88d831b344fc46bf8d9e27e2148c69f05211af634f873e8d771b044fc46b98d7a27e235bc6b913f11ac635889f88cdf19bc4fc46698cd227e2262c69f09891abe55389f88d53060c1f746a58086321a113c955130a089c4d746a38f461f6c3ee86a318720fc41f7838f07091a8e004838d070a0fca350cc0f06260e6a34ec43d070e0fc2349c4091f051a2e2f08afe8d1310345444687883a106c5b58afe8cfb414c09d8ae88cf3122c242836d088119d61e38e668ccf08fc58c41a783ae069a315c62b0f81198e3ce83ff0f81195e21e83c71925194e5d781928c9f3a3c1ce43df86f20f7a162c15f0589191e7508adc8093046c02446458c7218d21afc35f0d221fba31dc1bd0c6918ae3e284d78e322c92250c083014e3de2223c48b090a111c621409b81361ef2146c785185e135c3e7418580e60a3207cc0070012061407c431588020c540ca43338f5e12843d6419f90ba226c23582a7055a067c199908482f706940bd45f3826a3a422f8c6b50db9177e0eb828085bb034c4d942798cd22ea2094ceeb05ba0a5445b4013821603841bb82a31186233451c88cf10f21ff413e83a7187a0e64095812902620ccc76580130122299404084bf10a609e22e9c2a306f21e4453445cd8b9a0eda102c48b090608142204217842e1f5c3a98cf28b9f3c9c79445cd8e123dfa2e1cbeb13c516ee6f789ae8b732204441881f1092027a2c3cbe913c5160e5368a3d0615085e6a087d681670c1400c842f169e29dc5ab87cf0166085c373457382460e522b2c79f1ba5154608584b68a9f042c70d45379462345a284c70b0602142434244258086109214bc75d0f361e647984279852e09e2297c0191d1914ae63b8a030eaa3722293c0f7096215fa285c78b14d106be06c8f8082a318940a88589150606ba280c669157a15b43b344ed97fe21d451787f90d96091432f8d1f170a132c34044e9949e288a269ca23119a21e455d43ab854600dc21a84370216165c31183770f0a12fc2c488d9150621e4442893d07560e9c6df86a11ebd12ee47d83b6896b075c78c44b38f0e1c043d544978f460fc42e487da892b188c2c4445d8f5a1ebc28587470e1d104611f83f986ee09c4626839487231c240a0436b86f229721a9c44118f10c562008eef05c23f9a117c1dd08e501b61c38b0308a620641f9822f080201b2187cb031e8640da182c43107b60cc43e742f589ea13e439242e58f4a2772166c37712250b167758eac85870e1c1f941718f3a1e6c0b842bf8832361215cc2410e120b94598874d112623dc34142b78afa40e4802876685630d5c4c2424f8a9617f4127428783660462127c7a10b9d08ee2a6854b02e107d60d588d683b3091415641a3833e34720b1cfd30e69057e0af82491d210336210835308d501b63d183151605011e4c2806d008e1f1c1168aa90f2e0bcc09089bf02c60de41e58e8b1d0e2ec473e89f312de27e468489d70a4e036452680cd18323dd44378a19082e00fc0848901112a29b44bc846882c71f1c1168aa902c5048620190450f82)) (q (ReplayFast.packedGroup 6 0x26fc4b781d7036627fc0dc8a0108921bdc81f8c250c361cac4cd80b110f20daa0dcc65f163a26fc25f862304a206e44678901186230dc35586a70eae099c39683bf088a022c3f78ab101b204d42488aee837312fc128879103ae21bc45388e903721fbc0ef872d042e105c1dd837501b204d41cd42518f2210c4398821683bf077c32085251562151461881570b7e23420efc5d70bce2ac20dcc03f182506ce4b783d1163a26fc4f687a90f1617a40d98a010c462a7a0d9cd3715d20f4457a8b1d08920eec1df875f07160ad43a28af100162c7c20a85c90fc60d6a0d3c9f307a23db456d89ff080e266c61d824b0b060c2c13388f5077e2a4420b84491f9e28020b7c10b1a4903b61e8877a8197233c4808d92818b302c00540c3890a0cec0d9882080bb19dc1d489850096261439e865f0cee0ea402e8bfd09da21bc43a8a390ff228bc123804480bb261471a886f00ba21d2022c27106ee0a8c1d38c5703522e2450783290126011202ec9851472315c480886d066e09c41bb82a3074e06a439e865f0cee0ea43fc8a2f1712283c68b86810ab6024c370850714d239740b1404b84e2042c559402f8cf208140f98af6804f00bc4df80cb139a009c061805d13fe012c50083c707a60f444d780ed018a16a43ba84c3044e19c439b40ed8dfe0c32062c0c50a9613ec28d85170afd0316493857909f61c9c17188ba80bb27fc0258b171402002c2a680c501da13ec39087270f4e09941fb83f3135e0c241888417088211ec2a983d307a20a1c26d816f00ba17dc2b840ed8a9a146c28b89270aee033c07780ed0b1a25bc4aa83c70b4a26bc0d389ec82db0024171813313b9030e4e6802713fe012c58b8a010dfe030c005816d09f61c8439387a70cda09541718c7b0d3a08c420b89af04ce272473a887c82db27fc01389cd0186002c500816d0ef616342d485ad0b4a275c4aa836f13da188c25a896f0266266c3918a01163a26bc1d586ae82db145c28f851b13fe280437f8b5f125224d44998a9110f223bc0b6858d0b5a16944aa89ed1f9e188c20b8a6107de25bc1748eef032905b62bb857f0eba033c1328a29135d030e58b804b140200242a680c50a9a27fc2a9816d082e10f414389af018613ec39387a707ee0c440b785fd0bee25bc4f680d90a5230720b7c2a316960c5430d896f01b228a473d886e8187153428d8517124e15dc06780ef0b1a16944b780c303ae27b20b6c54d102e0fcc3d38bb109f627b428b89270aee03bc076858d12de25540b5c623096903d61798722819726fc4e6802f004e012c07a40c5801605b405f8f3080972c5c2a984f90de21bcc63c84170096037c7ca82870d3a119c4d7404b962e094437886ef0096032c3b3404b8de61bc434e8553162e31e420b828713fe0d4c04589af14021bfc005821506ee1e143b68b5f125224d451c8a9110f2235c4e487cf072a28a408383350a5d009e37f89cd0096009c378869d135e03141fb83ef0eca05ac4ff8461082e26bc2a989cd050e05bc4f685a5176215ec23c84b1006200ac18b872282df280401bc76d006d05ae01386f1009603144e683ef082e1a744d78553050e098c2a8896e818b2734025802709f200140628717037205ac0b78087010606c40dd81de844b27b43018ec883bf2734243848507a20dc20b5c61101ee05aa0dcc4f9018a3e5406f87130dda1bbc00286ff091a12a413184f905ca0dd41258afd13ae1a1418586c320061adc4c283d1075d0316378869d135e1bfc1bb80c5091a12c4018802b095227cc391831706d226141d4900319060e52062c6ff0de21a744d789ff08c228043c286df000a03140b585d10c0a27b43d589291266233c54888ef03721d945318a010eda27fc3c2858d0c4e16a42d689d712aa042c2b58623092a36fc21a85850c7e12fc2a288b4837327fc63c84171f9d05ae4728fc306a5031627c82e50eca23942bd85a50c31009e02589cd01ea0a6c1f780c5004e00b40dc84f502d6089439341b98096273407a829b07de031407b800502de06e432b89ff0dfe12aa062c3ef03be03143b288e5124e171c27d40c587e21d74062429b888210f414d896f01ee01ac7e184cd0a3613ea14dc9af13fe154c50086ff050e03645b48a28850f170c4aa422595ee0c5a025c9cd0de6012c07aca270cc5012e37989cd01ea012c112851b1e99089607b8a0101ea26bc3b686f303be27fc37f8fc311ca15fc2208fc50b1a13ec28f819903f6080c4aa89ed0afa14f45af810b151903d637981df070e10f440b80f483bf12c428b872081eb001407a857f0b5a077a07ac00501ea077e21e86f3078e3e9458e8df1050e0c24240404b93fe1bcc00380050dfe27344d7804b096208940ef872705da13d4043834302de0a6c255c9af08c32804186cb6909710a6e23088e507e5089625889af14021e1437986ff061a0c2438e881309f6152c5af8929126a24cc548887911de12e4406857d0af617442fb858d0b5a27b411383d1148d012e4ff86f314021bfc4f987230e420b841848311193a2da428d8e35130a0f4425c88e5124e012c3ae844101122cd4240402f937e0a6c01740c5924e13ec3908c55152d00be4e68443018a12ac2218c650f461f743ed8819044a1d8c3b2838d071e002c01785a90b4a130c29883ef18721724184848307a21dd437c42258886) (ReplayFast.packedGroup 6 0x26fa0f3c547021a161204cc09903ce190a31fc36720a5026632180990c7d1936020835d03b1192e1ae8dd08c6726e456843c38e1218ca142c3c3050a380a320c24301ba2ff231dc7f71c6918e623387e08c6b16742f080e117f61d4458c8c008c67092c29546318546305200ec7090f65006e00e801b0739039e4db80e68c5f12ac3de4619857e322451646178d5e06e41eb420184020222207c40f08ce1f2a0a3c1471f71185628987bc8c131b6c233877e8b7f054c0ab8a1c8a9f1c9427c85a6883b10746ff432188b614c43ee431986420c640508b1489fb282418e44e98ab61f0226bc1f704120222264c27106ee0a8c2a78802893b101c33a43a384e20dfc2df8ab9074502d63d086448033006411b88d30dca0f7c1ed81a5016a1fa223ec7a311550c065158875143228bc4978b8b0d0505661228a0314ae0de44378875110e1fe44338a2f03b20bec1808ef10a12005416988c1011a1074696815907b911462f4887288570fec33c848304121102207c467098503ee3d3816901f50f2e5e48bfc84b3127445088b68447003c2818066841f119c5db41db85460de41cb886f147235dc5e48bf108a229e4215809103d506e612881da820f14fc2c88562800b1ea43ad87830f3a1e643cd8bb5041e06e411984d7000626fc002825900ee1b6427d89c5131e1a543bc837909fa123428a83cb07aa1ddc3e283951346252c2c6840f10de21dc2178a8501c205cc4438a4f020e0f6c1ee8ba70ad20b5c2a0878d1aae20ec6764005800a083c4f14005976a000c4e6879d137e001426b8bad037208cc3cd87990446144c592439987a6097e254877a8447088c505896e84470de40d9c0e5073604062748876800b1e643cd81b909f6001426b875b02023c4434a861503661b04361820f176a1e744df84d7037208cc3af8f6f130a088c1e983c7044d088e1bc822313ae25bc072839b10de1dec467895504be12a2111c9d701c20de41cc88750ff221dc5cb886f1472010c15482670c2e11f2080c9850372088c1078bb500061e744df83790f321e6c27d81b309ae08cc3af8101131e3dbc4ae80e5073621bc43b8a39172e11f64ae80e51322000c4c7847d128e010c2cf812b01fe13241e383bc8993262c26481da820306e43cc879b09f60014080861488fb0de41e986af09921822080c4d7041e2ed47b781b904461e744df875f0eb61ea430b86af0d820f4c34a85150f8a11f40804617840e0de44378a39099218244d783c7155d1826001860909523e844b74615976a182e00189cc8367135c3ad81b28c07088c148425f897e2b92002c0050012097a2ddc209088906e63cd87990cee35c42dd879b0f321d6c34d81b90f8916ee10789e30eb61edc34b86d713ae180c2dd89848c0f11f42b545bb8eb61edc34d86e90f721e744df8bb500061e5c3cd87990b7633844e645bb891a0de407286070b7637f42c680e5159d16ee0728379072e21bc43b8a39172e13242dd80e509f6252c2878ae7176607142b5460781ca0de4303860914523224264460781ca2f3430384090cce266a304cb510ef60f4c4d146078b1a33e4254424986f221e4445839b07ba0f6c144824902ae054c66546038f361e643ad84fb0db22e8a2efc0871969083e5da8003139a1e643cd90290c06177c36c8605041e26122efc6d713ad083e10786770c0e177c1f6896e8bbf16840218d2f0bbd083e2559027041d181e3cc871b144e2eb2302cbeb12a9180e3cd87990eb635b434a46018d7e19a45a145f98b0602b42b845f78a261f120e5c4ab0f8105460e58150860b1e4418245bf8d921a92058c76f016101c61518070826f0f3c09b45b58ede30da24ac76b092916c61e38c8e888f0f0c22345af89564092108c6390421169e31c86168b4b18e430a420d8c7208322d1c65913d9160e32a89ec8ae319444f6456b8cb627b2104c20913d907c60f889ec83ef07dc4f6455b8bf227b22a8c5f713d914ce29989ec8a6b14d44f645378c9a27b2298c63113d914be31789ec8a5318044f645258c1227b2289c60713d9142e30289ec83fb07f44f64201840227b2278c60b13d912e632589ec896b169c4f644ab8c0627b2254c5b113d9080e10189ec894b168c4f644918e321baa13cc25904f111ee37f8a1688cf16bc4f644618e52130a21ac2fd139910c629285e50c9105c60b8808901560652098c1311e6900be1fd802e8503091414043af885e1f4a131ce3510ea1fe44378a39048a197c1d786c704c60b3a1d7c65f048a1b2424982ce875721dc5278344874f1f347fc86fa826f414c141813715d10d6e0b2865281670de43c582a315fe0b2c43989291472221c54880b281f703ec599819286a70e1c229849686870b9c38a831e862b0dfc285430b8cbe3e2c185431193721df2186c5150a2213c2184c0e50bda308a176c91d15ee0c1c0b0831485d319c4540816c85cb0a4c023429b878632820e4c41d039211b2132c4450911098e24d804484a316cc3f042178cd203a435786c11ff216cc1e683d50fa2399437c41df87a62f7a0dcc51509f506ce2528e10834f0f44386407787a23a2202cc05900ed05be14983d107aa27344aa8003008e2802082c46513362b242038f5881db0f4407f80ed0b1a16b42d485a512aa275c4f68109021604140b789af0d861b6469b8b1d15d227cc3b784bf034e))) (q (q (ReplayFast.packedGroup 6 0x16a40d989e2844b23fc46c829302de069c177877b0db616344eb8f6913c6409c31180ed1da507d6170899a835b06b40fa405b862e266a012c4b50a1603cc2b5857f028a1394054802500b5052e4ff8225137d02f60a580bd02990d0e29884470af10956347869b20aa09540478654844b08941ff89e300ba27cc3158f7106850f2e2048a5f1335036e06d81d30ac614142ed8ab0869b10241f642f9888a120a16fc591097e36cc71e8de4845b197c116429d90fa285455d422d918a153c47a416b86f205aa111cd51133508662f481dd1e2e190c3a788e9119e16d2040c0811562218c2eb81570f2a05e441e883f110e28641ef839d04320b6a046c1d7172e2104477812f02fa05e43218649011a088c28185bd1a55051e20780e8816708b451680b30baa051a14cc7850e121ec2116c37708a1051e50c892f10de221c51c83770f0a10bc57f8a17169e17946c14065828e119413882670d86019433486b9073e0a4c116422f84aa266a116c4610c2d051e03289cd04e2099c36186690d721de41e98461097a0a744f182a3028e25520e8cdc51459051e08580e10b26270a032c271028e1b2c4eb806503a22732032c1df00ca18e44aa8e2113c5074603282510459051e14c827100ca400c4ef863904a2254c1a683ca80cb1ca480140119dd6051a007c357113611cc0e88ea108d621e41038c450875000600083571d4211ac117823f065e003c49888751dd6200c1ca801106fa0dec5a685d50bca2872007c23f10ce0be417d800f0a1a1c140328809100a202c49c8da30fca1e24199400186ae11cc0e88ea108d608fc40787ef10be000449c8395143224bc001846b08e6074454a8eeb0d0e10ec0a3c3330f12051c752400180020044007839d10ea2864433892f05be3bac34341af835e03647f441bda04e080c28585830ad615fc56b850f0c6e020c0de81930322101c7f145cf86f23e82275c005158d139e254814b0b9e168c273877e861b145418686b309d518861bf842f16ad178e1e88eb687031db421b8d691d9a0e022e5ceb30d5e0f340dc45b18ee228e448086ad0d561cac6b58c968a9f1dbc25f88cf1202373c53f40b58fbe02d43ed405988a601622a2c52f0aa217e462087dc875b1d1c1d687428a870fec4cd4541a08a266a28fc45507e10e463c2859b0bc209041c8441f92de3e844f143cf879e107c829844b06ce120a231c4850916118c0df833d011113361e88ee51eb111de204899a883f1214245844d18850fb63e08693144d0d1e06c8e14866f0fec20489c0821312fc2da85890a8a042455843358a86150450e4249866e225a0b1c65f19d21a9c19a8cc30e6a058c48886211139038e3c8888b0492038c14b42ef930a05bc3bc42978f220f7414485be84030014278874883e307c4100423193c60bbc118877b0b52275a118c611139a102c33183d1078e2c8431587c502461d743cc879b0dfe08c414b85a902790a5e4bd890713a508c62058729052e03dc077800b098608c2177c2ef13c50cee813857e85df0bbc20589cc85df273417782978c221f1414b8b2085df273430884c7133603bc33189bf0c561f1437f8bc7098608c4177887506d627ca177ca2f083e0fb2118c61116421d743e287990f3613ec28b85770a3e1d7c3ad862b0cc62e7c0d3873704c21dd41a382ef0bbe08c419d8170868f122c24183471ddd0ebe3c883ae88e3142c2b544478a9a046a1e4c5cb037a19121d2c4230749088651c83770c6227240d4880f0fde217c3f3813504410ef645680f1162d0ece3c38789116d0e2e08586308187030c241438987124032188c8b91d19006e1ca8ef519020dec1be801b113d0aee22982ba859316a418842c78b3a004c60342bd8d821cca15bcf950f890ad6287856a855f409c6f742838cc6146428d854e84cb19dc811804484b711243ee87df0ebe1e7c35e83490771094e2fd8b66843f07f425a850b0b0505ae1258aee826f165c0b541158cde1bf207ec5051a9a227446f405589522d42028c05500a2275a02ac137056e0f2402a86db1cfa2b142d984c508e101460288113026e03f412d8253001503f6028811501fa19f415b8c430b621d642d6858d01fe04dc11989f313c612fc61e8f571ed103f61e4877a80a30f24574905300a2052c2c680510b5a03f42544051826e0f241578051088a0efa07ecae920a60f240a18137005a2ba4829828307922bd410f80fd04ce09944f140fd877a0e2c07e42838b620af44b04265819e0f2457a82b704ca2a4c75989f684cb0adc09b802d043e25bc2f18759019e12fc3118e24826f2bcc132813704ce0adc7458283088a281c06785c30c5227ca141c2b504cb04dc14182c6826f04dc22383c904ca310c23b8e84858f04541da8b79011104de31f8136856b0ad45d542c18b82191215ac3c905820ad416381370766122215ac3c91d5e0ad43bc42c187160e2442742b78f920b243e483c9056e0144160878f0de90ade69b874084cb0f24163813700a20992112c3ff044904a6077854d07160ada073ca4301ce04a21b9c003176902763ec87dd18822cf41a5809c8687144c2ad84fa856710042588073006613341a184fb0e3a0acc5f08b9d01520dca32bc7a3080203ac6f98b3d08aa115c0fc8b08845b08b44aa4655953a15ea329c65f13e5194606f84c11f290bb64b7899b05da) (ReplayFast.packedGroup 6 0x9fe171899a84eb10344cd427386d2266a130c2f306e10976525899a84af0c7c4cd424d8636266a11ec31d133501e603c899a84631c744cd422d8e3e266a112c2f304c1071e509899a837b0bcc20a41bb8e36266a0bbc403133505be12b899a82d709744cd416386da266a0a9c40713350546200899a828327cc3c285e100a226141c88c3b13ae1eac25d89b8826f00f46b7410586961af2068c673106d032620580bb1f2a0b8203bc8791455014601c89cd086a0b944aa858700a200e44e6843505ca25540b7870d15e63acc3bc877b13ae1dbc4f986c30b1a12a429f84bf0926197c2f085611186232446388cf1202153c40e892f14fe1e0c5ac84b30f02058a028c039139a10d4172895502de0a4c4ff82ef0ef61e5c51f870d15e63acc361858d13c6275c4f9853f045a124c32f86ff0a9e2c144618f8e8073119401c805112aa0504083896e80a300e402880c913e601dc06889ff01db052c51140d1807201441a28051019227cc01c80e108ca233443c8711135e23f432f8e1516fe2b240e340c9807201440318e8b119a128c4d7407780ee26fc01c805102de18244eb859f01c2124c06489ff0bda15a446688c9118e21e4517892f0e2208f44d7899b089e0a12064c0e102962f4c3314077807201440b7860913ae167c070807713e6124c06489ff0296159a064c78b0bda15a446688c710f224bc0bb8c3280a300e4070846502de25bc02886090abe26fc06481db135d03260b7855f137e275c01c8e8b11fa12744f9899b0cbe124c362816a80a30a6c4df82a300a227fc20582e1099a280405d80df1f2a0dac1258879044902ee3cd8fc080a30a6c4df8dc7007305bc4f18039147e255201cc9e3034e01444d78039137e05bc05d8a0100ee39f43bc84430f4627cc4eb86c3019102ee01c89bf02de157c4b789e301b201444d7837701da119405d80270a3227fc09b84b70c12105c4eb8485038a3dd205dc039137e05bc2af896f13c6036402881a7135e0ffc1fd89ff133604dc51490270c1221d42f189d7145e113c4f94051807226fc4f1827f00a225ba01cc9e3007226bc028896f1eda04144ff8379093a3a2c4cd807b13e501460b78e7d13ae23f425f876f00a225542cc80ed1fd602ec46c87fd100102ee2c484950c36093201cc9e301da05bc1cf837f0376403c4b780771fd639f43bc877b17d2069c4f989d70d8616344aa84bf1bc6075c7af827504e600e40a887eb02a603442a380bb11b228320a8c42d02a21fba0ddc9e301da1194082842f169e21f443f8a15127a06ec4ff82311642330417041bb949a033c3e38fcf037904160b78a0100ee1de40d38b9f020a27cc361865f13fe092c3848a3306d505064aa85c303760ff44df840b13fe1e2c203899b12aa01444d7837715e6275c143858d0952178403b89f31876092c0a042878f160a8c0b785e30efe27cc61d86c31a6e092c249865f061605ac2aa85591fa106ee4aa81fb02de0a1c7158f6b189e31240dd8367104d0a6e0b7855e8377133450081fb054605bc7158c4f15e60da462189d70376070c28e80cf04b6166c62e89ff034e12fc3118e2509de174431589f284b712a42d185830a2214e2083c9cd020e096c4d742838f0a0b3212dc39904b6288c1bb80e51186233446388cf10f224bc60e89ff0c460a0c4c28bff0796200c4f984eb13350a0e57981a714fe275a12dc2f7118e24bc12d89f314020ddc1e980e5119a21e45ff8985079e0e6c125899b081200bc4ff89bf0f1605de0bb867b1599096e500837707320f4c2a98063158a1abc03b87791186275c4c2904d0d8609c429f84bf0612173c1f485b0820f27341cc83d3020e27cc0318ac51186275c46786af14fe186c311824d84b62802083c9cd00a22614122867707320f4c072855302e6041c4668879186626fc017899b0506163c4ff8c3b0fe1041e5e081df13ad018e0318465086a0a6c2f6806912aa0394759824d020e275a14dc06912aa154c4ff8373042e3acc4c2824d13ae1b240728a23097e01544d78a2904e216c44374063939a0a6c4ff806312aa0bde1e98a2304bd0a6e14d834512a90a6e4e683d305362b144eb429b8bda0394083424d8b662edc12889f30b6601745eb423d82de0da41fd842b183a28042218482838f092c4cd8177137e0fec4ac4177918e24bc461823d049a0a8c3c58379159a29a438087070669052e03489cd00c627cc4648a2f119a21e406c8711135e0f1c4b0814b0536069c36d89bf13ae30cc462823304961bfc4cd8ac90812309418c8a6682970ea41ce406381b20a5c4cd8063119a21e438889af1d16200c4c24063944603643d4806313ae119c31c8def0bc626bc4c285930a7e052c452871080c70a5c4cd800501b236b46d5848f0ba21ef437f80630cc626fa031c06300ee2612031c3790bb6167c06c8043047e297c0318c1910ea0d441ac81c702ee219c55882d705fd0a5e002905c81c71f1c21a824b0dfe1c0c384870b13fe14644df837905c225bc14b887901c630cc21780e501b226bc4f18a4112a90b862058f6f164a1efa14bc6ff0f8e10d438489ff0a3226fc1bc870b0e06092c1518225130a0b841e983c706d625544d7886f10ea10bc51c88870ff229dc310829700ca0bdc6be42e18ef6163417089d7062e278c2d690271b4e255218bc8ff119a03945df42e188ce)) (q (ReplayFast.packedGroup 6 0x32c011814102a70a6c2a040cb81e2054c0b587650b5616b45fc402382a201cc0788851017a063c1c380cb0112054c011838f02d606642e383e502de01242d28303139905be044816f009312a4024416f80e603c40cc818f0b8e169427b816f0d7a27cc0b8837f208e27fa0b8c5110b660c320b7c00314021d7c3ed40cb82a201cc07880bd0332063c2e383eb07ca1d7c06584fb06ca0cfc3ed802e819700bc04280ca82a703c40398151017a063c1f582570332171c28d84fb05ee27fc078807302a202f40c783eb04ae06642e3851b09f60a1c42881530dfe0dd42e887b3126a21e480c415387d205bc02d40bd80a202f20a0c75f06c60da427d40bd83f602f44e640c9887e297a05ec02f03f2267c0e28375167a032405e817103e903260a080c9133e07141ba815302e30ac42398893142a297c1bf415382a201cc0fa816b03ca095c11884fa828307e44cf81c506ea0bf459e80fb03ea02f40f282fd03fa07b40fc8b3d0ebe04fe32287dc81f70ac42398893142a311c1ca40c9933e07e40648a0101972cf42b240c98f8e00ba05ec18b0d5102be077835a81530dc407d40a3897e032a04cc003139a0f4c083896f014627fc05e877f0d8607ec33b8163014e02bc0718141029a15ac06785d10d4100be5008003139a0f4c25d8099020e25bc05189ff017a1dfc0fd805118ba02a4064813f005e054c20181be827f280425d8099000627341e9810712de07ec05189ff017a1dfc05480c90a7e1e14151805106fe038c1fd8261067a12141fe89bf06f204fc4dc865f1f162a2a09fca010006273425d810712de07ec04c80a313fe02f462e849d0152096c29c84f50c6d032600189cd00a20dfc245848902a6111407189af188a017443a89b9145e02fe4eb849305fd02a650084bb000627341e98099020e25bc05189ff18ba02f40fd8083093a14d405480af13ae05342458493019e054c09f8566817b317425440a383f60f4c028837f0cee102c17080c9090a122c19e83fb0a7e098405180af086a163c05e85b313ae400c2498aeb0f6a06540cc80bf02e102f605383d31bde02f42504435895213c42b543a789e6218a0e1c3d3005d06fe24284630385037e0fe896e813306fc5e683d3095216cc2c684bb0aa62804001811d0546275c4f98107074e12fc311896f15ca233c54188e9127a02ec4ff87850bc23f5c313809881770b8420580bb01bd06fe5a28434818f32ac1fb83ef037e031a25dca010006278c5f589cc896f03cc4b744b3811e2182251c7770d1a094a218c29b09f510260a9896e834b0f440d24311802a283a13ac50b12dd088e13a80050c22088a16ec1dd1a350806100896e8407080c4b742ab94ae26fa14fc319090d06e65168243046e354c6aa831082bf057c3f741a986aa0aaa05bc1b90d8219a423086f90fa21b7435c8813016e08ac28041a584e61022093c1a9034a049c656829f168d04b650a82dd02590c1e18381511795034e0f18ee7161e224c069812d942a290c2f9812c870710bc1c143b381b2042c0218ed0874b134c4a4432988ce1dda0f5c26f03d504fe1258709119a232443c8a2f027e3d4a0edc0e103b50b6611f8da6825b3d8c7dd83b2821f294c773832903c6010c45c869110de21dc50c8887172e23bc4978ae71e5a3c3409681a308623ac449c80d30216375c558880f08760b643c98c7e812338d450c889510ea1fe44378a39139211a4032826d03b2024440740cd821e0e92008c35720f6033454a801085a3325c211842105a112762d18f8d0ad512563458a5114ad123e4038d5e881f08fc30c41e582d2103c0a8813303ca002a23ec881103e12fc2dc8e3d0d591146151886f1432240444a892f083a354c7508aff142e1fcc2f285d5117a1b843328450800308fc1ab839510ea28643fc889500020ab200cc0d906f2224c50a801914590aee22987a302a20aea213c4bf084d035e2f0868b059624d406b889b10f2191c516445f81b2117a228c6c91c810dbe36482a3097e02c443c8a5f0eaa1d5c70442bb870e0fcc1b782ba871709c41c541b3824606ca227c5cf137d012e122804a85e30024791824d85e20932223c73f0c060932215c875145e21dc52789f306fe275c8018c5f177510563f084db0ca50dfe028898485bf1b2416f41c38632070c27341a18f320dfa07dc0fb03410a5e14b899a84ab09544cd434d8d1e266a17ac34d1335016602c899a85e70bcc17a426585e6099219bc33713350806100899a881f195c4cd440d8b02266a204c42b1335101e27e899a834306844cd42b38566266a201c49d1335100623e899a87f70bcc2ef402f805e266a174c2e9133505b60b6899a87db1a244cd43e991e2266a1e7c98d13350d6e1ad899a84f309e44cd439b98d2266a1bfc693133506160c2899a86e719e44cd43038606266a068c0d113350dc65d7899a824304844cd436d99fe266a1b4c5f513350d8e1b1899a83cb07944cd4367a036266a1b2cc73133504ce099899a86b332144cd435198f6266a1a5ca6713350c7e5ba899a863b2f444cd431b95b2266a18ccaf713350c5e64f899a86170bcc61c430998d6266a183cc6d13350bfe1798b8e85ef2e4c4cd42ef975a266a037c06f13350b9e183899a85cb0d944cd42e385ce266a166c2f30e4d0a6e38b899a850f1c544cd428585e61c92039c0731335) (q (ReplayFast.packedGroup 6 0x21e40dc400d8006280402389bf001a03644b7803503c600ac2e88033166201dc064403380d2278c2fe860f09f617440f1800314020544099837105c607040058073006608f412b834f04663b9c1c980779126290c5a640338006280402382930dfe0d343d98935135e0ea403b402b802e01a44f1857d001a037401a806913c6005c0158003140226fc47287a301b225bc0a881e50266078c08e84650a96023c0398185032e3c3c59a8211014a02b4019823302921bfc18d83f1082e294c73b83388293071c290839b09f500ae0f180031402011c1ab8b31019200ac44987510e0a04be52189391d5900d64df801700062804023829300d2278c08e8034801b26fc00b80031402011c149806913c60474006803594021e8c23290271fd615fc2bd803507ae142c29487650a9a114c1908f5b12c613ea093cf05020738040b8400d937e078c0018a01008e346c00b829300d2278c08e82a308ca049c07c896f02a20aec09980a9135e002c5148271001a05ac4378a190ffe27cc51c8895125e1084782810311720882093c0031402011c1498148802f000c50080470526033c00b8127025e26fc0a4c0c1073a08cc40983a88183000c50081e3008e346c03489e305260474232887714322e5c44a892f1e1a3b9c45c8eb113ae0d542d480c1059227cc1eb8f051f760164558807112dd04be00b812703c6033c0018a01008e29340cc8a1913e624bc23d82bc824f078c06780031402011c149806913c604740938a4d033211444f989d7098a0082093c0cf03c6000c50080471a3601a44f189bf01f225bc07b80ef0266002a07cc1e30006280402382a308be224c43e8ee714a622e41aa80710292057c21d83f5126a21dc13888391d622104081815d195901c622f889314a63b9c41581e3000628040938046802f000c03489e31402011c149811d08ca409c7f5877707ae005c4df87a31eb60c8468590371bee1ad4148835301f20c3a00bc003140201a44f190270eee1b0c06780470526293443b8875108228bc09789d709b618e420a89f30752345c03886810e0e1c0429e85770ba2142c4b781d502f205f40ab801704b104be0678a4d10ea1fe443b8b9708ca04740018a01008e0a4c03489e31fd60f5c1cf90270eee1b0c021817501d227cc1d484250c9a0aa41aa8599019e01a44f1812f1d3207344b7827b01ee142c10a84b282eb010c43a87f910ee210c5cb81a90b3212fc0978d6109ba137c0e684ff02e901d62468465023a000c5008047052601a44f18feb07ae409c3bb82450e52015c271865f010e1a0447f8879073a03644b781f100e906ee2978a00811b01a44f1811d0f2e020604080031f36000c50080810bf602344df8177165102364aa80810bf6152c0468d5882a7409c7f5854507ad02361bc81bb0dfe000c5008047120e295c43b8b9716521ca418e89d716162b9c8134081810213ec116860d0f7902060a98231137e25bc4aa829b0c5e000c500804701b2077436f8125149a0d741aa8877143222540e4859701b202342f3808082a705dc12d815309f5096e306840c84630fb41b4843082d705ac15940a9871e02a2117c4211b0105c67dd8eb102e101860bc817d00c216fa011c24b1456294414c4011802208bc449401180461064008422f942a31141bf422586ee107a008c417137e000c500837f188a41ec50c81dd125e25bc00887a309a907b60a8896e82b325bc0ac85af0c7a26fa0f2c1f50a3d07062298308822b0b8c08a415f82be0d7a0dfc0d91005066652b8a19125e22547828ea10d0e11b20c6c54b096a15442bc418b833225ba0b8c3251d4905be14e8a768297150c1f8414586ee0194070810b0b262acc1508e288283141c27f892a817719dc05d896f0296018a08fce35191229da060c4a70cd21b4c300822f02d608c4143808f001613ec502880d01821714540411b851e1bf2073c6c913ad032e07285ed1fd902f62ff896e816317f44b7409d9c0a18ba043c4590ac901d6813847080d70364264400980120464397404d87b60f7416d8157074d00d62a8852f0f4200d2024c6610e0619fa01ac5830bf20272017ca1501cd00ae06484730ea237ea014c0e10b2614fc3f68c22804733241bf401f871e0e3400f800a802326bc00889fe803f03c405e802f01960504011838f071a0e1c3b2875f06ea1d8c3ed87dd0616012403583ef07fa013400f80290b5616b43bb8b6501ea1b343718cb2803f00bc3ee80f1095214bc298811b011205142b2801f09f614940c8402981e200bc3ee804d0fb600d4078802f0fba013430d87db0e56003408e818d00ea007c014802b016213ec166811f0d36022408d8c47010e1b42058c61b0e5600bc08e87470aca1bb4044869b0382311c043c73b028a0e542c685b310de21d443c837f14721fe405884bf13a609944d24035805e03c40c88c750b4a13dc28d85150069013602683d51d3e050a01ac087057a09441128c4706fe00cc1ca9003006a21d43fc82ad06ae2732043c6bd010e1912035c049005e1d7c07880bd01961f741f1816102d202242b284fb00ea06641e4852480931d7c01780f1017a032c3ee838f070e020c02483c90ebe0e1c1c7808301e202f401780cb009201ac3ee82c10321032e59e83e10195050601780bd01e21d7c20283bd20da13ec3df8c65167a032e1f28f508047) (ReplayFast.packedGroup 6 0x40a417186fc80630104325402b845e03343f7401786fe001c0298a01001a12a402a825f07aa002410780e90eee1b0c00b802512de048c4df89ff13ae26bc3c5840f0c32106415f84bf048608dc6f2887d142a212c1cb83db01aa00aa012c1fd043e03cc28583430049005e4f189ff06fe26fc3c58123000e0a8c4d7840f0c32106415f8243046e21f44408a39142a212c40f8891136e2aec1ed8fad108e00ac53e8665199a01f403f81e9002d00ae19886e68013001c4aa837f000e014c0158055140238e4004821701ce278c3cb89d7135e0ddc018886f1576297c100403184e212fc2d8402b800e014c5008e390012085c07389e30f2e00ac4b7806313ae230c7d087550a9d00ae0038053140238e40048217005641341cf80e71d66278c3cb821b06ce26fc158823f040e21bc43b887504d6293c3fc82ad054e09bc15188cf01ce275c0208a7f097e14fc2a786250c3a30f43328ab116561412015c00700a62804004879700560d9c008c011135d00ae11289ae8013001c0298a010f2e0024015822301020db44b78a411d6602dc4df81dd06fe26bc20c82710ffd00ae1bf823f06ae00342d68a410eee03a436183f9135d0036003895480131e5c317902709460272003c465023a01a44f180031402011c14980070f2e0024317800d20421c4c01a84fa80330554408400d80062804003806913c61e5c004862f0dfe011c0468357047e27cc81387770d863fec0ac400983c6000c5008007011a011c83d8893142a08fc03489e30012184431e8dba8013000c5008047000e02344b780d905b9001e0018a01008e27fc02b8009000e25bc06c845f0bd201c444982cb1dce22e44df835502be03e4060400980ae078c4ff80031402021c0234007800e015c4ff806913c600244df8151026600cc0c280af001500264ff8057001a000c500804700d2278c01589f3094e12c400486df205201b42a587a11bb21d9c3348019037211444eb402b80ae078c4ff800314020664023400980ae27fc0158aff0bca285c75886770e1d001e4ff8057001a000c500806913c60474232820d000e06d40db81b1049e00244f990290dbe016401889bf00563ac457f906b142d01664ff800d00d2278c00489f30006280400381b700ae119408e820d0362093c81486df03c6011c5988d1b0192224c06e8751025d00c60a882e307dd0026003808300ae119408e820d03c627fc006848d0006280402382450572066406989bf06ba1004018400780ae119408e820d03c627fc006848d00062804023806913c60844045800713e60ae40188075001206644df4007800e015c232811d042202840558085041a27fc00680031402011c149806913c6129c02c89ff001a01a44f184a70962000c500879f09f2015c0f18047052637643a5854d0ade002c26180a500ee021e59880c911261d4450a8a43058901de27c834d088e0c7c068400780ae119408e820d03c627fc006848d00062804023806913c6001c25384b12052152c3d085fd00da37641c487670966002c334858d0aea059c55f80ff13ae039c021842680db27fc006806913c6129c0018a01008e0a4c08e846500b30f5c149811d044e1aba003c05708ca0474108808b000e27cc018c0031402011c4ff8057048a003424689af025a38d4180889314321c04497810280130e1c02c815102660c1c2ba80a9095e002a003c05708ca047410880a10156021410689ff001a01a44f180770ada01d40018a0100ae078c4ff800d008e0a4c08e806d137e0de401580c9142e1bfc1788119000e376400583c1088e0022003c00700620932036c7a300da0f243ee407780ea000c500805708ca0474106806913c601dc3d187dd079219142a5806c80ef015c0018a01016a119408e8211014202ac10681e313fe011c03489e3137e0de401580c915fe285c2e886ff080e06246538ad7027d01d64ff80570006280420b845314a600644df405793fe00340018a01008e0a4c03489e3023a11948138feb0eee00d41eb807700ea015c27d86cd0a2a12bc287856b0ae206dc04384b303e211640044087823a01a44f18003140227fc813877708ca011c1498feb07ae01dc006803500ea015c36684fb095e376428a850f0ae215ac0db8087038a145c1a0896f0416036404280ab1a36104c12e40878f46114c7ad80090d62023c3b3407580062804232811d008e0a4c03489e31fd60f5c81387770d8600d4006808700ea27ca043c6cd09860eb203bc465023a000c5008047052627fc03489e31fd60f5c01a9027001a03a425890291bb21e7c043874b064202242a6856f001617e408c807712de0e1406c81d5061e346c4df8413024a0d3c1ac407780d2278c00680031402119408e8047052600d48148feb07ae0a8c03b40a58cd612c43a186dd0d1a1b8c114828f0252002a03bc50b204e1ddc3618feb091a28043cf808703e215ac2c1852309c6186c4eb84c30b320eb436684bf0cd6149c26c8dd90a7a1d9a01ac7a102a5005e1aa841b08d1003603b8035001a005c03489e301b20b2c2e8833a80ef00d400b806913c625bc285833a806b003401a801980562bfc2f28a171d621e2c0018a01008e22444498887142a0064526403580d2278c00b800d00562bfc2e8857f0b1a000c5008047117235546a985a913ae043c3f7402b8006280402389351136))))) (q (q (q (ReplayFast.packedGroup 6 0xc542c180311b2102be1bb8945129e253403bc49302d101a603b801f0406102413a902700d2160c2b580b70632058407540ad825a26c203bc01f00ee04b44d740919f4e25da03bc077003e080c2048069137e01fc4f1407d84fa2b8443e89cb12f901de4aa8199003d01a604281968063186c01a401f80fa007c018405f80ee26fa02ec1ed015a02bc044403186fe273400680690122273401889f3048a026c4ff8bb50c5e043402a86ff05e60d5c4d7817f0ca20ddc75c886510de21d431c805f14721fe402e89d6821b2ed431786ff096a043414d822d137e13ec1bc8253091a05a2086c08502ee072a02ec05d0219024603489cd006227cc25a811d14821ddc4d786c3048a28ac43a87f910de28e404889d70e52011413883111c8902461228a2b10de28e41bb805d10ea1fe43268090821b233c1bb824505460764153826d00761fcc06a8547021a239c40a81550c5a00d4267858a812309145158a19125e177478284ad156222742108355012101a64e689e300d2255409f89e2828b09140ad413f806227cc02a824502b621dc52780e50ace275c4d780590c7100ae195802a81bf01544d740dd81ba0222018c03100fb00344e6403186fe273401889f3028a026c03e89e304ea12dc25a815f194e12344ff862f03021bfc4df837902d1026e39d8639200501f64f9809b0c72015403e89ae81370d5c120811d01be23fc4ff89d7176a04fc249809a828b00c44ff8bb5027e0c743e040fb810a03a206fc89b033e11ca018c0df095200c40a280fb13c609d40af856b09c61dda07dc9f3139a00c40a282b1049604741e186c315be0f341bf89af005e3fdc032837710ae108c21080fb210a0a920a2c9f30786023e801837e8063273404789e300aa00c44d7408f8952037c13a84b702be160c2b58ca702d61ddc05b808f0476138c1a08144806327cc018805904a100c61bb89f306fe00c44eb8e35200612b4249886f10ea286418982cf14721fe449787010c9a0a54168889d04da0174407412f810a150c078812f032d03fe0d58b2a80ef0e1c0468183077203fc13380768353119c6f7419184060284081848480f301e411e412d88120f1c0c840dd810a0d440fa80af07de0e3c06e80d3025a2394788805a8333102408c83d309161214055831882db035c0b6416184ea0524299853504763782047c4a901be07b413a84b702c215e40c5804100e6023a0cbc0a10192121c05b831881d30e34074414396ee120a097c0a309ad03c605080c08027038400940eb8152121a009c0131b55029e1e98119040a121419e8261014e050c07880eb025e0bac00541958f363e620c9c3cf0b76063a07cc0f900f2062a0c8c3cf026604a418c82f8831f120c24282e509ad063617981568313033425c877a830702341dd40ad810a02b40c440af810a02bc0c1418983da035c1f94187813a0302049cf051f762ac40498ec2823702d4043811b0d7505868138160830b0274244418383ea0fc20c0c115021e1f020bfca1911f23202054c0ab015202220bec09d0191030e1da83b1018505d63388c6282e710bc3c888871522188414487d705ae0b4c3f38d9c81e7338407987c482e3198c4e6414980de05220b6c14905ce0fba0b5c4b5096e09d42bc4169848a2bf47784167848a18ea0b2c4bf0b3213720b0c55115ad057e25b82750afd03a60f6827f008203a41fb415d8b3230aa0acc1150f8105362cf80431b322eca027c04f01e20532082c0cd020a03220abc1730b4d054e0b981bc82a3063c4b74149832a25ba0a2c19112dd05060c9896e827f13c44b7413383de25ba037c06f12dd01ce039896e825f061c4b740f181e225ba07bc0f712dd04b60bf896e825307fc4b7412583f225ba08cc1fb12dd0456308896e821f10144b7410387fa25ba075c0eb12dd03be077896e80f301e44b740f98c1e25ba079c61312dd03a60b4896e81bb060c4b740d782c225ba069c18112dd03460b2896e819b1f6450040c98fba2802060c7db140102de2988a00816b1b3c50040af88aa2802056c457140102ae2268a008153112c50040a588b62802051c6d1140102862218a00813b1124500408d88a62802045c7a11401021e3cf8a00810b1e8c5004045848a0112041c5e5028101fe03481da80fb01a413140778ede028a03ac599076501c61c682e880db1dc41d140138b26004a031c773028901763b980cc80b3014402e405780a2089a029cfc906fd011e3d2811480830e340b640358ee6079a019c54306e500c602883a880571ef428984fa804b13ec7ca8614803f0f5412f40179fd6409c3034001801a0004004c5cb0b5a03a2000c00d1c72275c00489ff06fe005c33b80e7000e014c50082a30b2a12fc5a48001137e1e8c00f400186fe0a8c1bc878b00020094485893508b900961bf889b110a107415f80d7135e29044f1401f8b2a0dfc00f87db0fba1cac2e4861b079208641b781ed07dd007e1bf82a3082e114c4d7827108fa315a00bc00d000e014c500825f041e12a402a83d50eee03a436180170f460dfc4eb89af06ee09c4015896f004a007c4f184bf05be09dc20b8151092d00ae1bf800700a6280400684a901d201544d7827106ee083c4eb80170f461ddc36182a3097e09dc2d8885510de2aec1cb846f13c6033c0c6834d006200ac440881f0d561ab432e872b04aa) (ReplayFast.packedGroup 6 0xd44f9801d000e005c319808f002100d60038017176a33843e08035019a030405582c08063120c2458129015100764f9837f003a1b1c017c3c313fd00761bf801d000e005c4f98bb5005e1b1c32f8955037e075c06c886f10ee21d44208a2f1b3e344437f870b0a321ef44df85d1046a0182017cbb5000e0dfc4f98ce1003200d437f818701e2048c483402982061f52008c9d717d6278c4ff85e10926166c3848010803b0dfc149801d000e1b34535401d83be001a00ccbb50f7d001e028800680231ecc6de892f0e9a2fd2003c00706fd003618e87bf15c61f02003c0070019003e7f987bf031a1f02006c9cd003a003400b81dd13e6003c4f1895504820d5c2d68a410eee26bc3618377098221dc43a8a190ff2219c5178895171207641538d9f0a1211a4128826d08460e844eb864d00762ac406a85490031003e07282dc801b27cc00e800d176a25540078115096e06043de89bf0dfe295c43a8a2f0b5a15fc3bb848d05fd003e4f1800d13e6273400e8955176a003c3de87c10dfe043c4df8a57124a21d45178011079a094405f87788023004400b400f93c600344f98017139a00744aa8241176a1744008800f0f7e043c4df8a5716a216342d9842a801f2ed400b87bb006a030400780cc803b003400e89e3139a2ed4040800d13c62ed44f98121055621bc51c8bb500521ef43068195024226fc27d8a41135e0afc394866f0986046a014c121137e27cc37f829b1f2a2494513854b0b5a1ca4585401d802e27cc00e81010289007e02c89ae803b00345da801b863a1efc00ac7c1017a3e52007c0a50581001e00389cc801b0dfc4ff89cd001e005c4f9801f001a005c4f98245002a26fc1bc878b14ae07444378a190bca17544438895125e066c7508d53203900564f98017070e023412282a30aa616b41e6877d07720eec361826702260f0c2958701003a17a400a8929126a24bc49988cf10f223e44778a551dea006c1bd837d1e023d8200ac1dd0bd2091429587070e020f0c75885ef0f5e22f443b887514322d4c40588410ff2225415382a91d42357c1aa801500ce05ec558401d81f600bc062805c801f0dfc01489cd001e005c4f989ff13c6071400e85e1001a091424a89bf070e0114017c12500b900761ab87090425003e1bf8031139a278c00b89f313fe09142f0803f06ae1c2400e802f126a224c434800f08d60cbc17d403f9a92275c12285e103a226fc01f800c808b03940a280cb0ff62c3c43b88930932126c1aa835d1082123a01fc387010a0f342d98183022630fc02780e9001500c61bf8029802e27344f989ff003f26bc71a8a19112a24bc7508126802f014400f8029176a005c0be80b7030e01f40188399007e1de46f784670be100fe1dc8f55077d005e0188feb003e00a401f804512aa27cc5da807d08ee00c43bd80c908ce005c051407d803e027420b803113e63fac1cc877b12aa119c03e80a38122269a01fc0310052007c0518bb5007e0302051c031003e02a4104848b02c600c40148bb50f8200d40c4406b829234d40c54031803e0f1c0184035806a1efa018c029176a02d401880c8806b3fcc07e40318376041c0148bb5016a01144aa80c1021a26bc00bc01f00520ffc09189f319c226fc1b5886f147221d45178877172e233c06c8bb5018206ec05b861b00d618e401880a309f602242898533002e2fc42148035139d01ae035837e821b1f0428985b6820f00a400f8bb5016a11dc3e080c9016e14dc14f40fd8dda0a1207ac5191fe60a1206fc1a109f502d64f9801f0052028402280b512aa105c0918a5d10de021e51c8086816b11d45da84e903423fcc27d403f890a120c0fb88b2806b1dcc085859902ba00d42c28589007e13442658753085a04d4340402980a200a2043cbf1135d018e1018409090d00c604380b5018100a6014803106fe007c15789af00c603644f98245073a21bc51c80df07161ca206fc9f300c601d44eb40638c0a007a014c02913fd01161cc801e805300c4022806313e61c244f185ed0051018e00f839912a90116018801f13e6018c4c389e5048a039402289b1013a0f1c0c78337186621dc527856703522762022c03101ca261c00f89f317fe0114025812f137e14fc2c988a4808b27cc4c3803101ca2ffc43a8a2f0ff221bc51c809b003e255c06f84c70c66197c123804481bf27cc42289d880c7007c4f980df06fe091403180d9073a21dc5278f2513c5018e232806301d7041c4aa40df86fe27cc71a8877149e037c1a289e281bf007c232895500d3041c4f140318062007c15789af003e00c403480f513e60dfc1bb89ff040609d48138583037602dc27086c30ad60abc3848169120e1234394857709861d843ae811b09f614cc05480890093028c060403186fe278c024803100d2007c4ff80af93e6092c5bf8875145e0edc029846713723cf43bf404980620122031c94f00aa269a024c0df12a900c601889e313e601a41bf80e106ee297443a8a2f10ee293c4378a390496018c29f8593085201240d680fc806301a44ff803112aa27cc384837704960a8c00f83d30c66064432f873b137e19fc3c588f511fe23e45348879125e38d47ec87b10ab225f2018c9f30e12007c101808f015e0f4c2548191137e278c1bf870906ee0a8c622816702d221bc2e885d90bd6126c2ab855d119e)) (q (ReplayFast.packedGroup 6 0x376c43940178026001c3c289f30e0e12646d240138026005c4f14013800e000c4e68399000e000c4e6800d004a04b44d78007002e000c4e6800d004a00ec01585d100262552015c203006610240158479088201bc0a4806b03160f9c016805a8057080c0158062807700340038003139a009409689bf12aa01fc4d7402b881205b418c4025800e000c4e6800d0076150c012803f135d00960038283000e000c4e6800d0076150c015803f136205c43ce81a10ab60092015c9f312aa00340038003139a00ec0208e2d009627fc0b8879d0a3218e42ad829b005501060038003139a003402081a5130e3e542ad81708083001c00189cd001a069428c8986807727cc1bf803b05560eac4aa403b937e0dfc14980070f2227cc0068955048a0aac1bc886f10ee21d44438b97149e28bc0208d1713fe026c0b4867f0472126424d87530cc200ec02280491b5e16340038003139a003423b89f30fc20d2c048404986f2176c27988630b7e36241ef404593e6126400387910006273400684d706460134219859301b5010600680070006273437f89ff08ee1f142fb855b01bd00ee1bc80070f220034217816f0c420cb401d4017800e005c30540318f4a00c200bcbeb002d00ee10e804c806b1d742a58040802f0dfc0068035094a00ec13a8409040615ac1a587290a6a26bc0228017137d011620483d908820bb4243403b855e00ea01fc3c7032500ee006837f12aa26bc003876d006a12944f98465048a1fd443788750c72105451c89010ff21b1c62b82711712092421b8a0f007a0d8201ac00d007e04b41bf895513ae010c4f982450546400c0038035135e00ec4df8a2d085e01b4437887514322a443fc892f051a076201dc9af13ae00fc101800d081209d41bf89f3008a409c06780f701de00ec276800b0eba01c2022c203081209d4813802e807f27cc1bf8245200611944aa89d701b2010c1ce88750ff2076415483270b3203644f98245073a21dc5cb800d03a60a04095819d06c100d600689ff08ee00d201dc577056a378201ac4ab1c660ada017cca701d200ba018c75d0f4e04f2017c18b028201cc068800a804716742f08785012a14ec41588eb127604c4296401987f61222007c03f1399003600689f3000e000c4e6800f06fe278c0718beb12aa06fc43a8a2f151600d439482af13ae01d44d74017800e0e0c4f9400f801a27cc00380030aa60dfc03480e312aa06fc0298875145e2a2c01a8638801b001c00189cd06fe003400789e313e61ea4003802f00f61b0c8018ddb00230f1c57c400f801a0dfc0038003139a154c0078011073e02bc02a89548023001c00189cd001e080c2a989f30e1226bc6ed8c450046004443785d1119e005c4aa805308ce33642c1401789522b2a007c0070f0a000c4e689f31dc217841c889550b9a18cc4eb400d86fe0a4c0038003139a27fc670800d135e003c1e389e3148205646f78961022a1d743cc85a90f8a0a1436689270f86005607b80ef0015003e2a9800d135e001c00189cd13fe33841bf89f304960f1c6f789610b1a1b0c00a895500a626ec4dc849909363c840074015878e001c4f98119090a122c04c844480231b0c0b48907092626e44eb400f93e6197c00389bf040e0de4483886f0e0608d419a85d2801b0dfc14989f3000e0e7c1bb800f001a026c00a80e313c618e403b89d6801f0ddc1cf8007000627344ff81150cc631145f589bf10de25542178086801b278c1cf8007000627344ff8ce106fe0a4c4f9801501c600343ce851902e203d4379800f1c422552007c0c7014d00361bb839f13e6092c1518007137e15cc3c8842f023e21bc43a806504d228e44438a2f02d22d3c1ee8d9f0932126c05c8a1d0c3e05ca003c0110032036400680170bd2075c4f98007001e0dfc122839d10ee21040bc814f007602740188017001a27cc122839d143224bc60f403b802227cc00b801906fe09140d789ae806326fc04285430585007e06983ee8033003c003801f06fe003c0038011002e27cc01889bf010a02841e389af007604cc094847f0112006400a804880770284204848702c60c6402e80d7162e01cc710815101ee278a018c01106fe27cc12280070546003400b8a2d10de21dc43a8a19147224045cb87f9125e371c1e38eb11e0a3eec4f189af113a35dc5cd8911101e1cd40f0803d10da1ca44eb808f0b42024c0ec401f8812007c24281330632120a00fc40901560c64018401d816213ea008c955008a004200cc0a1081204cc09480dc801b00344ff800f000e2ed417a400d93fe00341bf89e3001e001c23b8bb5003a007c00389f3048a003c23b8bb5002e006411687c102ae170406480a10365007600b800f000e11dc5da8019045a0a6c00e87c0803f02741a5817d00920f1c0a1401d82ae17040824015803e278a006c00f000e005c4f9800d002a279405681991c42255a00ac00f000e10245da8015003100460078199000d0036003800f001a10240088986801b2ed4204800d002309cc1e88030801f007400b837f0022003c01d8045800e119401fcbeb00d1003e007801106fe27cc00e8017006b255416c834713ae21dc3948034801f2ed4003801106fe005c5f5800f07fe26fc1bc83cb10ee00d65278a2313c500461bf801d002e00d4008803b93e6255401789ff1dc2400c39489e28023) (ReplayFast.packedGroup 5 0x1be435c801502e9000600180010017006c4b040018006006c00f80010eee11840d387d10d6e1be435c800b001a0054376822b0026022c36a4001800200744ff86ff0f0a1eb449a8879004f0dfc62289ae803b006c00f801d00a200f2000c03313fe1bfc0018001135e01044df8543004d010600d801f142e0ebc49440338036007c00e8033007b11843e8403b93ae0b641bf4003939a00060008002806f02ec0014035852e000a019c279000500c60a3800280130024001402f9ee2000a002c005000500b610b80028057124400140258d5e000a010c7cb0005007e3348002803b1ba4001401b8d82000a00bc021000500565568002802740a400140119c0a000a006c6990005002e34b8002800f1b5c001c00313c60034003860b0022001c3058beb12aa27cc003837f048a002c009811113fd004623b80111c66037a008c0070c160034116860d05dd002e003860b0016003400d400b93fe002c00b89f306fe004400a824503a226fc149811d001a10f420483c7022d00564f9837f048a0044363852b001a002c00985e50baa17444f9837f00221b1c0038769002e102437f8701002a26fc176843d003e0f1c240401593e622dc01588750ff221dc477886f1522221c1228013000e34c41bc8305156200f431182ad0b2e025a008c00313c600441bf89f3001609140e889bf001a10242328027001a102421e8309003e3e9400e828b002900464f9837f048a005c008852b004a00b2008c00b06fe000c36190030022278a016c2a3002617942ea80070f0a27cc38088b720f224dc015c2450c9e2952012c0130c46001a005c00b06fd008e1e88e7c801727fc0118025135e27cc1228013000e00341bb80b3137e00ac06780f701de13b400589d710e603a42d485d1006100ae0068013000e27cc1228017016611942048027003e007400682e30f4a004c00380370056105c3958fcd029500960098007002e008c006840908ca27cc12289af1bb602cc4df8027003e009407b80ef001621cc038827f0ba21e9c3d282ed00f213ea012c02d0039007e204813302520c64220808903ea007c11e401d801a009407c801c805b0034023872b0057004c003878513e6165c01b810b1b7e250c43c87fd110a19047838fd507010096006802f0282062c2d480d100e60d0400580350af9008e00189e2802f25542e18003802e001c0018013001a27344ff801b001e03b44aa401b8342006c3cd8f9501e613ea00bc007002627cc3c285e106fe0a8c12280250b3a038471686350a76005c380893b0046188c7eb4025800e000c0758955000e000c4e6811913e60dfc0068245002617840e889bf062e))) (q (q (ReplayFast.packedGroup 4 0x1fe40a68137055200340f5401f803e0002010c955003a006c01a89ff0042278c2cf80e1003204b401f85ed0a8604e2010c0010036007e00382af00ad007600389d6803700740038955003600ec008401d806a006e000800700320f1c232837f12aa275c0738001097e188c2d0837f00860e7c15189ff120a1e14398872d003620a445389291fe205940418109150624f459b81a308722ac42ea8afe8037000425f8623119e2404548809f0b12312c59b40198002001c02b40178002164425f82a3119e08d461e80ff14fd0056000809d0029002e0058c9b0665005604280288017000411f839d17da21d450c81e1039e1fe449782a9066609bc3f9400986fe255457389d6800f0004262800715a2002c003800915a2278c01b8954802707cc00c4011800a33843e087bf017a0042005c023002d00260038ad1000e0ca44ff80070eee16a44b089e312aa0b1c4d740018006000401c8025078e0024261802080130024012800100720f1c018802d0016004c01b83a480270024012803500720f1c0058001006200b44a7897d134e08fc0d740098012006c4b080028013000400180090026069c0184013802627fc7708954802700044f1400d87562dfa005c02b000a338401787c1017a13ea000c0030002001400d801f0072002c3bb84610fa2) (ReplayFast.packedGroup 3 0x244aa845f1055002e000800d000e0dfc4eb80e70016080c00d823f003e0f1c02a82af032206144aa89e3069e010c694849e80170004003837f01ce00444eb800d0072006c11f801f073e0f1c6f780150b1a26fc1bc800b12aa2fac4f185e119161a2c00b8928801700043c5823f008628b44378a19046a24bc005401f8002001c1bf80e713ae26bc01384111b9a21bc1a780431472255462b83d302322f9a00dc001000e00340cc812d00ad0036232800d001e00341e9825f17d6278c62e8011802227fa006c001003a006c003846506fe25540738043004208fc00f89e30b3e038401b89ff17da2dfc43b8875172e)) (q (ReplayFast.packedGroup 2 0x54009875f000a2ce463783c502a6030a009c001001a003c04e83c70072004400a80131bde05f40c3864509f21af434f8349091204ec1df4015801600445f58007006a070c22789e480230dfc003800b003a27fc01a82d912a9003e0058465001e0062004c95513c600dc4ff400780161194007800b000e) (q (ReplayFast.packedGroup 1 0x141cc8955003a002c006800f1bde16344b086c3000a0e641578f1f078e278c000853f0bda0d1416a805f11850016005800d000e003c1e3809d0022) (ReplayFast.packedGroup 0 0x3000a0e6400782af0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h43 h56 h58 h64 h90 h107 h120 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z4164 u56 56) u120 120),Z799,Z799⟩,Z1534,Z2366⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3577,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z947,Z1653,(R Z2565 u58 58)⟩,⟨⟨Z494,Z3784,Z494,Z494⟩,(R Z1102 u30 30),(R u37 Z1907 37),Z2758⟩,⟨⟨Z680,Z3993,Z680,Z680⟩,(R u57 Z1250 57),(R u43 Z2183 43),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1558,Z2386⟩,⟨⟨(R u71 Z362 71),Z3635,(R u71 Z362 71),(R u71 Z362 71)⟩,Z986,(R Z1737 u33 33),Z2601⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,Z1128,Z1957,(R Z2800 u120 120)⟩,⟨⟨(R u7 Z714 7),Z4034,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1358,Z2241,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z160,Z3456,Z160,Z160⟩,Z877,Z1582,Z2457⟩,⟨⟨(R u65 Z421 65),Z3696,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1012,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2646 u123 123)⟩,⟨⟨Z591,Z3885,Z591,Z591⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1393 u123 123),(R u101 Z2304 101),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z264,Z3521,Z264,Z264⟩,(R Z912 u90 90),Z1604,(R u57 Z2493 57)⟩,⟨⟨(R u26 Z456 26),Z3753,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1051,Z1850,(R u37 Z2703 37)⟩,⟨⟨Z628,Z3964,Z628,Z628⟩,(R Z1206 u56 56),(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z776,Z4135,Z776,Z776⟩,Z1474,Z2341,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1541,Z2370⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3591,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z956,(R Z1657 u128 128),Z2570⟩,⟨⟨(R u43 Z500 43),Z3791,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1106,(R u37 Z1912 37),Z2771⟩,⟨⟨Z690,Z3998,Z690,Z690⟩,(R u121 Z1276 121),(R u43 Z2195 43),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),Z1563,(R u43 Z2394 43)⟩,⟨⟨(R u71 Z367 71),Z3653,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z994 u28 28),Z1753,Z2616⟩,⟨⟨(R Z569 u28 28),Z3873,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u7 Z1137 7),Z2026,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z722 7),Z4043,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1366 u28 28),(R u124 Z2263 124),Z3158⟩⟩,⟨⟨⟨Z178,Z3477,Z178,Z178⟩,(R u26 Z881 26),Z1586,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z430 65),Z3712,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1018,Z1819,Z2657⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,(R u71 Z1174 71),(R u57 Z2083 57),(R u57 Z2921 57)⟩,⟨⟨Z761,Z4073,Z761,Z761⟩,Z1428,(R u101 Z2313 101),Z3225⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3534,(R Z272 u5 5),(R Z272 u5 5)⟩,Z919,(R (R Z1627 u28 28) u30 30),(R u121 Z2516 121)⟩,⟨⟨Z462,Z3758,Z462,Z462⟩,Z1060,Z1865,(R u37 Z2719 37)⟩,⟨⟨Z635,Z3973,Z635,Z635⟩,Z1219,(R Z2143 u58 58),(R u57 Z3010 57)⟩,⟨⟨Z780,Z4147,Z780,Z780⟩,Z1489,Z2345,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,(R Z1548 u90 90),Z2374⟩,⟨⟨(R u7 Z339 7),Z3614,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z966 u67 67),Z1724,Z2583⟩,⟨⟨(R Z514 u3 3),Z3820,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1112,(R u101 Z1933 101),(R Z2777 u56 56)⟩,⟨⟨Z700,Z4005,Z700,Z700⟩,(R Z1282 u90 90),(R u43 Z2225 43),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,Z1568,Z2418⟩,⟨⟨Z386,Z3660,Z386,Z386⟩,Z1000,Z1758,Z2621⟩,⟨⟨Z574,Z3877,Z574,Z574⟩,(R u7 Z1145 7),Z2048,Z2824⟩,⟨⟨(R u71 Z733 71),Z4048,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1375,(R u124 Z2268 124),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z184,Z3501,Z184,Z184⟩,Z891,Z1591,(R Z2482 u128 128)⟩,⟨⟨Z441,Z3718,Z441,Z441⟩,Z1022,Z1828,Z2677⟩,⟨⟨Z602,Z3953,Z602,Z602⟩,Z1183,(R (R Z2112 u97 97) u107 107),(R u57 Z2925 57)⟩,⟨⟨Z768,Z4107,Z768,Z768⟩,(R u124 Z1438 124),Z2329,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z288,Z3564,Z288,Z288⟩,Z926,(R (R Z1631 u28 28) u64 64),(R u121 Z2529 121)⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,(R Z1075 u69 69),Z1870,(R u101 Z2734 101)⟩,⟨⟨(R Z651 u69 69),Z3978,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1231 u120 120),Z2152,(R u57 Z3014 57)⟩,⟨⟨Z788,Z4153,Z788,Z788⟩,Z1495,Z2351,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3395,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),Z1554,Z2379⟩,⟨⟨(R u7 Z343 7),Z3618,(R u7 Z343 7),(R u7 Z343 7)⟩,Z974,Z1729,(R Z2591 u122 122)⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z3830,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1124,(R u101 Z1938 101),Z2796⟩,⟨⟨Z704,Z4012,Z704,Z704⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u43 Z2232 43),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z156,Z3446,Z156,Z156⟩,Z868,Z1574,Z2435⟩,⟨⟨(R u1 Z398 1),Z3666,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1005,(R Z1762 u97 97),(R Z2641 u123 123)⟩,⟨⟨Z578,Z3881,Z578,Z578⟩,(R u71 Z1158 71),(R (R Z2060 u103 103) u120 120),Z2847⟩,⟨⟨(R u71 Z742 71),Z4058,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1389 u123 123),(R u37 Z2281 37),Z3194⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3510,(R Z189 u67 67),(R Z189 u67 67)⟩,Z903,Z1597,(R Z2486 u128 128)⟩,⟨⟨(R u26 Z452 26),Z3724,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1041,Z1839,(R u124 Z2688 124)⟩,⟨⟨Z615,Z3959,Z615,Z615⟩,Z1194,Z2124,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z772,Z4112,Z772,Z772⟩,Z1447,Z2335,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z293,Z3570,Z293,Z293⟩,(R Z940 u3 3),Z1637,Z2547⟩,⟨⟨(R Z487 u90 90),Z3778,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1097 u30 30),(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨(R Z675 u30 30),Z3984,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2166 u122 122),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z795,(R (R Z4158 u56 56) u120 120),Z795,Z795⟩,Z1499,Z2358,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3353,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z800,Z4167,Z800,Z800⟩,Z1535,Z2367⟩,⟨⟨(R u71 Z320 71),Z3578,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,(R Z1654 u128 128),(R Z2566 u58 58)⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,Z1103,(R u37 Z1909 37),Z2760⟩,⟨⟨Z682,Z3994,Z682,Z682⟩,(R u57 Z1251 57),(R u43 Z2191 43),Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),Z1559,(R u43 Z2388 43)⟩,⟨⟨(R u71 Z363 71),Z3641,(R u71 Z363 71),(R u71 Z363 71)⟩,Z989,Z1749,Z2607⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,Z1129,Z2011,(R Z2801 u120 120)⟩,⟨⟨(R u7 Z716 7),Z4035,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1363 u28 28),Z2260,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z161,Z3463,Z161,Z161⟩,(R u26 Z878 26),Z1583,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z422 65),Z3707,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1014,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2647⟩,⟨⟨Z593,Z3886,Z593,Z593⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u71 Z751 71),Z4067,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1425,(R u101 Z2307 101),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z267,Z3524,Z267,Z267⟩,(R Z914 u90 90),Z1605,(R u57 Z2497 57)⟩,⟨⟨(R u26 Z457 26),Z3754,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1054,Z1856,(R u37 Z2706 37)⟩,⟨⟨Z629,Z3965,Z629,Z629⟩,Z1209,(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z777,(R (R Z4136 u56 56) u120 120),Z777,Z777⟩,Z1479,Z2342,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3380,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z805,Z1542,Z2371⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,Z958,(R Z1658 u128 128),Z2573⟩,⟨⟨(R u43 Z503 43),Z3792,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1107,(R u37 Z1913 37),Z2772⟩,⟨⟨Z694,Z4000,Z694,Z694⟩,(R u121 Z1277 121),(R u43 Z2196 43),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),Z1564,(R u43 Z2401 43)⟩,⟨⟨(R u71 Z368 71),Z3654,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z995 u28 28),Z1754,Z2618⟩,⟨⟨(R Z570 u28 28),Z3874,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u7 Z1139 7),Z2029,Z2806⟩,⟨⟨(R u7 Z723 7),Z4044,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1369,Z2264,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z179,Z3483,Z179,Z179⟩,(R u26 Z882 26),Z1588,Z2462⟩,⟨⟨(R u65 Z431 65),Z3713,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1019,Z1822,Z2663⟩,⟨⟨Z597,Z3945,Z597,Z597⟩,(R u71 Z1175 71),(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨Z762,Z4074,Z762,Z762⟩,(R u124 Z1429 124),(R u101 Z2317 101),Z3231⟩⟩,⟨⟨⟨Z284,Z3545,Z284,Z284⟩,Z921,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2519 121)⟩,⟨⟨Z467,Z3759,Z467,Z467⟩,Z1067,Z1866,Z2722⟩,⟨⟨Z641,Z3974,Z641,Z641⟩,Z1220,Z2144,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z782,Z4148,Z782,Z782⟩,Z1490,Z2346,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,Z810,(R Z1549 u90 90),Z2375⟩,⟨⟨(R u7 Z340 7),Z3615,(R u7 Z340 7),(R u7 Z340 7)⟩,Z970,Z1726,Z2586⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,Z1115,(R u101 Z1934 101),Z2784⟩,⟨⟨Z701,Z4008,Z701,Z701⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u43 Z2227 43),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z87,Z3439,Z87,Z87⟩,Z864,Z1569,Z2424⟩,⟨⟨(R u1 Z389 1),Z3661,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1001,(R Z1759 u97 97),Z2626⟩,⟨⟨Z575,Z3878,Z575,Z575⟩,(R u7 Z1146 7),Z2052,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u71 Z736 71),Z4049,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1378,(R u124 Z2269 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z185,Z3505,Z185,Z185⟩,Z894,Z1592,Z2483⟩,⟨⟨(R u26 Z443 26),Z3719,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1025,Z1831,(R u124 Z2681 124)⟩,⟨⟨Z605,Z3954,Z605,Z605⟩,Z1184,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z769,Z4108,Z769,Z769⟩,(R u124 Z1439 124),Z2330,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z290,Z3566,Z290,Z290⟩,Z932,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2532 121)⟩,⟨⟨Z479,Z3764,Z479,Z479⟩,Z1076,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2736 101)⟩,⟨⟨Z652,Z3979,Z652,Z652⟩,(R Z1233 u120 120),Z2154,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z790,(R (R Z4154 u56 56) u120 120),Z790,Z790⟩,Z1496,Z2353,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3401,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z819 1),Z1555,Z2382⟩,⟨⟨(R u7 Z344 7),Z3619,(R u7 Z344 7),(R u7 Z344 7)⟩,Z976,Z1732,(R Z2592 u122 122)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z3833,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1125,(R u101 Z1939 101),Z2797⟩,⟨⟨(R u7 Z707 7),(R (R Z4013 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2234,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z157,Z3449,Z157,Z157⟩,(R u26 Z869 26),Z1579,Z2437⟩,⟨⟨Z410,Z3668,Z410,Z410⟩,Z1006,(R Z1763 u97 97),(R Z2642 u123 123)⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,(R u71 Z1161 71),(R (R Z2061 u103 103) u120 120),Z2850⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1390 u123 123),(R u37 Z2285 37),Z3204⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3512,(R Z190 u67 67),(R Z190 u67 67)⟩,Z906,Z1598,(R Z2487 u128 128)⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,(R Z1046 u5 5),Z1840,(R u124 Z2693 124)⟩,⟨⟨(R Z621 u5 5),Z3960,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1196,Z2126,(R u121 Z2939 121)⟩,⟨⟨Z773,Z4113,Z773,Z773⟩,(R Z1469 u30 30),Z2336,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3572,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z943 u3 3),Z1638,Z2548⟩,⟨⟨(R Z490 u90 90),Z3780,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1098 u30 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2745 101)⟩,⟨⟨(R Z676 u30 30),Z3987,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2167 u122 122),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,Z1528,Z2361,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,Z801,Z1536,Z2368⟩,⟨⟨(R u71 Z321 71),Z3579,(R u71 Z321 71),(R u71 Z321 71)⟩,Z952,(R Z1655 u128 128),(R Z2567 u58 58)⟩,⟨⟨(R u43 Z497 43),Z3787,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1104,(R u37 Z1910 37),Z2762⟩,⟨⟨Z684,(R (R Z3995 u56 56) u120 120),Z684,Z684⟩,(R u57 Z1253 57),(R u43 Z2193 43),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),Z1560,(R u43 Z2389 43)⟩,⟨⟨(R u71 Z365 71),Z3645,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z991 u28 28),Z1750,Z2613⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,(R u7 Z1132 7),Z2022,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z719 7),Z4038,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1364 u28 28),(R u124 Z2261 124),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3469,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u26 Z879 26),Z1584,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z424 65),Z3708,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1016,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2650⟩,⟨⟨Z594,Z3940,Z594,Z594⟩,(R u71 Z1171 71),(R u57 (R u43 Z2076 43) 57),(R u57 Z2919 57)⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,Z1426,(R u101 Z2310 101),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3530,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z916 u90 90),Z1606,(R u57 Z2499 57)⟩,⟨⟨(R u26 Z459 26),Z3756,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1056,Z1857,(R u37 Z2710 37)⟩,⟨⟨Z631,Z3968,Z631,Z631⟩,Z1210,(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,Z1485,Z2343,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,Z807,Z1546,Z2372⟩,⟨⟨(R u7 Z335 7),Z3610,(R u7 Z335 7),(R u7 Z335 7)⟩,Z961,Z1712,Z2579⟩,⟨⟨(R u43 Z509 43),Z3801,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1109,(R u37 Z1915 37),Z2773⟩,⟨⟨Z698,Z4001,Z698,Z698⟩,(R u121 Z1279 121),Z2223,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),Z1565,(R Z2406 u39 39)⟩,⟨⟨(R u71 Z369 71),Z3656,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z996 u28 28),Z1755,Z2619⟩,⟨⟨(R Z571 u28 28),Z3875,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u7 Z1141 7),(R (R Z2034 u39 39) u56 56),Z2817⟩,⟨⟨(R u7 Z725 7),Z4045,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1372,(R u124 Z2265 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z181,Z3488,Z181,Z181⟩,(R u26 Z884 26),Z1589,Z2465⟩,⟨⟨Z436,Z3715,Z436,Z436⟩,Z1020,Z1825,(R u124 Z2675 124)⟩,⟨⟨Z598,Z3948,Z598,Z598⟩,Z1177,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨Z764,(R (R Z4075 u56 56) u120 120),Z764,Z764⟩,(R u124 Z1430 124),(R u101 Z2320 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z285,Z3550,Z285,Z285⟩,Z922,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z470,Z3760,Z470,Z470⟩,(R Z1072 u69 69),Z1868,(R u101 Z2729 101)⟩,⟨⟨Z644,Z3975,Z644,Z644⟩,Z1222,Z2145,(R u57 Z3012 57)⟩,⟨⟨Z785,(R (R Z4149 u56 56) u120 120),Z785,Z785⟩,Z1493,Z2348,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,(R Z1551 u90 90),Z2376⟩,⟨⟨(R u7 Z341 7),Z3616,(R u7 Z341 7),(R u7 Z341 7)⟩,Z971,Z1727,(R Z2588 u122 122)⟩,⟨⟨Z525,Z3824,Z525,Z525⟩,Z1121,(R u101 Z1936 101),Z2786⟩,⟨⟨Z702,Z4010,Z702,Z702⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u43 Z2228 43),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,Z865,Z1571,(R (R Z2430 u103 103) u107 107)⟩,⟨⟨(R u1 Z392 1),Z3663,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1003,(R Z1760 u97 97),Z2627⟩,⟨⟨Z576,Z3879,Z576,Z576⟩,(R u7 Z1148 7),Z2055,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u71 Z739 71),Z4053,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1384,(R Z2271 u107 107),Z3192⟩⟩,⟨⟨⟨Z187,Z3508,Z187,Z187⟩,Z897,Z1594,(R Z2484 u128 128)⟩,⟨⟨(R u26 Z446 26),Z3721,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1028,Z1834,(R u124 Z2682 124)⟩,⟨⟨Z606,(R (R Z3956 u56 56) u120 120),Z606,Z606⟩,Z1187,Z2121,(R u57 Z2927 57)⟩,⟨⟨Z770,Z4109,Z770,Z770⟩,(R u124 Z1440 124),Z2332,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z291,Z3568,Z291,Z291⟩,Z935,Z1633,(R Z2537 u97 97)⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,Z1077,(R u101 Z1891 101),(R u101 Z2738 101)⟩,⟨⟨Z665,Z3980,Z665,Z665⟩,Z1235,Z2158,(R u124 Z3098 124)⟩,⟨⟨Z791,Z4156,Z791,Z791⟩,Z1497,Z2354,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3408,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1556,(R u43 Z2383 43)⟩,⟨⟨Z360,Z3620,Z360,Z360⟩,Z980,(R Z1734 u33 33),(R Z2593 u122 122)⟩,⟨⟨Z546,Z3835,Z546,Z546⟩,Z1126,(R u101 Z1940 101),Z2798⟩,⟨⟨(R u7 Z710 7),Z4015,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2236,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z158,Z3451,Z158,Z158⟩,(R u26 Z873 26),Z1580,Z2439⟩,⟨⟨(R u65 Z415 65),Z3670,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1009,Z1765,(R Z2644 u123 123)⟩,⟨⟨Z581,Z3883,Z581,Z581⟩,(R u71 Z1163 71),Z2064,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u71 Z746 71),Z4060,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1391 u123 123),(R u37 Z2291 37),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3515,(R Z191 u67 67),(R Z191 u67 67)⟩,Z909,Z1600,Z2488⟩,⟨⟨(R u26 Z454 26),Z3746,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1047 u5 5),Z1842,(R Z2696 u120 120)⟩,⟨⟨(R Z625 u5 5),Z3961,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1199,Z2128,(R u121 Z2940 121)⟩,⟨⟨Z774,Z4133,Z774,Z774⟩,(R Z1470 u30 30),Z2339,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3574,(R u7 Z305 7),(R u7 Z305 7)⟩,Z944,Z1644,(R Z2562 u58 58)⟩,⟨⟨(R Z491 u90 90),Z3782,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1100 u30 30),Z1905,Z2748⟩,⟨⟨(R Z678 u30 30),Z3990,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2168 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z797,Z4161,Z797,Z797⟩,Z1529,Z2362,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,Z802,Z1540,Z2369⟩,⟨⟨(R u71 Z330 71),Z3589,(R u71 Z330 71),(R u71 Z330 71)⟩,Z954,(R Z1656 u128 128),Z2568⟩,⟨⟨Z499,Z3789,Z499,Z499⟩,Z1105,(R u37 Z1911 37),Z2770⟩,⟨⟨Z685,Z3997,Z685,Z685⟩,(R u121 Z1274 121),(R u43 Z2194 43),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z847 65),Z1562,Z2392⟩,⟨⟨(R u71 Z366 71),Z3652,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z992 u28 28),Z1752,Z2615⟩,⟨⟨(R Z567 u28 28),Z3868,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u7 Z1135 7),Z2024,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z720 7),Z4041,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1365 u28 28),Z2262,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3471,(R Z164 u3 3),(R Z164 u3 3)⟩,Z880,Z1585,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z427 65),Z3710,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1017,Z1818,Z2651⟩,⟨⟨Z595,Z3941,Z595,Z595⟩,(R u71 Z1172 71),(R u57 (R u43 Z2080 43) 57),(R u57 Z2920 57)⟩,⟨⟨Z759,Z4072,Z759,Z759⟩,(R u124 Z1427 124),(R u101 Z2311 101),Z3211⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3531,(R Z270 u5 5),(R Z270 u5 5)⟩,Z917,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u26 Z460 26),Z3757,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1058,Z1863,(R u37 Z2716 37)⟩,⟨⟨Z632,Z3971,Z632,Z632⟩,Z1213,(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z779,Z4139,Z779,Z779⟩,Z1487,Z2344,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,Z808,(R Z1547 u90 90),Z2373⟩,⟨⟨(R u7 Z336 7),Z3613,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z964 u67 67),Z1723,Z2580⟩,⟨⟨(R u43 Z512 43),Z3816,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1110,(R u101 Z1932 101),(R Z2776 u56 56)⟩,⟨⟨Z699,Z4002,Z699,Z699⟩,(R u121 Z1280 121),(R u43 Z2224 43),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),Z1566,Z2411⟩,⟨⟨(R u71 Z370 71),Z3658,(R u71 Z370 71),(R u71 Z370 71)⟩,Z999,Z1756,Z2620⟩,⟨⟨(R Z572 u28 28),Z3876,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u7 Z1143 7),(R (R Z2035 u39 39) u56 56),Z2821⟩,⟨⟨Z728,(R (R Z4046 u56 56) u120 120),Z728,Z728⟩,Z1373,(R u124 Z2266 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z182,Z3500,Z182,Z182⟩,Z887,Z1590,Z2468⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,Z1021,Z1827,Z2676⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,Z1182,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z765,Z4105,Z765,Z765⟩,Z1437,Z2325,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z287,Z3563,Z287,Z287⟩,Z924,(R (R Z1630 u30 30) u64 64),(R u121 Z2525 121)⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R Z1073 u69 69),Z1869,(R u101 Z2732 101)⟩,⟨⟨(R Z647 u69 69),(R (R Z3976 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1225,Z2148,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z787,Z4151,Z787,Z787⟩,Z1494,Z2349,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3390,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z814 1),Z1553,Z2377⟩,⟨⟨(R u7 Z342 7),Z3617,(R u7 Z342 7),(R u7 Z342 7)⟩,Z973,Z1728,(R Z2589 u122 122)⟩,⟨⟨Z531,Z3825,Z531,Z531⟩,Z1123,(R u101 Z1937 101),Z2788⟩,⟨⟨Z703,Z4011,Z703,Z703⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u43 Z2230 43),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z155,Z3445,Z155,Z155⟩,(R u26 Z866 26),Z1572,(R (R Z2434 u103 103) u107 107)⟩,⟨⟨(R u1 Z395 1),Z3665,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1004,(R Z1761 u97 97),Z2633⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,(R u7 Z1149 7),(R (R Z2058 u103 103) u120 120),Z2843⟩,⟨⟨(R u71 Z740 71),Z4056,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1388,(R u37 Z2278 37),Z3193⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3509,(R Z188 u67 67),(R Z188 u67 67)⟩,Z902,Z1595,(R Z2485 u128 128)⟩,⟨⟨(R u26 Z450 26),Z3722,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1032,Z1837,(R u124 Z2687 124)⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,Z1193,Z2122,(R u57 Z2928 57)⟩,⟨⟨Z771,(R (R Z4110 u56 56) u120 120),Z771,Z771⟩,(R Z1441 u90 90),Z2333,Z3237⟩⟩,⟨⟨⟨Z292,Z3569,Z292,Z292⟩,(R Z938 u3 3),Z1634,Z2541⟩,⟨⟨Z484,Z3776,Z484,Z484⟩,Z1080,(R u101 Z1892 101),(R u101 Z2740 101)⟩,⟨⟨Z667,Z3982,Z667,Z667⟩,(R u57 (R u26 Z1239 26) 57),(R Z2164 u122 122),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,Z1498,Z2356,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3410,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z830 1),Z1557,Z2385⟩,⟨⟨(R u71 Z361 71),Z3632,(R u71 Z361 71),(R u71 Z361 71)⟩,Z982,(R Z1735 u33 33),Z2594⟩,⟨⟨Z547,Z3841,Z547,Z547⟩,Z1127,(R u101 Z1941 101),Z2799⟩,⟨⟨(R u7 Z713 7),Z4016,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1341,Z2238,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z159,Z3454,Z159,Z159⟩,(R u26 Z875 26),Z1581,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3689,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1011,(R u43 Z1773 43),(R Z2645 u123 123)⟩,⟨⟨Z586,Z3884,Z586,Z586⟩,(R u71 Z1165 71),(R u57 (R u43 Z2067 43) 57),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z4061 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1392 u123 123),Z2299,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z261,Z3519,Z261,Z261⟩,(R Z911 u90 90),Z1603,(R u57 Z2490 57)⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,(R Z1049 u5 5),Z1843,Z2700⟩,⟨⟨Z626,Z3963,Z626,Z626⟩,(R Z1205 u56 56),Z2135,(R u121 Z2941 121)⟩,⟨⟨Z775,Z4134,Z775,Z775⟩,(R Z1472 u30 30),Z2340,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3575,(R u7 Z314 7),(R u7 Z314 7)⟩,Z945,Z1649,(R Z2563 u58 58)⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,(R Z1101 u30 30),(R u37 Z1906 37),Z2753⟩,⟨⟨Z679,Z3992,Z679,Z679⟩,(R u57 Z1248 57),(R Z2169 u122 122),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z798,(R (R Z4163 u56 56) u120 120),Z798,Z798⟩,Z1530,Z2365,Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
