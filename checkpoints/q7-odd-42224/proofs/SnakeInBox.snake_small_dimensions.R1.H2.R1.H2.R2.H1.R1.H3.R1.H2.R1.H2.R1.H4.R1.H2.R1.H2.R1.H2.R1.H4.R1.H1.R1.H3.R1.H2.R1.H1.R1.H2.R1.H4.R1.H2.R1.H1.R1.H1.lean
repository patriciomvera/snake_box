import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 102266124582956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 1695943) (lf 14020088513050138345532)) (node (node (lf 3288473609) (lf 139651399532616) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 6107586587) (lf 3211559)) (node (lf 88520954929301) (lf 94905178124558541550600218) (lf 123710025179297) (lf 3359067)) (node (lf 10625756950164884652048) (lf 125908377247941) (lf 15906726061) (lf 13422878792))) (node (node (node (lf 1368199) (lf 12080242740) (lf 1368199) (lf 1368199)) (lf 1333091880732508168) (lf 5839167571) (lf 1040509)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 51132995575837) (lf 3506485)) (node (lf 120409073885339) (lf 68723570810925) (lf 128658297356450) (lf 3408231)) (node (lf 8264866511433774596240) (lf 1477224663142154248) (lf 13503584176538449985582) (lf 17046757502))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 58827026571307) (lf 120960776315076) (lf 3482023)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 12349513892) (lf 139103053717709) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 12819292335) (lf 1612353545167495206) (lf 3375481)) (node (lf 55528357404707) (lf 876611) (lf 15973810384) (lf 92369446043676))) (node (node (node (lf 647199) (lf 13422362691) (lf 647199) (lf 647199)) (lf 24741897609229) (lf 118761685827734) (lf 3522835)) (node (lf 100615985504407) (lf 101167352037526) (lf 140202833862875) (lf 3440973)) (node (lf 4228112407) (lf 12752191648) (lf 13355992209000642732074) (lf 3383707)) (node (lf 99517413499043) (lf 14027432133) (lf 7986667575) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 13892943916) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 53331750395977) (lf 16980476124)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 14967070875) (lf 3457321)) (node (lf 6789122479188201341064) (lf 12752216234) (lf 123709890896033) (lf 3211615)) (node (lf 123705863954585) (lf 56630687899719) (lf 15906676941) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 123157382692916) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160359) (lf 5839151123) (lf 3162371)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 123709890978005) (lf 3473719)) (node (lf 18143888236565) (lf 11658900734477227884572) (lf 195720318328868) (lf 3359083)) (node (lf 10699336765825203077155) (lf 128106595131529) (lf 17114718439) (lf 98966247473176))) (node (node (node (lf 24740957921293) (lf 139650191573046) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 120960574849172) (lf 3178761)) (node (lf 98966516727957) (lf 1499191) (lf 9298167940976811344076) (lf 3227975)) (node (lf 121506572230797) (lf 17114325151) (lf 15638257893) (lf 3473785)) (node (lf 55528357437477) (lf 1794253) (lf 1007699) (lf 102265050841116))) (node (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 59927477723173) (lf 119311441764505) (lf 3375385)) (node (lf 819742003801809030) (lf 101717107974297) (lf 140202833862815) (lf 3342673)) (node (lf 14966595743) (lf 680003) (lf 16040943787) (lf 10470088732)) (node (lf 125906229502117) (lf 14832738501) (lf 8389615707) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 14027432137) (lf 69826438225983)) (node (node (lf 14026940553) (lf 15435874383) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 68725718605909) (lf 3457325)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 1013431976446263456) (lf 3514795)) (node (lf 123705863938201) (lf 127008023060679) (lf 15906480301) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 139650057355316) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160329) (lf 46734814781461) (lf 3252619)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834773) (lf 121510733455517) (lf 3391803)) (node (lf 33537319477269) (lf 69823216705591) (lf 15906709733) (lf 3244399)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 140203773485231) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 13893058618) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 12618104422856248672326) (lf 3244301)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 9298167940976408625308) (lf 3457353)) (node (lf 990879889489084564) (lf 140200551866527) (lf 15638241481) (lf 3219847)) (node (lf 29140078338053) (lf 1925339) (lf 1040503) (lf 116558702215196))) (node (node (node (lf 1433735) (lf 13422420040) (lf 1433735) (lf 1433735)) (lf 90673421238057828838834188) (lf 123709622493385) (lf 3522841)) (node (lf 18143619768341) (lf 12416622761) (lf 8265145767599913156766) (lf 3424597)) (node (lf 14966579351) (lf 55531042054213) (lf 68726792478765) (lf 11543830572)) (node (lf 30239321546787) (lf 14832738445) (lf 8523833403) (lf 117659019165736)))) (node (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 123709085524113) (lf 17114710206)) (node (node (lf 1812127763) (lf 17046683727) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 53332555767837) (lf 3375413)) (node (lf 50031738724379) (lf 33539064438813) (lf 1876131) (lf 3457381)) (node (lf 10805780625) (lf 1646665) (lf 9298226494919463764140) (lf 15436144742))) (node (node (node (lf 79791760605864921497911300) (lf 12214460470) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1044936279962468488) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 46731190509573) (lf 139653010145376) (lf 46731190509573) (lf 46731190509573)) (lf 1387137825643986964) (lf 123709890928797) (lf 3244351)) (node (lf 85837127537679366701088780) (lf 12819325111) (lf 130307497435301) (lf 3482023)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 16040960209) (lf 125354526933016))) (node (node (node (lf 112160656195725) (lf 125356808634426) (lf 112160656195725) (lf 112160656195725)) (lf 129205167022243) (lf 103367511432038389123694614) (lf 3260687)) (node (lf 47832446984211) (lf 11437512784544503480342) (lf 69825364418591) (lf 3244363)) (node (lf 4228128799) (lf 12819308705) (lf 1925227) (lf 3441021)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 8523800679) (lf 126454307012636))) (node (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 129753983254668) (lf 977398781112287384) (lf 3522845)) (node (lf 1261025489527685140) (lf 1531963) (lf 12986944728738600452128) (lf 3359063)) (node (lf 53328528793625) (lf 55531042021381) (lf 68726792233005) (lf 12214919222)) (node (lf 56628540153895) (lf 647239) (lf 8389615677) (lf 138549740404776))))) (node (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (lf 100616656707747) (lf 1827023) (lf 16980476124)) (node (node (lf 5435957257) (lf 14227767375) (lf 5435957257) (lf 5435957257)) (lf 3154468903) (lf 104576584825608357357961242) (lf 3227943)) (node (lf 88520954912905) (lf 94905178115550791936065562) (lf 123710025113761) (lf 3490139)) (node (lf 10805829789) (lf 125358017413317) (lf 139104127639781) (lf 1105999))) (node (node (node (lf 1630343) (lf 13893009460) (lf 1630343) (lf 1630343)) (lf 1333091880732491784) (lf 6107603027) (lf 8523849825)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 68725718556701) (lf 3522869)) (node (lf 119857371906203) (lf 68723570810909) (lf 1876069) (lf 3457383)) (node (lf 1335331) (lf 1477224663142137864) (lf 16040943847) (lf 85772107743256))) (node (node (node (lf 900803498022609030) (lf 125356540198966) (lf 900803498022609030) (lf 900803498022609030)) (lf 32438613270563) (lf 990910679573102740) (lf 3514795)) (node (node (lf 117108525703317) (lf 139653412798566) (lf 117108525703317) (lf 117108525703317)) (lf 12349513876) (lf 121510330736797) (lf 3195205)) (node (lf 88521223397517) (lf 12819292319) (lf 1612353544697462822) (lf 3408249)) (node (lf 55528894275619) (lf 876635) (lf 15839592656) (lf 94568469331996))) (node (node (node (lf 647215) (lf 14227767363) (lf 647215) (lf 647215)) (lf 59926403964965) (lf 122060220711062) (lf 3178773)) (node (lf 118208171548823) (lf 104465886920854) (lf 123710025195679) (lf 3457357)) (node (lf 6375858207) (lf 1507488) (lf 16040960235) (lf 3408255)) (node (lf 125906229436579) (lf 14832771277) (lf 3080310) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 53331750363153) (lf 16980476124)) (node (node (lf 10805715085) (lf 15034081376) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 1810525) (lf 3522857)) (node (lf 7969714099905612644488) (lf 12752216218) (lf 1013431976714764496) (lf 3244383)) (node (lf 15100813471) (lf 98530627489893313900199942) (lf 15906676909) (lf 14362001415))) (node (node (node (lf 40133852209157) (lf 125356405981236) (lf 40133852209157) (lf 40133852209157)) (lf 101716168319113) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 15944596496389) (lf 125358687682646) (lf 15944596496389) (lf 15944596496389)) (lf 3959840803) (lf 139103322218715) (lf 3506487)) (node (lf 15944730714125) (lf 1564735) (lf 1603340847750348836) (lf 3441003)) (node (lf 11208532131) (lf 128107668971721) (lf 16040911023) (lf 100065759117336))) (node (node (node (lf 24740957888517) (lf 12482797626) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 990910679573102740) (lf 3211529)) (node (lf 116558702772373) (lf 34638307680279) (lf 8265136760400524181660) (lf 3342663)) (node (lf 88521223348365) (lf 105015911309487) (lf 15638257865) (lf 3506553)) (node (lf 29139809902597) (lf 1925325) (lf 1007667) (lf 10469531676))) (node (node (node (lf 1433745) (lf 15435874371) (lf 1433745) (lf 1433745)) (lf 59926403915789) (lf 123709622509769) (lf 3408153)) (node (lf 963857191877664902) (lf 12416639145) (lf 140202699612375) (lf 3342675)) (node (lf 10671579287) (lf 1613893) (lf 1941613) (lf 11274616839)) (node (lf 1026915284316102818) (lf 15906480325) (lf 8389615675) (lf 11274936360)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126455380754476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486285992611741450374) (lf 15101206733) (lf 115457101795695841518534718)) (node (node (lf 14027071633) (lf 15436734566) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 51133398294557) (lf 3522861)) (node (lf 1269787) (lf 33539064504365) (lf 1013430876934635680) (lf 3375461)) (node (lf 10805813393) (lf 963883583378350214) (lf 139104127590605) (lf 15301640199))) (node (node (node (lf 40134926016521) (lf 102266795671606) (lf 40134926016521) (lf 40134926016521)) (lf 828755251310133384) (lf 51132995510293) (lf 3260675)) (node (node (lf 46730922074117) (lf 125359358771296) (lf 46730922074117) (lf 46730922074117)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3440955)) (node (lf 51129505521685) (lf 69823216672815) (lf 130307766132933) (lf 3285391)) (node (lf 1368227) (lf 7969930299079227113608) (lf 140203773452463) (lf 116558433779736))) (node (node (node (lf 112710479126669) (lf 116560715481146) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 12618104422856248672278) (lf 3162383)) (node (lf 30238650343447) (lf 11437512784544503578662) (lf 1826911) (lf 3490121)) (node (lf 990879889489084556) (lf 140200551833775) (lf 15638241449) (lf 3375485)) (node (lf 55528894341157) (lf 128657491869900) (lf 974951) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 13893173320) (lf 1433759) (lf 1433759)) (lf 95119165653132) (lf 123709622493337) (lf 3244315)) (node (lf 13745439023113) (lf 12416622745) (lf 9371954918371161129118) (lf 3473749)) (node (lf 14966841503) (lf 46734143692805) (lf 68726792429645) (lf 12080021511)) (node (lf 56627600613411) (lf 15906480269) (lf 8255266875) (lf 123156577386536)))) (node (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 14027399313) (lf 17114579134)) (node (node (lf 82814444134824463330082835) (lf 17047347326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1369121227842879504) (lf 53332555702301) (lf 3391797)) (node (lf 10404224882845128286226) (lf 68723570860077) (lf 1925351) (lf 3506533)) (node (lf 123705863905425) (lf 40136939708425) (lf 1957999) (lf 16912449543))) (node (node (node (lf 92919001391241) (lf 13893025846) (lf 92919001391241) (lf 92919001391241)) (lf 1044936279962452104) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 46732801187861) (lf 126459138850916) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 139103322218701) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 12819325103) (lf 1062977070777794724) (lf 3359091)) (node (lf 29139809902627) (lf 647245) (lf 130857723298000) (lf 126454038577176))) (node (node (node (lf 112161729937549) (lf 126456320278586) (lf 112161729937549) (lf 112161729937549)) (lf 1053937981860438178) (lf 122060287959238) (lf 3293455)) (node (lf 47832447049751) (lf 855785096552431766) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 6375612447) (lf 1556664) (lf 7449976939) (lf 3473789)) (node (lf 95119098552483) (lf 7315497029) (lf 8523800631) (lf 138548935098396))) (node (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 1008925627771322520) (lf 3178785)) (node (lf 1261021641035644936) (lf 94902964506261946789871642) (lf 123710025212121) (lf 3473751)) (node (lf 18143888220177) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 12482723847)) (node (lf 56628540137507) (lf 778319) (lf 8389501021) (lf 139649252048936))))) (node (node (node (node (node (lf 1327238) (lf 109962706092076) (lf 1327238) (lf 1327238)) (lf 127004935774371) (lf 1958095) (lf 2072812)) (node (node (lf 3288604689) (lf 14228774996) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 14967087323) (lf 3309863)) (node (lf 119309428007061) (lf 94905178124557991190806554) (lf 123709890961617) (lf 3244381)) (node (lf 123705863954589) (lf 125358554316997) (lf 139104127639725) (lf 1695879))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 5704933395) (lf 1040481)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 68725718491165) (lf 3359031)) (node (lf 119859250970779) (lf 68723570745373) (lf 59930162274341) (lf 3506535)) (node (lf 2617548835) (lf 114912455598217) (lf 17114718443) (lf 92369177608216))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 120960776315028) (lf 3522821)) (node (node (lf 117110136316053) (lf 139654889193596) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 139103053717661) (lf 3227973)) (node (lf 121506840682651) (lf 17114325175) (lf 13208400242012120989734) (lf 3424633)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 974931) (lf 98966515908636))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59927477755949) (lf 123709622509781) (lf 3277079)) (node (lf 118209782161559) (lf 12416639157) (lf 140202833862871) (lf 3178833)) (node (lf 10805829783) (lf 565315) (lf 1941739) (lf 10201653272)) (node (lf 99517413531813) (lf 15906513101) (lf 8523849851) (lf 102265856147496)))) (node (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 12396576851988690042896) (lf 16980476124)) (node (node (lf 14026940557) (lf 15301640271) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 53332555817045) (lf 3244331)) (node (lf 7969822190145161576596) (lf 104466155389082) (lf 1013431976714764448) (lf 3318163)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 16980484301) (lf 14362402902))) (node (node (node (lf 40134925950981) (lf 126455917625396) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160357) (lf 1744981) (lf 3195139)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 123709890977949) (lf 3522871)) (node (lf 51131384569883) (lf 34638576148527) (lf 195719848296484) (lf 3309933)) (node (lf 11476967587) (lf 119311039013001) (lf 17114718383) (lf 102264782405656))) (node (node (node (lf 42334217805837) (lf 109963645616186) (lf 42334217805837) (lf 42334217805837)) (lf 129204361732267) (lf 1761367) (lf 3227913)) (node (lf 1237015) (lf 34638307581975) (lf 9298167940976811344028) (lf 3375433)) (node (lf 121506840682645) (lf 140200551866551) (lf 15638257833) (lf 3539321)) (node (lf 55528894308389) (lf 1794255) (lf 679987) (lf 109961632350236))) (node (node (node (lf 1695889) (lf 16912449603) (lf 1695889) (lf 1695889)) (lf 59927477723149) (lf 123709622509721) (lf 3473689)) (node (lf 963870386419851398) (lf 12416639129) (lf 140202699612319) (lf 3375445)) (node (lf 14966579355) (lf 46734412161093) (lf 68726792478821) (lf 11275395112)) (node (lf 1026919682631049378) (lf 13758931085) (lf 8523833451) (lf 13892911144)))) (node (node (node (node (lf 73735) (lf 138550008840236) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 14027432081) (lf 140203773386943)) (node (node (lf 936836693155217544) (lf 16912449615) (lf 936836693155217544) (lf 936836693155217544)) (lf 1071961176664260774) (lf 68725718605853) (lf 3244337)) (node (lf 32437673631771) (lf 33539064504349) (lf 1892581) (lf 3391845)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 139104127590573) (lf 15301927012))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 1044936279962468516) (lf 1531274456545771588) (lf 3285391)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125476) (lf 123709890928845) (lf 3244349)) (node (lf 51131384569877) (lf 69823216672799) (lf 130307766132901) (lf 3309935)) (node (lf 1400995) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 102816082649251) (lf 12618104419007622332438) (lf 3211535)) (node (lf 47830836387863) (lf 11437512784544503578646) (lf 53332690034775) (lf 3162443)) (node (lf 990879889489035404) (lf 140200551833759) (lf 15638012073) (lf 3391869)) (node (lf 55528357404677) (lf 5436448837) (lf 974935) (lf 123155772080156))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 129753983303844) (lf 119311307448473) (lf 3277083)) (node (lf 18143619751945) (lf 12416524441) (lf 9371950412022486253726) (lf 3490133)) (node (lf 1318945) (lf 55530236715013) (lf 68726792429613) (lf 12080701492)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 8255135803) (lf 125355600674856)))) (node (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 1333091880732508196) (lf 15101206673) (lf 140203706269886)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 68725987057693) (lf 3424565)) (node (lf 10404368998033204142098) (lf 68723570860061) (lf 1892515) (lf 3539301)) (node (lf 15100813465) (lf 1477224663142154308) (lf 61030076833839) (lf 16912539772))) (node (node (node (lf 110511187435657) (lf 116560447045686) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 121510599237781) (lf 3416479)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136010772) (lf 123709890863261) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 12819325087) (lf 1892455) (lf 3391859)) (node (lf 55528088969251) (lf 745551) (lf 15973843176) (lf 138548666662936))) (node (node (node (lf 112161730035853) (lf 138550948364346) (lf 112161730035853) (lf 112161730035853)) (lf 1053944579064422562) (lf 999917878962077846) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 104465954168998) (lf 105785658223678075989245982) (lf 3293515)) (node (lf 2080595991) (lf 12752191648) (lf 7315742763) (lf 3539325)) (node (lf 99517145063587) (lf 7315628109) (lf 7986798679) (lf 139648446742556))) (node (node (node (lf 1140957193) (lf 126457259802696) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 1794139) (lf 3359011)) (node (lf 1261025489527685128) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3490135)) (node (lf 53328528777241) (lf 117111747322053) (lf 15906726117) (lf 12483354682)) (node (lf 56628540203047) (lf 909391) (lf 8389500989) (lf 98967589650476))))) (node (node (node (node (node (lf 1409359877) (lf 11543371820) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 1712209) (lf 2072796)) (node (node (lf 5436088337) (lf 14362001487) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 14832853147) (lf 3375401)) (node (lf 119309428007049) (lf 104466155389082) (lf 123709890961569) (lf 3277149)) (node (lf 10805829785) (lf 1630279) (lf 16980484325) (lf 14227767303))) (node (node (node (lf 22541129293829) (lf 117659824472116) (lf 22541129293829) (lf 22541129293829)) (lf 128104447402149) (lf 6107619411) (lf 1024097)) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (lf 3691405347) (lf 105181121531399715726917660) (lf 3408183)) (node (lf 1286173) (lf 11658617006051033448476) (lf 195720318328900) (lf 3539303)) (node (lf 2886000675) (lf 128107668906181) (lf 16040943791) (lf 94568200896536))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 118761551593620) (lf 3547567)) (node (lf 117110136348821) (lf 12148048020) (lf 139103053652125) (lf 3211591)) (node (lf 121506572230805) (lf 17114325167) (lf 1071984270166769830) (lf 3449251)) (node (lf 24741763391493) (lf 1695949) (lf 974899) (lf 100066027552796))) (node (node (node (lf 1187975) (lf 15033172035) (lf 1187975) (lf 1187975)) (lf 59926672416781) (lf 119311441764553) (lf 3326231)) (node (lf 118209782210711) (lf 101717107974313) (lf 123710025162911) (lf 3211601)) (node (lf 12819112095) (lf 581699) (lf 15906726059) (lf 10469212167)) (node (lf 125906229469349) (lf 14027432077) (lf 8389615723) (lf 11274838056)))) (node (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 12396644407632502292496) (lf 2089087)) (node (node (lf 10805715081) (lf 15302516836) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 53332555816989) (lf 3309867)) (node (lf 7969822190145161576584) (lf 12550750362) (lf 1013431976714698912) (lf 3490145)) (node (lf 10805813401) (lf 98531217821735768159698950) (lf 16980484269) (lf 15033171975))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 128104447385737) (lf 51132995625029) (lf 3227907)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 139103053766869) (lf 3359035)) (node (lf 18143888187405) (lf 34638576148511) (lf 1603340847750348836) (lf 3162479)) (node (lf 1351843) (lf 128107668906121) (lf 140203773485287) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 12482895930) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102815948431523) (lf 47834326425623) (lf 3178765)) (node (lf 30238247673875) (lf 65424633159703) (lf 9298154428528259072156) (lf 3408201)) (node (lf 720662262378037388) (lf 140200551866543) (lf 128108608430249) (lf 3187075)) (node (lf 55528088969221) (lf 1925327) (lf 1666398940255895602) (lf 13892812828))) (node (node (node (lf 1302663) (lf 17046683715) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651596) (lf 119311441666201) (lf 3490073)) (node (lf 1253401) (lf 101717107875993) (lf 140202699579551) (lf 3391829)) (node (lf 12819095703) (lf 55530505183301) (lf 59930565189677) (lf 11543085063)) (node (lf 1368103) (lf 15906611405) (lf 8523833435) (lf 116559507521576)))) (node (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (lf 1384489) (lf 15101206729) (lf 17114710238)) (node (node (lf 1543675923) (lf 16913129596) (lf 1543675923) (lf 1543675923)) (lf 26941189365801) (lf 68725987057749) (lf 3309873)) (node (lf 32437539397651) (lf 68723570860085) (lf 1925349) (lf 3424613)) (node (lf 15100813469) (lf 1035945575865442438) (lf 139104127393965) (lf 15435874311))) (node (node (node (lf 79791760533807327459983364) (lf 109963377180726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044928033423917192) (lf 1531274456545771540) (lf 3293443)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125460) (lf 139103322218709) (lf 3211583)) (node (lf 85835946946058649289785356) (lf 11732696719070832476190) (lf 128108474179749) (lf 3342703)) (node (lf 1351717) (lf 8560262142083443769480) (lf 16040960233) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 123157785346106) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 12618104422856248573974) (lf 3244303)) (node (lf 47832447000599) (lf 11437512780695877238806) (lf 69825364451415) (lf 3195211)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 1049465172316979368) (lf 3416479)) (node (lf 55528894275589) (lf 7315529805) (lf 974903) (lf 125354795368476))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 129753983303820) (lf 123709622395033) (lf 3490077)) (node (lf 10330320810210796666888) (lf 833265998702641304) (lf 1843297) (lf 3539285)) (node (lf 18144022470681) (lf 55531042086981) (lf 59930162339885) (lf 12214255623)) (node (lf 56628003282983) (lf 663631) (lf 2072701) (lf 126455112319016)))) (node (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 1333088032240467976) (lf 8265082710607389065360) (lf 140203706269886)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 68725718556749) (lf 3473717)) (node (lf 102815008792731) (lf 33538661785629) (lf 1925283) (lf 3359079)) (node (lf 15100813457) (lf 1477220814650114056) (lf 13503516619794991923246) (lf 17046683655))) (node (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 121510330671253) (lf 3449251)) (node (node (lf 83418980732527781374738436) (lf 139653278580836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101167217803412) (lf 139103322218653) (lf 3547567)) (node (lf 85837127663780156267462668) (lf 17114325179) (lf 1612353545167495238) (lf 3252619)) (node (lf 29140078338083) (lf 876623) (lf 15973843152) (lf 139648178307096))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 1417261) (lf 122060287959190) (lf 3358995)) (node (lf 84023517546408279781031942) (lf 104465954168982) (lf 123710025195735) (lf 3391821)) (node (lf 4228112411) (lf 1556640) (lf 7449960491) (lf 3359103)) (node (lf 125905424130211) (lf 100344827939109294114897932) (lf 7986798647) (lf 94569274638376))) (node (node (node (lf 2214731785) (lf 138551887888456) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 6376104027) (lf 3178789)) (node (lf 1261025489527668744) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3539287)) (node (lf 53328528744465) (lf 125908377215173) (lf 16980484331) (lf 13422362631)) (node (lf 88858040197222780681601030) (lf 1712335) (lf 8389369917) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df403c4aa78b1609e2552c03f04712a8e21384d508a118a63a7862900011b1639f86c495430cac1694a9f81ae03ea54ec0cf01f5193639f864c92e325c421a4a9b8b1a180a4d0c2eb1341040e047810300852a6615b8935086d2a5e17882be952b02b407f8939056d2a4e14e82d6952322fc28a88c2951f0c5415b4a8d88160e82545c20705b92a2605a80fe950f172c30087190a512a162e4843695070a7450f4a8181a6033c47c4a7f839a26ba487c317121d29f61b8852694f70ae44cec5cd086d1a264ce86888de31804378843694f3073445f4a7781ae178416a4a758712150a3adc5270e331d6c38c46478c8e19c232ac65500c90ace14f81cd056624e407f4a73818a0b0a538c32b06c1289e51385e294df247415b4a6d82da04924dec9bd0d111906320868894d7241c2f14a6984160b7231ec63d1461299e2ea842114cb178c4b8843694c70bc41604a61815e293a52eca5d0c7a1d0c2f185c50a5a268c21c4a5f8bae212236cc6d90789297638a852c926f24dc3774a5b87e209e2489c4210bba10e448986ed0ec21cea52cc49914a5295e26984f894ab0dc44c64a5386e210ea528c0e505bd293e0be8a4d806a03fa525c5d31185292605a8438948f174c2f14a458aaa170a521c20305b91b6e0e382228c6b0f1431a86da9483015c13c4a3f83ea0cb4169466f8e2219ba51ec46d1477189c45c4a3986260a7c4934a378bbe07e41694a358bae178a490c35b06c60d244904a33802e006416b4a318e2a14a2517c1f9043928b60fc821e94570ce4514c2ed06c1289e46b82b4944b12bc2244a23816a0af237cc7610df1288619c830a943f0c8415a4a1d890e048a35dc19905ea0d82331c6590e661aea05fc001017e18a43a7866294370e042204a198b521702473c8e70afe168c2dd4a178316067c4e24a1589be116a509c0e100f1284628e8004941f178c2e885d30bae1f743ec8a0d8f8e282e1a289c094131394503c5a90c2d28161a38618940716341e946d5883a1442315c62b0daa0f12500c55b0a4d27fe210845293fb02d415b85cd087127ee2f882fc91e723cc15a49f98b5a17024fbc29104711bc63ac87470de127d62ed833105a927ce0ce836293e3093c18449ef853a1f8a33bc24b0ced279612589e493db065c1b049eb8722118a4f4c0cb05850c1e1838183049601e236bc6d7078919de1a583088c87190c33b49e789ca186a4f2c11f00f1278e127830e934b0cec4d249e1897e181a4efc41708ee144a4eec347069201e24edc239035608ea4ecc33905bd275e127827493ab147c1e949d3926a0aea4e8c1e1058d18362c7860c939f15ac4e6c48b0c05272e2c785c29393180c28b88e6938f0fac1f48602938b16b403c49c38b0e180a4e0c5a90c3126fe0b4861a937b19043a449bb872211824dcc74911e214b24dbc58b0a7526d60f282c08eb71ce43ad49b387da01624d8c93d057126be14e82b8935b0d1430c49ab857226a6479852c934f09cc13a83f300b1269619e807893471c6439c86f29343081c1a082da933f081c11c499d8c821a7a33cc6470cf11a4639c869091b3236438a499b8eae1c524ccc983130d265e0ee82c0932b0cfc1854993864a0c6442e4991867e186a4c7c19d0215263621084389313162c4c4498b8b1e18124c4c4170b85261e24c843a930b0fac2e1498392e2178a4c0c971087525fe0f2897d85e208ca4bdc775000925e63a185e292ef165430249758ee200124b9c43912e323a43a1496f83ca20424b6c2f3058125ae3c4888500f11c5e3a3871692d31df40024967833a22ca225c0c50895259623b819d021d258e0ce87f292c3139430b468791fe1a1a4afc16d024525761f4838292b700144acc1af0581255e07c86a50ec219a24aac065078a19543a886d692a70dac2234951898a181a4a7c5870c09253619584d30c351c3e388870e8d5b191c356475f8ec21d7a4a5c7470e89252638f8540928f24043a0494582d603a24a1c56b0c0925062c58279011a170a49fc4bd095a0f4a49ec6470d4524ee07d89398d3624de3ab866a926b244435048dd868a2372499c3f100b924c639d85ce92530bcc49483608c93019401c86530e9e1922497c11f061524b606382c69257177c2a0465d83de150231dc6cb00ca18ec32e4929830e066403c4927838a0ad2492c0510129248e19081d3056924860c98078923f062c0cf8078923b1a8c2f186470e99237617a834900f200ec46e491b8c821c8c2a04919813a0b0a48bc3450c3524560e682b4922710842e7463f853e180415b863f0eb1244632186f4921f0a7c15b490d84f209dc0d6825c921712a425a83d28eab1d5c3aa4909883a143a483c8ff0e812416178835a9207177c0e481f90a52150438989018ec21c7a47fc7610d4923f628c800491f7050409d804b022e045447cc00100ca18b43a886548c630004317c6310c5d23de15a88f58a5223ce34f88f18e721c62477c29d056d23b625784c107a523ae06682d491d31d5c37748e7895612ec1e948e5813a0b1a471c37711c300041e2862f0e7e1b6246fc4b70c05237611c823b0356085231fc63f0d3918e6000863b0c71236e3aa88d98eae1d0a46bc74311ab1d5c34d48d3832e0d7a468c5ad0c31233e426885910a60dc421a48cd83f21502465c4b3098e0f4a464c4530b9a0b52463c37f0881) (q (ReplayFast.packedGroup 6 0x516266833f06be064c0a68144954f0a742eb87910bee1334518896306c60d7c17a833f13ba1fcc42b8051062e289c39d81b7154e22ca576c5a90b7919ee03286530e9e19ea575c59b0b792ba619f89e695cf01ac03483568d4b16bc30c46638efa1a9442a4659878e0f3426744c9866e198c03243078e6619620a2c4cd146213240a2830695cb064c4924a5f8ba2297a4f2c1cd1021132657089e507de1322571c29d146d279651884cd15c213241f8814f13ca09da570c487061528c61e383cd099127162ea85d7107d249620d8924931316442df492186560d7a48dc93f0f9117e6268848b0c4e18842fc87ff10921de441d8841159a105c55c86a5127e20fc3e387158baa108405d8a648ce3152c50c45f98c42189c268848b0bae0a742fc88170ee220244078acd0d4a2034210867114621f0a338c417101212b449f85a51012292c2df85550aa215ac2f187df10221d0c0e6863c8bf31884313842d0bee17e42668791111622e433883e3083613244ee848506be18740c189c48ce317dc21684cd0c4e262445986270c4222e42eb85e30e821d343a187610d7e1d5c38f86710e2a246c2aa87f3039a1cec2fe85289237222c3c885c30b8215ac2cd85a90b5a22d449085290a7e149c0e6838706d61fcc1da82f5004a00fc3db8a8913ba1bd60ba835e8bf326242eb8621085a17dc15786f50bf222fc48d8621095a2b7e56c87dc9237105c14e85f7149615542a587fb118607340fc891b0fba133c1918591056a16fc34c89498b361d844a4491b83f2234c49f832b0b0228dc2df86a90b36246a37ac3c7079a1bd4569c127099d17e620b8ab913120a7424585f90f2a223c56686a51156108449f87d714630c8c05d8a988bf3105c55c82af15b21bd42fc893f0ed11bd620b8403157e1f3c2aa819706c6144423b82f68bf3105c55c8acd09162b6420b86a51462108437a80b50bf21214256851108ee1e8a2fcc417053a175c52585550bc62b4c3a0873b0ec217e44984ab98b4a16042df4a31882e28c455c87d295b30c8c56ac0bb15a128c62eb85550bc61fc43a181cd0e761d5c2fe8a308d4b11ac3524ad1853a175c5374acd89fe067c48f89dd0b5a187239dc29d0bae073451346f588420a742eb84370dda1bd43b087110e761a8415b85f90b9d26263108627085a17dc4c44ab193ba0d7a4c4c58b0aa2170c55f8989083613343c888b913ba2ac40c1835e91d70cac4754ac785721a2410e4aad82920c3a51ec4310a59134655684d114792b162108436958714544224ab9895a292a555c799000914ee2a9853a947b122c313862111721efc0ce8a3d15661fea499c933158928f631086271172067419081c5147a289c14e829f109228ac42f4a3d8c42189c45c819d0baa175c55788b11092027451e82ed01ca0432525c5c10b860fbc2b183d292c7063c0ce84cc924f121422d49238ba2292a1f4c3e907c60ec23d8c343068201e2352c4e5159a1442268c4d10f622b0c5568923124e1a9414e829f0f5620cc0ce8ad6924f105c27b81c513de1fb43d289630aa211dc28885c10b86121456346a58bee097c2688aad15861ec4491892706420abc15a86990d361d843ab86a50e862ae42a88aab148e22ea55ccacf082e17042d68ad10f4a1d9417b87ab0f76247c55c8360959f1014201883b0fda224c30e8ab9865628da493c54b0a2a249a491c3210916248c28a89ef1572210c2ba8a8711ed2aae2ba88f493df074c0e287f4924f16a44f78927078e0ffc1e785990b7527be01080230a8d249e2d48acf1431248e4f78ad50e8a1d343a386bf0eb21a8c55580bb1246155c493829d0f56067456c49278642249c3f6851715a52b762f582fc95b713f42df4ad98fc628e44198ad7867e0d7a491c3210916248c2e5829d053e1804419856b067e16ec27e861c92470c8449389230fda1db456987f50afa16ec567c41d09fa2b3a4f7c4050b4a27bc34d87570e862b5652385e30bae21124f7c32115aa02ec15e82b7038a27ba56acad3038a28e454188330f8e0cfc1858121097a0f4a569c93f0f812b462d28405033a105c23b85110b8612141f783d2959f277430e47b189a21ec41a282ed033a0d823d8c4d1155a0d1430d87b10916139424287b50c3216941e984bd14ce02ec3d14ac389a22b0c1a282eb0c3613fc1b04355868a0d821a9c35306aa01e2566c41915812b2e37c8740958713445568ac3159306745594ac580760252561cac30642122c3d887ab0bae0a74564861b067e1eb42f58ac50b8617042b583ef0b4a18041e9875d095a1afc3d186a301762aaa564c7b1090a2b142e185c1158f0fbc2d283d2958b154c51381d30f712b0e1ff841d0a1213f455987651583277430d44d18c4e134255fc40507fe170255ec33f06c12aee2108454956f007c00244d1955a1edc55b87f309a20bb442081c515730c8434e4ab180f216b42de85bf0aa20f8c20f469d8bae0a7451344d189162adc3f984d106420cac19f834510ae210415285eb14721a6434e87610e8e1a943ac8a370c0222d42ba8ab0956f17dc21684cd156b063c559c2f506c513462fb842d099a063c1b044cd89a20f2426640e185ba081c03c80e105bd2ac628a88b2955f171c2e28a98955b02d42458aab0d421c4437a84370d361d5c3a185c50bc52aae190848b056e171c2e68a649553) (ReplayFast.packedGroup 6 0xada589c0b5056d24c608989308cdb19f43364b1183461caa000c0010d1e091a587c12502a52c360db82c096170cc42ed82a513ea0b4c583c1f5160d253653b894d0d792c2611f88f8960f07c45404b05839214a21b9c37308752c0e54081f5052e0882580c1f10372087a31dc3f90c760e3a57fc56b0a512bf60e4822291bb176c16940ed82d603b23c4c41d0a251e1614e873f056e1e0e46a86a68ed30d341884761807a106c04a4757824228823a8c2a1054618c2106c5d11246083437e474f8f8207343eb473f853a0b5239ec29d05a51ce612787108e670d1c46e466390a2198a35ec5e10d791cbe3c880048e571e7400247298eca0012391c77900091c463c480048e1b1e3400247038ed20012380c79500091bf63d080048dd71db400246e38f0a0f4a370c783000910060118004872f10041cb439388020e4a1cac40107291b7e3c28004871f0fe41c7438d87f20e321c5c3f907150e3e1b3838e871b0d9c1c6438b86ce0e2a1e2c70d07890196386806480031c3400046338e6618ca341c73f0d051b2639f86c88daf1d4436b462d8ea218b2361c7510d8519163a786448d7f1d3c397409b8d7e026a009c6bf00251a2e35f868a8d271afc34945cf8eae173a32bc7570cad1ac63ab86b08cbf1c4432f46dd8e221bf2369c7110da5196e39c865a8da31ce4391467d8e721b42330c7610cc1120e3b0848283531d840d446538ec2194a2e7c73d0b9d158639585608cc31ca42b044838e02120a32fc703090510ae375842a87bf1b841ef465b8dc60f7a32bc6df07bd0f1636e83c4835319f40d4409b8cc2026a329c65f0135019632d80648c8b194c03246378cae0192009c6450025000631b80008c6718cc00048fb863223ea525cabf14952a0600b8a808c9300543244ad98aaa2a9250ec19d13bd246e428891a93eb0a944fa499f85d6267a0ffc01903fd080600c820088570da421545a187fa1682206c3f70819167e1fe859e89bb0fec26e44db87f6136a1bdc36506f500e600a8038806f005401b438f80360e3a1c6c01b07190e2e00d838a881f0fdc20740df802e037a06ec01701b9011600e804480870074021441f87fe107a075c01f01d503b600f80ec81d3007c07442138042084a108c02104210856010821489e7100c27944f5880613d2278c40309e116d620285b4820700740814147828e28724a2c01f12891cde272850c8d7b108406b8452860f0c1c03246678cce1af439b4963868a187a49fc0d705ad082610482948c5b18b40004931813a0542492c371073d094612882748ea7166c2a0452f8e9223c429746af8d3219ce3b086ae8c5f138430d44d189ca105c235850a899b1d844984253807a249208ec11d000218bc339414589a2051412984cd0f8602ec191848b155d133626688090c42189c40b880f15b224fa266c3450e8d094e0a282530999039e07382de899f0bb416f44cd8bee10b44b18753099a122c57a84cf016a2abe5578aa98d46178a377c4850c351a8e3a687430d7e1d5c35186ef0cb3267415b44cf95ea1e8c55487ac899b1964266835f15c22bc448f84cf04962bee1f783f104ed2bc600f802105c51d4e245833915ea0ce41a286210f7e217c05a875292c717dc216896305da0d8424583450672188457a885f0fba2aa605d8753921e2abc48e40e185de038238fc7610e3e14fa129c1450ea6094a22ec0e508b90b6e00f802105b5233e31087a08ebb2144554475391a62bec18b85eb032e2b7c1a2832b09160d8c17687530c0218842b5889b068a1e8449f8af10f611d4e18b85eb053e1d4c3ae87610d7e1abc35182fd121e0ad411e80b5036e233c2c5827495f70ce409388510efa246c3d8858115e3014420e85bf0ad209da56fc2eb06c52b662d28618919f1e940e687b884a7094c4674a318b52151a467c1450c4e188446783451171233e2fb842d14620d7c0c9818314761d16468807887c70f8c1f785be84a7189c3c8414589a2094c3ff814515b21f0a2fcc5630c3105160a284d104a6202449f85f90ffe175c3b8848b085a233c40083170c42205c2d2874515b618744ee8a6f883a16fa3a2c56b0afa1d12467c4d104a605140cb8ad70e8f188440b4253828a17e421685f70c42094c32c87470ef221243e38acd064602ec56b8833053e122c5578a6e8e8f2bc43a3469b8d361d5c3a18a348e8f2b7c3a38ad90ed11d1e2fb842d0cb22bd414e85d7159a1d1c4674af790b62b763a18a46919f2bd41af832b0bc6289c3a0874d036e1d8435f82750d5e1a8c11e82b701762b743e44747891610b42b5858b0e8b178c3a287430e8e1d5c3ac86ef0c0217242f588ce95eb0c8c18b87c895e32b7c19f835f09fe186a129c48b04a62bc420283ff107621442eb85eb062e16fc2b588db8bc6236c3004af195e21de4424893f1572234c20e89dc95e32bc43d08af7127d2bc612988d306562bc457a89dd068e10740288ab912192bd614e85d710be17ac18b8a270bc606dc3a08af504e9094e12984050806226c57cc33f0c39094e49f858104a52bde2d28ab909fa185a57ac761047a1abc17e4af385ee0d8a556c33f0611136626c84d712a9094e49f8253155a09da578c581127d2bbe51e8434828b13440a28627101d2a9e1c38460828b10b42fb86270c421e4442088b90bae2a9c3db80b5028a215c0a6c91d121d))) (q (q (ReplayFast.packedGroup 6 0x2b7426984e909c2139442a80d5180316fc50b8801175f2ea457bc99b12f1285e4288ab9180103562e9877d10a21dec425884f0b3616b448f807906c201ec50b85e30f5a1d043a186f91202266c5ad8541169e14a40fb81cf01a92b7620b88510efa18742d285ad123e2d64288848b0cc6246c23b8a67015e1eb21aec62710ae0d743d689f3142f0bb417982f51066206c3f285d70e760a742f188590e821d342a488ff127a216c15b8a3701760cac56e435d942e2bdc50b862110be0b9417888330fca175c2f187410e8623fc37c890113361d5453e88590a92216c1ae86010b962eba1aec62110be189c42b848b09461f240cb835c97eb1d5447484350b92180257bc81b17ea21645fb83710fca27f42a68af697eb206c05a80ef0c42217c31388570a92154c42d82f7148e0d1435184a315bb234c3e44a178c42217c50b85a90c42217c313885715ba27b430e87c909ca128c0578a6710a92b76428877d068e247c1b14a178c4e215c310885f15ba1f9401a88510efa216c52387410e9a1d0c47f86f90c8e1d545fa8833181a21542728a1706560d1c4ee8a37123e172c484848b0c01285e1b08a170c392fd61a28bf506c205d407f4add8aa6153442c885b14fa266c56e4c19832e0d8a49dc0d7053a02d449d8b12982f0d1c48f4c1581ae191c35680fd02b229da47cc1f503e223e25fec21901f52a9e47f890105ae150c0668aa69783177c06b838917fa11542e682d71782150a5fec5df17fa1bea22cc0d714ee173422c4c1397661952608c5cd08a9303e2b681bd11c130362ef80d707122aea605c09d01fd30264cd8526980f03ec602c0a3016618b2601c09f0c6130062c883d297ff177c0fc8a2d0736150a5fec6d10a852fee36886f297f303ac16f4bf786e2292232ec345135a0b742cd865c97eb027405a82c310352fce2ac88e097e324f415a4bef813a11125f6c09d088d255e4ab873e97d311845f4845a97d7165c3054be982e203a25f3c0c508891b362108450873b0e7429f89010d992f9601283a0949f02b45274be39386180c42c856b16a1245614e891497c312bc3034bdf87de181a5eec48b0c0d2f6e0c98362927f07e449f46ab92221aaa5ecc0b50f092f5e29389a3934610d25eac1d305792f4e2c283d2949302d45244bd18c0a181c2c288ec979f18142bf88ed0c0d2f363a68647149d19a6229866901f123b642888ec979705f407c495d92ba11124e3c9c707052f2616b82d30c66058433280dc8823171421084250a8618b4363838a87eb10441fa4bc783ae0ae25e2c9f10e551b7653b86dd0d7927f646a88e913f929260e68a489787030c2224bc18da21aa25dfc38308812ed625a84130a25259617680e5176a25925dec4a909c214325ddc029015603fa547c0ad151d284e17687b105ba0b7c1078a12977315bc5824bb7884e10a44704b7d84862df206ac0d501a223e25dac2ed033a00f43d8836097670a9c154862c9763035c53582d8931310544c445b18b6218625d7c5df03f215042cd833505a52eb62cd853e975707843884ba98aea2c124dbc1e9136d2e9e0f0872e8dbb1b74355432f865e0cb431b4ba58b1215f41e94ba3917222044588ba1882e11ac2894b9f8a2a2e5e28c8aaa962f109421c435d90a21df41ae8b9706bd0d76269835d09ca2c5c4194b9d8b4e16fa5cdc287050208725ccc15701f528fe1528a3e972f24244ee4b69854a034c5b44b958b4a185a5c9c99b17230de40e7852c971f0a9451b472d80ca1a5e34b829a8af715ec1e2872c971b2e144594b8b884610d25c4c79f10de25525c3c5190df92e1628c872e970714544914b8183c625d25bfc36906ca10d25bec16102ba0c125bdca330eed2de60db852896ef2234434879312a92dd61a289e696e70b941b146db96e618c401486da96e706e40f8821c96e30b4c58382d486bb0d14172835c8d931b241c5854296df00a40e7822296db0a9417f4b6b80ae0fd25b4c32f05a92d9e28f872a96cb225c1e94b63910a0f4a501c58714052d8614c822296bf104c2874b5d805e05ec07f4a03911e280a5adc5d513fd2d6620b850e96af161c4084b55853e2c4a5a9c7fd0b2e1614599433586561862199c335066619522cac56b0b2a21645a8c1cd0a512d3e0de852889070b9416040cb824e032a1ecc3d909052d3615284cc969700d410f483596960a9441a470785ca0b0a31ac3db08750f6621b83d90871120e31a8707094d11fe2118119092611fc24144db88fe136a4f4c2e513d119ee1b48365087111fe211847f086d060633d818096970da42664b498fda0f4a5a3c4cd0dd92d160eb852c857726a415d4b43902a07843954b4193362c92246c423091a10da59fc32b0b361862524c52d0e3a1c6c49e891105721734524464f822e0c0a315c62b0c9d2cf60f780cd05c527960e289e49677005c00a80fa967324d45964b358da21a7a374c40f0c721ba2530c0af09322cd45304b378e3a14b259ac66b11d2294a598c68b0c8e2cc2599c82307a52cc61118221036e07bc16282e1013a033407d4b2f90760f4a334c6f90cd12cb60578499086d2cae28a88c0965318dc364838c964f177c0fc8542964b0dc42964b23805e05fc07f4b2181fe03e40178a80963f090c0d44b1d8052087a329c425019e194a58dc80914052c662128436962f1af442a4b15815a) (ReplayFast.packedGroup 6 0x1eca3e7c7cf07a5213e23284b7177d213618c82fe880300143868401003e118a128c58104a1198e5fe82d68cbb073415180a1057116562e3892881ab198c42e80d510b6174c2f1859510a602ec32e81d3131620022cac663179e217206ac59501aa215c312885f0cc621742a685a915da26b42c788331002212e2eb829d063e30823bec56b0a4d1dee072846908c1198e06a862710ad03563be85e30cc6035442e46638ef6198c3d6477b95921652331c74311d202b432e81d30386075c4008bd110a6181c428877b1096213c24584bb095610dc21d83d3084a108c1bb8bf28cbb1d0c4cd88e90e9a24f415e82b9140a17344298529139e10da2cac7e5039a19743d680ad01aa217433188570efa178c3a68743127a23a44cd82bd05720c7c50285cd1002214c2ca89cd086d1df62ea85d70ba221544198b7510bd198e06a885d0cc6178c2e98c1f10b5198e056874d0e8624f447482bd057228142e68b2d10a519763f28663109a2594429865d10b626a442f877d1066035442e8a050e75035619180d48efb0d1417688510efa284c0cc8360843b08744de85e29353198c426896510a621443be86250c42215c42e819d08e612dc5028513083a1cec50988328cbb1f94331884d12ca214c0e6865d10be1894310885710ba11cc5028c2a92cb073405d88ed86e2297232ec5d30cc621340e685e30e821d343a189010d16266c2968bff10660bb432e4663839a21443be866310ae1894313885f10ba26a456e885b0ba6178c3a189651336214c5028be30e7623b44198c338b4a26b2618ca6b146d30be3a085e295bb2b744e049a98cc6215c313885d039a122c24c885308ea26a4502c31f17a220024b2c74311d21d3449e80bb14f5239e31486c106f5198e0ce88e7063e0c8c400885d17a2214c05d89df17a2214c23b819d10a21df424584bb0956299c1e988550cc6161420b835f0a2205cc2df89650b4e0d5a473c85101aa2174617885b0a96105c4738a1c8b6716cc5024c2f81aa217423b81cd185e30ac4294c2f8ba6073405d8c2d923a0af2615c4b713531114220809d06d626a415e4c2981aa2172613c6830c6d3096140827d0a81308e0e186309843074c5134c1f8bc618942eb885f141620ca60ec4c7153530060c98c00982f0bc411a4c01830601e25d2c46708b52b76338841b13b92b062bf8604942f15545754459868a0d6a06ac62710ae188442f80d508b21df4428856b06be247c2d685bf0a06187222cc56b10a21df41a2834713ba20cc48f841d0bae16fc2cd85a50b52185442d890908b2214c0a2881b0bc61d0448088cd0fca246e178836288b3214448540d58c42217c313885710a21df406a885308b2216c2d489c1068a2774419841d14322b745d285bf0a9a216450b87e510021bc60e485d7125111663be88510c4e215c310885f01aa214c29e86f110aa246c42683890ba6178c3a0874311fe1be43aa8ac1182e307426984e108a21724300848b18021df4428853d0de221542e985e30e8224041c486f908a214fc2a182870852115c3a1899b11fe1dec4258ba50b7e216450b85270a5220041b58375034a074c316881b0d0207fc22482cd08b203143d64c1d81aa214c310885f0c4e215c428877d0c3a0cac1a2834713ba20cc48f841d1212144424584730c021eb42e58a76982f0354429891b0e8224043be88510c4e215c310885f0a7a1bc442a884d07122eb62e98bac95831d04480877d10a2189c42b862110be14f43788855109a0e242e98bad0efa214431388570c42217c29e86f110aa21341c48ac110b22e94600c41d13ba18625d2c8510efa2b742df885117492b7627084a90c3a305c2874ac1842e1d2c369874313361d04480853d109a174c29185290aae150c10c83a1080e170248dc77d10a2189c42b862110be035442985d308e2105c48d850b0a26138448f85ad0b8216fc2aa8551142e1f9442c8801150f0724494caf70a51246e3138857082e035442984710efa2144310885f091612d42548acd07a614442d28adb0afa285c5258859100215543f281c917522a1c38988ff0c3226b41958a3710651bc6272846508b60e5420b8511159a142a1aec0af14cd035606a862110be189c42b88510efa0d7427484e109ca21542ea86f1082e19c42e085c3072e16942d68a1707a601e440083eb0b120ed442c803f175e1f92378c4e510aa10842ea84e909a621343788a1910b61d161c484510df21d0452346f190a21df420e89dd0e890d7606a862110be189c42b88510efa0d74378841d15811bc6426842d0c42217c313885710a21df450c85c110b60e542cd85a50b5a174c48f850f0a22122c0a2891b10361bc41958345106624a4399846d0fca21540fc8389129b291c4a385449253174c21687ad08f202bc2318a47019a1d043a188ff11d2267416a46f19252279c23c435d81aa188442f862710ae21443be84170b8216942d6891f16b214442458663123611dc21087ad015e2b1437886ed0b9623fc37c8add068a253441940d58c42217c313885710a21df41ae884d0aaa105c33885510fca216c42c85d301aa0cac1a283471066247c0fc8c010a22198c23b85e30f5a1d0406b88ff05b13006310885f0c4e215c27086151801306e3a18c0d93362ea206ac62710ae188442f835d109a154442c84170ce2216c2e985550fca)) (q (ReplayFast.packedGroup 6 0xf4e03683d28f6301b43d8435380da0d4a4eec06d13b92b360368acc81c301b407049c980da272248fc06d123d269603689a48e6701b4399407980da01e2654c06d13aa0012653c8130a363172651c06d13aa1caa650c51d0df9313e40b832111892fc60a78155090e049257cc06d18022ac2567c06d0fba275437e49c7938e110255fc51d0e451cb607d80ff02ae021439649ab8b8e1104222809d06d626aa55bc467118d2a5606689d894e7147439749b38a96105c1d846898b8e1a24111496387a212bc258493996ae162c40a48f78a362302261c0ff12720ae2258c8a50fb6130c2588b6491bb131425784c10f9d226e28e8467156e26ea365c6390d95225e17582dc912701044ae488f936609e2442c0d717b12146021823290770e24228482391f20b5a3f6cc4f06151bc625b86068dbf0bcc539460b839a3222091c127024514c606082be8a5f05f454a4405838a0af2201c4bf0c150ffe219852c806f00dc3268636879f119422d43cd836e24b21e3c1f905a108a60f28a96835b0a9446e4103835a09da03bc0c70e0d01b61ff806d080a16fa036cabf0a62223c036856b079a0f3c0818b1b045201dc44d85d1150d08a644786f11075089e1b8852f0bc5040e44b83c71076175c2f1806d112e0f1c36f874111fe085c08186211135040e41d8ca7159e0a944284077880610144b14075839a087a036c0750b16223c1e6858f18ce1fb403b856b044e0f1c41d822900da06dc0f2852910461c7414e8bf080db1fb4081882300da22144d3488b923a2a3a442c62711160ffc20181970a1e051425c888484531fb403a83cd0b1e319c11386211136329c428831710460794081422780ea0f342c78c670fda01dc113882304520f1e20184050c42258c44d422984520f1c0f7883b14d61cf4439c32b06b5089e20283ff0b82089c114806d152e0d8c139814b134d0f1e2e985d7078d1b7e28e86de9013025c16b407580ea1fb21e3c893041620ea114c229157d01d64048075079e0f1c2cc85190dbd06d62a981e7182d01d603b83cd079e280c03a856b036909760e988f6836b214412e81b51045097614f81d3062623da0dacc9f0dbd01d62b581b510460c3c03a81dd0dbd06d60e983cd079e0ffc20183c7080a14a438d89110b822be42aa889b10e618944458ca10f9e181c24584b7110a02ec529407580ea0b1c0a3860680ef01dc1e7825d036a096a12ecca304b9329e201840515f1329615480cf05ad328e12786de84bb01dc1e781b504b9040e60b82f1152e25fc2aa810306c523ce0e688f316a132860cb84bf0a1d327e1788996993b06d41874c9b8a3222fa5edcbdb134a0d6a64cc16101f10b6645d81cd10590b4616c85c705a1325e1b88836992b24e407c4c9386e221fa648c8e913362bba647cb7f015218b2646c27704e615ac5bc49e3853a29da4eac9d5049e06bc13949d593c627525e9c59717a5275602b89d4991707844964bdf97be1812546c0331519237619888dc93c704844f14ab182a601445584c898b2a0ae263ac0b5086d19960518b18861b0cec18646238cca065c41d8779180231d442086070c46211a643c24904e532162e083e50b7931e63108846961f252c2f146658cca211c63c806918ea18844248ad706be189c4208909083a138430a8b0f0b7e014c2b28b2e9433152450c49b193621d3263ccc7518f2181c4234c7990761de41af89dd18f1320e0f182c6990315fc3044c7f8b4a187263ec17f18f700bc07e473580ca1cd212bc33b04ad31e6310884884af095c18446238c462fcc4244c778e9a1d0c49e8a7b91d229ea63ac7230cca211c63b8c79097a31d263cc51f165d31de3328847095a31d6313884098e7189c4234c7182420c2a637c567061119963038605183a12cc2bf8b2e860f031c22440df860e199406f4c6d839606ec31842118a8e14744d685b3042131ae2c4857d16c931a6272846d0a192cd62ef81f914fe2cd42a14c678b2216045b24c65895e180a5fdc56b0b1e14a40e9881688230bd401d810886d30da420846538146194a00ac01517f5318e17582e0987f0d9461f48c98bc2232247cc01911f131862ef88cc976317845d844d987f6136223fc5f508fd1c7e2ee871e98930bac62448e786ca239a5dbc369176d2e2644c8b88948316445204b7d85562df2547c29f151d317e1558b1e8ca70aa4329463b803618ea58dc58f163508361068a5e96af163c5ab4c5d90120f4a1cbc023072d0e560118394982706c41094937926e2cb25fdc02f0052304a344c689056910e6210838906e2150c5fd84388cdb0e8433680fc98b716143024c5981ae2f2a38cc7190c01315e0f086fc978307e45e04b4586ea2d1262ac89b07a5314e4cb86fc98a316143044c4f86760c3c0d6825a989b0e2438f4c4b86e210e2624c35b17b61ec21c9c0230725039e3d880e700f1311e0ef8aaa8697081c1a582dc988b02bc52c4c43848a1982620c40b074530fe1b7837511c130f61a6861898770d8c1ad8347180130e64cb872a8eb71d6c300495d92ba111a61bc01f00420b8261acc35105e0c4c40a4c35862e0c6c3fe4c2b813a0b12610c1dd12e92f8e5f182dc983f0ce41ad4bfd83ba1caa5f9c34711a12f8e101872a97a3158c2da4ac9870a0ec2509c0410475281601f823a82d705ac07549a989462b124b2c0bb015a) (ReplayFast.packedGroup 6 0x33be5608c5c99db2b8426549f193e21c0a53dc8d514f5315e62b82c099d72bbc3ee48cb9196205a674c6d30741339e31c8aba806700cc47c46398d8e0e32036cac100d910ae31c842a99cb06941004935817a0de467289350875339605e8bc699c7145c62e4997932e1c4258bc0a9162d33862bf83d299bf2e9c1604cdd87da016a58cc0a91631336e3038bdf0c0a12cc66cc57f16c5335e60e86070c0a12cc2bf8b3299ab07e40d649d783c2275a46ec4af11b9334e0fc8a7499a302ec4774ccf802e00641684ccd8d960e32665c6270ff133261bc852c998f20441b88804998b291c1b889b89987078c3754cc1857a0ad4296852905420a8c0078cb28cfb19f43a44cbf818a257265ec627118132ee4098cb993aa2aaa1bfc37f0aa20ec2659c3db11cd304e214809708a907fe316868103fd268e1b889a30a59196646a88e90cb10a2e1458c129937326c37e4213898e31520d8c1b1042532a61c487cc9947005c00d845683630b8c0d8830884270b8c184828b0425328606a8858987b215c5fbc9d50e5d2ca61fc8b2895df1e8442f8ca9102d2afe4ea871094770dc44cd88e915de294a505cca31029171e62b88168567171c51d85d30bae211415987bb01ca282c49146bb868a038635d80e08b8f175c2e38abe94170d1426744ef89de186a2e3ca0b0b8d2e5e31387bc9707146c1e9420d81ca083417044ef89de01e230fc4eb0c3d2dd61a280e5099d061e0cc818700f12ce620383a293b303944ec45838a9a16f2177c4eb0c2d038e086811101c600ec03c42538b063172070c2ef01c106360c68252965716141e940e1986e0d4c0704ac38656166c269861c9533277430e4a3188ca065c25c8736912f153451845c78ba23282159c2b30b8e174c2eb8897108a0d141758a43155529ce53988b49477174c2ea88ac912f175c2e38897157d285627583d2912f0acc1058345112d26ce2cd8c3c93572e5c45d43818a2e0e0246ec4c107a51a2609083d2896310b446e84b08cdb0ec4317c37d07a5171e2e88ca11245164e26084c3895e3152159ccbb0566130c2c985c70ba6175c0a289ab068a2714422883d09ca242c2d786168b8f0acc2c985c7068a0d1c2eb89c50ef2139448f890913b9171e15989ab0b27164c26182b30ba2171c3cf8899124622fc2ea81cd116219b431784b909521f74056832305721a8434f88f5197219bc3208575110200d4344466d8ba217544588593117e073449189b3056518be2e885d51162248c232862f1476137c50a845f070e0e440668881006a14342858175080e19b251dc5d10baa22c42328c551476027405684430fba0f840cb8512947717442ea88b108ca073449185c705721a845da8cb90cde05d4506ca4d110118be28d89228b27175c1598b83098603bc50681450c5e279c1a285928c5f175431784b5113928362eb82b3170628341a28349068e27143bc84e5123e242403c4a0d856626ac5c145938b2620f24d5c5d50ba6279c506459388ca139422f89e7068a0d2407444c38566164c4d585d50bae130c2eb8a3b09ca1bc44f3834506920d1c421883d0ef22fdc48f8079106e106453cc46b0a2128ee2ea85d3141b32f445649ab8566164c2e88923118a22fc2ea81cd116226ac4d9c8a7196602d452e839108d60dac4d949ab896e11944d545938b262e0a396c3150fb5164e2eb85d50986175c2e985930c5e279c1a28ac28c5f17542e989c5115a0d144d6862f0b5e0f4a2c9c4bb0b25130e4238b75115d0ace2e285c7098602d439682b30c4e1f54251832315310ace2eb85d3147628342e984c30e5a2cac53c8a3b0bae2ce41594a79816a0abc2e285c705b229e43ec4b39997e28ea53ccb39057128ee39684c3016a17442e285c711721f7459686f7127a2e0c53c82b88e5b1cb451d85d70ba6189c5064a3b8ba228ea396c4c30e5a2cac66085d71416188a660c0b50ba60abc2e285c7118222ec16c82b90d421a7c48888f118ea273c2944bfb929e2302396c4c3016a17442e285c7118a2e0c45f81cd05721a8434f891111e22fec4e68c748d131a2410f827d0e5914be0db821e898714bc2eb85d30986228c505883c898714bc2eb85d3098628321c0c38107a5130e313852f0bae174c59584c3108e282c46044c38bae174c2618a0d916a282c42044c392a2175c2e982af0b8e3304159887d05b21f6401a80ad02fa130a159ca0d015a05f42d489c1135a0cfc4218837106600d418a82b29983175c2ea85d3055e32fc42288bb05b222b41a289ad08ce186c4d584eb098216941e94cbf842232f650589c49657174c4a78b2a8b27164c3014cb1815a1f0a297c5d1114e174445c852f1137189c462452f8ba2175445888b91246226c4408035196214bc4a887dc996325443038bdf0c0a12bc6584211872216a42a58210941328241ca43cf89ca0f3a4e4c587139132ee2e987f70a3a1baa65cc46b0722146c4d9837d18a932de1a9861b0c3213bc65ac5ad00f132ce65988808a5f171c2974cb38ff622fc5fb88a699631f7462a831f0b0a205a657c89f097e1f42656c16101f9237e25983d28a6712dc46f8533088132ae4f789e50fbd232e4ea86fc80db01b44654bdb80da2f6a5e9c06d17a530ee0368c3a956301b4558490b80da242a4eac06d13a9039e03680e6989301b46244c0180da300256ec06d15b9)))) (q (q (ReplayFast.packedGroup 6 0x2aaa1e7c52f058d0e7e4ac884510b60e7c195833115990e7e4ac884510b60a942268ccd09ee175c17887f705e61eec44887990f2e18844618a79072a21f41e780350bc6228c3a0874b11fe1b4c5b48a3f05aa0b4c06789e713ba01ec331839e98f7034c3a686470e821be447f80f91932056c4644beb82f631ea595c0d302ee03e2566c9e7118529e653c8acd09a118ee13e863a8fdb2fac303860509562caa0a3c2c305820cf40a38d230fd92c7e0f88b1e95571884461495995560b944ac4d058c4a230a666cd290581309e613820099732304659c32106460c5c6824c918c422302581cb011605242e659890a96f332e442d445188a611440688ccc9587174c1c48ac294db2de415f46ed99221d0a342c54b0b4616f2331c63b03f2005a151c0a1054519260dc81c711c112262448a6c8013035c05a829d05661bb437b88ff0df224f432389e305ae2aec15c80fb01f232641428663001201fc324806507121a1467247198e322ea26c6c36306b606644d24b098be20bfc4fd8115022e2c226c5c19906c51c662ba871887530ea42234bb78852109c5db8c3f1a19359e4ee8d6714dd34be04087348e5b34bc57a872c9a5f20bc18e87c49a3f035c68f437d88820df46974ce584323392659c4e51729304606b85d7039a1b9c2f180a101621d043a188ff13360b5c0f88529180f32cc296482381ae10843a086f908aa1af43a6864711fe0b5c53b81f103f207d40b18b29071a00bc60386c68dcf175c48e8a7e881b1b9c20684f886e70a945b48822816702cc1b94937926e35e200ac1f9078e318416b828900292b0e06b86f918221c7c56184569b130cac39e4d8794fe1a7c4788641039a2cd4516839b0a59361620d85c09b07031c0aa4d81853e35fe0e28a269afb0a7c0e98313056935ee4d28c6e861b3004125830c9af302bc62c4d778d1628ba6bac46508812b2e1e483d10b3128ee22b8acb0bc50ffe15983710bc629743a1899b07fe28ea4dcc9b90bc51bae55587010e561bac4ba85750bc935ce0f38553047535c61aa819f06a535be17282dc995b05646564d6d8ba635ae4a38a748e6b0ff439a85a09ad314541cb837e941313941e78b95121613445044c95992a23ba44bc20b112d077e0ef82349acf18544844d379a6e23ba611c1d7184535962f1890714ed118e231878c9ac712f425686e2925f24bc03c4b1b8afe2c6a4abc0d712ad3586275845e9abf32141e94d5d8b3631824fec2b306e2178c4fe8742996b178c3a188e9133632d24a3c9470bc5221644288ac9ab723a46acc0af1351355e20d8a449aab178c3a0890118c1325e64b88429aa70a7414f88329aa32f7c6884a038afe280a6a7c56507a530462f08c10940f13845034cb586e229f44e7843a89db00fc1da440f89da186a1cfc39f07420db42074a79882e139453c435386a632d2442c82d110a21126a6c34d05b908be11780949a9715d45c64b5996b211e42864b5f897a2d7a6a4c5e311b229f26a3c1d31a8b16545134d43815e12645334d4183521c4a69ecd3d0c0d34fe21184369a7b279c5ef86ef099534ee0dc81f318bd34e63ed84bd116d2f165e288148ed3126409d416d8ed205b424484f09a3b105468e4c9982b232623c5c8870f1534de06b8c948cd3035c3344cb58c3618642748cb493e30c2c30d895f8912257a386c09d158a1c32432c9f10f851e2e432878b12a9197e2f484910cbd34d626986bc9a670aac12189fa9a6300fc04a4c0f85ce28125c5cb8b0a5a303c29349d593aa1ffa697c51f07a5287e3188751037e287a696c8f716c92e2e2488b8a9a570b4c16a81fd03f62a02694c1af1555349e31784409a4b14541cb4d238ace0c3a372c2a514ed19165ef86050c0e15fc2578b32881f1914372840e9a4307cc10f4c1181ae23fc37c8c109a3f02b43c24d1d8b22170a68dc3ed088530466088a769a330dd41cf4d17896e270a019c58f080500b601680329a2b24543c18ae29a27181c26084af1a232b041e94d0f8d620bfa686c5730a4d342e0ae8099002d197e211865e926324c417f40138156004a647c0bd191d17962e98a8687b317941ec401386ea004a4abc2b312ad1e161598784944f0acc5134cdb92a2336a669c5e119a522162f088848873177421c4bd985662f6241dc5dd10752ca600d8b2894eb177453a49d985da2762208c19908211cfe159873e8e7b0acc39e497b818225ea49cc5231271258e21689628a630bcc2984c678b1e319a635c58718d50fb61f68382815302a4151c2a3056d17be5d982d487b317b42f785c907b12cf659e80fc9a0b341442d4c0b98160b1a290c5650a41342614e8b1297a72f4c4024beb89762faa683c6050c0e2f7c2bf84ab07a5341665d87d88403069c1004d0386ca149a59bc035044100ae2e085c30afe16d2009c04b03aa00ac0098b36940b15545028207046928162aa8a0500f1340601d811086cf0d9c29f483b884220ea661c1e7198506ae0d5897499fb33f4610c1e5184133f667e87de99ff16041e94011802210ea06fcb430581005e00b80de99fb07843754cfb902233e628c897499db02cc6764afb806a088a1f8cafb07e20f8c486c28f12190f661ec8a8499ef0a3c2da4cf5850a1502194c6b50651238e0e188e299e7009411b4ced805203fa382c60717be33b2253c6310e0a129a678cbf70fa9) (q (ReplayFast.packedGroup 6 0x38445a81ed033a0e7c4168621028a31a446147bb83da038445a846d033a1fb439bc8c10c42230c48587368d2314bc45187ed118214ce29981ed01c222d4239819d0c42230c5de8bb507a615f42d285bc8a6707b407088b508e606741cf882d0a66230465c862111862ef45da855307a61fdc2d281c5135a1a74422453383da038445a84730a6514be297839f105a0acc3fb81c50bc6299c3a6848b127a1a4415e46d589d214322e7cd7f0fed14be0f682f501c227cc45a435383361b5219dc74d0bc507b60f688a306a6230c19d8c9086a7038445a81ed11460e7c41687bb05660d4c195833f068a354c4228a091aca22b21a9c0e1116a0e7c41687bb05661e641af8175123e067c0cb85ad0fb2187405684e5115a178c3a6864701f2035c1a9884483db0e7c41682b30bc61d3449e81ed0b9e204a0f6c52f11821eec0f6839f105a0c846848a23108a071417587f68b9f1eec1cf882d016a14bc46087430cb21f643a6893d121e2de2297c52f0c0d0f66474842f0b9e17b41ec88e1025a194a3cbc8e914f610ec69f8b1903ae238a297c0e1116a12ec2558d1085b30acc48e41ed873e20b415985e30f7614bc451839f105a02d43a181ed1182196443e87d883db1d0c3dd852f11460e7c41680b503da1fdc3cb82d9110b2f7453d486b8bc61d343a1893d14f6273c64446598646128c32c452f8a5e1d3449e839f105a0cec65c87bb10fa1f640568a8f11de21aa43ec0e1183222d23f6c0e11a2e22d20f6c1ed10b61eec1cf882d01c222d41b181970fb22a3c46a87430a5f0e7c416834b8566178a19dc0e10de222d20f6c1ed01c222d419d852f0c422af4461433b8f32038445a891f06760d6a0f6c8a303da311c0f680e1116a27241a58553118208d411d81ef004a2aac3dd839f105a038445a87991ae22114684893b0d3222b447f8d8913cd134607087ed116907b60f6834b81c222d41cf882d0f320d6c1b18c19123e1f6419d8d2883db22ec26888c10f76038445a839f105a1e644fe887d082e15542e1834b139617042c6857f0d420f4c33784ab03da23441b08ba106562212468c175123e2a2401289f683db038445a839f0f3235c410185b50f6201cc52181ed140921ae6c8884489a31eec1cf882d10d627f443e87bb10d60e7c416814501c222d43cc84170aaa188446184d11ae227e4442891f14e10d2e3dd80e1116a0e7c41687991a122d54422885b06720d2c48f836090d70e7c416879906460c5c3ec8bdb10b51e5e07089c9116917e619f85f88e0b08fc17b46919966181c460423f86720c220c6c29f062e0ad2070c39f105a26ac07087f7039a08fc42d829f031a1f6424bc315144d063665e80e10fee26ac1cf882d047e216c14f81cd05661e644a888a307fe21f42f18a270e9a0c4c49e8813057202d43dd818f031a0d7c4ee8d04847f1c1412b879901c208fc24b8691134a0d6c11f80e1073e0bdc3ab83d3183a32f2382c79901c208fc24b8691134a24ba348c39f03260d8c2d3c35f06720bda24bc23f031e2b5c682423f9a0a08fc3138d13118108fe65e833f09ee1c12070c39f105a08fc3488799092e216c070887d17b6169c1af8ad70406269224bc0e110fa155411f839f105a0c5418b83130fb2230440986070b1e12cc26385bd07a6169468240e181c208fc42289ab073e20b451a874311d2125c42d8315062e1f644608ab50c0e1eec24584c5114602d45294497873e20b43cc80e1047e21144d58a350e86266c474886b0f2e0be44df87bb15ca1f6446888a3016a0dc41ff8a5314fa2c5c1348c23092e0ca2468c39f105a23444ac4ae58f3208fc4df87bb01c221144d58a350e8623a43138c451182234445149bf85ea3632468c39f105a25443ec86070c0a0c7c448c4af1635169e17a8555047e13dc1cf882d06b2224466688d110b60c5c18988c11026181c2c784b3098e16f42d383d292b323041908cba91a331c41848257051e357a448c799047e0e7c4168c010d231f64313831f12b22302277c9dd09dd08fe6c787bb0c4a230c31388c101c221141cf882d13560acc468835f067e216c11f888b0fb108fe3cc88c306be277403d833f10b60cac1cf882d053a085c448879712a2228c4fe8b1317b221f434c869f01a600fc20d8d571a6223fc3488ae50ad6011c39e881303a609c411f8c2691a3365c6c78625118613dc3cc83591b2a26fc3ec88d1180126fe09389bf034136566c787bb01c221141cf882d0566064c6ca4d979b1e1eec31288c301c221141cf882d05661e6461d8d958fb202b46c9c91d11dd363e31288c30f320bd41ad836303322772344c5910b021a22070cd8f0fb203843dd82eb073e20b415985e30e9a24f45478d91983e216a6c7c79918912f4614f81d3144d080e20d806b0aaa17045e88d5681c303841a28d0481c3038468241df8406077a694c31510b532ce1cf8cb31059050e600830d0496050c13b4d07853e0c0a4acc98b10250e7e1cf88b512b232f2666c06b00e606824accccd05e21fdc4ac88450bae18142f18743133615ac683858f160a204a683c5871175326608b8652873f0e7c68388c08a5f1bc4460439f8c42230c5f98959108a333417987bb073e22b42978799123e0d7a331c4170cc52b361528a798bae3592331c47106fd14be2eb832b0c42230c19f885b054a35921cfc39f15d2) (ReplayFast.packedGroup 6 0x2ba44f3896903d70cac5c7407181c2008400e81b50aa608dc3ba81b70d3901be02d879d01c2175c3ca85750bc6236412d406780ce016c3ce86270f22000c31086fd00661c0c07085d7004200742c085910dc613845038401005601bc3ba897f0eda07e46b68781143a105c394850b0bc611c43a18d5b0e2101be02d879d0c4e1e4400180330e0603842eb83230b9e364a033c0670eea038402d879d000600cc3818771064a189c3c885cf15a1019e3b8825d0ad6016c3ce86270f22000c31086fd00661c0c07085d700e201bc033802303d60bc4179876d0e5207b401585e30dd61d0c2c488e90dc613842008bc11ab21e04331896a83db03842eb8515150e1e520f5c2c10ee2097402d879d0c4e1e4400186210dfa03842eb81ed042e07ac28a85890a7214d401586e3076a07e427087811ad610020f6c1b70ad6330c3ca81ed0a5109762b5857d0f2a07b412dc0e1000600cc381805b0f3a0c9406e8775004200742948b05036e25f43b641ed81c2175c57b40dd853a097202dcac10006181c02d871109162f7c3718485080218142b585870f2a037400180330e0603842eb85e314ce1d0c04e80af13361d941798a6c81bb000c01987030e2a1dd202dc4af03d900ce00180330e5e189c3ce8607158212cc26386e2806703842eb85e3006612f40338d63097e1e7400186210dfa12e438881450eea14cc39480dd00b616944b0878d032e122c070806f0e821d0c37c88e90d7a1c342698bf1067e31fa06ec5a512c21e34010851b0056038400e8ab912fe105c31d403387e6000c1e480330dfa1384200844d032e143412d80e10bae181c1af879d06560cfc1b18969020a0a942f1872916b203743a040338c4200cc3ce43f387e60f240cb825b013a03842eb800318a21e7431086fd0a360d7c2d2802b067e0d8c4b089690f1a0a942f187410e9a23fc49e859f121e1dd21e4c19700de019c20183c9024a0fcc0a983cb00b50f26303879d00061dc42018969063617ac0cb80670792016c0a981131242038415285d705fe134658786b287e7181c3ce80030c421bf4201819700de1b8c092841316be054c1f988d30c2a16fa201c4030c0e1e72201c1970006188456b86fc84b7019c12d83cb08061e7462884d08807096c1e880030c42100c37e44d180b60552201c06f06be054419f812484b703842eb806f0006096c2688969054a05440898489024a100c3ce86210bd61bf4200835f140e0cac1b1802b0bc61d0447f86730b3e0bfc18b8774880700cc12dc25b00de019c201805b17e1100e03783c9024a054212dc0710006096c033815500b60fcc55684030f4218843ce463b8f022f043b64491892234fa2e7c09d00e201bc033801d003e02ec056896b0eca11cc4c7459f81c2000c17982f10e5224fc3b642db8c620b6a1dac023003a105c1da44638046007c21084628a67063c00e8003003e1dd44bd810985e60422297c21d0102087a268c15502a2015c09086e2873f00d45164353806a2bec516863b043d0c9e06b85d714ee0b5c14281f916510b860588bc685b71ad419341ed89821b8a070c0030ef20d4c00180e10c4a1cba070c77909a21de4010801f03da1de41cf82db05c217440708021003e14bc631876c8a5f000c3888775016a0a7c4e48795039a139e4d885e285b70e7c07087790006139c39786250dfa0b841a289510eea0b6c38182b305da222c39444e78de20e7a268c00306a50e7e3bc80030f3a18841a9c6fd068a2bc2170c77905ca30da0f6c76505da0b82070c77900e201bc0338021003e1d7419c82e281bb23fc53b878d1462233a015c02b1026037426888c081bb00ac40980e1116a0e7c41687990c42230c06e8145114612a425a83d30b4a160456d8a6f1531037631088c30f3203744ee835281bb037401588130c42230c07088b503da06743cc841d12122ae427083d30b2201546b38095020e0d821a9c3531146038445a8621118607b40ce8c69115a0e7c41688d30fb20f8605d84a314cd037631088c301c222d40f6819d0f3203721a9c6211186038445a81ed033a1e6423980dd8daa1e245f9807880570e7c41683e111820d4c01580dd114602ec3ec80e1116a07b43cc86211186139c17a85530e6627b2273c39f105a0f8446086211186038445a81ed033a2b5c42d829f0642173a1a9c39f105a22ec0e9835307c30e7c416802b01ba228c05d87d901c2278445a40dd87c223043f680dc87c314cc06e435391820c842ba8d4480571a4401588ad01ba14bc45140dd9176037407088b5096e07b42398a1d138d03760f680e1116a11cc1cf882d03a6067446085750c42230c5de8bb507a616944d6884511ea2a0a015c69101c222d40f6819d08da00ac451873703da038445a846d033a12dc2898d7507c2277c427402b8056038445a81ed033a0d7a015c7f711821a4445d87bb0c1e07b407088b508da113412f819d06a6134c27380dd00d61074289802b097612fc2cf89330aad167e02e876081bb0cac1cf882d0d2222ec0e981ed01de0acc3cc87b1134a01e44228d5310b609ec4d783130be21a643c286730ebe0bfc17e861301320574122859f0cce03721a9c39f105a074c07088b503da06743cc850d06a612fc3d887d9108a0c7c34e47bb83da038445a846d0f32230c27289e706a62772348c691115a1eec4518bfb0fef))) (q (q (ReplayFast.packedGroup 6 0xf4c3fb822d1481082648088ff01d213441af866303be22e42d6854b0cce21041ad85d700da0a942f58209052a07bc11284cd0a860b5c5208275089e160450a88a889a303a40ed806d09a203a413980510c461982268c32b0cce2104152806d0bd608f4146866306c60bc441485d7062e134417e485b8cc6052c64346db8db61f52407c55514251b6e5fb80e885cf0b9c16244ef8eaa23a4192843f894614f21bec6db044200bc31b420597e6216c4f841dd85ca0b12074c0e900da352c40740e9800a1464074416d83ba081411b8c1681d300140b68829193e22cc002880f0fe6179412d4069887e2fcc277837d00d213ac6b0891701d122160cc8d0090fb0cac19f8a37054a215a416cbf3030d1aee330806c82db01b40b6866083bf1884036416d94e6077c416884116ea20b442081df00da203c19082ed068a1aec3f9816d10ae0a7c43e88f3171921f66a5806c82db353430d828b02d9077e3db806d0566203c0ef87f30c4222e448e81c500da0c8451c82bd10ae02b45f987d510b7198c56b41df80da203c19081df1166213e2ba8d468a67082c1758ad90c7614ca0efc553105a210417581de908b0a242d0482d8b6a203c45987ed00d91fde2d885ad1abd1fb6190857501b9198631088b882df0a2c6a6406d916e1fdc03688b70fda05bc414898b101e1984420881385ca1dd44f446618cc21fcc2eb88b70bc61d0c4cd86050ad6161c58288b28fef181c45b47ed9a2622da3ecc9730bc51eee0d780048f6301c430b47a188ce0e5a330c16f1052327c397416f916e05bc5f08660881f188c20780788f3b0e445f4479985d6307a3cbc8dd1a4d1e260d982dc8cc322dc0b786610f111e5611b857f0f2309742de45b39a6616ca330c66111b900ee01d810e8f132a6c67086028edb03fc07d817b15011d7614f831505691c3661e87d48cc3147c39741db83b61cba0b7c89f056622dc3b680b502de1fcc33088410dce22cc38685870eae178a330c16f0eda198445b47578e86273453d46618fe6227c05a82b30e1a178c3a687430eba24f453d87d50572122c14f860910ae16343ab8ce082df1db444f82b3116e05bc420866705d61f5460f888b10ad077e0ef872e82df02d415986610bc50596074816f02ca0d7a330c78f10ce22243a0874d0e8624f447489af036e253c45981d3101e181c2c7848b04ea1e5c21d8a85047a0dc42928879142e19823b6c7b70eda1fcc3c488410f1b0bd43bac77506b60d040c3478985ea2ad43ea878915aa227a3c4c3150dc6215a3c2c2f50f032fcc0c383628ef30c7c5ea476d8eda22da1aac2ed06a91db6159876d0bc51dd617683628ee303341cb476d929e22cc3a1899b0e1a1d9657f86048ebb1d0c38680bb11091cde14f8a268e67291c011470d839a07144598977101d1c0e06b89f48de3034407d403783f20a7415982d715c60584517807504fe020401b4003800626fa277c00309dd050e00181428dd7000c6bd430d80060c32371c0031b191b560018c0e8d6b000c50246b38006256a29ac0030a69061e001818681c7000c07146a5800632da348c00315f11a160018c3a8ce3000c55840e78006039a333c0031891198e0018c0087d7000c1f5463b80061ec2311c00313b9173e00189a48b6b000c47e4079800601e22d9c3191611089e0e48226880b0c7c20245af8d16191c5ae8035160603ea2d5c31317a116a61898d808b4723a45c984910cca23822cfc83313aa1f1a2c4c6230f8d160e0568bca89db155420d84ec8aaf02b42a7c32311dd15362698612800b000c002454b8b5a0d1c30e453d950a1802101c53d0405152629e8cf680571a140154547970600aa29cc8970055148629e85208a6b284401541b18a7a06c2299ca69005514762c1802a8a3714f449145158d4a00aa108c21100550a2e29e828a88c727ac0154403943200aa200c5b300550fce4e0802a87d72b7401543c995da00aa104c20900550ed6338802a872f26ec015420f841e00aa102c20500550e461c8802a872b16ac01543358b5e00aa12ec5a30055096e28e802a8417082c01542378a9a00aa10ac54f005507b629e85568213152c01540e18a7a0852038c5a9005501be28d802a80cf14f41cb405b8a7a16d2019c53d0729008e2a4802a80430fac1f78440803f0cd451b401d867e1862001c0e10006175c02d879d0c42189c37e87910042122c00f80230dc612d4388801d14ce1e34272846314c9008e010805b0f3a189c3c880030c421bf42d280230b7e13f45ca40238b0209743b8401f8042122c02d879d0c4e1e4400184a9090a1c442008a67003b016c3ce8021028a1dd43138791000600cc381801d003e02740578765033a0422010c05b0f3a189c3c880030c421bf403380210a3616a450385bf08261b8a010c01d0042000c011897500b61e7407085d70bc61d3449e806f0eea25fc3b68741120223fc03386270f2200ac0fc82370f1a150453a859b0f02105c2df406f80b61e743138791000600cc38180e1053a0c8c2e782b68047016c3ce80030c421bf4011802100de14542d487950a8e15d42a681ed0ed901be015800300661c0c02d879d064a189c3c880e10bae008c03785e30e821d0c47f890111d201c43b682370f1a096c3c08a1d0cc61ca46ac871084b7334c07042378056016c3ce86270f22000c31086fd01c2) (ReplayFast.packedGroup 6 0x7220ec41d003912de281801c8833106400e4417882e007225ac4ff003911ee27e801c88e713a400e447189c60072227c4e10039104e272801c8803104c00e43ab896a00721d3c4bd00390e7625d801c861b12e400e4191832200720cac19500390a6e25f801c84b713ec00e424d88e60072112c4b70039065e0cb801c842311c400e41df95ae2fcc331416584b61b820a1c035074219f42f1410387fa0fe41fb8371073904061598947014103a6310889481932404050c3f907fa14fa03acbdf0c0e1614261406d9416217200ec01d14e501a604286950535011e2f18c4d0e8100765c28069006621e445980a10fe601b400e888910ce1e3c2e981ed008e20a40e68a470e821d343a18901127a1a2c4cd8b51168a14b42b585730ada2ffc4208075043e07cc2de85c30b3614fc1c488a90ef61edc32e88e108fa19842d286a5082a0f4a03ac0a10fe622cc0348879008e20a40e68a470e8224043a6868b00da1d0c4cd852d17fe210449e818d10ae174c1cd853f13661aea023c5d30bc60074023806910f202843f98741120201d4064884119a622a4234895c8193011c11280e880eb011c3db870700d221e405087f3006a1d343458047108228b40db82c6808f01a443c88b301421fcc00e888910ce02740238829018e031439787d50f6e068c2e980350bc61d043a681031202191c3458841073e07e40e78b37184a1db2023c09d116602843f982b3039a011c616406980ea22cc00e80e900da0324420810110520314397821103c209440b284670c4222e40348d6108820f4c2c88a5a820302843f981f9013a174c036878f039a0a740238a7f11e62b1c68a86990d3e18842b6827f11fe240432082d718c2087c0b08d2e819301d408180c90d760d541a28101099d040e07482e519bd03263db8075116602843f9806d1052011c1268857053e23cc310856b11720d1408181270191040e07487d50e5e0d7c42d814b0205011e074804700d901d6459806d00ea1c1c41481df06460c5c3ea885702860ce41af41df83be1edc126885701421fcc15dc1cd0e6d093605087f300da0ce41ad835f05ca05d40a188290faa073405682bd0d421a7c32188f116a218842fd88b90276044c4ca41df83be1aea112c2e9174e0b120efc82d06a901d6459884103be089400e84750ba601b431088b901421fcc0e6806d17e6061c56b8857031a1e0c5f98187053a02843f981f910fa0b5c06686190b36042c63080250e4e1a2c03a41df916609340ef8828849b03a45d382c684231edc05087f303f2174c45480d70bc61d0447f86f912020f1c16b892b065617342cd845309a6184430e88b883bf1edc420839901421fcc036801d085a1e3c15781cd053a304417b88a908ce077c19180ad12a60aea0efc06d0faa1a143304047862e215c1918cf0803b077c023801d0faa227c074806d031e084441486bb028a01c456b86710912185a0efc04703be0896108882883bf011c00e889f0d761f540ef8841053a02843f980e900da063c1af814515ae0cac1a3887d0d22215c35381130bd60c5c68741df831e0d52023c047003a1f5403681df0cc6100433041df913e089442b80470f6e02843f9888910ce077c45c835f06560d14311884100f6175c1528b9f1166178c3a0874311fe2e4c5b84047808e1aea112c01d0db5011e44f87b70ba6178c3a6893d003a1f543428225008e2102112c06d05ca0d14414835f016a243c0a18856808f227c3db80a10fe6174c2f1874112021be447f80e9003a1f5443e81f906be150c2a0866302860e1c2cd854b10ae134c15286bd05ae22a4066861f08c216c43fb83d308f60eac1d3859107c62daa00ec06d01421fcc1268829008e0c7442b81df11720cfc1f9835b0ba60b942f188410e8207e44a4801c808f227c1268829008e1edc108c06d0c4222e4046c2f30f01011e03684a3024e03a4057862111720c3422788b3042206dc023810900e221e400e837110ae17ac3ad856b011a09e2023c211036e01b425180af01d2174c26885e3008e1d0c13c88e90eaa15ac29e4211889e22cc03684a3015e299c4548621117202843f980e904be22244338a5d06ee0de41b888790422174c26885e30e9a1d0c32388e90c7a2d74248856d0c56013a046c06d0c4222e402384d1021201c42df808d044913460368621117202843f985d30bc61d043a688ff0cf205040ba8b7306be21f4420444f824e01b425180af061a188445c80e901421fcc0f4858b173e1ccc24182790e821d34420804711fe19e443e86f502810c36074830d03d2162c4db8941111d0c360368621117203a405087f31112219c3c788b314ce22a4186807107920bbc6428cfe861b174c2f187410e8624044748755087614f41ed856b0ada168c2de81f30ea50936036889f0413128c19180bb155d076e0e68c2c814303a40ed820910ae02843ea830d05e20bd4414824d0f6d0c3635d820910ae02843ea87810f6e09345318828849b0acc445422587ce107a104c0e90e5e093c55686ba814303a409380a10e19050e07481430d120c32050c6671082175c61781df117203a4268835f0cc6152c036835b05e220a418b86671082175c0c18175054a17ac55a87b7024e219c3c788ff0ce62da4104823d049a341c11288a909e2035c69b847d05ae02c4050840103f60472112c0e909d6)) (q (ReplayFast.packedGroup 6 0x22c0a5805882cf059c14640558e2201542df83e7175609e202ac3cb0e721ccc45287110f6e015c02a87d10faa07a413a85b10eea15222d8c7330eb222920f4c73910a61ccc452831d0bd606dc0f488a10b621d6603886ba8b63016c29487170eb216c424e86008fab16b435d47b7921a09da399c6050e231c442c788a488b3188422c88a68e23188445386270e5e113c38887330b611ebe23584d08e731ce44538621131622923c7c4ab0c0d1ce64c8878f0e720c3a3cbc18b033e01e23c7cabf12bd16362c68cd8841b18143038bdf0afe08323c5c6230d751e0e209845a8ef7107400e47758c4e16c23b6c1f9006a0e7c59b8b01038e0a5c14c83bc8eb718844524753819a0b342a6845e8e8b065c1af468783f20a941cf868705a51cce0cf87330fa2138425588a5091615ac31088a715ae1ec442985d3063a1cde2f588da8c7f17ac31f4733832e12b427045b18c4616c403c84730c3516c62d6854b089e1cbc2df84010b622d8a397c5910b022d8a396c18b00f216b42a5844f096e2ae42df859116c51c960cf8362851b0a3403c4719871213cc6b6874b03de1b4c5f282328e2316e430b45118aaa1442386c4130c351bee1b1835b033e173a28cc5190e2113962728606841b12ac5b1410f841e1efc10685e281cb0394176819d021e00f431d8a50821b0314179810c8dc317ac38c46d994be178a353c4cf08022efa174c06f18a908362ea88b1056620c452f82e90419083e31386210d4a178c15985d514be20c445882e50d4e107410780e68d4f188436c86e10bc617544588465003a133c26183ab0d4e3152370c6a5033e062c03c85e3056620c4107ca5f0c76083a36cc6210d4a229c36c88bf0bc6171415985d514be189c41888b105ca0e1444083710db61f7425180af086a1bdc3238a4d02ea0d8a36dc19716e50e1620b810908d60e442838661099e0fa41c246d98d4a2e7a107c20f1add141e0cf818b0a0d1b5e25488c68d9b2adc28b86c5875612a462a46bb8c42229a1c9c391174a04241c946a780de1a9628d85e28d2b2b042c986068b0f045c04f813a88c7118c4c5881688c7181c3028bdf091615ac2c3857f117e31540e485e5090a12cc25587dd02fa2984057888114ce22c423180cd01f219ae31e866a8d232c1445f4689861a111233ec19f06bd078e0f180048ce30dec36283fa8cdb0eac2548b2e86fb01bc5b1405f80be0df2281c05f0a05199e02f876c806f017c01b45af80be16ba1ecc05f07b1195602f8bb68013017c004437380be0dca324c05f0c9118de02f8b8a8c57017c470450180be14022d9c05f1a1500b602f802c802f017c00b457b80be30fa2a2c05f11f1132602f84c8865f017c197418180be060229cc05f16e10cce02f83328a27017c4aa44e780be15ea1e2c05f0789117602f86d6887f017c32a406580be01921fec05f160d0fee02f86d887f3017c31b43f780be2c821dfc05f16150ef602f8a808777017c47d41b5816a139a0b2c401099d040e0cf863a820317445358cd481d31f4458987a2819302bc5e685e281430c7421f401580be1d343238741120223fc06b8c7b002a03ea031c1e712dd017e28988950c4e05942e983f907f60324441805f110e1b3437d86d1014101860c5807880bf144c44a862b02ca174c07488710066017c3f585b30cce1ebc41c846d08b9017e1df805f00c60eec1de80610192220c0b285d302062ddc080882107fa0fe41fb82f1036a07bc6b98545004a33a439240e988d6144c44a866301d2188c29c466782ca174c1fe83f903f22532074c0e90c362262331c419033e0072330c39108d60ec2321c20b0469032606485130c4e22521c9c4170422130c1c8806f0cd903261c98513112a0324315c4130a71032644380c90a69187e20b819d099e12a452540e98a2603a22d9c3f907ee050a1c9c5b50725151e25483d28727151c1c983bf077a0eec031806100be16cc064803308b61e2a2d9c5130a8e174c44680a101d22264390899b07260e8444a841709a212a41e985a515721704403855517521faa2a3c393074216cc20b854709a116ce1c983a1177e0e4c1d08513112a12a41e98b950a73188444c43a188020eac26843938a260fec1fc83f708ca093410888870f5e21c41c985d5019216cc3a0874b0df21b4c22b80e90742035c44c8035107214e43f545b38baa178a2a3c4a90a8d024e26f809309a1168e2098b9489f7320427d450f9582143a289c535020220842898c9f0dc1144e3f58535131618144a788070ad617944464511882e170a064c0c90e8213ca064c5dd0191116617284588a1f181c286cbdf09560f4a285c2250c0d142626884cf02d2067c283c079072a1702282c477033a133a00ac5df0029140e18c85b28a03177c69544ff8bba1d1227ec1c1163d07fe00c81fe840b0cfc10244fb84221e5a27bc2ed0ee913ce2ee85e289e30bd444244e985f21cb2272c225195d068627b81a0899713dc265441f89ee107a271c4f709e50076288801c89c3143c00e44df8a1a0072268c50b0039133e289801c8337066c00e419f833e00720c2c185003906260c4801c8317062c00e44c389be0072256c4ad003912ae255801c895312a400e44bf8a0e00720cec19d003912f6280801c88cb119400e446d88da0072235c46b003911de23b801c8977142400e44b98a0a) (ReplayFast.packedGroup 6 0x175c0a6455b83be200229dc5d71aa9139e20b8477003912460ce86c8881f14c43e141b383561ffc2eb840f0366260c248440f8ab214ec1b58621102e189c0d587ff0bae260c4c6843b101a122c20741b38c4206cc0d587ff0bae200c40b84e70a46178c3a188e90c4e17ec562843b101a015c66341b383561ffc2eb8983036514ee2b688110ab606ac3ff856b0bae17fc3fe85e30e82240429d87df119a2e7a29dc0630a7517fe2f3855903561ffc2eb829d028a17fc34c84cd08421884313880d102e103e209885b0a961074200840f18b917fe0d587ff0bfa23ba0d9c49f0c6906ae2ff88170c4220540d589390c0906ae2ff88170c4220540d581b305ca1ff417687a7016a0acc17587df1022279443545ff835606cc17287fd05da1e9c05a82eb0fbe21f43a68743127a221440889e519120af453d856b0bfe1d5c40a488590fa1d3449e81ab03660b943fe82ed0f4e08144008b55129e30d243ec1b305ca0d2c3fe41b3836621f41a288838c4a205a43ec1b30682214e3cb83628357214c3fe887d1ade214c3fe81ab090521f642987fd068a205c1a086250f2e2dca431c7970d751dd631088148417082c10a877490a7202c429881710c621e640a86250a1505c6233817090e3065c18686ba90cf0f6c1eb83a290c7214c3a34857849a2fba429c80b0fe620544298c3318ba189c42b485b8a961e5c2704857868a0acc5f989ad0b360fcc386879707561aec40680471009214e40583450c36113c420c7f31073189c40a482d938613042578ce2905307bc2a0820a90431194220477d93361df20d8c34d03611eee0d7897489c71eec496445b842211120d9c2dd036625d21c8c4c1095e329a0b8c391072e116c0b884e2900f0a9440047f783f215223f9c607112218123f5cc9f12e91f560cb830d0d4d094e3038bdf0c0a12cc12943b184220ec2101c2030c751ede20d8d308f171194230478388ca116a030c78300c20d823c1c19f06c10ec62aa84170a2217041d88acb0ac618ba3bac2eb154a18ea2e5c8c5021f306c08743018c4220ba17dc2fb0b960c023acc19d049a04421c0c4c307011ce623287828e6709341868bc28313066c0c480788e5b2d5c3024419883201e2388c46b072d1b4627084df082e11e2364c2f306c51aee10886a9882e133a33ec6bb0c4a065c164860f089a009c354867d060e0c3430386c90bae1b2e15283311ac91b263d483170f7915ce31087bc860f15cc18681971b063374183467d95ce19f2183c30d060d1aee307844d0c4a009c5e7862110b91aa6186824d0186137c2448150804f0c340cb835f004e173c20e84e109ea048464e80048d43141c27045bb882e16ea06cc42901b2114a347c2f305e21e92165c5cd0596114a346c7a900061f82264c19d06c10156175805506b50a161668285015a23bc350866f165603ec64a807f09911a262fb83170646313c567885e8d0f035c06986c907f117be5d985ef05a6033c0f8862c8d070ddc31540f5827e04f405580f502ee151410f45b18b9e0d7a03ac0750c0916360e78b1c8ae7322c002455d98ae205a2a4c2b31525146656082138c0e12cc1094459815a0c8c15984a31551105610886c5099d0f9e1c48c13017d039e31d8a8b01cd0f8e20b8a4a878b1194222437d818e1a22182c2f118a50a0e2bb856f05050bbe13581c1005a04f2146c8e9133610d421d8423084a02e451e8283838218aa13bc2250c05091e47280fa80af11ac02b422989161382111c2e5183d000628c8000834f113c3d84001834e000435d402783060cf41af4001834e009c00080710bee22844058627041a088c20982ef172a18745b1878b082a0f8c0cf84e0841b08341e44223913a175411b85e318361fba106c071190a17042cc841d0c4614520d3c1a7041a229401386070f621814242858c841b18944534057882e104c331854b00c20072013c0571142000440585e50ad615d401342018aaa27e20f2c5551495069e10688a482cf2c34294405780ae1fba04cc07b0a0102260fc8d6c80af0bc44cb40558c76067c56f402d822e0464315400180aa15ac00080278c0a2292000c459107a009c1958000804f009c35d4001805a00042eb873910a60a9402a856b02ce0d8c1788c310fdd00b600085d70e72214c15280550ad606dc0f287ef0c42229c04687b3004e0cac3118687146e21d4354841b0da235742df40278c4e08a2000c73910a60004195833107e6229a000c73910a6000418e87d1054a175c43180550bc61d0447f82d30ce617ac2b5825f173e228414685730ada08dc3f78a3f03e2009c182823d048e09dc3478057078a11f41be40278e72214c15285d710c61e1c02a85e30e8223fc169856b051a08dc3f781f1021221d45cf88a105aa1d2c369815d013200b431088a700e202342df87b3080e29dc0a183a3071e0dd436540018e72214c15285d710c61e1c02a85e30e8223fc16982d50e961b4c3a6868b0ce617ac2b5825f05fa0bfc0ae8099034e0a0c2ae8001048e1a34347868300ca08040138b9f11420a340e78109044621d4044837507450a361e486ba8297067c311835a80ab015439988a50e221ce4429814b0fde189c31088a704520d1441e82a50bae29ac0f4422986be19f439641e98656188c51b841d00e216fa0b3c27904ea022c0b3414b83ca0bc4114827906c6))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2f1874111fe0b2c2678225102a188440b83a1101a2b0c0ecc1d907e50b2e0d587ff058a1e9c2eb88050bc61d040cf84b50c0e205431082db102e20343118ac307e50b1640282f3018a10cc12683ab095231742238cbf058a15f429b85c283bf00343fe81df10820b2c3d382f3018a1d641d4861e8597210420b81df03561ffc2eb8411101a035c1da8225075612a40f2881518ba1f7c31085e3102e1d042d288ff0df207641f9861d03f20f1c26982ca876b203420b86bb09a21e5c26983b50dae205a1dac1ab0ffe035c20b85d704020ed43ef85e303f21d0420ccbb111fe1be4165c2cb05ad1046420841703be0e8440b841109a2130c27d87748823077c42084170742205c1128774880733ec1fbc17d0bae178c3a0874d11fe2404323868b17760ec62eb81f918c22c9c652838b0d8e17bc3168bb3051206f416b852f0d0d0e4636f87a702fa06ac3ff85d710060b0c160897519fa02743ce81b7034607e42f1821d0a761d341408647041b2eec1fb41df83be08163f9881483bf189c10841d983561ffc195833f100e29da0d2c6070c0a2f7c257867c81431e5c26f84cf08e61062006c7f30dba205c00680a1102a189c0d281090419069600688150c4e1b7440b8411014220440d587ff00ce1cec1d887de814320b440a86270422104420b8d68801b1b7440b800d00e2069440a81ab0ffe189c1f98623083a100c2e08811046e1cec3ef400d83561ffc2eb88050bc61d3449e88ef034a205436e8817001a10cc0508cb10f4d003636e881703561ffc14e8805144e175c2f1874d127a23bc0068741034a20541c881df075612a43e18c5d014a15642d185a5101a06ac3ff85d70bc61d0c4cd8741120223fc401876f040a185c30c862909a60cac33f84ff15c619540ec43919072069640286dd102e06ac3ff829d0bae25443e185e3144e1d043a688ff0df2240449e88ef015a02dc05287a7086612bc11284c118ba15641c880330b4a0694406846908c223ac30c41a5836e06ac3ff85d710061dbc6698a7507121f7c0d28aa305ea18ac20487188dbb188443c46d78c42181c40a441188ce105c1d0c4130b460e8420884d087cf1c341f383f28d0b084436b467d8aca3172008cb190c5a323c00889ae80170dec007800b01fd19a64e184ab073a338a31ac41700391316222880a86fb1ff4031880b04220df223ac4750186131422245ff92a22054313887088eb11d44028433098b131441c830c8bef06ac37387fe89c71f0c0d587ff053a138c3fe455b8fd61f7a298c4650fa9149656187408867181c40a862703561ffc2eb8433101a14942f185310e9a24f442b88ee8a6320540d587ff06460fec3e1867d102d14963fe881517ce189c126443399f211a41cc8433177d06660cc809488670e64219881508d2189c20082db8c4e188416d84d0886711a44e34431875610462548c5c87f717dc157832307f61f0a102c1ab0ffe175c0d2873d167e15020efc00d11fe049c0d587ff00c6202c401876f03be21c44028033040a0cac39e873f034a033404b878b017e0f9e561880c840b003448083e7034a1c3410243e78df206ac3ff85d710061dbc386880d15860f9a207c1ab0ffe1194126880d15861e9a0efc5f7173e32ac11b820c814306ac3ff85d7185e077c40085eb00c6202c313809d03561ffc14e8673032e0c340a88113081d018e2fb81ab0ffe175c031809d01421ff414e80b501761e9c3e186270c4205140c8881703be05441fd8801022617ac2f187410ce6103e49082fe87f730d42ad4295872a0a521e4c32b0c461cfc0668410840b29d440641b3835628d43ff40a1814220441028b9e814306ac3ff80a10fbe0abc031809d0bae200c3b785e30e821d0c3aa83c9036e00340de8531086610c41bb8525081e18c415f82f30f4e02bc1fd84cd036618021fdc5e70bd20fea207c0a3014e103c3d3453180c60f2400681b703561ffc2eb80a10fbe178c3a1899b11d2200c3b785fb086a127c25186370f86028c29887a68bf710942fd43c983561ffc2eb85e30e86266c29681ab0ffe175c2f18743133614a41028523198e04242b583c90e8d17ee6868636800f001c006821e8adb0aa4404420583561ffc2eb80a10fbe178c3a6868b0e8223fc0fc8063013a0b0c17987a7015e1f0c10282d7054a200431081df102d0b6e2098816840b06ac3ff81f9013a03cc1e741b383561ffc401876f054a0a9c16d40a185e2018c3108817036602bc05087a683671a143e140a18f02205a031c62700c5021e6a4880480c71d1c0d587ff0bae018c4068421010e05d43cb819d0a961e9c2698668810f018c406842d03561ffc2eb80870f4e178c533874109161be469a86d0810f2acc04340638826021c2fb80570a961e5c05081ab0ffe175c2f18805010e06cc0d587ff0bae1d3449e8d4911de1ff4178806305810286102836310020bc461a4087836606ac3ff85d70c42205c04387c30bc61d0c474875501420814400414d882e1702043c621102e189c3ef8127032e077c400814d0ffa0d8c17987a7010e122c1d384ad18ba168c533880c810f06ac3ff82a50bae1dbc2b68805006a178c3a0874d0e9623fc323868b0da628fc5b48a4d030202140438221074607e45cf8cc68adb06ac3ff841700ae216c40684d312421b720a6c621102e077c40081ab0ffe) (q (ReplayFast.packedGroup 6 0x266c5c985fb0869007e47f801e840b335c3e241fd89822a6a0facd1d0019077e5d9833283b3105c084866083672a3c65041ab815a1de20d2c68d1035059e2b7857708b9057e1448cf4823b15dc2b788e906e22dfc14640878846124c21a408586e210ec37b86f30cf223c45928a7d03aa07042bb826b005a04fa03fc6250f7d018e2f287e0809f0a7c1e182450be6341c17e815f02390056246862a801b00340b3804e801b2054006801507f61d1a00ac04f002a2014031880b08ea1e9c09381ab0ffe175c3b787fd018e01f43ef85e3006a1d34323868b09c601fc313830d125a06dc2628afb08ca203406b8c1501fa02140c0407f809e031c03e87df08ea1e9c00a880503561ffc0fa83cd1695013e3e18015009e202c031881500fe1ff40d987a7015e0694043407f809e202c3e1801500c6205405d807f034b0854396407f802a2014031881503561ffc2eb8669196a2042027c7c3040a003419187fd0ab6003419187fd0dbe1e9c00a81ab0ffe175c2f1874d0c8e189c0278b5d17d6027406680d7101a119422f844707022572027c80303561ffc0068015100a0c8c3fe86df0f4e189c2eb85e30e9a1a2c3238035009e03ec06680d7101a119422f84130e8d013e01a809d015604c416380fd036e0ff45a54015802a2054313804e80fb085c67e8a96809f005440a8747002a205403e8801001a0cfc02787fd06461d143e1404f802a205403e8801067e0abc1be89f0802b013c40680150ffa01fc40581a50c4a0764027880d034a189403f880b002a1ff420b81df0a0a1e9a0efc1ab0ffe175c2f1874d0c8e1d0447f89e301ae0b2c49041a5834a013c406807f101600543fe860703b3122c14d87150f85069640b807f002a1ff4302860717be06942598b1a834b00343e184cb062a12144c8880080ff00543fe800d0a16189440b860512a2181c5ef87c3095e0c5462e85f910010056027880d002a0bcc3d381a503561ffc40580870842059c49b87c2802b0b0c3f581df013a013c406839903561ffc401876f0fbe07643d380d70bae178c3a0874d002a31ec47f8647071a03e407d86c700fe00a45d9832683bf0274027880d03561ffc40187eb0fbe077c3d380c510162f7453341df8bae035c2f187410e9a31ec47f86f90c8e115407c80fb0b9a10a403f80290a8a0b5a027c04f08ce202c031881502ce013c2358883009e119c405846f0f4e1f0c0578063102a06ac3ff846b0bae200c69e82470656188c19f807b1002178c4cc82a50e820de41f588ff0a0101f6006831d062e0df43e1404f809e202c03e86050ad6013c40581670f86077c3d3824704aa06ac3ff85d70bc61d0c4cd8529036e149c1bc837711d21d0412987df015e0034401876f14c61ff414e81c303fa2cb421b805709260f6440b41fd83561ffc2eb85e30e9a191c3a08901015e0e64401876f06d207bc0fe86670aaa33ca12ac1df03561e72129c04f1016059c3e181df0f4e091c05781ab0ffe0e642eb86e704b6178c3fe874d010e191c0be877101f1091e4a7881083bf059c3e1800d03be200418a824683bf059c3e1804f129e000c40887df03be091e3fe82f30d65077e40580bb0bed013e2ff87c3001a013c400831d0409013e3e181df0ffa013c4ca86dd102d077e00683230409013e027897512be198c2e7830904b209542188862809f06ac36f8945072e1e9c3e1844d07321ffc401876f07220bc420187de801b077c40a800d048e1f7a006c00d101606ac3ff804f0ffa175c2f1873b0e9a204449e825319a21f0a123c1ab0ffe013c3fe800d101628d43a6893d19a234243e18ab50f4d077e00680631015013e006880b009e01f60318814809f18145ab800d101606ac3ff81df010e059c3e180af042a0e642eb88030ede15ac24c817d015e178c4cc874d0e860ddc1bc86470cf223a44cd80ff0282199403e804f0ca214a43268631037a00e210ac52303561ffc2eb8cc71331059e30384b3098e33ba043c80b03561ffc2eb8669102218142b580870c0a15ac334881103561ffc405839902ce0b1433488110c0a15ac10a87df03561ffc2eb85e30e86266c5a78b9311d21d34323874111fe0e640b388030ede091c195860709160fbc14d84ab0cca31743e1862d0a2a02bc5ae8333102d091e2eb85ef05aa0b44340859503ea06dc6728246859705d40cb80f9015e1f0a10ac669102218142b5839902ce085420b850712350b1606680d70e2220320b3c1ab0ffe175c12d85e30fbe1d0c178899b02cd096e0d587ff0bae178c3a6868b0e82240437c88ff0e86200c3b78b9318c20ec42cd80d70d7a0f1c269832b0c22187440b41df8f4e07663dd896c836725b45c08811036e0bcc663891914b9003642081df100a06ac3ff850b102a003420e81d9086210cc3d386210366205c3a0862307cd0766006841d03be2014285881503b210cc3d38747100a06ac3ff85a30c4620341f9852503650766006841d0a16205423d8621102e188c63f400d8a16205412d800d003a1e5c2a58746801b077c402800d0ffa0b143d38465101a142c40a81b30e8223fc3108817081e076212dc1ab0ffe00343fe81df058a1e9c40282cb08ca096c40680d705b61d040d942db901a134c0d587ff0bae23fc37c88c908ae0cac1c48607102a18841f98816859706ac3ff800d0ffa077c16287a7100a) (ReplayFast.packedGroup 6 0x88c4248bbb0d1621bc3cf85750af2078a0eec1db10620c143fd81d904e6231410781eb0e9a046442f822310921d0c3aa868b0c8e01dc3ee832510de077424a86010aea22fc133c37f110200d407e876d173d07760ed8831060a1fec03b87dd04e62314107874d0c8e07640f5811910be088c4248bbb0d1621bc3cf81dd0aea15e42b881e3917e0dfc4408035149a2c0404f862a83bb076c41883050ff6076413988c5041e07ac3a687430eaa266c32380770fba0c94300848b160a22fc1bf8881006a293407e809d03b904660ed8831060a1fec13988c5041e1d0c4cd81eb02322ea445f411984e623142f581db10620c143fd81eb041e1d343a187550d1619e432387410ce601dc3ee832503b20dfc4408035149a2eec07e809d013e077424586c50c0215642bc81e3023204f4133826b15f5078e437879f0c9218ac0b18afb16fa0a5c5c441dd878a22c406b884903c60772139c50b03b107ae0ec81eb072223120f5c1db106207ac42485c7090507ae37e85d703b620c418287fb041e1d0447f81eb10be28fc3a6864700ee1f7443781a308de027410641eb83b620c418287fb041e1d34323807703b21bf4237824f0396071c04e83c70512067c20e8415141901de0ed883103b207ac03b884883d7076c41883050ff61464462820f0e9a191c0ec830d018e0f1445880d701fa00d422d888083b3076c41883050ff6229c23188c5041e1d043a688ff0c8e33b40ec87dd0db6065c52f884903d607dc01a80fd0146035c13982a703e22a841af4273860a1fec01a8463118a083c3a586d310de1e7c31686c7071e249454841f7832e07ac23188c5041e21bc3cf827317460e9c25682e883d7118c462820f0e8223fc437879f00be232c1af81eb10bd07660ed8831060a1fec23188c5041e1d0c4cd88e90e9a19e43238741120202bc25189a9149a2d7407f80f9086e10ec4588881004a17141b5846b082e07641dc83b30aa20e1c45f8543164e07dc10c85b30a5217f409d41db83b61a2446285190fba0c7c1ec41db84ee226c28c87dd03b61fec159891d015a2a3c477885f0f3221220edc2770566189c46285190fba02b44a781db117d09de13b88a7016a14943fd8463118a083c3a68743127a19645118b550fba0714577452584ee229c159891d016a152213bcc9b0566148c2f187410e9a19cc49e827707b2231429287dd061a065c465835f10be0cac14f85eb1262243a292c0ad0a4909de0e9884f1a8a23142b582768a9323bc02a88488a6f11942548bbe8a5f24f44cd8cc086ff084420b837f0d9a3492292c8bf11de0af40d98849039a1bec17587fa8a2b146446244ff853a162227dc19315ce0d7a271c03317d1132e1438b48898f07ec0f987e283630a241e9416b861605ac0d842598a1e1ef211cc25904710ea621280a7086d00361d4800c87e30fc4006425f84be30d2262c72f001901d603a800c828f097c0a344c198b6003223ac25f159511be4e8800c88c3319c006445d991a0032128c251001911564bb800c885326d400644038cee00321e3c9a700190146028800c84930924006405d84be01721c6c58500190e2e12f8598849f093c00642c58b2e003213ac275001909e613c800c8513160400642878b2200320f0c58f0019071e0f0800c8373166c29d4163805e2d8202fc5d703f2178c3a088ff194a1d34345864712021be429d828500be087c2978b9b00521a1c1e382d71766058a02fc1f9194a071c0dc862d0d8e017c168854301ae0e2a02fc1b903f232940e3862d0512058c16b80d3077a0a6402f416385121adc36382a50a860e2c35e861102c60cda142c1f9006a0e7c3b68b371602071c1e38299052e18c465683f88147028c54e42738e9a191c3a086f901ae208c55d82a705520e3416286c7153e00a4316424b850a1a6447f85488397275c0064117865602642e7409b855a045c04f842901361bfc22a41bb84960032086c28705121cf205fc29d05661d0447f8a330e9a1a2c49e81f9080629fa048c2730019011607782a50e8223fc16b80cd042e02fc207819d049a011408687c4808b093418680c3099e110c08583a50122011205fc2a505921d0447f8b7b0e9a24f4487818d039606ec05f444d85321cd2219c4650826117a218c61d08261d14208c7a301ae1f4a1fdc29d07f606ec15a43fb853a0ad447781cb07f5001e0fc8c61039a1c9c49e86ad0d16001c53f440f80022092201c1cd000f001c01b427f84fe0196032869680af1ce402b8032817f15b405f43fb8ada2f221f5cd510c0e12144a783eb07ce1ec43df43eb8f7201fc3d586050ad6181c242858f001a0f9c3df86170b36240c3d28c9f0e510ea62cb83f10c0d01fe28783a900fd0f9e312850e85bb20a416e43d9931600321e6c63b06b5082e20b81090a0d080e101820a87870ee42358066876b1a8c52343a9868a30cc5ef83d30dde181a1d0c3450c32166c0234397931200321c8c2250c1a00321c0c58b00190df623b86628667189c417432798ca2cca16dc4a916650b2e2e9853e84a7105c12942418b3a09042b042c581ae30146734255895a0952161c4170a090a3635887630c25096e2ef8aa684b3276c070425584aa0e7469c425596ca0a6c3e7415b85ea13220abc15b02ae2322129c1890039091e152833113f5077e2a282d103be0b5a10ac37111d2))) (q (q (ReplayFast.packedGroup 6 0x15fc1528c5508fa178c3a0874309fa23a44cd83a917722e44341852a828f10b44098131917e0c143fd80f50a32172a086c197001903d600587bf05e61572074c00b0f7d02863de88af0dca217202bc0d50fca0bc440d404585ea0bcc3f0403b8f2e0d7a006c00d007618843ee403b8076189c006c00d0fa21f6c56084b10c0d00ee507874111fe00343e880e90f8e175c02287c100ae0cac19f83470c461f243cb82a505aa033401d8433082100ee12682f50075015e02287c101d21f1c2eb8a0f0e821be400687d102b6015c269844f08261f4c2088457014232a41f940a18422105c10081e50141015e5078741120200343e8854b0c3a1e5c2cd80710596015c3e98ca9042218d2022c0f5008a1f2207ac0f50fb616d43eb8a0f0e86266c19f835f17521e5c046c1bb1559011607a87db01d21f1c2eb8a0f0e8223fc00687cb054a02341f9853b03f2166c022843105ad023608680e90f8e283c3a088ff065607a451b828705120232086c0f50fb616d43eb8c1b141d03d600684e481d32fcc48b84130fa6175400687d11866113c3e783ab068a1e5c35d87cd07420fca06dc5290a4e07540e088e6811b036c3d8401f82da0012006c535001a1f6c310800d0fb61f74313801f0f8a023450787410df203a41ad835f05ca1e5c3e3854b0b5a134c209843116b61f4a074ca0f0e8223fc195833f0c460d143e4819f0f8e0a941b18a3705e21f0206dc44f0f9d007e00f87c9141e1d34323800d0fb6036c313862100061f7402a87a3067e1c3456b87c7016a05d420880f881b700343ed8621001a1f6c07a801f0f921f743e08131141e1d3449e800d0fb602a406d80ef1a12189c3e3870d02d5036e3ee87c10f92283c3a6893d0e8223fc3e587670f4603a43e3829d01b60ad463686b881d308fc176816e81b7174c29d81f90fee2b8c08683fb01b60cda00fca0f0e9a24f43a0890111fe00343ed8145055e10b43e5876709d20a7c48780e91626189c04e819d0c421f741aa87c7028e0b0c3e0801f0f99051e1e4815a803f174c0fc8a7507f500364a785d30fae003400f87c5028e000c3cc87a309fe06d40e983d8828f007c3e287d70e9e283c3a1899b0ec904c6507874111fe0cac19c8ae30f8d007e00687d70c0e18145ef83d90ad615fc3e78ae1028e0bc42f287c0801b0034507874313361d3449e87d70f821f24302856b03c214a46be81b714c61f12006c7c9085a05c43ee800d0f8e14ec1528a0f0b36007c3a0400d8f9204c461989170c0e003424287ce82e31f2421681010f8e0f64098c7d70262204c3e2829f0626289a098c1b7039a120c3e24129806a028c14240f586462bd4190886515ea0cfc310868881e30bc42144077850e0f4a013c01b164d002e03b88c50c4e01dc4628b87117e03c43fd820f0e9a1d0c49e899b001620c434481cd0a520af40c68575015a33aa005c00b00ee23145c380f10ff6083c3a188e90e9a1a2c3a0890111fe22fc0ba886f0f3e009c24580f5114e2e4c10a888103b21f745b98d59109222c41d8838481eb009c03b88c5170e03c43fd820f0e8622fc3628c0d0dfa071c1284027801601dc4628b8701e21fec107874b0da61d34323874111fe22fc0ba80270fba078c45386bb110200d40ed88b10252035c07a813301f504a60ba8b73109103d632381dd02f605dc345867910de1e7c06b80fb026204bc09480ab01ea15140b881c904fe0b420f1c00b00ee23145c380f10ff6083c3a188e9117e05d4437879f0946356410a8ba2804f002c03b88c5170e03c43fd820f0e9a191c3a188bf02ea21bc3cf86db14be212401388a703ee0dc410a8035093e266c4748b93014618da013c6db0d7614c401384fb060d03c6005817506be01dc462830510620154424829d0d120acc005832b0bc61d043a688ff127a0b54078854883bb027c37841db88ca2084267836b1671076618287fb0db6297c0fb884882e321bc34583050ff608842a2884905ca2cc203bc5190fba01dc4538463015e1fec182883102e222fc22a89c3063e2e7c24583b482e301dc45384630ff60c1441882b3001614643ee817b02fa05d4437805506be2124195829d0c0e122c255839d126a31543ca8a6b0a0101de00585190fba05f4285400b8016076c41883050ff601dc462846300ea229a03bc62700ed04661d881f90b19002e03b889b0016253c45f400b801619bc3a586a50a69002e0ec8575118a14643ee81db10620c143fd8bbb0016293408c809d0c821d240ee400b83b620c418287fb03b215d446285190fba01dc5dd8463114e15bc2bb81c90f3e2204005809d01f21bf406681a302e222c423387a10a3626e41b584410a3e164a0b8c5d504ce239c4dc400b91020c143fd8bbb08c6229c0e4886f03ba1d343a1874b13361c3c0b881e311621a2c0b1800b0a59099e06881eb813e03e2005c00b0ce21b0c24784d50819078e233844706d626e20b8c5d30baa14b4458836b144a05c20eec5e30e0e297a0ecc1db10620c143fd85e50a69046618287fb0392058c4378035149a2d2c07e809d07fa1c1c424407783b620c418287fb03d609cc462820f0e86266c03b869103b620c418287fb03b209cc462820f03d61d3408c885f04462124345864710de099a03bc273118a07742f385e903b620c418287fb00ee1f74107874d0c8e07640f5811910be) (ReplayFast.packedGroup 6 0x15ac24584950ba6128c057862107e21e5c24f85e314ce1d0c41f88e909de0b4421d8381192d127e31080af0ba614ec1af833f0fca0c7424f897889471a3c29d87aa8167079c17982f105ca16e42b185b70b360fbc2b5848b0a1e1ef44368b65108e120c3fc84a90826175c03885070002052405782d110fe178c3a6874311d2352405988bd0b5e0e0224fc8e90eaa14f211ac3ef0a8d079e08185630b6e0fbc287823503ce0a444294235846a214a24dc53b092b188403842358b36143c1ca83f10c42120a0f3c1e70469120e3fc853b108d079e0f3838b184111fe24280028087154c0f3804288e704341b1446f86920d1c03c414d8aaa0532021c5c1047610740214463846e190a103c36100c2067c0c582070d6a21421d7c34506c2018425a833d87e20fea187c19d06c50c1e1a2840c84af0fbc6a7414980020c3c18383d104ae31bc3758797067a1074208814900390c3e17982e50916143c18786210f7a211c42e88af015e1c0c3558ac4861f143c2c485db0c421ef442e86cb115d05261798479097212fc1f7850f060e0f442b186eb1a462b4c0a485c1075e0252183c3ef060e143c1e984870952104c231830e88db1884233ca67115d118e00280cb049e320c1c5445b93de24744d74455906e206441e884313fa1eaa228c577093601341b7865a889f074c05d8a59063e274a090c1211441113615a8606824b0bd40c78362801b0494006444b82123612223c465066e117a222c05102a5110e08485ba88671d3429787428863056c222434d869a1012214c00b02b6110a1e1c56704f100860108bbe873b00d45cc8a4c830b04840a8409389be024c0c28078832b065420984e0807f155420b8079085200fc1ce83c2885315541ce84ec88330a242df441587e210120d0c59b008e01c20a7c3f100f1049e09381a080bb049c02e4059824e0162006c14f0019054e0a9800c82a305440064185830a00320cac19500190a6e14d800c874f0e9c0064413895a00320c1c18300190146028800c8327064c006418f831e0032060c0c10019014e029800c8243048400641498292003208fc11f00190d5e307835680b7183c02d44118c1e13d2001c6170005103630d8002880b186400143fb8c3a000a1fcc47300050cd619a8002869f0d3c001435186a2000a1a4c34900050d1e1a3800287e713ac001433f867e000a1a2c34500050fc62d6800287af1694001407180e2000a1eac61500050d361a68002810b0c640424037839a00da1e0cca308a1013e1e0804e859f0b3c3a943cb8bc2208a0ecc2b303b10ec666785ee82b317841d8415787960fc2068c15902ad026e068809a87930a0422643c7856635221e2c3170c7d011e2ee8046844f175c113437f89320dfa1c9c39307090c162f9830484a711dc1294203868a080a1dcc2ab09f90ece05d865881b3178406c40e588ee03921d8c0d708310506126844a816f113c001406d80da0032052c0b7014a18aa09dc13b0282012c01643a185ca0d6a1cec40113090dfe057817d02810236046800281030204620421b836e086c605435587aa0f5c29542838d0a084428b828307a50cde2098002832318840b5c7850005052e05680b502d502f605684048153189c0c8842d06960abc45082c9042e143c45e80a90296259c17b40a98e9a24f43a0867311fe0a744348ad706be21641958623062e17ac487873d0e7e0bfc03d80a9017a05742a242ad8c4a188428788bc848b0fe42898631048a0ab4327430d86e2244a0aac15500190c1e17986e2860b15bc62142e98c7610742e142d188d6130c00e410385ca2dcc081835a856b12cc0064197832e0032142c50f10fd039e17580e685070eac50d41bb837600ea13fc83d107e35643d542778b8616fc0f6839484e7130c3d74267882e04242e14255913a035c41e4251815e02b44124247923a288a121c595036908564f78a2680c7018c415421384860914315411d933604720c4c1d50505038e0c4846d01c5083e48e81b28403072466241f7817623bc46b8a4683d312e423b85bf0b8607b412e41e5815e2b120f1c79709762e720f0c673048d0776057847e83b3178c05a8756838b05941e941a78ba624a20cbc12704a9031e063800c81b715d42ea85e30e9a1d0c323899b0eaa180424584a50d7605d413380da823b047453e41918c42000a0c6c4a9169105ee1f9800282ef069c00140f591ae1de2074c0bb0ef1030e0c8800c80eb237c006400b81860032001c0e902f605dc462800b117e1304001400b82f605dc22a88c4800701d445380f51062063400680bb00061fec373800a831b05dc10988c482f703d4418817b063e00340bb851482f703d441880030ff6071434e800a80eb05dc46280030ff6002c07a8831085a16d445f807502da1cea03ac17700ea23120bbc0f51062000c3fd868900160b2436c874d127a245464d4003800605c60ce8ab282df2544006400382de229c31388c501ea20c41598519001a02ec24c800310be0c54554416f8c4e1a54462416d863e05ae66d800c82b70c34006400b9092002c27b87be828f1ccc00641318176123207acb8701e9043e108820b0d5103d607480f50dbe229a07ac8bf01ea04c400681471092297c087815b1189043e182810f0ff5056e00587bf05e60c143fd81c910de1e7c37186070c0a2f7c42f848b0ad6)) (q (ReplayFast.packedGroup 6 0xa0e1e1809084ff0f5c2024267806a178c4de8afc84bb0d14202425796860afa12ac34506c1094e3c682eb0f7a2a3c2c18a9510b9092e02885cf178908fe0ad8465021a346c0aa4219836210a2100c035167a2d2a0f3c0c7086107965a182c683c711240d8c3ed02a9052627b88468287008c00e85bf090a10441ea40a58286148c01180a5029207b40ae82ed05d213220aec52303da143c0118aeb090505261cc815c8287143c0a4850f0f7a02942e987f90a46008c43f81ed0402178c452874d075612a40ad8143127a2d9405e882f05ca078c17483608287143c3de80a50ba61fe40e488470906166c0a1887f0bc626f41cf415d8a1e21fc0a4c0e9114a0eac2548b650a1e2d9a074c50f014a174c436879b0046122c074847708d6178c3de88af0e86144421088e90ff231d402f882f0237040c42340e9885a03a420b80a50a46008c0ae8149070e144408d869912022eb42df415d8aaa105c2e9891d023716fc28787f90b3615a42418103105e28e411f885c81d310b420b80a50a1e174c291848b032e046c2f187410e9a1d0c480893d11d203a441781430b360b2c1c3815d0292155424182e5075d057623b846b0f7a0794457414987d22b220a1c023082e16fa08dc197082e029428780230a22174c2f1874d127a03a441785bf0b36016c2418291052635ba052c50f0f36008c24580a5114a046c038825d0ba2065c0a1826710fd050e08e89788237143c05288a50a4621b43cd80230916046c2e8844310fe09fc1b885e30e8623a44cd84350876108c21281891479046e28780a5114a008c245844310fe0dc4071c261040e22ba052c50f075612a4696404585da1322011c257001e188401184a9090a143c4528045033a139a04bc621001d01160078621082612a42b5848b0a1e09fc1c0850f001e17442458017105e02ec18f8aa8804712a4007856b0916143c0118621002e09fc1c08045173d008e254800f0a1e1d6c007850f0ae6105c209800f0ad6122c0578023029a1704310850f0ff21e6c20b83990ba204242a885e3117a11b43a0874d0e86069c16889010c8e23a45c981bd02ea03fc21b821906d1008e00786210826121c2e8850f016620bc0118293051e0cec49e8a8f06222172011c00f091618842878413015e105c3cb82d108cd003e04b83f1001e02942428253082612a428780b3082e15ac2458023060e0b44071889d081e1e1c452883d0f660c8c4b2855704aa347c1e2824a81c7122c071879b115e211c41787bd001310840048c7481c7122c0a2882706ba1ea2052c0970b6e0f8c007409788fe095a011c797068e06c2007c3ef004615f41e9847f004615f41c083ef0a1e166c0598071008a003c04b82db081d025e2be83ef07a6174c24284a908260c1c41e853b0fde178c3a6893d0a9e05c44b2404598d620bc209831f0291003e03883f10166166c01182830afa0e041f7856b07a6174c523874112020d9c3a1875511d210b4245847d08260ecc1d4832509de1dcc5fa8601013a003c128836d0bd6179c3d480470a82206c315882713b207cc263804501c5008e1f7856b0916143c0f3827f012e22840118563016601c41e9882b148e104c1d987428047025c0f388a110f6143c245856b04fe081c45585d50bc61d0437c80231076134c0014023828a008c41540978a1e079c1f7814307a22b4c1448559014a0b4c10388770baa178c3a187550e961d04245887504c2299c2b5827f0c7a1be41bb800f040e21dc210877f10c2070400184d308a6025c31586330bd2197c33a860102ba0c6c08d414387de050c169c1e7014a21d4287848b0ad609fc0598283828a207a052c50f091615ac0f3827f0ad6122c14185e30e9a1d0c49e899b0eaa340c3be837106de103c3c3852903a6070c262847d090a104c1838323107a18042a785e701490a0e2e282b3081e0dc45eb427f90fe22f4452837118121d0c2f185c517ad09862ea842112e2178a11ac3370f05081e19b8002836312d419e87968293122c2548413114a02ec1da4101908e040442e414388fe0f4a09fc5d30bc61d043a188ff11d209fc0fc899d05a5010e2b5804282530a0c25483ef093606c200bc491002d01be2f288bc802f18842878023055e005c20784a902b601bc2ec83ef0ad61ef43cd886d18d622f443f8b650ff211840d385e30026156417881c10e821d343a186fb0ce619e44cd885d1326149c2f8836f005a04a463c833116d904a628782f10df6264c0db848b05ce081c04e832b027e098417d406f8ad618846358043917a17942304017804602cc287806f0702010c2ec848b0bc618843a0874d0e861ef43cd886d18d621fc47f89010c8e1a2c47484130cca02bc53387f9006a04a41ce8b5d01f6211c00b82e5184a2cc2021c2f1008501be01185d90ad6143c11a402383ce00040a481430046143c037856b020631e42ed82358c4205de45e8d4910fd01be1f7806f02ee0f4a0a4c0b3082e04242e04143973e08d417982e5092a079c05983ef0a1e170420384bb083a12e424f828906be11bc0a48c790bb618843de87f910fe050c5b28387124d127e1f7849b8a1e15941c54235816608d224ac0b305e208d62e084bb06c5079e2b2823481670fbc2b185470166079c17882e50ac6166c1f78495165e126c5a444958002104c05981e705e60bc417285b90b36) (ReplayFast.packedGroup 6 0x24e01e803f01261e940ce86c90fda1f82049c03f007a175c5d7403d807e04143fc8259033a00f4049835e81c70a44457409384b21244417833f10ba0c5439d403d807e1fe4248882f039a067416480ed114a0d7c0ce846f012601440cb803d06fa21fc1b88cc5066a038a01ec48b066e11ec4578095007a324c1304105820a12443d28367028a1e5c1a3807787f60db405b8076828b0d7c0a2846e820b082408287a5033a09340c2819b04aa0fec26f83d7031909560cd80b704fe2d220cdc3ab02c906160ce8349033611ba082c03f020a06141b44209820a09543f782090fc10956082825506be06743cb87b30f520fc41f083fb066e1ed212ac03f030b11bc0cf8185039a0c8c34e419b883a066c19b8142830b0d9c20e8397083206bc05b8b32820b04140c2868f08e50616086835f021a11bc1b38145883a0e5c20c8185035d041616480ed021a04143f787e10f4a05141af8093821a0cfc237834701260d8a082c10d06be0434164833f08de0d1c1b182f70126104c1d38367083a10641e9409380a2055422281050912024a022c345008900de5c8803682a30bcc23940ed821a06c4579815b021a093400583170852133c0a883a501d9047e19f811e846b0bb41a8421580e208dc2e0419b83361dea103c0710a3907de1c68b4883a3157c2d041358baa178c3a188e906e2295409a8260838b143c41741bf87ae081a03bc28900ed06462ea81a7169e0f02090c10b10fd038e24580e2821707341ff40ed89be042c19b80ec81530d3c20a403f85fe00fa04bc44b043d00fe15680a9007e013e1758255068a0bac5458796807f02a40908843012e013c1ae8511029a105c011856307e20e2c3cb803f07f2138204bc0a9009e14440a6841700460a2414383f10a0a0f4c3cb80b705a21aec368404f81520d7404b882b024222f40278323032223bc46a8743006607dc279823511410646054804f012e20ac04e80ad01761ee445082f512ce09341b084f108dd02a6027809710560acc3fa80a9068a064402287b9123a02f20c8c0971056048445e804f0fea02a41a280450f72116445081bf0422105c2068191016e0fc41eb879707a60eac0e241bf809e025c41580ad056621ec2f1874d0c8e1bd452641918b7e008c1448287030a1342054c843024222f404b882b009e064405487b883230acc48e85568153210c3fa8121117a025c41580a91142259c12683670322133c20e83868323008c2df847b0005013e15682ff009e0d140f3404f855a210c0c882ff012e20ac3dc829d024222f415b8321056621a43c9810d073a056c10a86bb10f60e7c42c85e30d3a1d043a681d1037e19cc49e82a3143e013c1ae873100660e8411ac23511550e8653c8389108a1c7a1aec23706b90e7e086833f06bd085604b882b053a048445e832104290e7604b882b0f720a7409088bd056e0c8415988a1123a2c4a0c8c2ff028e06421c3c46f0809064645080971056210c09088bd015206443fa42b7856e0bfe090862711790ade086835f021a0e1c42c82ff1142056c09088bd0c420ada18bc15b04330934005821885ff048445e809710560514310835f056f0cac09088bd012e20ac18b85eb053e11bc028844502aa044c04e82ff0d5e0ada1c3c10d024222f41af8621067d061605b83d282430f9c09088a1030a1812090c121070e210c1a282eb06b50e1e1c387b9012e20ac1ce82b3123a34221cec0970c0a20ac1ce831f16ad0e76302844d14050e1e0b5812082df07ec62f4121812e20ac15987f502421cb44f783870f72091c45085e30e9a24f405e816e848f0acc1234387812e20ac39689ef02420e1c27b8842870f025c34e882a830b2f8450141218c0a025c41582b30e5a05b44f7831f062621640c281b5053a210c0908a02830b025c415872d0626216418f860505661ee40c78a2b1086116c04e8a03056a061204bc097117a0f6404b88bd0a6a0ab430283870fea327c2904387812e22f43038605140612bc450848506a6210c29a88690f260d9c02f83fb0f7211bc1798d8a8287050c26743819b1611ba04bc0970f72189c24840978c42025a0d7c4e1004616fa04bc627035e0e041ac832b05e21fd41728843067e11bc42c82a514f222ac19b8367083a138404b85be8373170c2df81b902110e060d782e510860bc43fa862106d10db61af84b70b7d0da620283678b3614ec03841e7821a0d7a0d8c0c703ce056c22482110361047e046811f00f2064c1af42d78bae035c2f1890705ad0d7603885c1083a087a1a9c34507410d461b1819307990b060c98078835f0b040d7870082a70434270848902a5047e1a8811f06150cf640c87a901ae28ea196c32b08de0cfc1a2841d1036206427084cf054a0cdc126882714f21ea2188c19d00390b6e202822188de106c2df421f88de05ea10dc7f910da175c2f187410e9a1d2c47f89010c8e1a2c36982db006a034c0db81cd039e20bc1fe8221058e086c0be80c681a700d406780d301ae087c1a98d190a890b6e06b88af019a21b43cd887f02321e82169c7f90bc61d2c369874d0d16191c3a088ff18fa00bc1e780d7019a21b416681f907621b1c45787a1071e2a3443f42cb8812114215fc62b005a17d4426420d865a0cbc60183ba82c71d3434586470e8223fc0e48a3f0772058c106853918060cba148c3370819)))) (q (q (ReplayFast.packedGroup 6 0x1be3f4881f109601ba05bc12509ee1fa43f084ff03a60ffc0b68a268127074c24c844f0b9a268a003c079000d01064238041106501e6179838106b5010618c849d0dc1001e04980ef0082025401f8399000e2064013c3670392069c2b582da800f00fc0e485d3001e0c7c02780070eee01e2003c03f122a001c34c8901004d01060208093012a1f8401f884b0fc5025608282ed068a061c1b0400783a60a7448a80071a2a1a6434f88f311fe19042b787f7145e05841e440938082063c049800f007e025419984ff03a6174c0d385e3144e15d43a682650ff235dc4234095807e162404387e103920d9c0d3856b04420d7a043c03f03a6250c0d3404180820bd43c685550472276c1f885210b79020e62283710dee1bcc33c88f1164a149c135826906fd020621180870bea2d1a026c371093229f45eb87130e3a1c6c38b85c90846109433986931222296405c804d04260c0c17e8083025604540af81c104de0204122404d809a10241ef408384e204ac18140398c961c2401c84dd010613e203cc4330bc501de0d3856b03b101be3c6883680af0b140fb404f8176126463b834a807b00d406980fc801f143c007401d89821432007c01d009e003c423803d00ae13243de80e30bae035c03783fb06c20fc43cb406f89a60d840ba84b5097a178c3a0874d0df2191c4ff80f917de229202bc03d0e4a11ba022c7bd114a02bc436879b007e21fc0bb818911d900f60078847007e0074178882f008a079c425801d001e211c17882f50f7a01140f3882f0bae00f41074045801e007417a87bd05e220bc01f85d7067e015c107804480af16ac42e404586b211bc195800f003a0bc4417829d05ea1ef4028841d14f202544578231066e06fc0fa819516c9003e00e804f001e0d6c01f801d06ba003c17882f500ae0d7c08680450f2d015e1af879707e201da022c3f107f615d40d381d30f5220643b985d30bc61d0437c832509a60cdc41380d716b60cf4229840f0712172406d881e801f00fc00e833f08de067c007804500ae15d4192835d083a174c270848b0e6e30a202bc045001e11bc0cf801d068a0cfc1ae841d035e174c27083d70046170c02b872480cb035440d405780461444195803f042e0bc417a8057045a178c0ab85eb063a09d43a0823d07a619cc17e84a9054a1152022c00f08de067c20e81af09c206541eb83a707a5003e2378725068a0cdc4e283d508de067c00e8349067e00fc10b82f105ea01140328057063a10740a685bf0bc6050c23c800f0e9a0cb449e8d531629019601f801d05ea0bc41a2833707aa02dc237819f06920cfc0328589083a05342df87ed028611e4011832c80cb0144029847b074e0254115828307a5014e2448444808b0bd4178834507aa11bc0cf87ab0f521fb40a2403d83760c2200ec03f007a007402283070ff201944234045808a00f400e87f9007e21b43cd80ef09a60fe419b88af0baa178c3a6893d011a211c1a2805310ba28e441782e517f1014e00e803f008a00f43fc886d09a60cdc45780a50f36023442383450baa178c3a6893d016e0fe40e4834d044602a40bd83d7034220bc03c806f13722d9443f80bd00a615ac1b583f4811b17542f1874313362ee43a086f90392035c06c815908ae114c0f881f9084e2c1429681670af618e2022c01d008a0d4c41782b3068a00f40f385e30e9a24f40c681b2808b00f400e87f9007e211c0228065881a175c436832b067e11bc42e807b054a178c53c87410e8622bc47f899b0a720b540e78cc9019a111c4524045908e175c3fc886d09a60cdc45780d70bc61d043a688ff0df2191c46480d90656079c1af808d17d605d442e8bbb06e5007601e803f00ca15d4076801d0fc60d4c3f081d30089007601f801d0bae15d426983370fe204fc2f181230e821d0c3f286f913361d5418d85eb0d7a18043f7848b0a4e0dac1af84bd0881048e09f80b707f20e7c091830a827f0cdc3f8832b067e2b343f240ed80ca00fc07685750bca05ea076c57508de067c07685e5083a01c40d740ed868a0cdc4e28bae80cb00f403280ed003b00741fd83f100750076195833f068a11bc3f287e3033e107415284e1003a06bc01180710b8607b453c846b0fe103b6076835f016e1e5c25b83f10b7e106426540ed816e11bc1ea841d072e10645a44065807a03b4032840d016e0d7c3cb84b706d20fc42df8419050e2cba046c35f011a1e5a032c03f01de0cac19f846f033e08240a98065083a06140d7801d09c201c4245802302a2170c20781ed015e11ac09f4185883a02dc1ea839708322cba032c46f033e01ec19f806506ce10740d740658bae0cac2f187410e9a23fc37c868b199e061415285eb16d228fc0328b6f106a14e20a9c0510b120d9c20e85bf001e054a104c46f033e03bc1578af2831b100c01d418589a60cdc42a80d71191024e1a28a28808b0c846a2403d807a024c3f180450f49024e01e80930f5603b60768797020b0fc412e40ed868a0d7a049c03f0922024c076810482a30f5c3364105833a0d7a076c33f068a20cc40c83150575024e049835b05da1622049c3450b1100f601f803d01260964076810509920bcc425882e820b024c12c87f9007a00fc23780a506ce061420e82c3049a16fc43f88a50ad6089a076c19d0ff200fc0a8835f105e0cfc42e825f0e75) (q (ReplayFast.packedGroup 6 0xae407d82a10052239a024c82f0f7a19740e682170f36033402482e10572239c0798d20809320bc14f82e310ba0a2c3824015842e0b2417b8048801b21b43cd817f02f210fc588862c8007001c00880310ff2002c007803f001a1fe40138071042a081c037839907ca118400a841f12c6014c001400d905e1ef415985e300920bac423829d0e8223fc436874d127a0b8403b400b8022001c005818f001a063c1af400d88de01440aa89630019013e43989568063001c3f94011801e00fc0188037105e229403c87bd009e003c159803f0ff20044423833b007324f43238252802321b43cd8499053a24d4004817d01760acc2f18999036a1d343a1874b06e2070c49e864711d21c3c00880ff165604c401c4079905e01e4027c1cd009d01e641787f905ea1fe424c80bb0566178c4cc874306e229ec43f81b7101d01d63a68743127a191c4cd865d0c160ae45dd8a4f0542301a01bc00707b1006e05d8a7f1b0e2cd434c869f003623fc32088f1006d00c6003803f0062229441782b310da1e6c03a87bd00f207345248247036a0de403fc29f0ea20ca203cc82f114a1fe402482eb00f2009c103856b078d01e64178847053a22943de82b310da178c0da874103ae23fc03bc07706be060c0c980bc80ef0cac04c846e80eb03bc09287f9039a08d41a583ff108e21fc05f804180e2025a006c007067e0d242378051001900c600384c117be01d4303402780e2025c43f40158326087a003c535001e00fc003802700ee00c431380790f361ef4436801510ba0cfc1118369108d00560be85d30bc61d343238bbb0e8623a434585e50ade15dc3a081c913720be469d801500fe01041a282e505be080406681eb11cd01fe152816280f30d4c2c4862703f214ec0e485d30f361ef42f185e5043a1d042b788ff079201bc5b4885c806300fc03b8027000e00c400740638ff2012e1788c388063189c3fc804b108e00c4047885c80970bc431380948063018c18c85d3172e189c3fc82f110da1e6c0be82c90bc61d343a186470cf2266c0258001006215ac2bb856f00f221fc009807f0916123c040852d038209ac0c4802d013e04da040c79b06d6112404e80f90e56033c0d1857a80ff004c2b785770ba6178c3a68679063205f417780130ba6178c3a5870f0e9a19e43238741137205bc03f40318ba6178c3a5870f0e86266c3a686790c8e1d0447f874905e2189c436879b02fa069c29381b7038207541b5808110fe0b2c03f848b0892027407c80ff019e00c4049407f91fe0c640be858700fe18c42cd808300f6102c23780868103155411d8025185603fa025c5d30bc61d0447f8b690e961c3c3a188e90e9a19e43238319093202bc1bf80a70876012c0d381c10101018e0318cca812b0d145f140938c62020a047c33f1209021e52b83fa81070a94197850080ff240433982a50bbe0c142a0853f057e0e6c16680fc80f315542de85c307e208e401283ad074a2fb407f404986b601241b14077804e001c007803f0c0a15ac2f286050afe174c1a98607091615ac5ef807707d605f403c87e70ed61f8c5a4847d095e178c0d380010e9a1d0c3a581c103aa02bc6a180830c8e23a43878b2b01fe199404940798c0a0d4c2b582f1193e246c1ad846f068e023c0708233036e069a03bc6050afe2f7c30382b51692018e178891b06b601260c9846e804f001c007803f004e0ccc2e986270f7a178c3a6893d1afa21740d5806e804f174c01f8007001e012410b81c9010e1dcc40e87a90bc6018c4dc87410e9a1d0c2b585770ade2404323868b11d208140be8bbb004e206412e859b07ae15040f98015104a07f41934015893202bc1d48014804f07245ff8027103d012601f800700ee01fc3f085d30bc61d044808049068a0bac12e859b05b9012600785d3000e00fc03b807f0f52178c3a6867902fa206404a856b0092206c19f830b0c8a1824089840f04a2122c09c826d0ed101262bb856b0ba6178c3a5870f0e8623a43a686470e8223fc3f0817d103a2da4053882503fa01e42aa881f002601240e0816e814f05f424c8c451af202bc4c381dd01fe0de40b38038812b00fc007800700ee01fc40c85d30f52178c3a5870f0e86266c474874d0c8e05f440e87730a5207040ea8645081e094424c8c451af20ea424680ff1656024e316803880930a9418c874d0cf21d04339881d0ee631943018b33091615642c3802d057e04f4024820c80f316f4632807881030c643a188e90e9a19e43a08673129605f424c837f015e0ddc0ee813b150a0124120824480ff174c03f80ad01ea178a03fc07f10961eaa03bc077040901e61eb8b3280ef174c0e980790bc601dc3a6816d127a052c15e407980fe162403c831300de1eb203cc94301b901be19f80a906be10340b482c0809b1d04234825a800f01e4003800f007e0134199806f0392174c313887f069626e43a0874d12021a2c5ff814880df332c199878d024a212c639404d800e00fc026821703da021c04a88190bca0d9c2b585bc809b00fc00380ef001e02dc03780930fc21dcc40e81a50f1a206402686451049013615283190ba612641b8811d01021c84367804d0aee15bc04280a7017206243158213164a07ec6a04093807e001c05b884b012602543f140938f1a00fc0078007016e01bc049884b1a2620f205ec14f0809) (ReplayFast.packedGroup 6 0x6ec14a401f846e000423280210a6e007c230879080430eac2008508803f143c29b8b64802b143c41787bd108e000c2e8887f0bc61d0437c829d002a22bc06b8389008e29e43088456802b119427140138a1e01544238001009620bc0018417001a08442aa8511029a02b40118461050e0a2408784cf09a2016c0ba819f09860a3c4578067009e0edc02c822b012100060088000801f11940108bbf02ca100413b8796801b04340ad86ba800300fc003800d0a1e005400780a50ff2004c000801f021e21fc08d803f000617442f1874313362ee43a586d30e9a1a2c32387410df223fc1338299052e00d40e4886d0f3600f4069817501f6076c45780d1011a10fc0c084d709b204bc099816706de0d5432b401f801a001c0018013000200fc287800f0ff2072405285d1003e21fc0f681a7137215ac1b585bd1042166c02388ae803f0034003801300020054007850f0ff200fc052841704221aec2688797003e211c17283410f12001200fc4d3007e143c436879b0a7602342cd88af0b7e130c0214013807e001c287800f0ff2072400185d10bc61d0c4cd8013164a21fa009c013002a00fc003850f001e1fe400185d10bc61d0c5c9899b0e821be40e480a510da1e6c0068399082e0e4c08486a1115e134c210808d16b6064442380cd0ad60b9417482de8027001c287800f0ff20054436879b001a017c08d400f801a007c003850f000600340128001005221fc00a82f10df611cc4c9885d01de21b43cd803f0066004c0078847005a00c40c5879701d62682018c00d000e0bc4239850f00060d8431d8343068210740a180310822138400b83ab087a0ba402e822f05cd00c600183d108ea016c2df402d8a1e11943c180e70986067c395819b0a3e2d92007c5f10ba20a9419885e314f21d0447f8673001e27d4699884d0902033c2154029800e143c0018417029a1444094821108ea158c35d84d10c5e062c4108410804b001c006800305e21bec28784731326217400a8025005200b44238bfd08c500b601f887f06e202bc00185d10bc629740bb874104c60782014c2f10df6105c105814d0a2214cc1b080b3072a13840b98356804b001c001800d05e211cc00a80af0a1e1bec42e85f11326085c436879b0ba200fc0148847004a21fc009802d01ce18ec457806107120c3421c827b01360aac0ff402d807e0dc403d806b033e1074030832b0062149c016856f09a608a40424031800600fc389871b0ce6244428185cd189500b601f80030be21744293852d0ad615dc2b781c104c616fc016859b051a0bea012c2f108e602bc2888555040615ac030836100e626844cf81750daa033401281b70cd603da014c03f085a000c2f880ef0a1e174415283310bc629e43a088af0ebe32642668423008a105c0a680e908d6166c2a684d0802b001c006803f04b20674179801500020934062819b022200a405282c307060502014c0c511250056003850f04b200fc0b880a5058600fc43f83710ff2072400185d1137100463108002801f17c45a6400d8006001c006850f060100360018621001e00340038259007e0b640d5400f800618840038171007e02940ce850f0ff20b0c43f810b114a0934353400d800618840068205105d00360018621001a001c007810d042e143c2d4885d0b4e1bea007c00d000e030c10b803f0a1e0294161887f02160864452400d8a6a003400185d1007e001c28782590ff2003c02a8588801f0434287886d03a60a740da88a502b61aec43f85ab0bc626e442e874106ea0d7c47f8116801b001c28781250ff1001e3128003801e189c003800f007e000c01b800d002200541a98846802b00a400a817d00722294020809d04ad00a610b879b05ca211c2eb85e30e821d343a18647133600a40be8bbb00722294020809d013e0b4c018821b10ba03f419f8309058e00d411e81b70a5a14a41ed88e703e20a9c0d440418bae178c3a68647042e2c8c10d80f88073175c436879b0192350c43f83f7008100a617280288063175c2f1874111fe085c43682d304360dca014c847002b047c42e80150002031c0f24015854a175c2f1874b0da61d3434586470e82240447f874310da1e6c00a887f079604640204015972628fc1b88b41006a06f40518c41077a0dca008c007000600dc3de82f301bd0036001803700c5000e007803f002210b4018882f0f360acc001800d039a00540be80ad00ea178a00ac7bd105e073400a884705da1b8c42e8027853e125a00ac82f039a0a7400a8a27062a019419f817a802b0a743de81f9002a022451a804d115d005605f834a801b004401887f9000620bc003800f001a02b4013874d127a191c00a81b3036e0cfc05680ef0ff20d6c1af82eb108e3164457840d02d20fcc0938461011609e2013c01100620d2c4174015927a26bc01c8846801b004401887f902d61ef2005c69b0eb9000e01f8011006220bc1598007001e002c3de8003039a178c3a6893d0cba005402482e10052211c1a285e30e9a1a2c323802716962bec13e800d040100a641782b30bc60054014884680930a7c0364029905e1ef40e683450e9a1a2c323842d06a200a41af8175040100a641781cd0f7a069c15989b907b61d3449e865d0d16191c3a089010f3610cc024802901620ac41bd88e70d8207cc35f821d0a8206a414081d08053))) (q (q (ReplayFast.packedGroup 5 0x29ea009c00b04b2000c2e8800d007e178c3a6893d015e000424581c50c161b9c0d9856b0c120094423400d801609640578001001a004c28784170ff22914011846104e6119a009c00d038a143c3fc8417148a15ac287886d0f36002c12c8055108e0a7425084930006174401f85e304861d043a6874303ae070c49e899b1a12149c096842f0ca613342f6862a801b002c12c80af0006174401f800d050a003e1b889810bc500360058259015e000c2e8803f0002124c25081c5050a143c4fe83710bc61fe43cd886d02ee23b418a81350fb21d043a6874300aa15ac0db81d7038609d406a85c9084a1d7c32388e91336211c315863103762cac500870b0656136c309400b8922000c310803f001a071405d81cd001623b424582850e2a003c287884701ca22ba007c0ef000a00fc00d850f070a22ba005c03f01760734476800a801b000c310850f02e21fe2005c2c30509001600581470009002e0018621000a06741268013042e143c0cd800b0586105c254802316ca16fc015859b09ee120a005c00500160bb4187400b8002143c0098005001a00fc0e68847001e002c06a400f800a0674126819b0a1e004c10b803f06be173c20e84cf09520574696400d8dbe007a002c0030c4200340098001003e040c1c88847001e001420b80230371003e12c8001001a007c00c80030ba2004c2f187410ebe23fc0818217108e21742f8870313ea06b445780cd08ca003c167845f002e166c00a836c8033000c2e88013050a178c3a6868b0c8e00d400c80010206142c3cd886d108e008404e809f01560b1c4ae81b708ca2bec5a588af04fa07c406b863100d203f2010c0010206142c42380030ba2004c2f1874d0c8e00d410b8a9f115e003c00b81cb0e55006608681b0801b000c3108019001a000401f8013039a0084012802701a9009619c818c804309640098217055e0bdc018401984b2004c000834b00420a1400c809d015a056c086815500a218ec0f34019807e07343a6868b1696006449e82b9007e1d0c4cd81cd0a5a0d943a6868b0c8e000457d8b4b149a2d1413e875100d10086009825906961d3449e874111fe085c157800100060bdc018815b0b120434016823f004a0084457870310b900c61a5874d127a1bec0d9402d807e0734000809d0dce0ae4391829f0b3d00a6127872a804b08940f140218496055200fc82f044a2f845a98608800b003435d80050f2e067c0e38249012209d41438058802b000c0b9847b06ae0a4c2df40138006188428787f902e2143c000804b105e000c2e887bd00aa211c14e80130bc61d0447f8015003e22bc53c82d70e060cac0f7885d0076) (ReplayFast.packedGroup 4 0x191c3a088ff00160434000886d10ba00440e281e716e60cac2c4810101420ec41df8acd070a1b1c017838f124a0062008c03f039a000c2e88001172602d40da8247167601fa007c82f05e6030412b400980061884005810d0002004400185d1007e071428787f902e22b7c12c8589016a00240098017078e16c414280510f6d002605a850f0f36002400788af050a11ac20b8555099e0b4452540178002002c0b88259016a043456f835f0006174401f848b00260f1c1428417029a1444270829308c211c41ab40138a1e21b43cd856b07ba144443f837111da1f640e181d708461094253401180061884000800b00c60a6c00b400b8006002c006c0050a1e1d6a005c011007e004c10b800d0016000c2e8800104b202bc2f1874d0e86191c4748b9316762d7433d801b0732143c0818417108e2cac00e8461003e008c13988ae803f1d0447f83cb01ae0aa40ef401d8b8616fc084859b0905006e0058259015e00fc00980030ba2178c3a188e90cf61d343238b5d16761d2c3698b931336000400c8371006a2c9453e8c4b0746219c0de84250dd1006643f801d10fe1e3c5e9860880270044000800d0026007400bc78f0c1203c402b40138ff20034000807d00160014065400d8022002c00185d1007e0964057800d0bc61d0c00981c5039a)) (q (ReplayFast.packedGroup 2 0x41c66284cf11ee065a008c005007e002410b800b0922079c11a882f039a00442458197004600540f48311082e21fc1b8834b0dda23b2008c03f00120014248882f05860482002c00b000200fc00185d10bc61d0c4cd850f000a092c014845c800b00fc0048259000a000c2e885e30e961b4c3a18b930e9a) (ReplayFast.packedGroup 1 0x2da8007000600340018621001604340008009007e001428780110df6003c12585b1039a10743b0819910fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h28 h44 h52 h58 h60 h64 h66 h73 h88 h94 h96 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,(R u101 (R u71 Z1997 71) 101),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z340 7),Z4113,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R u37 Z2294 37),Z3500⟩,⟨Z573,Z1471,Z2468,Z3733⟩,⟨(R Z782 u32 32),Z1755,(R u120 Z2783 120),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z995 u28 28) u52 52),(R u57 Z2067 57),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z443,Z4134,Z443,Z443⟩,(R u57 Z1244 57),Z2347,Z3569⟩,⟨Z635,Z1518,(R u113 (R Z2537 u97 97) 113),Z3786⟩,⟨Z806,(R (R Z1843 u44 44) u52 52),(R Z2830 u56 56),Z3938⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,Z1027,(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2372,Z3632⟩,⟨Z678,(R u96 Z1584 96),(R (R Z2616 u49 49) u52 52),Z3858⟩,⟨Z871,(R u37 Z1883 37),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z3960⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4079,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1082,(R (R Z2220 u105 105) u123 123),Z3410⟩,⟨Z525,(R (R Z1391 u89 89) u123 123),Z2411,Z3674⟩,⟨(R u7 Z722 7),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z2722 u49 49),Z3881⟩,⟨Z895,(R u101 Z1932 101),(R u57 Z3015 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,Z2022,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),(R u101 Z2317 101),Z3512⟩,⟨Z593,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2476,Z3752⟩,⟨Z791,Z1773,(R u120 Z2791 120),Z3922⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,Z1005,(R u57 Z2080 57),Z3317⟩,⟨⟨Z450,Z4140,Z450,Z450⟩,(R u57 Z1251 57),Z2356,Z3577⟩,⟨Z653,(R Z1524 u32 32),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3801⟩,⟨(R Z833 u49 49),Z1860,(R u120 Z2837 120),Z3942⟩⟩,⟨⟨⟨Z261,Z4049,Z261,Z261⟩,Z1050,(R (R Z2168 u105 105) u122 122),Z3351⟩,⟨(R (R Z487 u66 66) u73 73),Z1341,Z2376,Z3645⟩,⟨Z687,(R u96 Z1589 96),(R u120 Z2674 120),Z3862⟩,⟨Z877,(R u101 Z1891 101),(R u57 Z2924 57),Z3964⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1094,Z2253,Z3432⟩,⟨(R Z540 u73 73),Z1423,Z2418,Z3696⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3898⟩,⟨Z908,(R u101 Z1936 101),(R u57 Z3111 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u120 Z2049 120),Z3231⟩,⟨⟨(R u71 Z367 71),Z4122,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2335,Z3531⟩,⟨Z598,(R (R Z1499 u89 89) u125 125),(R Z2486 u128 128),Z3763⟩,⟨Z797,Z1799,(R u120 Z2795 120),Z3926⟩⟩,⟨⟨⟨Z159,Z4033,Z159,Z159⟩,Z1016,Z2126,Z3322⟩,⟨⟨Z454,Z4146,Z454,Z454⟩,Z1294,Z2362,Z3591⟩,⟨Z664,Z1566,(R u113 Z2568 113),Z3821⟩,⟨(R u65 Z849 65),Z1865,Z2847,Z3950⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1056,(R Z2191 u44 44),Z3375⟩,⟨Z497,(R Z1362 u28 28),Z2381,Z3656⟩,⟨(R Z701 u94 94),Z1595,(R u120 Z2685 120),Z3868⟩,⟨Z881,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60),Z3971⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1101,Z2260,Z3439⟩,⟨Z547,(R u96 Z1431 96),Z2430,Z3710⟩,⟨(R u71 Z749 71),Z1726,Z2762,Z3902⟩,⟨Z919,(R u101 Z1940 101),(R u57 Z3118 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4017,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,Z2055,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4130,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1194,Z2342,Z3563⟩,⟨Z609,Z1508,(R u121 (R u113 Z2523 113) 121),Z3780⟩,⟨(R u96 Z801 96),Z1818,Z2804,Z3930⟩⟩,⟨⟨⟨Z164,Z4039,Z164,Z164⟩,(R Z1021 u88 88),(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨⟨Z458,Z4152,Z458,Z458⟩,(R (R Z1312 u28 28) u58 58),Z2368,Z3609⟩,⟨Z674,(R u96 Z1580 96),Z2586,Z3830⟩,⟨Z865,Z1870,(R u120 Z2888 120),Z3954⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4059,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1067,Z2196,Z3386⟩,⟨Z509,(R Z1366 u28 28),Z2401,Z3665⟩,⟨(R u7 Z713 7),(R u96 Z1638 96),Z2700,Z3876⟩,⟨Z887,(R u37 Z1910 37),(R u57 Z3010 57),Z3975⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4107,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1128 u88 88) u94 94),(R Z2273 u124 124),Z3458⟩,⟨(R (R Z569 u28 28) u44 44),Z1447,(R Z2457 u44 44),Z3716⟩,⟨Z765,Z1732,Z2773,Z3906⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),(R u64 Z3162 64),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1141 7),Z2299,Z3501⟩,⟨Z583,Z1472,Z2470,Z3739⟩,⟨(R u96 Z787 96),(R (R Z1761 u66 66) u97 97),Z2784,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z996 u28 28) u52 52),(R u57 Z2070 57),(R u64 Z3267 64)⟩,⟨⟨Z444,Z4135,Z444,Z444⟩,(R u57 Z1245 57),Z2348,Z3570⟩,⟨(R (R Z647 u69 69) u73 73),Z1519,Z2541,Z3789⟩,⟨Z811,(R (R Z1844 u44 44) u52 52),(R u120 Z2833 120),Z3939⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4044,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1028,(R Z2165 u105 105),Z3337⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2373,Z3633⟩,⟨Z680,(R u96 Z1585 96),(R (R Z2618 u49 49) u52 52),Z3859⟩,⟨Z873,(R u37 Z1885 37),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3961⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1083,(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨Z526,(R (R Z1393 u89 89) u123 123),Z2412,Z3675⟩,⟨(R u7 Z725 7),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R u101 Z2729 101),Z3882⟩,⟨Z899,(R u101 Z1933 101),(R u60 (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) 60),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,Z2029,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4119,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2329,Z3515⟩,⟨Z594,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2482 u128 128),Z3753⟩,⟨(R u96 Z794 96),Z1787,(R u120 Z2792 120),Z3923⟩⟩,⟨⟨⟨Z156,Z4028,Z156,Z156⟩,Z1010,Z2086,Z3318⟩,⟨⟨Z451,Z4141,Z451,Z451⟩,(R u57 Z1253 57),Z2358,Z3578⟩,⟨Z657,Z1553,(R (R Z2564 u49 49) u52 52),Z3805⟩,⟨(R u65 Z840 65),Z1861,(R u120 Z2839 120),Z3943⟩⟩,⟨⟨⟨Z264,Z4051,Z264,Z264⟩,Z1051,(R Z2169 u122 122),Z3352⟩,⟨(R (R Z488 u66 66) u73 73),Z1353,Z2377,Z3651⟩,⟨Z689,Z1590,(R u120 Z2679 120),Z3863⟩,⟨Z878,(R u101 Z1892 101),(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4093,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1095,Z2254,Z3433⟩,⟨(R Z541 u73 73),(R u96 Z1425 96),Z2420,Z3706⟩,⟨(R u71 Z742 71),Z1712,Z2753,Z3899⟩,⟨(R Z913 u66 66),(R u101 Z1937 101),(R u57 Z3112 57),Z3988⟩⟩⟩,⟨⟨⟨⟨Z61,Z4012,Z61,Z61⟩,Z966,(R u120 Z2051 120),Z3237⟩,⟨⟨(R u71 Z369 71),Z4123,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2336,Z3534⟩,⟨Z599,Z1505,(R Z2487 u128 128),Z3775⟩,⟨(R u96 Z798 96),(R Z1813 u97 97),Z2796,Z3927⟩⟩,⟨⟨⟨Z160,Z4034,Z160,Z160⟩,(R Z1017 u88 88),Z2135,Z3323⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R Z1309 u28 28),Z2365,Z3593⟩,⟨Z665,Z1571,Z2579,Z3823⟩,⟨(R u113 (R u65 Z853 65) 113),Z1866,Z2850,Z3951⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,Z1058,(R Z2193 u44 44),Z3382⟩,⟨Z499,(R Z1363 u28 28),Z2382,Z3658⟩,⟨(R Z702 u94 94),Z1597,(R u120 Z2686 120),Z3873⟩,⟨Z882,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u60 (R u57 Z3001 57) 60),Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4104,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1123 u88 88) u94 94),Z2262,Z3445⟩,⟨Z548,(R u96 Z1432 96),Z2432,Z3712⟩,⟨(R u71 Z751 71),Z1727,Z2770,Z3903⟩,⟨Z921,(R u101 Z1941 101),(R u57 Z3123 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u120 Z2056 120),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4131,Z410,Z410⟩,(R (R Z1206 u32 32) u56 56),Z2344,Z3564⟩,⟨(R Z620 u5 5),Z1509,(R u121 (R u113 Z2525 113) 121),Z3782⟩,⟨Z802,Z1822,Z2806,Z3935⟩⟩,⟨⟨⟨Z184,Z4040,Z184,Z184⟩,(R Z1022 u88 88),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,(R Z1313 u58 58),Z2369,Z3610⟩,⟨Z675,(R u96 Z1581 96),(R Z2593 u122 122),Z3833⟩,⟨Z866,(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128),Z3955⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4060,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1072 u69 69),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨Z512,(R Z1388 u89 89),Z2404,Z3666⟩,⟨(R u7 Z714 7),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R u37 Z2703 37),Z3877⟩,⟨Z891,(R u37 Z1911 37),(R u57 Z3012 57),Z3978⟩⟩,⟨⟨⟨Z334,Z4108,Z334,Z334⟩,Z1129,(R Z2275 u124 124),Z3469⟩,⟨(R (R Z570 u28 28) u44 44),Z1468,Z2462,Z3721⟩,⟨Z769,Z1734,(R Z2776 u56 56),Z3907⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),(R u64 Z3172 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4005,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z947,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4115,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),(R u101 Z2304 101),Z3505⟩,⟨Z588,Z1473,Z2472,Z3745⟩,⟨Z788,(R (R Z1763 u66 66) u97 97),Z2788,Z3920⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z998,(R u57 Z2074 57),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z446,Z4138,Z446,Z446⟩,(R u57 Z1248 57),Z2349,Z3572⟩,⟨(R (R Z651 u69 69) u73 73),Z1520,Z2560,Z3791⟩,⟨(R u1 Z814 1),Z1857,(R u120 Z2834 120),Z3940⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R (R Z2166 u105 105) u122 122),Z3338⟩,⟨⟨Z482,Z4167,Z482,Z482⟩,(R (R Z1338 u89 89) u122 122),Z2374,Z3635⟩,⟨Z682,(R u96 Z1586 96),(R Z2619 u52 52),Z3860⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3962⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1091,Z2250,Z3427⟩,⟨Z529,(R u96 Z1421 96),Z2414,Z3689⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2732 101) 113),Z3896⟩,⟨Z901,(R u101 Z1934 101),(R u57 Z3106 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R Z2034 u56 56),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4120,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),Z2330,Z3521⟩,⟨Z595,(R (R Z1497 u94 94) u125 125),(R Z2484 u128 128),Z3756⟩,⟨Z795,Z1788,(R u120 Z2793 120),Z3924⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,Z1011,Z2117,Z3319⟩,⟨⟨Z452,Z4142,Z452,Z452⟩,(R u57 Z1254 57),Z2359,Z3579⟩,⟨Z662,Z1564,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3816⟩,⟨(R u65 Z843 65),Z1862,(R u120 Z2841 120),Z3944⟩⟩,⟨⟨⟨Z267,Z4053,Z267,Z267⟩,Z1053,Z2170,Z3353⟩,⟨Z493,Z1358,Z2378,Z3652⟩,⟨Z691,Z1592,(R u120 Z2680 120),Z3864⟩,⟨Z879,(R u101 Z1895 101),(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1096,Z2256,Z3436⟩,⟨(R Z545 u73 73),(R u96 Z1426 96),Z2424,Z3707⟩,⟨(R u71 Z746 71),Z1723,Z2758,Z3900⟩,⟨(R Z915 u66 66),(R u101 Z1938 101),(R u57 Z3116 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R u120 Z2053 120),Z3257⟩,⟨⟨(R Z386 u88 88),Z4128,(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1177 u88 88),Z2339,Z3547⟩,⟨Z602,Z1506,(R u121 (R u113 Z2516 113) 121),Z3776⟩,⟨Z799,(R Z1814 u97 97),Z2797,Z3928⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R Z1018 u88 88),(R (R Z2138 u44 44) u58 58),Z3324⟩,⟨⟨Z456,Z4148,Z456,Z456⟩,(R (R Z1310 u28 28) u58 58),Z2366,Z3601⟩,⟨Z671,Z1572,Z2580,Z3824⟩,⟨(R u113 (R u65 Z856 65) 113),Z1867,Z2858,Z3952⟩⟩,⟨⟨⟨Z289,Z4057,Z289,Z289⟩,Z1060,(R Z2194 u44 44),Z3384⟩,⟨Z500,(R Z1364 u28 28),Z2383,Z3661⟩,⟨(R Z704 u94 94),Z1598,(R u120 Z2692 120),Z3874⟩,⟨Z883,(R u37 Z1906 37),(R u60 (R u57 Z3002 57) 60),Z3973⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4105,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1124 u88 88) u94 94),Z2264,Z3446⟩,⟨Z557,(R u96 Z1437 96),Z2434,Z3713⟩,⟨Z758,Z1728,Z2771,Z3904⟩,⟨Z922,Z1957,(R u57 Z3124 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z992 u28 28) u52 52),(R u120 Z2057 120),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z440,Z4132,Z440,Z440⟩,(R u57 Z1239 57),Z2345,Z3566⟩,⟨(R Z621 u5 5),Z1510,(R u121 (R u113 Z2529 113) 121),Z3783⟩,⟨(R u96 Z803 96),(R (R Z1839 u44 44) u52 52),Z2819,Z3936⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,Z1023,Z2156,Z3331⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,(R (R Z1314 u28 28) u58 58),Z2370,Z3613⟩,⟨Z676,(R u96 Z1582 96),Z2594,Z3835⟩,⟨Z868,(R u37 Z1879 37),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z3958⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4063,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1075 u69 69),(R Z2218 u105 105),Z3390⟩,⟨Z515,(R (R Z1389 u89 89) u123 123),Z2408,Z3668⟩,⟨(R u7 Z716 7),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u37 Z2710 37),Z3879⟩,⟨Z892,(R u37 Z1913 37),(R u57 Z3013 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4109,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),Z2276,Z3477⟩,⟨(R (R Z571 u28 28) u44 44),Z1469,Z2463,Z3722⟩,⟨Z771,Z1749,(R u120 Z2780 120),Z3908⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),(R u64 Z3173 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,Z2011,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4116,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),(R u101 Z2311 101),Z3508⟩,⟨Z592,(R (R Z1494 u89 89) u94 94),Z2474,Z3746⟩,⟨(R u96 Z790 96),Z1765,(R u120 Z2790 120),Z3921⟩⟩,⟨⟨⟨Z153,Z4026,Z153,Z153⟩,Z1000,(R u57 Z2076 57),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z447,Z4139,Z447,Z447⟩,(R u57 Z1250 57),Z2353,Z3574⟩,⟨Z652,(R Z1521 u32 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3792⟩,⟨(R u1 Z823 1),Z1858,(R u120 Z2836 120),Z3941⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R Z1046 u5 5),(R (R Z2167 u105 105) u122 122),Z3339⟩,⟨Z485,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2375,Z3644⟩,⟨Z685,(R u96 Z1588 96),(R Z2645 u123 123),Z3861⟩,⟨Z876,(R u101 Z1889 101),(R u57 Z2922 57),Z3963⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4089,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1092,Z2251,Z3430⟩,⟨Z538,Z1422,Z2415,Z3690⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3897⟩,⟨Z905,(R u101 Z1935 101),(R u57 Z3110 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R Z2035 u56 56),Z3211⟩,⟨⟨(R u71 Z365 71),Z4121,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2333,Z3524⟩,⟨Z597,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2485 u128 128),Z3762⟩,⟨(R u96 Z796 96),Z1791,(R u120 Z2794 120),Z3925⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,Z1012,Z2122,Z3321⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,Z1288,Z2361,Z3589⟩,⟨Z663,Z1565,(R (R Z2567 u52 52) u58 58),Z3818⟩,⟨(R u113 (R u65 Z847 65) 113),Z1864,Z2843,Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1054,Z2185,Z3372⟩,⟨Z496,Z1361,Z2380,Z3653⟩,⟨(R Z699 u94 94),Z1594,Z2683,Z3866⟩,⟨Z880,(R u101 Z1896 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3970⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4101,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1100,Z2258,Z3437⟩,⟨Z546,Z1428,Z2427,Z3708⟩,⟨(R u71 Z748 71),Z1724,Z2760,Z3901⟩,⟨Z917,(R u101 Z1939 101),(R u57 Z3117 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u120 Z2054 120),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4129,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1183,Z2341,Z3550⟩,⟨Z605,Z1507,(R u121 (R u113 Z2519 113) 121),Z3778⟩,⟨(R u96 Z800 96),(R Z1817 u97 97),Z2799,Z3929⟩⟩,⟨⟨⟨Z163,Z4038,Z163,Z163⟩,(R Z1019 u88 88),(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨⟨Z457,Z4151,Z457,Z457⟩,(R (R Z1311 u28 28) u58 58),Z2367,Z3608⟩,⟨Z673,(R Z1577 u32 32),Z2583,Z3825⟩,⟨Z864,Z1869,(R u120 Z2886 120),Z3953⟩⟩,⟨⟨⟨Z293,Z4058,Z293,Z293⟩,Z1064,(R Z2195 u44 44),Z3385⟩,⟨Z503,(R Z1365 u28 28),Z2394,Z3663⟩,⟨(R u7 Z710 7),Z1605,(R Z2697 u124 124),Z3875⟩,⟨Z884,(R u37 Z1908 37),(R u60 (R u57 Z3003 57) 60),Z3974⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4106,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1126 u88 88) u94 94),Z2267,Z3456⟩,⟨(R Z568 u44 44),(R Z1444 u124 124),Z2435,Z3715⟩,⟨Z759,Z1729,Z2772,Z3905⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z3158,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z994 u28 28) u52 52),Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z441,Z4133,Z441,Z441⟩,(R u57 Z1242 57),Z2346,Z3568⟩,⟨Z628,Z1517,(R u121 (R u113 Z2532 113) 121),Z3784⟩,⟨(R u96 Z804 96),(R (R Z1842 u44 44) u52 52),(R Z2829 u56 56),Z3937⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,Z1025,Z2161,Z3333⟩,⟨⟨Z462,Z4157,Z462,Z462⟩,(R (R Z1335 u89 89) u94 94),Z2371,Z3620⟩,⟨Z677,(R u96 Z1583 96),(R (R Z2615 u49 49) u52 52),Z3854⟩,⟨Z869,(R u37 Z1880 37),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R (R Z2219 u105 105) u123 123),Z3401⟩,⟨Z519,(R (R Z1390 u89 89) u123 123),Z2409,Z3672⟩,⟨(R u7 Z719 7),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R u37 Z2716 37),Z3880⟩,⟨Z894,Z1931,(R u57 Z3014 57),Z3980⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4112,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),(R u37 Z2278 37),Z3488⟩,⟨(R (R Z572 u28 28) u44 44),Z1470,Z2465,Z3724⟩,⟨Z776,Z1752,(R u120 Z2781 120),Z3915⟩,⟨Z938,(R u101 (R u71 Z1988 71) 101),(R u64 Z3174 64),Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
