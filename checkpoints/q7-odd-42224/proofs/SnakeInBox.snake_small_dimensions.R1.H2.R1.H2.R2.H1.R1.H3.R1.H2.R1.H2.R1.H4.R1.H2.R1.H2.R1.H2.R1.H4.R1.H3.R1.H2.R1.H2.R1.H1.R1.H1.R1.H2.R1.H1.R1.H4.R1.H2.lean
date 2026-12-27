import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2450866 : Store4 := (node (node (node (node (node (lf 155653) (lf 11437260579116744491030) (lf 1585320401457348640) (lf 3383707)) (node (lf 1140957193) (lf 1614019) (lf 139104127639781) (lf 117658213859356)) (node (lf 10805813403) (lf 647239) (lf 1007675) (lf 1695939)) (node (lf 56628540137507) (lf 136903762026697) (lf 3506487) (lf 56628540137507))) (node (node (lf 2483101701) (lf 12416639145) (lf 15504007331) (lf 12482723847)) (node (lf 1286291) (lf 125908377247941) (lf 7449927727) (lf 123156577386536)) (node (lf 14966579351) (lf 6107603027) (lf 1720442135784570974) (lf 116561655005256)) (node (lf 101716705222823) (lf 14832853147) (lf 3342663) (lf 101716705222823))) (node (node (lf 1630343) (lf 137451504222362) (lf 1108012517094375590) (lf 15301927012)) (node (lf 84023517546408279781031942) (lf 972891882211819716) (lf 1859795) (lf 126455380754476)) (node (lf 1335331) (lf 14832836821) (lf 3482023) (lf 16912449615)) (node (lf 1417261) (lf 105181121531399715726917660) (lf 3277149) (lf 1417261))) (node (node (lf 95118293082253) (lf 4228341807) (lf 8120999977) (lf 116558433779736)) (node (lf 10268893321) (lf 1925339) (lf 16577650871) (lf 12482797626)) (node (lf 11611185315) (lf 9076798002144061571222) (lf 3424537) (lf 138553498501216)) (node (lf 11745452199) (lf 8265136760400524181660) (lf 3424627) (lf 11745452199)))) (node (node (node (lf 1106053) (lf 11437512784544503480342) (lf 141302345490641) (lf 3506559)) (node (lf 9731940489) (lf 1613893) (lf 139104127590573) (lf 136349911810076)) (node (lf 14832345229) (lf 1695943) (lf 16846250171) (lf 14362894422)) (node (lf 100617059377319) (lf 123709622395033) (lf 3277117) (lf 100617059377319))) (node (node (lf 1155205) (lf 136901614297257) (lf 129757741859012) (lf 1597575)) (node (lf 1253509) (lf 8412670170696942895236) (lf 1007735) (lf 138549740404776)) (node (lf 6509830175) (lf 14698586323) (lf 1720439936224313406) (lf 126457259802696)) (node (lf 828759099802173576) (lf 14698569883) (lf 3342667) (lf 828759099802173576))) (node (node (lf 22541666230281) (lf 368669) (lf 8121016421) (lf 16912449543)) (node (lf 118209782161559) (lf 972891882211819656) (lf 8121147479) (lf 12214362166)) (node (lf 15235063971) (lf 12618104422856248672326) (lf 3162383) (lf 125358553464916)) (node (lf 130303739125901) (lf 139103053766869) (lf 3342687) (lf 130303739125901))) (node (node (lf 9961593105864873607174) (lf 105015911309487) (lf 598057) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 141303956299993) (lf 13893058618)) (node (lf 125905692598437) (lf 123709622509781) (lf 3195163) (lf 136354877866086)) (node (lf 16040452263) (lf 6510338079) (lf 3424633) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 101717107859607) (lf 8302034753247350751392) (lf 10469212167)) (node (lf 14027071633) (lf 55531042086981) (lf 1067481769849749676) (lf 102265856147496)) (node (lf 6375612447) (lf 6510223437) (lf 141304224768237) (lf 15302418532)) (node (lf 6715398561535624495238) (lf 8265118743802991411352) (lf 3473729) (lf 6715398561535624495238))) (node (node (lf 1105927) (lf 16711622809) (lf 129757741613220) (lf 1695879)) (node (lf 1745029) (lf 98531217785703672605851654) (lf 1007667) (lf 13087637548)) (node (lf 6509830173) (lf 1744981) (lf 17249009888) (lf 14362992726)) (node (lf 96218878664867) (lf 68725718605909) (lf 3539285) (lf 96218878664867))) (node (node (lf 110510650499205) (lf 1564735) (lf 843849) (lf 94568200896536)) (node (lf 7895918115861830975622) (lf 1695949) (lf 974903) (lf 13893025846)) (node (lf 1351717) (lf 119311441748167) (lf 3293455) (lf 123159664394326)) (node (lf 1062944631225090188) (lf 139103322218709) (lf 3490145) (lf 1062944631225090188))) (node (node (lf 1695889) (lf 105015844126878) (lf 16040943787) (lf 94568469331996)) (node (lf 102814874558611) (lf 14027432133) (lf 140754200477880) (lf 125356808634426)) (node (lf 11611185285) (lf 123709622509769) (lf 3522857) (lf 11611185285)) (node (lf 97318457376912) (lf 123710025195735) (lf 3187075) (lf 97318457376912)))) (node (node (node (lf 1597603) (lf 1107989974287310998) (lf 15504023779) (lf 11543085063)) (node (lf 1728659) (lf 112713432342661) (lf 7449960495) (lf 11274936360)) (node (lf 10671579287) (lf 123709085524113) (lf 140754468946140) (lf 16644595832)) (node (lf 22542605918217) (lf 104576584825608357357961242) (lf 3178821) (lf 22542605918217))) (node (node (lf 581639) (lf 94905178124557991190806554) (lf 127008828350631) (lf 14362402902)) (node (lf 30238650343447) (lf 8486466157489704943750) (lf 2023651) (lf 116559775957036)) (node (lf 6509830161) (lf 1531274456545771588) (lf 3285391) (lf 15302516836)) (node (lf 129205167038635) (lf 53332555702301) (lf 3490135) (lf 129205167038635))) (node (node (lf 6198790635083801870468) (lf 516143) (lf 6912811049) (lf 13087473688)) (node (lf 153933775577110) (lf 1794255) (lf 16712130775) (lf 125356540198966)) (node (lf 55528357437477) (lf 122609976631447) (lf 3277079) (lf 138552827412566)) (node (lf 11879702699) (lf 139103053717709) (lf 3375473) (lf 11879702699))) (node (node (lf 1695903) (lf 1597507) (lf 8389501035) (lf 13087506460)) (node (lf 981871590655615122) (lf 13758931085) (lf 2056315) (lf 13422362691)) (node (lf 1368103) (lf 136903762043033) (lf 3359031) (lf 1368103)) (node (lf 1515685) (lf 1843297) (lf 3416479) (lf 1515685))))) (node (node (node (node (lf 286725) (lf 11437512784544503578662) (lf 1585320401457250336) (lf 3408255)) (node (lf 5435957261) (lf 1630403) (lf 130307900350637) (lf 123155772080156)) (node (lf 10537361549) (lf 778319) (lf 16980599019) (lf 14227767363)) (node (lf 56628540203047) (lf 119311307448473) (lf 3522871) (lf 56628540203047))) (node (node (lf 4630585349) (lf 12416639129) (lf 15772442787) (lf 12483354682)) (node (lf 1745043) (lf 125908377182341) (lf 131407344681134) (lf 125355600674856)) (node (lf 14966841503) (lf 5704933395) (lf 1720442135784570942) (lf 117661166649416)) (node (lf 828759099802173604) (lf 14967070931) (lf 3195211) (lf 828759099802173604))) (node (node (lf 1122313) (lf 483373) (lf 1108016365720617126) (lf 15436144742)) (node (lf 100615582834835) (lf 7969930299079227113608) (lf 137455464104146) (lf 136350985551916)) (node (lf 2885984291) (lf 14832804037) (lf 3547567) (lf 16913129596)) (node (lf 11068532857727317475340) (lf 123709890978005) (lf 3211615) (lf 11068532857727317475340))) (node (node (lf 112711552966797) (lf 4228341791) (lf 6778593321) (lf 117657945423896)) (node (lf 14563877015) (lf 1053962173398220994) (lf 1117028512710705334) (lf 13087752250)) (node (lf 125905692565667) (lf 9076770979996205891734) (lf 3473689) (lf 126459138850916)) (node (lf 12819226795) (lf 1826911) (lf 3252619) (lf 12819226795)))) (node (node (node (lf 1204357) (lf 93696104730988573316399126) (lf 141302345490593) (lf 3539327)) (node (lf 11879456905) (lf 46734412161093) (lf 130307497500845) (lf 138548935098396)) (node (lf 990879889489084556) (lf 1827023) (lf 16846119099) (lf 15033172035)) (node (lf 127005875314855) (lf 136904298930329) (lf 3375425) (lf 127005875314855))) (node (node (lf 1351813) (lf 136901614297241) (lf 129757741858980) (lf 13422878792)) (node (lf 1745049) (lf 8412670172895966150788) (lf 974931) (lf 100067101294636)) (node (lf 18143888220177) (lf 14698602707) (lf 141304224751841) (lf 136352864600136)) (node (lf 828759099802157192) (lf 9224371956933029675162) (lf 3375445) (lf 828759099802157192))) (node (node (lf 40133852274697) (lf 1024045) (lf 6913040457) (lf 16912539772)) (node (lf 118209782145171) (lf 972891882211803272) (lf 8121147447) (lf 13087719478)) (node (lf 11476983971) (lf 12618104422856248672278) (lf 3211535) (lf 126458065109076)) (node (lf 130303739076749) (lf 121510733455517) (lf 3375457) (lf 130303739076749))) (node (node (lf 1187975) (lf 105015911309471) (lf 8120770601) (lf 136349643374616)) (node (lf 1269787) (lf 6241755205) (lf 141303956299961) (lf 116560715481146)) (node (lf 11342749829) (lf 119311441764553) (lf 3522845) (lf 138553901154406)) (node (lf 16040583343) (lf 6376087639) (lf 3449251) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 105015642742935) (lf 9445746397716005126304) (lf 10470088732)) (node (lf 14027202705) (lf 97926681079912863791333380) (lf 1135037413930401964) (lf 11274838056)) (node (lf 4228112407) (lf 6510223433) (lf 141304224653533) (lf 15435874371)) (node (lf 8486285992611741450374) (lf 1794139) (lf 3506497) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 136901614182553) (lf 1892455) (lf 14227767303)) (node (lf 954848893111255172) (lf 127008023060679) (lf 679987) (lf 109962706092076)) (node (lf 2214797329) (lf 1531274456545771588) (lf 3195139) (lf 15033172047)) (node (lf 102816082665643) (lf 53332555767885) (lf 3359063) (lf 102816082665643))) (node (node (lf 92919001325701) (lf 4228341815) (lf 843817) (lf 100065759117336)) (node (lf 1253401) (lf 1679555) (lf 7986798647) (lf 116560447045686)) (node (lf 24741763391523) (lf 122610110881943) (lf 3326223) (lf 125358687682646)) (node (lf 1062946280693858444) (lf 139103322218701) (lf 3514795) (lf 1062946280693858444))) (node (node (lf 1302663) (lf 105015575691422) (lf 15772442795) (lf 100066027552796)) (node (lf 120409073885339) (lf 15906513101) (lf 1153058410315055288) (lf 126456320278586)) (node (lf 15369347237) (lf 136904298930391) (lf 3309867) (lf 15369347237)) (node (lf 3959873587) (lf 123710025195679) (lf 3219847) (lf 3959873587)))) (node (node (node (lf 873787397950718084) (lf 1107986675685179542) (lf 15772459235) (lf 11543830572)) (node (lf 10403111059) (lf 125908377215173) (lf 909415) (lf 13892911144)) (node (lf 12819095707) (lf 1008921229322190992) (lf 139105000063196) (lf 16912449603)) (node (lf 2751782949) (lf 14967087323) (lf 3227973) (lf 2751782949))) (node (node (lf 1122439) (lf 104466155389082) (lf 1108016365720846534) (lf 15033171975)) (node (lf 47830836387863) (lf 1646665) (lf 2023635) (lf 117659287601196)) (node (lf 123705863954589) (lf 186923151433796) (lf 3350935) (lf 15436734566)) (node (lf 129205167022243) (lf 68725987057693) (lf 3539287) (lf 129205167022243))) (node (node (lf 7379382255801213173892) (lf 516127) (lf 991333) (lf 109961363914776)) (node (lf 153933305790472) (lf 1925327) (lf 16712130743) (lf 126456051843126)) (node (lf 95119098552483) (lf 122609976533143) (lf 3326231) (lf 125359358771296)) (node (lf 11879702695) (lf 121510330736797) (lf 3457393) (lf 11879702695))) (node (node (lf 1695919) (lf 565315) (lf 7315742765) (lf 109961632350236)) (node (lf 981886983952621714) (lf 15906611405) (lf 1024123) (lf 13423370312)) (node (lf 30239321546787) (lf 123709622493385) (lf 3408183) (lf 30239321546787)) (node (lf 1507492) (lf 53332690051153) (lf 3441021) (lf 1507492))))) (node (node (node (node (lf 286739) (lf 11437512784544503578646) (lf 1585320401323032608) (lf 3441023)) (node (lf 2214731785) (lf 1728707) (lf 139104127639725) (lf 125354795368476)) (node (lf 14832345243) (lf 909391) (lf 16980599003) (lf 14228676692)) (node (lf 100616656707747) (lf 136903762026649) (lf 3391803) (lf 100616656707747))) (node (node (lf 1122437) (lf 16711622839) (lf 8634112179769926238370) (lf 1597447)) (node (lf 10537345157) (lf 7822338331541218279556) (lf 909393) (lf 126455112319016)) (node (lf 1318945) (lf 6107619411) (lf 1720442135784439870) (lf 123158724870216)) (node (lf 792726454291169416) (lf 16846151899) (lf 3244363) (lf 792726454291169416))) (node (node (lf 22541666164741) (lf 483357) (lf 9076870067985174806694) (lf 16643981319)) (node (lf 118207768879251) (lf 936859236700815496) (lf 2023543) (lf 138550008840236)) (node (lf 11208532131) (lf 990910679573217476) (lf 3178765) (lf 117661971955796)) (node (lf 130304007577771) (lf 139103322218715) (lf 3277151) (lf 130304007577771))) (node (node (lf 918820095555379332) (lf 4228309039) (lf 991305) (lf 123155503644696)) (node (lf 119307280507017) (lf 1679437) (lf 2039929) (lf 109963645616186)) (node (lf 15369281699) (lf 9076798002144061472918) (lf 3490073) (lf 136354743648356)) (node (lf 16040452267) (lf 6510338139) (lf 3375481) (lf 16040452267)))) (node (node (node (lf 1335429) (lf 105015777091751) (lf 141302345474265) (lf 10200743943)) (node (lf 14026940553) (lf 55531042054213) (lf 139104127393965) (lf 94569274638376)) (node (lf 2214846487) (lf 1958095) (lf 2072701) (lf 15033983072)) (node (lf 127005875298467) (lf 136903761928345) (lf 3408193) (lf 127005875298467))) (node (node (lf 1613957) (lf 12416524441) (lf 125909249589412) (lf 1695751)) (node (lf 1286277) (lf 1630279) (lf 974899) (lf 102266124582956)) (node (lf 2214830105) (lf 14430134419) (lf 17249042680) (lf 138551887888456)) (node (lf 1400875) (lf 1810525) (lf 3391829) (lf 1400875))) (node (node (lf 40134926082057) (lf 1024029) (lf 6913040425) (lf 85772107743256)) (node (lf 118209782210711) (lf 745549) (lf 974951) (lf 109963377180726)) (node (lf 15235113123) (lf 12618104419007622332438) (lf 3244303) (lf 136353669906516)) (node (lf 792728653582860428) (lf 139103053766813) (lf 3408225) (lf 792728653582860428))) (node (node (lf 1302673) (lf 105015844192430) (lf 16040960235) (lf 138548666662936)) (node (lf 10404224882845128286226) (lf 7315497029) (lf 141303956054201) (lf 117660227125306)) (node (lf 15369314469) (lf 136903762043093) (lf 3424553) (lf 138555109113976)) (node (lf 97318524526761) (lf 6376054815) (lf 3506553) (lf 97318524526761)))) (node (node (node (lf 1335443) (lf 855785096552431766) (lf 1859683) (lf 11274616839)) (node (lf 1237139) (lf 117111747322053) (lf 1957999) (lf 13087604776)) (node (lf 6375596055) (lf 53331750363153) (lf 1153060609606910172) (lf 15436636262)) (node (lf 8486322024707362447494) (lf 6376104027) (lf 3522881) (lf 8486322024707362447494))) (node (node (lf 188423) (lf 1116994424628641944) (lf 6912794663) (lf 14228185172)) (node (lf 1237015) (lf 7896134315035445444742) (lf 13651140118577370775602) (lf 11543371820)) (node (lf 53328528744465) (lf 186923151433810) (lf 3227907) (lf 15034081376)) (node (lf 102815948431523) (lf 68725987057749) (lf 3408215) (lf 102815948431523))) (node (node (lf 92919001391241) (lf 516155) (lf 8121016393) (lf 102264782405656)) (node (lf 18143619768329) (lf 1794253) (lf 7986667575) (lf 117659958689846)) (node (lf 55528088969251) (lf 119311441649815) (lf 3211543) (lf 126458199326806)) (node (lf 7449468967) (lf 123709890863261) (lf 3539297) (lf 7449468967))) (node (node (lf 1433735) (lf 516129) (lf 9224444023324234498218) (lf 102265050841116)) (node (lf 120409073901723) (lf 14832738501) (lf 136905708208312) (lf 136351925076026)) (node (lf 15369281669) (lf 136903762043081) (lf 3391789) (lf 15369281669)) (node (lf 3691405347) (lf 123710025162911) (lf 3375485) (lf 3691405347)))) (node (node (node (lf 1089541) (lf 9076653869361651826838) (lf 15369789603) (lf 12214255623)) (node (lf 14161240211) (lf 117111478853765) (lf 909359) (lf 116559507521576)) (node (lf 14966579355) (lf 1728595) (lf 140754468831452) (lf 16913031292)) (node (lf 1333088032240467976) (lf 14832853203) (lf 3211591) (lf 1333088032240467976))) (node (node (lf 1237127) (lf 137451705688234) (lf 1108016365720846502) (lf 15033491552)) (node (lf 47832447000599) (lf 114912455614661) (lf 2056419) (lf 123156845821996)) (node (lf 123705863938201) (lf 119311307530437) (lf 3416479) (lf 16643981391)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 3359067) (lf 1053937981860438178))) (node (node (lf 9887797112474236461060) (lf 34638576148511) (lf 827465) (lf 10201194520)) (node (lf 1261025489527685128) (lf 1794243) (lf 16577781975) (lf 136351656640566)) (node (lf 11342749859) (lf 9076798002144061571270) (lf 3375385) (lf 126458870415456)) (node (lf 12819243183) (lf 139103053717661) (lf 3482023) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 581699) (lf 68726792478821) (lf 13892812828)) (node (lf 1286173) (lf 15906480269) (lf 1007723) (lf 1695811)) (node (lf 30239724216359) (lf 136904298930389) (lf 3424567) (lf 30239724216359)) (node (lf 1499191) (lf 53332690051105) (lf 3506557) (lf 1499191))))) (node (node (node (node (lf 9518817198302440767492) (lf 11437512780695877238806) (lf 141302345490653) (lf 3473791)) (node (lf 5435957257) (lf 1859779) (lf 139104127590605) (lf 126454307012636)) (node (lf 10805813389) (lf 1712335) (lf 16980598971) (lf 14362001475)) (node (lf 127004935774371) (lf 136904298930377) (lf 3195197) (lf 127004935774371))) (node (node (lf 13221568645) (lf 101717107875993) (lf 1876069) (lf 1105987)) (node (lf 1286297) (lf 8412634141899923931268) (lf 202317522370640) (lf 136350717116456)) (node (lf 2214846489) (lf 14430150867) (lf 1720442135247568958) (lf 125357748158536)) (node (lf 828755251310133384) (lf 14967070875) (lf 3260747) (lf 828755251310133384))) (node (node (lf 40133852209157) (lf 1024059) (lf 843877) (lf 16644104312)) (node (lf 100615985504407) (lf 972888033719779464) (lf 991351) (lf 102266795671606)) (node (lf 11476967587) (lf 1761367) (lf 3195149) (lf 123159530176596)) (node (lf 130303739125925) (lf 123709890977949) (lf 3318163) (lf 130303739125925))) (node (node (lf 918828891648401540) (lf 4228309023) (lf 991273) (lf 125354526933016)) (node (lf 14564139161) (lf 5436448837) (lf 25233924214) (lf 12482895930)) (node (lf 11611218085) (lf 9076798001593970114710) (lf 3522841) (lf 138553766936676)) (node (lf 12819226791) (lf 6510338135) (lf 3408249) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 135802505339063) (lf 141302345441441) (lf 10201653272)) (node (lf 11879587985) (lf 46734143692805) (lf 1135037413930598604) (lf 100066832859176)) (node (lf 4228128799) (lf 1712209) (lf 1711436586065690716) (lf 15301640259)) (node (lf 127005875364007) (lf 9150593986187843240136) (lf 3440961) (lf 127005875364007))) (node (node (lf 13221798021) (lf 16711622825) (lf 1062975421309026468) (lf 1105999)) (node (lf 1745053) (lf 56630687899719) (lf 1007699) (lf 11543273516)) (node (lf 53328528777241) (lf 8043744303020015894674) (lf 17249042656) (lf 14228774996)) (node (lf 10994736874783114616866) (lf 53332555817045) (lf 3424597) (lf 10994736874783114616866))) (node (node (lf 92918464454789) (lf 1423205655862673436) (lf 991335) (lf 92369177608216)) (node (lf 6715326495144419672198) (lf 12175328519692063703106) (lf 974935) (lf 12214460470)) (node (lf 1017906985415508131) (lf 12618104422856248573974) (lf 3260687) (lf 138552693194836)) (node (lf 1062946280693907620) (lf 123709890928845) (lf 3440993) (lf 1062946280693907620))) (node (node (lf 1433745) (lf 105015844192414) (lf 15906726059) (lf 92369446043676)) (node (lf 102815008792731) (lf 5167947789) (lf 140754200477912) (lf 123157785346106)) (node (lf 125905424130181) (lf 119311441764505) (lf 3457321) (lf 125905424130181)) (node (lf 97318390276241) (lf 105784551419033653416149022) (lf 3539321) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 1107989974287311014) (lf 6913040483) (lf 11275395112)) (node (lf 1269907) (lf 125907840344261) (lf 909419) (lf 109962437656616)) (node (lf 12819112095) (lf 6510223377) (lf 140754468946156) (lf 16643981379)) (node (lf 1384489) (lf 6376087579) (lf 3547567) (lf 1384489))) (node (node (lf 319495) (lf 1531963) (lf 61029808136231) (lf 14362001415)) (node (lf 30238247673875) (lf 8486430125394151096454) (lf 2056439) (lf 13892943916)) (node (lf 6509830169) (lf 186922681647172) (lf 3252619) (lf 15301640271)) (node (lf 129204227498147) (lf 53332555767837) (lf 3424599) (lf 129204227498147))) (node (node (lf 110512261243017) (lf 516151) (lf 8121016361) (lf 10201096216)) (node (lf 1261025489527685128) (lf 1925325) (lf 16712130791) (lf 123157516910646)) (node (lf 24741763391493) (lf 122609976631495) (lf 3227927) (lf 136353804124246)) (node (lf 7449600047) (lf 139103322218653) (lf 3285391) (lf 7449600047))) (node (node (lf 1433759) (lf 21475344416) (lf 1941613) (lf 10469531676)) (node (lf 120409073868947) (lf 15906480325) (lf 140754200232120) (lf 138550948364346)) (node (lf 8412490009117514285188) (lf 119311441666201) (lf 3522861) (lf 8412490009117514285188)) (node (lf 3691405331) (lf 1008928926708908190) (lf 3391869) (lf 3691405331)))) (node (node (node (lf 872488965) (lf 1107989974220062870) (lf 15772475619) (lf 12214919222)) (node (lf 1253523) (lf 125907571875973) (lf 7449960495) (lf 117659019165736)) (node (lf 12819095703) (lf 5839167571) (lf 7986733119) (lf 13893173320)) (node (lf 101716168335525) (lf 16846135515) (lf 3227975) (lf 101716168335525))) (node (node (lf 1368199) (lf 137451705688218) (lf 1071983720075411622) (lf 15301640199)) (node (lf 84023517438318590189256710) (lf 119310502125765) (lf 2056403) (lf 125355869110316)) (node (lf 123705863938193) (lf 14295916741) (lf 3449251) (lf 16644694136)) (node (lf 1053944579064422562) (lf 51132995575837) (lf 3178845) (lf 1053944579064422562))) (node (node (lf 9887797121270329483268) (lf 4228341815) (lf 827433) (lf 13892780056)) (node (lf 153933775577096) (lf 1925315) (lf 16577781943) (lf 138550679928886)) (node (lf 125905424130211) (lf 8191327264458147414166) (lf 3408153) (lf 136354475212896)) (node (lf 16040468655) (lf 139103053652125) (lf 3359091) (lf 16040468655))) (node (node (lf 1187857) (lf 680003) (lf 8389501005) (lf 116558702215196)) (node (lf 10478164982626875817996) (lf 663631) (lf 1007707) (lf 1597519)) (node (lf 56628540153895) (lf 123709622493337) (lf 3473719) (lf 56628540153895)) (node (lf 34638307680279) (lf 1585320401457348688) (lf 3359103) (lf 34638307680279))))))
set_option maxRecDepth 524288 in
private def p2450866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1524034454d8a9a01a23cdc2210f3520661138818909300d444347f3861a2122178c7f305e114561438514908f137442347ed86521fb242cc28110b1216e1ba885a90bf121442f483d83e620f23e3c0570f8d0a4e13d829287df0c0c1f742b180720ac2060c035018102fe01a80be911f136c44747fd85061ff2152c2810549016601d805880b700ec02d431b860e0c6a068c03d01a1033e01e80ce832b00fc0ca4193807e064a0c8c03f03210fde18583f6865f0a1419742a785020a9a154c2810551128e18684a2884b0a1c21242b985060ae215ac28305690ade14182b690af041442b4529861614a23d1c03d0f45212e1b387308fdf1bcc22a86e48f771374159843a8aab0c7c05e834a8a9f153c0344007800e212c2aa45c385661bb2167c2cf0f76170a299c533000d14f61da853c811f023c3f748b789f6131c29ec53d0a1d177e30085de916b06d411e426f8a1208f2136c26f00ee09b2459c7a90bc922c627080cd043122be01e803f0429227e374889e915b14240dc823c87d70fb41f587bc86cb1254222435f86be12ec1b245d789ba0acc1b2454f8bae153a1cfc39f074208fa455c6ef07ce1bb2155c281055516de18f85b709cd0316062836091530c7c19a48a7861a0c2422148198432085c0638818873b0e741cd835c914b12ac19a48a3863e0d32450c4190875227e311807c913b02d41f183609137056c0da81cc913306d40a747d589f614922cdc5e30b3516de3ea83328a7f14fc2db489786c60d9419583f68b5316a41674895845e13d2449c52f09e522460bc821e911f089410c47ed87920eaa2fbc21b0432079c3f6453d8a7a17da446c4c10889222e1c68057058d13de1c384f6911312bc19a4887817202dc29b488589660cd2441c37309e522060c287b88acf02f426a82048ac317ac2b045438a86159a2a5c54b00d115be03181d08a8315042b7487f8316085a43ec7d5066921ee25e842a8adb17ac2b648798f6a101243bc31308091f6e065821a8b4b169416745ad8fb621b22b1c56f0bba158a2afc55f0b59214e28184bd096e214a43ac38d09e921ce09b80d890e30edc436486f851a1f82436c28d067521ae097886490d312dc433c38709dd219602680de8b4f0a842174539859e14e42d3486380c6074a430c4bf052a0dac1a247838bda15962e985648a2b12f420d87830a291e1e3c3856090bf06e40e8485d88321374159844090b7135c42344d389a605fc1014859867e0a922d9c6010b65215e04b83a101f1215620c87fa90a710ec22081e9094521461f8832b06b9213e14a8344909b126c1f384a8909717cc299484988da128c0f581e50479211e15987ff09821102422c08504ed14a608e83a707ed149e18f834a895314a42548526908712b425885249083131c273483f83d2077c0d445af8bd616ba41ec4d104be081241dc31d06c120c6418807d01de09ac11f4831836620c219cc32107620ce241cc4bd0a3520de2708218906b0acc1b34833883a10aa2d1c5a3059d20c6134823c905f090c37b482d8ec2092c35e482b8a621462414c1b50481156e139823e8a77156c167853b0b51209e1f38524904b094413b4813847e090408b8812904707b403e4821831209a410a481f8466205240ec0a70cdd1dbe12586a88e0b1c1431a876e9037191c38c876e9033062403e481789b613d240ac38d09ed204e0f1807c9023057c0d3480f883210a2406c1731017122421547818c1e19643c0453d8a7a179c27348098316069a403c16d03f520161c587ce90071fac16382c9052e0c6a400c2490d791ffe15984dd06c51f5e26484e7063e1f5a3fec4d709b20ae23fdc29b08591fe60c2821a8fef141c11f47f580361fce1408283058d1fc60e681cf05fa01923f7c1dd0fdb045c03e47eb860e0c24164456b8a8615aa3b7c22d0edd1fa60ae81fa8fcf05840fd42f185920b1c17882aa8fcb093435447e3876e1f6a29fc53f0b9d1f8618f83368fbf08b43eec16703f51e263c482768ad317cc2b445758bf215d23edc4050f631ec42d647d98912145a1f9c3f307551f5e19b87d58f0a179a3e9c0ab0e991f46382801a8f9f14ac27b47cd8c6a1cbc03e46e38dc6188c00d47cb846208b435347c9871a0ddc3ab47c7845a05b40d347c589ae13ba3e1c7a90b951f0608e80f88f7f13641b684f28af315e4300855c8f7b01a4167854b0f7717cc2d147b9842e086c08f80d0867b130419e842c8f6f0f7428c47b58b2617462e985d08f670e1427a47b18bf217323d7c32706c51e4e13b85ff8f2617fa2c1c5430b051eb633d87ab876e04c420047a98c0217fa3c0c1fb01461e023d3c507098517a62f585e88f4b106421e47a38232026c06747a187ce10023cfc3dd0a351e76302857d8bd615f23cdc18b042e1104221841f03d6128a3ccc6050f2f17ac2db4795826e09da3c9c6010b151e46193835c8abf17e42af45df8bbe12d22a9c0690a76154a3c7c5f90bed1e3611284f08f1718042bc47898bd21e1e2f5858e8a6f001c03485330be6152a29ac0070a6e14d22cac5430b291e162fc85ac8f070f141e982e2827704fc09d807c8f0305740b5801a8eff051c0de82df85be006a3bec0bd06990ee618883b908091dee22786da8ef30a6c1a2477788b6113c3b1477588b61b623b9c6f50ee3090c361476f83f6027c054815d0035) (ReplayFast.packedGroup 6 0x5f4388860b0c1216542dc8277027204a42a985a111960c7c1f381430691232e05a866310b62296234865a8e23135c29586650a46149424a83e307ce2294331441391b2232a034c413015a14ac129806909da0e5c09b82770b161e2c1cb813704a609dc0f985670b1e1584432857306ea1f9c05085f08ae71f9c05085d2872f1f9c050801a859b1f9c0d7c0a10c2501a6295825303e60704034856711ca1cc418583090e2101a6129857b0afe16043c5857d0b0a1e142a085b90b161814474825309a2140429185250f2a0c1428084d104a618ec001c49d0936125c13b812702661524034854f0aa616642b985c50b42000c1f7831f017a0d340a1c4690561000e0f982cd072a0e5c11c81af000605ec0a1819d009a117c149833a91d31e543a348e584a607cc26985670a561344280883d040602d40bc88e50f2a07cc12984d1040605e441e80b509a6159c473c7510eba216c234872491cb1f442c587a90a46149424a83e311ca146c25e84bf06c210f43aa48e58fa2121424684891182238e22f875291ab0c443de48c186be0d84020832b065a006414248a586c22216260843c909711a439044138a32147425f84b70a061414246848908262364442441384a607cc18583070612104c39a813704ee162c3c5883d0ace02d44254885802e006422f85e090d7047446086750dd21bac32a812d10d6236429586ef076e095c13b858b0b1a163c2c9878b0f0a15842e888851149230646688d50a56094c0f982451181235608e88d510d6236628c851d0a061414246800e91ab091433e411d823a02b43f6411d8fda0474168807100f20b6403388cf8216028407d411d919e235432a8257023a14ac377813709a209dc2c5858f0f161ea42b0845310ca1bcc37283750e2a22ac421411d8a32147427c85030a0a134446282f305fa042c05080fb023a104c377813708d209dc372858b06ea1ea4455852491ab2354121865091ab233c12988d90a562352470c13710c9236612985190a3a13e4281850509a223643c5857d0b161814121852507c6237c179841311ad237e00b80190bb5236612981f30ace090c35d83730d7a04dc1ba88d70d66163c2b08864919f233c32882430ca9233e467852b11b21bbc09b84d104ae09dc2c5858f0f161ea42b084530de6135c43286e50e2a12c4421852307c622ac24a88dd856610ec46dc4c106b91c562b38203040a1c5437648d984a6235646b858b0f16235412981f309a6159c268883d040602d40bc82430d76216c36048d784861e5435e48d5848611a435948cf8a3212dc27748bd8dd6090c35c48b98a3214742818505091a2162435c86b11a6233c45c88bd0d16091437b48bd917a19d409688c70a561bbc1db825704ee164c2e8846908021b941ba88aa917b07cc12988bd0a560914341813704ee162c2c7878b0ac2159c432868106ea19ea45ec245117921ae45c886b11a71bd4468c2450d1121ae43588cf8caa2336122864c9197146428e85030a0a1234461c019002e1802435c8c30cea1bdc09688c70a561bbc1db825704ee16342c785930f0a15842e88453067621ac06f840508021bcc14486e500860c3c45588c985660b0a463c5190a3a140c282848d118b006400b86e2918707cc12982450d1622f429588c18d0604dc26882770b161e2c2b384d3107a080c3408687016a05e442d88bf88d219ea45ec5190a3a140c282848d1177006400b85e2914b037c06c8045009222ec1db840506760bfc13d87fd114a080a45dc70b0e661ff438648b98dd6091433f4635803218d2443c2450cdd1ff60be87fc90b3006400b85f88ffb05ec42447118e220d7a3f6c7190ce2090c33a47d189ae13643aa479b88321c76216842b05ee0a9238cc24504921ab238ac0b502f2216a388c0b510791c3626882028e131d6c23086a08a6f1c2c399863b0a6d172623c87bc8b47154c2e4427984f2168c29b4701842a086425b84df047a06d40c946ff836a09bc00c43ab8a160eaa37dc35f06c2137415b46cb8836130a358c50b0cf208fa1f9c0ef04d608ea194c3290a1603d41e183f28d2b0e842858240887f10fc25c84428cf303dc16e4635802e184a0d9c1b3036a171c03e462589be1e6a2aac4d50aa9006e31e801a8c37192c31246018c1e18022fcc6470bf117ce30f85f28c2718d43e845f18c7217c22f5c6430bd5178e30985e28bc319042f045dd8c2e17722edc61b0bb5174e31585d28cb314143f645bd805a2162171c63105c5168e31785bc806300c42d1428380820a0a13cc62704f118a618487fc85730c2415c42b586120ad215bc309056d171e31885c685630c0413e82b085c718a4171401980320b8a007c00f05c5005e00b82e280371c3400d46258e3a006a300c659003517e638c801a8be71b2c00d45f18e12006a2f5c7150035178e33c801a8bc31c4400d45dd8d2a006a2edc6b10035174e37d801a8b8f1c0400d45bd8dfe006a2d1c62500350b7616e801a85070a0c00d427984f2006a142c28500350b4e169801a85030a0400d4287850e006a034c5c700d1155e2f185568b3f178c2cf45978be6168a299c5f30a65161e2f985868a8f17cc2a345498be215222b8c5970ae115de2cb8576896b17ac25a45858bf216122dcc5d30b7115462ee85da873318041cc44b58bc212d21ccc5bd073101a62a880688a93)) (q (ReplayFast.packedGroup 6 0x100a29cc31107660ffa175c33505d60cda1e0c5390b820f022dfc3950a92153c2df85c507de0c7c3f0833505d60f02498c39507dd24be13f827b066d24b626e88e49257122428d4929809204cc06f4925826609da490c127022a03621cac321072a0cd22ccc3f90a610e6619083af07ca0e62003c31f0646001c06041118a92152c2cc853306460cd419b82eb0525043e08781110a4923d618283030a41098e28083e904c509862808261107312742914417907210ba001c0030d221a7435486a712421a3c20b851d0a32140c282811d091a220e121868c823b1a6c08e45df89b2220a20bc52b0d42091447a824309d613b434689250d46193c122866f1206177c34f80b5082e117434b4417882e0c743ff8927888e1a92492c1731247122443dc87b0a35177e41e857910e5105e28084d104a607cc2ef86a5082e03ec25ac4b50c09177e26882b312460a2419b85ab0f161ea42ef82030a4610541b2c17906c9248e16382c1011a02b402c48f58cde090c34687e703f605c447a490389a202f41f3890292431a441128243048a23c4346866f005602843f385dc91eb02842ee411d801e006400b85dc81f7095447a4003800603ec3b686df023a1bda2d6c3130b59247e1c384f4823b090c12288f10d8a1a2c0b88161023924760a2802b023908e6128888e81f708e407d491b8e560acc2224919816a036248bc321075e0cd2131c2630a49212e267875681f703ec17cc45f0ec9076603b806d03e103ee37a80fb0ee106fe28184810a3503ee39f81730912146c25e85030a0a10bc42c802d05f207440e981d9037e07c400a806d01f6042c0594239800608e442586d28c6b003c31a484b8dd619843c6822509b614ac3a3813704aa09dc2c587a9121a1d14465884a922b0d5410d48bb801e22ea489c0350066036a066c0cd06c5244624a843a920b096412d854c90db1e1443642398472000c482890f8f1a1b1a482c78d120924362808255104d242e10b821b023e242604a80d08ae71acc2b9867a920f04dc09686828f1b136c3c649058a3a1464281850511fe123412186aa91ff1b4400c800f002e17ca46cc13711b209da2bfc4d90afd08e600182390d8e117c47f86f092070c7c439834b120316cc2ae48ff91e205940b981750dc602843f648ed8432086c46bc1e7072f05140c94239800608e2066c0cd07ee0d7215fc3b7066908e62958239057e135c26d86db0dae04dc12a879311e90afe11c88ed11ae0afc1cb48fd83ce064a1cbc2550a560e5c2c584530f521d743aa88fb8a02209a47cc41908550afe46b82bf04aa14ac1cb858b0f52238c280882711ef117c3ad4853812a086a15fc52b11ee09541cb858f0ac2089429584f5083223c4429816502ea1cd415f801a90a7089427a841911e205940b9817510e602d410c821b03ce00fc138807900da046c47c80b3057f0264261851110a60afc21448f98142042c169806691ef0e44470c22509e9235e46b822511ee232c47048f784aa14ac1cb858b11b21ea43ae88f58a02231a470c729099a126c28082550a4617fc1cb48d98b1e158447048d791b211a446b48f3816a21ca46bc8f511e50e5e29588d704ee091409b8683044a02b41cb48f5844a232a479c45f0e4d2366108846911b1084620c88cb06ea0acc42e843b007e08440c7818d0ffe128c19682df08da0a7c21448d9883214ac38f862b0e4a089446c813704aa13d41aa835104ee086c261858d031a14443c28429005a0a2419d85d3076e028433d48f1844a07ea477c17303f523b629586d7026e140412a82770b16163c3d48561118e219436d86cd11da209c36a48ed91ca23ae22f86d891d310ec22081e909452396159841910ba10ec0f484a3032211b40a2842a91bf148446ec799069108e632982390ca9236620c84db10a6110421d84c3031a063c251832d050a11b40ba842a8473089411c4827899e209a468c15103f5232e1ba84f4918f133424d85228473090c328824503f605840b882390c9923162a6859f0561230600788c490b3003c42c48b98e7e236445c488d87ca0fa43de486b809204d406f4715911a0d9a388c00f11bd161619183348007000c37a877100061bd40fe823511a21f9c165c0ad014217e2034c6e90595000e03486f70006090c362457f86ea13ba001c0030e9d150613b858f0ac2037a209c2450d15000e0e0866d0006094c0f984d30ed6159c3ac84d1107a080c05a817910b6050e234872c800715f4302878b0b1616042dc857f0a8215ec3c2858504a619b43a0864909a2140429185250006094c3c5858b0f2a19b208ec0a10c3501a608e886b00d21ba432a81430597236446341438a561bbc09b84d104ae09dc2c5858f0f161ea42b0845310ca1bcc37284d70e2a12c4421852307c622ac24a837511b901a60348661015a197c209814309da1f9c11cc0a10c01050e28084d10a56199432f865d0c1a195c12981f303fa050c2bd878b0afa16143c2858b0c0a09dc2918525027204a424a849d0936125c1f183e707ca0ff42a986690b52198c3e882e50e220b2c07587a304720d7c1b088c1035a10e425f848508e90b2e172810b00c20cec02c831b05120a2c165865a8e23148c24d852b0cca14941f387d10cd212540508601084210f20a1c50109a214ac332865d0c1a094c0f984d3107a080c33480b502f2) (q (ReplayFast.packedGroup 6 0x1a4425584af0832087429243258abe26d41fa81ab0dde0e4c1f285910b3e172c2e683250f0a1bb41ba836d0dca1bac22e8451075e0c8437886f3066610644ce82890851167e20183ff026e0ebc4674325864a133c1f284ff0b661ea41a58827016a094412b82190d8d16461f283130b421b942e5838d070219543758137127511ee4da83f50abe06ac377847b0dca0e341ba83810caa1bb445586eb026e133c2c8849b0b3e13f44bc860b0c1216542dc85270aaa02d436388250431167e26781370c421b8437388df0a4e155405a86c70b3e100c2e587a9047221322cfc6210dc21b9c2d084350b1626da2c8c6e507021bac1ba86ed063e0e3432a81370c421b8437385910b4a167c15889bd11bf16ec2d985950b9626dc21a84028b23133c27e849712f2237c3058609056216542e8859f136e100c18b854c88f7157c4da83f503561bbc189845d08a211a437886f30d2210642c884fd092e11ec25385d90f5225e43768379043a195409b899184ee2644253447b88ee11ec47c81690d59164637986f108321bbc18982bb0c421b843738597138622ac1bc8655026e08744e2888d093a26dc4e08590938b04dc0258540843b094412b86c7031608741aa844093871bc420c86230c421b9c4e1854b0272100c2e585d50f161ea42ca89b904ee11041288257056a1b1c1aa821c93871bc412c849d0952181c4e0c551094e11dc0b688f8937f0ecc14585390f631ec419945a186261b941ba86ed099e0e04375838d0caa0c4418b86210dc21b9c2d987a9137a149c05d85a10562126c426897904b2235627e88d48b4316842cf8553120a127425449bd86ea0e0437686eb099e26ee18f8348937305e40c586c709a2095c4218202936f096413b49b587ea157c0d584f493670c9c1a248d589fe1ef2445c13904ed200e053867489d3107c2614435862e23520d5c623098a136c26b84d90c5213a436386f30dda22ac12b84530d221bbc426860b0b0618242dc89b10caa06ac101843506920c7c3758451088e1b94378829b111506ae24d84b10966237c15784470dca1bc402b816d0592200c04981aa936302f44d6c56709660d2a40fc34b095e209a017c02f0549157e2af8691103e1b94117899308a21bca4c9c4d709e1243e3da8276903f157c34883f50dde207c2bf86550dda04dc48784ef09e20e0411486eb12061b1a487c4db0d8e135c37982570bff09dc2ff884c8abf157c375899308be1bc44ce85050792146240ac4d7070213ba2afc78d0d8e0fd437784690dca243c33a857f0dda0c7c40a8655017a0afc2af8872902b08c440a490f921e26a622f86f080d301a435649a78f0a0cd24d1c54301bd243e48785190a3a14144ce490f8dd20f341ef899d1182140c28b48cf8dd6112e1c2865487eb14ac4d383f513521baa1fac52b121e14ac22586f309ae13bc1c386e50716195446786ed017a268c378828d0a56233c26b84ef070e1b941c5865509e21bb418f822f0d2201341fa49a38a56233c22586f309ae13bc3118387056a269c240841911d1112e29589ad070e1b9422589a30de126b629584ef096e269c4d6851893530df44d449af84ee267e12b899e935b1ba41e983d7078a230424287ec935708bc34849a987a2146437484bf0a0a140c1a282f71181269e29586e90a2e1474282850307a623024c9c5170a3a140c4c949a58a56233a4c9c6e90792264a4d1c6e913461414281899d11820f4c28e49a38a32145c1e2899c93430f442958518933f0894363499d8dd2120424388c0933714bc3e24999883211024cbc0b507c61bea4cac4650dc9264e1ec88c092fb091c4be49918aa216424c7c78b0405263626c836d0f21262e11787dc8a8f07842a3498981e208fa4b9c56712e615522a3c14b0379017e02f85470a9522762cf85a48acb15942e880d9113a1002153c345005a0a9a4c3c04501bd261625885229307088c10d49818376053a4bfc1f503ee14ca2e7c5610b9d25f6125824d0d5a19d40fd8161128525ee4788161035d25e626783e70a4125de26b8441087607a60f48190919f13641b984ee87eb0cdc2af80da811304b4432402786e20acc20882c110a20b241fa88cf004e02224bac38711c125ce2dc858092e305cc0ba816512d525be0ba85da92db1364465496b8ce202842ed48b38d0e02b445949698ce602b42f948e189b623824b3c0cb065a1ffa4b2c79d0acd258e39282b30ea10226044805891671a1c05085ea822b22cc292410d821a045420041af815a06ba4b0c173085d09760f980b904b9257e05c80d892bb125c291495b8d06256605080ad00350ef61de847f0a1d255e13f827b0665220e489892f0f79000e4a8869100061aa422d844f0d461a9420c880d110525560df8505090e04724a9c505023920d626e883492a3119c001494f83e6097c101856702f221743ac47fd84061ff4102494d883a0a1a4a5c41d085d097612e820492931d0c00c800f002e186a4a3c4950f7518d6397863491871414281865f001e230a095c0490256037a4a2c4c90a4d099613382650a95250e05080ad0dc5230e32f85030a0a230a431c16110c600624a0c395066a0f0617583c0927f02840568600893312642d2493d8d7a05cc3ad493b875e100249cc3f909ca14c249bc0350066037249ac2e905ce0cea499c285050e130a2e0c2ff0606) (ReplayFast.packedGroup 6 0x110a1ccc4ff073126fe26b891e8fb713843ed499589c226520d7c0af035d24fe053893e8e231adc38848c18dd2230242cc73f10b11fbe3f786f48ddb14243764629808218a215cc04105710ade02082b68deb009c37a49bd896e26243bf823c9373052c0c9456381ba158c0ce499f81b624a4022899e8e3b12e438e49b581520bc24d7c4850a2d1e1e3c380d892ab0f0c1e78018907f114439346b18b1e09da1adc74d064e1d5a1a9c4850a390b0e1ad83530585048e09183a307ed03de1f38972801703dc00a800b05c21ac441f82408f7314744aa8518856b120428b41a791ca1ee2017c419087623a416b846d005d068e02082b480b7068c02d81a6831306241348216935b141c28d49a98ba208424cec421030e10f2204c4d90811220600a8880932b0cb4065836682df136c0b784f4862b0c5409c840486930f9c41384af0691047e10d811f042d250e34280ad117524560ae816b0509239601e803f0435209604a821881a3062c10d409b8136034229cc18b087a14e410b454982620edc2a447cf870e1f3a097c67f0e8e04bc41248cb85121f8245dc5e101421a1225ac501121a07cc25a48a7875a1462429c2f70555211e1a280a3050120fe0f181bc84cb1344132854b07d214922a4c5490801209626787470e9e19fc1f383bb0f85207e1db87c2841707cc12f820a81a30464068455f831a086a0d1c1a30116069a29cc21b023e157a027c18b0fb613d40b7804f107e062c1aac59f122a11020b7c18b122a110a0afc41902de057c1418440809f13d40c589150076062c4538443088212f4210821b042e24cc08f81eb009e01f2072c4f50316229c10d881f01ca0d5431240e58316086c01e84f50f7214e407282b50a8a11040b5815d097a24ca40fc18b10a5202633e88ba8f631ec41ff4115898e210412b8114854f0c9c1b483d1054d1bc639f8481090e2162376c5070a162522372c1e303ce053a370c16503f5170e00b800f05c624ca2a2c2271011069601386f5098e009c37a81a508b61bc20d2c1a50dee15142f38785004e1bd42e184670d21170e01386f5089e1bcc20c84650dca05b4406842d10aa1fb414486eb12861f840c3885d0dd906962a285ef0a86009c37a845b0de2113c379841908ce1a442e1824d049619d43568173085625f4110822d0d8e19544a181a5030e07140a741a582ce250c0c381a50086036c06f80b5017a04dc37686ef06e2211a2e1c027132a1bd22a2c02709ce1bd2042c087010a100a214c4b10acd10261b684f4835707ec0ae8942804f009c34881ab0dee08bc4be43eb89ae232a013c4290d8e095c20486eb004e0ab423486e5103e10a436381ab0dee188437086e70a8a114c37982b30dda134427d80bd114608242dd85b50f2e05f42ca878f0c0a24941de85230faa125c1f5454588521b1c26881ab0dee13ec20486eb004e11a4372881f0c421b84373857b0f1615f43c7858b0c0a0ef449285230faa231c24b849d0de60fac2e144098356209437b4027903e034c214899d0dda22ac21486c709a206ac37b84fb032e267437684d908d21b941ba802706ba0d8c1f180b50a4a182c2c1820902fe1bcc47289a8804f1bac21486c709a206ac37b84fb032e267437684d9103e034c23486e506ea13bc2a283e30a4a18242e889ab0dde101c204840b08a6093437980270ce926ae09b89aa8a8b267437684c103561bdc27d842909b211a437283750d8e0d7c05a84d10a8a225c30586f30b0611040bc820893570ed4200499f92fe152a4cec4290d8e207c05e84d503561bdc27d88970de6135c4ce820902f2110420c89a8933b10a440f81ab0dee13ec36384d5017a225c37984d70afa18142a2824d0842250c33a489782fe225c4634911904e182c30485830b7226b246fc137104e0374467c5430c1522c6259834c8f8714943e1840091570c9c1b684d907e9225e3ce8208904b02bc126867481af012406b481f8caa08c40d5897d0ded1ef626b84f48f6b08a44c94623870213d22d0c49d092e1ef22cfc41f09451646012802b034d157e0f582708a93269c2e64545918e148c48886f2885306ac21486f68a7308c443a44a582e21b8a23dc7d50f320d3a214c22512f9087e26f818d043d0e4e152848705ea21ea108c313080506ae0d58211045e0e4a1fac36308f60d721c9c4690d2108460d589ab0dca157c0d584eb032e114c22f86f30de20e4c1fa821111c90fd60d583f50dde129430585950a7204dc2144539935e06aa252c3f5035622ac4cf84a88727157c22986f308be1bc420c86e5035613ac1fa86ef092a129421d82b311560e4a23dc121012a033a225c5810afa16e4302881e87270e4c214c2310ca90e4e09b89af0f6a100a192c35f112e048c458421d88320b5c240802f91f200bc214405d8a92151402e41ab87ea1bbc4da8325035611ec12d83e90252243c20185a10b1609da0d5c55f136a0fd40d586ef06220e4c455837906ea0db432a86e50dd604dc22e845108d20ecc37886f30d22101420c85d5043a165413b439387ea1bbc18889b5072614e420186eb026e112a1c9c55f136a0fd40d586230b961e2c3d483930dd60db41c086e5056a117422884690de21bcc3488419137211021c9c5cd0f0a172c3d4855f136a0fd40d586ef07261bb418f82ea87270dd4372845d08a211a44df86f10de6)))) (q (q (ReplayFast.packedGroup 6 0x40e03887430d360b6c16882210fba040c37486ed0a3608de0fd816d0921040e34d82210bca1ea411b810284770b94374823b04861ada081c6e900f601e407d82710e76137c081423b8d360b94374823b0e5e0eb42f387850bca1ea43c587dd04421b44454825303e61cc41028203016a05e4104889a85cb17bc2ca82e50d6e01c416886ed0d3601ec03c87dd0442215c2ad42e580e21d0c16886ed0d26094413b82490cfa0f5c39a81370e1d08ee038874307ba19f411d82450dd108ee038874307ba19f411d82490d6d08ee34d807905ca215c0da823a836714c428b41a192320d7a081c87f0d3501c60d082db05a2143424782470496093437486b70cfa1a6c0b3863100f201c405080ad036608ec08181d08343091c374869b0c6201e4038824b049a1adc33e816d0fba028405681b30b8e08ec20e8103029e06840e6469b8e2a1a6a450c1790c29226e07d873a90a71c5434d818b129d0826184830b061a0822414c47703851fae1f385268e2b1c54233873e81cf039c0fd40a5931202942e347cb863a0d2a38ac7cb08461c523e5c45f0e711ede18f83e70a911c56229873a8e1f029c32f470d8f2a162c3c585b304f1033e067835c8dff052c0c840cf861201e4185835f065a033a349c07910ae08fa2a9c8db088904e609c85528c7f05fc100461583e61c32109c213088908ee03d8079047609cc2fec2210fb912b602b87ea88470c2418684d711410b9605180b10b8d03c608580f1015a171a104c4dd0e2907c61ef83cd0031076e29583d70a31065608f818900f9058e1c383730345022e11787e880c3003441481b500c2058c05789ef04120b940778421104627e40ca84e503b61a4c30a869d0d1e05840e681d1029e07ec23b885305e605e43e581f10c9e01fc04584d104ae043c10080bd0d3e23241f9c4750d2d076e31f80ee832b03bc4fc882302c2029c11a81fa81df20a40da806102c603bc1f987b713c1056e092827681df08240098829036a01840b181db084612b4047819502b61edc0e880ef13e912b644d89268847076c41481b500c2058c11d80ef0f6e249a0edc197032b06d40308161039a07640ca814f097a278a0cac1db03290826414801900c206d42fe80ef0f6e1bfc21181630412249c4fc816113b9082631f8829003201840da85fd01de1edc0b189e084030824256820083e307340a781db03e118fe22f8092876316543ca409393f2208c21089ef015e003441481b500c2058c387863f0e921b640b081cd03a2053c23b885302f2076c0ec81f100fe022c04989dd139e1bfc26882e503f6029c11a810f13f60822087c4fb0af61e2c2be878f0b16181428782770a460ec408785a093f7199c05e87531192276a4fcc1b5084206340b0814e93ef142423684c3088a0acc19749f189ae10f24f1c9e3047927be0da806113de004c41481b500c2058c4f889e913e61aa43db80ef0476090404786ed13eb0bec08549f388be1d9a3bec31f0ef927c60da806102c207420efc1df094523261ba88c893df05840e6489988b61d9a031c32709850186414806300c21bfa411c18711311ede009889b03de208a0e5c5070f6d058e0b181cb03a113be29784ee8b4f058c24585a693cf13ec413447593b6117435141cb8906279a030c1b5002620a403180610032108c2fe8509023620c413986e503d6072c23a49ed88a21daa4f5c7a9109927a62468485003111ee35086970d3e1aa434786a50c9e0f9c15780bd08f5279e245801893cb1a5c22886a493c7077413949e1924e277e22f84530ec5249e49386a293bb1b9413949db88be11a439349d986f20e340d149d7845e264a4e8c51705f61462386c25f0e1925861e483d911fd20a6079850b105122de28381bf0a36121c47f488d837617f2290c0f30215075e29281d70a41035e09a80d690c3106c3fd45fd8a1209021ddc50b01e608fa137c46f04dd031619680c4852f095c12a86c70a0e1b7c14b83b507761b4c2b2c0af0ce50a5e12b82550d8e141c36f829707ce04dc20085cd049a1e1433988a9015e1b4a14bc25704aa1b1c28386df0a12142c47f84bd07f2274443085650db20a5c297857f0dba22dc125847712c21aaa2b2c25704aa1b1c284850b11fe141c36f89d110c204dc172861d0d9209642b286dd098e139c45b85ef0bda11f42a185d108021014446856f810e037a2b2c25704aa1b1c28386df0a12142c47f8861026e13e425b84bf06ea093412586730d5602b405085650be617f40da81610a1e11dc2b74861875a0ed443086d293ab093433949d38a9e156406049d184ae1b524e7c2570db1273608f8217029e078c13849cb828a186a4e4c523092e09fa4e3c2570dbd271605087e9138702b430d494182c205c430d44d39086134a44cc42102b622622bcc0dd0af208222dbc32707e90eae07983aa84ff24bc4a0402f89ae00ba003c27f000d132626485b68017004400540e589be03924c0c423130126c601f8041087d253e184830d087d044649781108b7f0c0c2df49418606250225ac4d1129d0e4e26784b48693133c1a442a987260aa22d0c3050b4110d617f843484f313544d84031806209e2446c3031119001e01a800692a3065c4a840cd89c203322fbc8e50bed05be114816e9103004c440400b8a16002a4e0c2290f79082e268820a81cb08a4072444389ae) (ReplayFast.packedGroup 6 0x1822185c30b11ad27f63b0824d13f7029c34148d78446029c341809f0152006c3f38800861726ec18584db044607ec07188d6903f04c440f430b8616088c4f1c0a7013e02a405586130cfe1f9c12486b8928b1d641268680861726ec053830b0d121edc4fd430b89ce17942d989fb07ce251405a831f07ce029c11181fb013e02a42a486870bc6278c0a2830a93eb088c0fd80e313e927ee053822303f6027c05480e313f2138446bc98311ae08624fcc6810be209243f386ba93eb260c0a2899293d70ed44f548fd843623f410c49ef8d120e1433f49b9847a085c0f089b893d71f5413ac275080127a6283882a93c727ac2f2494b8912252a0f5c28703d610f24ddc0e3137527763f5824d0cfe1a041f389448fd71d643f5874e9377029c4dd8223139b157c04f80a90bc6093430d49bb81c61b8e11184df0abe264c37149af849a1d82371c09f0152178c12286e29327088c47289558a0e027c0548932929f091c377492787ce26ea462c301118909f63d485b304fa0d2438344c98bda17442f287a90b660f9c413834909920ffc27e84ff05620b9c44e49198eb2243437b455f89be157a46dc4df0436141c472818d126506ce24081b2851f0a3c19948cf82521002464c09f015217e2450c5070a2d226e1f388fb0f32149a2cfc2270316137c4ec859e90eb1edc3374863863e152242ec5310fb1214e281884d890a06ca418c22511252066110818b084205744e647438fd21d0c0fd471f88421c7a40bc4cf0e89171e00a85c69027133c3914811899e1a02405c0a1015a1eca402c0a3016224ca3d9c4cf0be11cbe00780190e5d1ec6016842e8ef310842224743805617e239fc48d11851cee26886de8e7313343b54735899e1d42398c4cf0eb105a60b4880a8e5f005c300471f831a110238ac18510211c3e26684d10db50c6e037831a8dfb134426786d48b3f110421f821703d6167a20ac3d308291ba626786628da313342678754879f133433443c387860f3a35bc3710566236c220469b891a06f217ac2f50a391a4e1e683df10b119f6240842e8cbf0f64151463188ca116c393407b866201e403d4515865a130a1e7c3cf06d21454007801705061e42316c369054226ca312c00f002e00642f842a3802e003c00c801a85430a8c15085ff85c6005c00c82808bef005c00c800f0bd50a7614e82808b8f06340d34363807a01041b145c38a3212141e686348617094410a41f1864e0c2a038c07103e10656038819480c301c403040ef80e203ba049c0710125156e03889e88a2b01c44aa44f380e227ba192c071064913be0388862801f01c4007401780e2005a00cc0710031023e038808e89d301c440c44ad80e217da247c0710a29112e0388812888701c4418442380e2189203ec07100f904ee038813a882b01c41cf85c287b70f8c10843cb86561bc21d5c531114d0d56016834483130f241ec885882df062c114816f03120d521c9c4870a3507960f284a2861b140c274430b86d61de2184c5030a0a2162174c32b07550b9645c83d3078a216416cc503135d08de1b684ee8417141c49541c98eda1d841b9875882070b841e4807a81e31da43ab872b10ba1d92067c40105d2100a052c3750bad01ee3a7868b07b60f2c4a4407987ba0f241ec880880e301c426684d10e76214c368407180e21cfc07884e680e301c43a180790e6a14ac08189930e7601e439a80710e861f3c0e44079819e1a6c184807b00f20c341f382e50e76108c429844309ae10ec39c86d104e6061c20a84bd0416197c16c82370e3e1cbc189828d063e1ec41c983b70dd2029433e420b85ca1cec42986d1019e02f4105423789ae08cc3d9420b85ca1cec42986d104ae0c24186844302f2033c183823704161ba2183c3e708950b96067869b06120c1c228871f05b2197c09b82e50e5e0e0416482db00861b4405e825701ba233c42642e5819e114438f82d90cbe04dc2ff80cf08a21c7c16c865f05ca1b4426d869b04520d1c03c825112120862172c3e704ae15543cc884c85b708a440b42d98d360e3425640cf8d361cc426c80cf04660b461bc84f48227126c4c840cf8e62136434d83090616044c168822909da033a168c73112da1c7c228873b0846117439c41138206044c4c9873a82270b64081c22f0d3503c6078873f02061ba4089873b10a608de03882d10dda1d0c34d807b00f209cc11782370d26146a089c0f10e7e1a6c11780f10e7e044c39882d992da0726228871e8227072439a81130da217943d4825710990726038874301e21cfc29585df0e62044c368849b0bca1ea43c582570a4612c440285670cbd044e078873f09b60724089423b8716082629584f28393114443a871e822703c439f84db093601c43a185ed0ba217bc2ca85e50f5216cc37e862d0cbe07242958735026e13d4228871f06ea188c398872f136e0f9c4bc884d0a4e100c27e84ff022610d20e4c0f10e7e136c278410381e21cfc2f287a90f160c2418680fb0e76214c22188a10da103c611d81030da203c437482430d6e17943c5825303e6080c0bc8205016a1ea434d80fb0e76082439885670fbe197a078c10300e21d0c16c807b00f20b44376851b05b609cc11e823f116a072404b80f9020203c216dc07105a21bb403d807905b609cc11e8547129e113c39d42378d360b6c16887dd046d)) (q (ReplayFast.packedGroup 6 0x5ee0b885d280030c0c2f7859502fa05ec000828f87fa09da000c5e50f1613242f685d10bce1e1418a80010a9608144bf84b3051d0d961f184c1108612a41b28202870b1374100820502f212c4421852307c612542a941238bae048c3ff43838076029c339436f810e101202ac0a700aa0e141b78683135e092435e885306ee20ac283883a86ef0f2432f436f80aa0e141c18331014e00ec1bb836f0d1e1a9c12b845582620e363c484e686df00ec02a838506de0e0c053833106ee0e3422a846b0262095c2cec3e70b2f243c108446b88ce1d5a22ac4670e550e3636e846b0d990dde4f784550cdd015605380550d060ddc4d782310d4218f41c6875d09ae092435e87e70a8b255441d438d871a1164392437780aa1a8405386830ebe092435e824d0ec2115c3ae87090273106440640e78a0e20ac1d6833a80ab029c01d81390d3a19bc02a83790dc5015634e86a7108201542f386970f0a092434680e710e21a8a09cc0a700760ddc4ec838d06f204e42a2872108b21d2c07484630e91153609882768a8b08c404f80a90f6e27e2299c3b707ce149e4878400827327641c6867b08b21a1c07484630d0904a6094813889d3093436f40e18cf60c540704377814e119c3a6868906ee1edc3ab437788ce0ddc269c4690e55039e0b980e6899300d401b820088ab11ac33d4325813e0c0605487e70bc50abe1f0853113a107ae12386f481d3135c0f540558d1e095c353869d05760ddc34f805501d1043612386ea800317b42e8800081c313ec1de85a080030c54086854b0a9a03842ab8001017d06ce41583df079a06ca0f4c441087605140f441b383660a8a13ec2430ddd07ae20c8977088200340a2879a832b1b6c22886cc830b090c37a411f892a05e421f40e9868e21042f285b30f5209f4493882706020ac427e84ff099216741d9859681c701842e940e18bce1e144ab85850a65032628383aa80ab0f9c347869d0d4e095c02a40c38f161ea42694055908204542f284b10f1616cc3d48203124e10dc254405382ea05942ee403f84ae0954363403b81c623842938227007e00ec02980550156032426f818b09d2260c08f8195018601f440c81ea8193149c01f80c9013e138402b805301d2038443a82270e4e11243f485ea81d3015c029816d0e39032604f80e30a4e089c01f8057056e0c944dd80c901c31d7c3ae84490eb5032602b805500a600ec11380c901c21da415785f9030a0652070c7ef09d2094411380e10bd606143fc8195016a226c37940e1863e0f9c22a89ea8193014c11385f101c21fe201fc527013e02ac01f84230a8a05740b5828281231e14437403f81c6149c4ff809109c20ae4054809f058e0bc411387c70e2a0a7c01f8280812327fc0718527044e027c47280c90572024415c8227013e27343b4845b01d1273622387770ec9032611380c9064a1fe44e649ff93fe1da4232872893ff1144227872a93d7029c2a4867a9377089c40349938a6212b628c851704de1a4a074c763058e1c5414f85ea8123015c113871505920b1c14f87f5018603a404884ac8e4f1d943b184550e4d0abe395874d055e1bd246dc00f054920ee12286ee8a4f149c07188e08457136c11589bb1326141c41d801511e205240a388da91fb1a1c228867a864b032419248638a0e018447289328a4f038c43185270eba02ac47e49e382c2006a47ec8fd13f92776126868291fb088c4dd809f015223f4377455f8446137c06483250abe027c4e6c0a90505149e43180e30a4e1da405589cd0eae0f9c11184df0e9a029c3448131076e0c7c20085cb0b661ea41a5890d016a1bd410c89bb04a2279c3b649cd844603242af88c89377088c26f89930a0e07ec00a800d0842051c4dd88db898609043e5c3a9065d1b8e3db869e8a4f218c0718223013e029c05480ab0a4e28144dd88410bca16cc4ee80b51399149e3e58841044617942d987a911b626ec4fc86e307ce243405a85270dd526ee26f80c9064a157c14148db8d0e091437947cb9082141c11185e50bda16cc2e889bb09be236c4c980b5019210844fc84c307ce1f2a4ddc6870e9620ec3d5893b87ce1d52091c529024608fa47ec01b04861f9c35e486390c61d7c22b86a090c702ac11184331076218c43ac7570e9a0f9c18f80a70a921a22431c22313c610cc111883b014e115c43a869e9077138406488fd043605140fd481f8dea091c3b6407980f219fa1c7c83b06690c2e1f2893a81c726ec1c780e30eba0e34228872481c70e3c185886307ce089c26d88e5070a027c05380a901c6223c3fc82510c2624cc2f184f9103d218e26d8379044e027c05480e30ff217c23e4c3e713d50abe48682af0c1216e4493438f871e0c2c11387ad813e07ec0ae816b00350e3e071830b0f5a0e3c1c188630f910e3e1c7822709c21fe446447ad861626ec3d689ff0706113c3aa886387ce029c4314a058d0e09343b54a03813e02a42f84a018bda17442f287a90f5627ac3454863844e1fa404f80a90bc6218c30949ff8f5a0e3e055838e8f5b0c2c11389bb09c20dbc1bb87f911ca086415b80a70f5a0f8c1b3899501520a123d6c2510f5a1fbe3a584550e411eb63d6868702620edc3e184fb0a021dac4fa86f28f5b1fbc30485d108aa1eb23f7c5250a0227fc4fa87ee93ff1f5422a872c9353126c25448d79352) (q (ReplayFast.packedGroup 6 0x24fa00ec60d0cba0cec19a831d063e198c27087a7029a24fc300864d003a04c407f8249080a0bbc041805e829708cc332828b05220bc41db864d0d2a193c119866505160a4417883b70c9a0eb449f80ad0556030e0cb8291037e1b840b2841d044a194c229866909ae23e4146879b090e0acc461872f0cc6130c1f3831f01860ea40bc814b04820b22148c25104ae194c26d8225111e085c0fd8095028a00ac30041298c9e1364229866905660fd42608977088223a4006812905ae0a4227cc4530cd10bc614582330cca13e4327822f0d2a193409882f107ce198c4b6865b121e21da34ac08b127d13e6145823305520aae22f8666855308cc33282ab032e23c42298669051a1064156842d051200b419d82a90b5624b42d989270cc50aae119817302ca194449f82490c990a461558059011a0b020e3c5070a2e14644e881c7090a1a5400b428b8466199430686570a6219ac27385e50bde1ea42ca829105160eb41d983af0a3213e444582928523094412a86550a0e1fdc28b851913a20e84137872e851719ac27385e70f0a17bc2ca85e50f52183432b888b122e0cd419d84af063e148c46382930cc6125433482910516199c32d84190f7511fe23f85a08a73106429c47ab8a0e1462149c5230f561492088c08501b90016088800501820f9c3f080cf05251efe28c89d10f7d073e24281b9039d14861e685208f7f0e7c1f0431187660c4420243fb8b420fec07347ad893612a41fdc3fb13211eae1f485a08f4b0f7c246851a8e4f137c0c587a48e3b12bc27e827e88630304439427589fe0f9413a8524800f0cd42e98006853f10c4215829f129908ce1198001045a1eb233ec41b0cf91c56122868283df075446a4065890a06e442f81cf03de0192119c0ab04651b9629787be8dc7235c486467792da1b5232fc08b140518f6054809f0c35184645a82410dca046c13945a9814e1a2a2a2c6df014e275205fc841017e179c25989a68a67029c344423384661c14000435d8cf625b434042338a66095c2a280010466022c04f80a90506029c2f182f107c60f9c2f8837909b20d7c1ae81fb007a24522a2c0010e0a14cc000822d01a616a442085e70f0a151405f83b7045a182604f87e9014e178c0b581fa817f095c42085e50f521e2c26485ed0ba2179c3c285ef0b2a02fa2a2c0a70a8902fe12b888b0ba6080c05f82048ba70fa446745a98fd223222acc2490d11153612485da8a8b08b405484b30fd2027c19a83b70bc502fe1818335095e02fc291855903aa153a181c305060612a2299c03b000208b43f480e0884f19cc0fd80a102ba05ac2f942f58a620924121868303961bba000c00105ea109c118882d03f6027c05489e2884f000417a86a10c7a08c429986bd0fce256c229875d09ae151217ac00113fa0004350875f08ae1d7417a87088367092412181b285eb106421385330a9a1af449e85050a06122421782a30a620bd20d9c6ef0d06141c0d9454d8a66217435e4533849227ea293c9970a490b261648026866708f41998240800302ac000444d88421e9a1ffc2470d210c563ff82b306290e0e125882e8647091437a428d8832135c0f488e9090223e2062c383002a2552061c4d713e2110424a82ad11ba12a202ac17d1189000600080550076030c347828d0fca08c407e832307c60f9c34f84d9018a0ffc1c180a900261772191c69d04ae0bc61db81310f8612bc2a4428d81862072073c4a90a4a13fc2d040bf863e0c8c05f40c38002015417880e70186114c1f387d10899030e12b828d0a9a162c061874b09d3135c226c23109e90a361db82570262149a073c2f10002015401d86d3051a0f8c1f386d509b2031407384d90c3e03f4118838307ff091401343838a0e25540fd8149028e130c11e824106560cce08d80f8851b00ec02a84e904620a34128803f0a0e08f40fd809f01520c6e0a385f2851b08c414687bd0db50a36118861f093612a430485d1051a091412486d5004e1aac26c87e712a90c06180867085e3029c00080550462114c3de868685cf091c01342c98a0218543ce85248323136441e8615016a05e41af8361110a0ada074c1a301d104a617882c9058e003414c831b0321039e1188892800300ec000813101ce1a3c35382570719039e000813101ce095c233874d0a66119c09487650002015407387570e9a0edc12b82e70b1616342c985d10f560f8c226876907fa21b439542e784ae1532146c3e70f5504a6233800101ce095c3a683b7049a1db42a6858d0f0a0924361817311920cec144894a81cf00ec23386dc81c3027c05485f2800301541c18257014e1a2433786110cee19fc42085e50bce17b43d4878f0ba2000434584fb076a279c3ea8523128a115c1f183e507d21a1c1fe80e08003029c33f8689108217b42e885e70f0a17943d4878b0cee0e0c000868107ce04a2000c0550706029c337867f0d1221042f387850bca1e2c12b80d3068e115c34382e70d0a0ccc1f183e907fa19ec14680010c2a039c33a43338d12210408a84f9095e0eac43e42e7814e19bc34484570d0e00ec49688be8253095c26484a9060a095c2928843095213e425784fd09fe080c41581d5075a0ffc200833305ce04a42d4446b82ca05d42fc43fd8f521e2c1fe40018bce1e142f78595051e255c00043fd8566175c18ac0b50709) (ReplayFast.packedGroup 6 0xf8606e819d016a02f40bc817f11cd0e162c587a90f1618ec38587330ffa021c42181f50a9621241f6863f0ea211a43ae872512c60dd41c243c191e2256c0b2875b08be1a8219ac78704ed0c8635086bd03ab114c3ae813911ed06ce00f814b03662004095c75f108217bc2ca82450dde141c096854301b2037c2f387850bca1ea43c5863b0e6620ac1d68585066a222445484b3064204ac35085fd0dae095c05c81150406211429183ef03aa168a095c12d01b204ac13b825b120a155c12b80c08387168c1f741b3803e1d7c0a588410bce1e142f287a90f1618ec38587330a1a070c0d986d704ae0e7e1cf8133024e07be0f785230a4a16fc0ea849f040612cc13f41ef896212bc38e820305d607bc254439f8dae095c188c789108106ce0d982d984421fa44ad41b38ebe06cc38442af895e13f427f83c11111070e00f875f029621042f387850bde150c2ca85e50f521e2c31d850d0d7a070c36b825704bb06b4377850104ba1854291852503aa0abc09985be855f18ec06f88450b7d07663f3895a8387007c35e81ad0dde095400f86bd035a17f435086830ebe08cc42085ef0b2a143413b812512a20f341ef8853054506b6341808180c2256a00fc01f02960764040825104ae09540138249023106a604b82f08233141c11e87f7012e046417889690ce6022c079868f116e23aa040c2490102021612180268103021448181fd0a0e04dc13b858d0b1e15d42b080df01b2010c05a803306ba0c5c201804b01020eb416c851b08ee26440e1849b035a090408d827303ce0774068822f0351034634f86970ae61a92042c507038204dc13b858d0b1e164c2ba85610ba2037c06c80b505f60d7418b8403010a02041d683e70a3611dc4c881c3093606b43e88241012e0abc045822f116603444b442af855e1a3a17dc1370b1e158406c80b50b261744188830b126e162c3d48507006e0eb428d847705f6022c11784270f5a136c10d818b11650bee28383ad0a3611dc05a8137055e1b24347845307f6236436d80bb0d9a15cc36a42af8a0e136c11288f104362394015814502ee24cc24084870016005a01bc5930ba204dc01b4033826e163c2b080d90172164c2e883110616162c3d4858d0f0a00cc2838037075a146c23b892f07f5099618187fd010e12c413241d9803e08cc157825104ae095401385070fee08f4294856f01fa025c17880b30d561e8c0b88029131606e40fd806983a61aac013850700d2146c27584ed091a23fc1d4857683a70e7c42b83e103b20bec0e945778f6e0d8436a456f8a0e08f43fb809705e21aac45a896885e3136c11288f111ca00ac0a389328233041442b86730232223a157c01f02960a2c15780a505e1100e09b886b063b158435840a58a020edc09b82770b16163c3d4856111f603ec29283e301be0364435804b016a0c7434b86a5014a1a7a178c027075a141c28d8477076e04dc18b82771322162c2c78593093615842e8840307c60f9c17880df01b221ac02580b5063a1a94347869f0d2e0dd41fe42af8296007c14583af07660abc131c5010f2a162c2c6858f0f521e142b0830304c6148c130849711050abe1d680270a0e146c23b83b7026e0bc413b858b0b1e1ea42b0893701b20abc05a83af07660edc09b88d90ade240c05c845307f61c4c38386f90ae70dd4091456f826e1b2435586730c3e0fec2298061014202b405d87d112650abe218808b045e262c15781fa886319bc3468061014202b42ee42f189b6089447882f1005625c421882770b1e158406c80b50436051422f88ba886319bc34680a110c50dbe2c785930ac217441b780de86bb0c5c43c8276863b08bc045835d015a028414185730be20dd41af42f1811623c42fe82af805625aa01bc4050616162c2c6858f0f521e142b081aa806700d401980370af10a2e09b827704f7162c2c6858f0b261ea43c285610ba2101418b8405061606ae49b833b111224d413d8292810f25fc3fe401f810e0954128814b026e0b2414582af076e007c37a82f10d11007e27385ef0aee150c1d681c104aa094409b801f10d6037c04082d9007e06ac3f641a584421fa200fc13709ce17b42e885c10bde15dc2a183b3076e0eb412c825b04aa094406f801f05b206920d5c69100bb08840d5401f803e017216cc507047a146c0d68828855f0a2c0a5808704aa094415782d90de90bc6283899285b3141c12489930d110abe09b82c909ce17bc2f685430ba210142b7813709ce17b42e8840107ce17042f387850b0a17bc2a1825b04ae24142ab84308517021c12a828b075a14c4034c5190a0e01a2145c14b026e0b24043825504a2061437a86c3115a141c3fb882b07421a4c157418584b6095c09b84e70bde179c2f685430f0a17442c285c108020a2c2024087829604dc3c982d9030a1a241db814b0c8a1c5c09b87950b1a163c2c987850ac2174444480df0616174c20283110a46021c2d042ef931e16aa16cc2e9029506160a5853105d21c5c32282d90d8604dc13b82ef075a1eac0c242ef826e164c2e88311061616343c2858b0f52101418b888905250b6645c82d90d250ba609b838c8593191449b878309cd0aae1d5829184b6095c09b88410bde17b42e885e70f0a150c20084050b0a0a2e1f38317120a155c06080d881ff0f341744083927e1b84155405f8fd2))))) (q (q (q (ReplayFast.packedGroup 6 0xd403488d104b6096412b8251003a04dc164800701ae141c0aa82210d9e0aac36e41558a0e04dc16486a70d320aaa075c0f30239035e36f82210d51001e022803504a2095c12c825b046601a400e81370592001c00281510fee141c06b86c304921a24082882a81af1fdc04b8507032e0cc441588b501ae17e401481d2800b04dc27380050bda17442e04007826e0b243a0876d000b04dc27385ef0a86261c2f685d10bce1e1412d825904ae0954432887310d624142a5859b0aae161c002815902aa093c1db8006803b08cc33686530cd61fdc28384e701d6025c11e85ef0bce17b42b587850ba20eac00e406984ae09541288151004e234411782250dbe1a3c3fb806904a21fdc07e80f3020a15bc45b81aa80d3095c3d180970a5209540138251066219cc059824900521aac42f8068835705644e74035818209d409b838d006a093412582f0806b09d4060838d0496093412b8255006a06ac3488221007d06ae2188221067500d612a81ab04b6096412b83b509f617942f785e70bda1ea42a187850ba21f2443588730b0a23d401a438d876a08bc112838d049a092c12383fb004d0e3612b803f06bb092c126833b8d5619cc050806112d109d6286823306420876328824d048e193410e86548357139c177419d833a1b0a060c8d1008b0cc400f8045018206ac1178225138e0d720d5c331003e03040d586a9008a262c36289c504921a2a10cc1610c3506ae198801f008a0304119866d043204dc3a0871b0c9206ac1db83af07661a2c19d84030f2a0cd413280b50dbe136c10d41ab8662007c02280c1046619b410c8137121e0cc400f8045018208cc3368219026e0c2c0d584048433094412b86df09b6086410b80b506761a2c1db88730b9e09d219dc91d03f509d612882570dbe136c10b8179043202d409b840107ce1d641cc83e10e5900d601a89d281db092c126897d03f610c401583e481830cc413a8331008a13941c682550dea096c12b801f01da030412589ab07ce04dc12b8251076a0cec21a86bb12da21dc35944358fba07ec34f868f0056058426c82190196177219dc9ab07ce04dc12b825106761aec35584d90432085c05a817907321acc1f0c04d0ac50e6626c837511250cee0fd802b02e6058422f82ed84a2273c2f084db104903061da84fb0b9617542e687a90a861e143c788f512ae1614287824b049a07ec0158971122e22a4439833b07c20304176847d0a7503b612b83b5045e089434784350b9617542e685430f0a1e3c2c2886b04ae0ed412684fb0a1e1b3c364861d04b6096412a854b0ad203b41cc83bd0b9110d612b8225026e0ed44d5840507ce1b5412b83130a5e15fc366438d866209d412683b506620114272824b048e1bd41c681fb00560f941fdc43107df100c01b879487cb1f743f4896a87c31a1435f806111750e36198804509ca091c37a824b049a08bc218836107190f061d885b0871b0ed409b840509f61f0c1f281ab83561e521aec045003e089413a86a90dbe03dc3ac835d11b215fc39640f787ce03dc2aa83858f32210a1b0c3b10ba90d7600f852e84cb162c2c782650ac2261a132c7a90f161ff413284b103ee07d42918535093106ae2c785610b1a1e142c587a9026e100c0d54275803e0114119866d030b0934326824b048e194410e802680ff0934326824b04ea25f2024c32d01960d82022c233003e0124022825104ae095403f81c10642092c325876d0dbe1bdc42082210bca17bc2d98543030a1d643f583e7016a280410c882103f600ac4de418584421384479821880ff095412b835d026e0b240c2807f0d8617f436e418584aa1b140c286f7076e1a2c03080a113850d7633686510caa093410e864c808b0114190813704960c443b64321849619b2022c045026e021c12682f1848e1e2442082ef85e21b0a043c2e90ed90126119801f010e0bbc024876f04960a46233876c809304dc16480490d521a9c34c83b50521012602483b7049a061609b82c9030a1db2024c1370592012403f86c304aa0bc637a819d8d12035e03082ca80ff0ed427d813704b2096c273853d0bce17b43c285d112ae0c2c20284790869012609b82c904b2096c12a82570e82192c3b686c50d161b7c37b88410bde150c2b88251049e16242a7807f0092035c221819d016a12dc44842ef84aa19b432a827d849a092c32682758ca20876030893e810f08cc00f8045026e021c1c686a6810f04dc16484670e2e1db43ca84fb076a162c2c687c306ba1ea43c783e5077a0a4a022c6570c1a19b433584fb076a139c29e85e50bde17b43d485950ba209d4291888b0ba611fa00fc01f0366011404382490351075605e83348353262c35e414b84a2095c12a86d701ab009c28387f7035208f2043c80103aa1a82022c1b3003e1a0c043804501162562043c25104ae095436b80270a0e2624178823c808b007c0d9814b06420f0413e86a10dae1a0c1c28133024e1434229875d008a05f424e80870c16160c2b8820101aa0672043c523095212c4177871c808b1a8431d87330a9623dc26b85070dae1a8431d870b0e660a3420c82ad0f4e0e4c10e8751017a0f8445180450b76160c043421d925a0cac10e82a287270f7c1c943e1817a228c48080da870b1c2c39982770b16163c3c587a90ac215b41f08049008a1ff41c284b11071) (ReplayFast.packedGroup 6 0x44e19882570dbe043e112802f137e276a071c0550cda015411880a70d160924362809f03f602a410c4055822613ec082805505fe0c1447a860708be154439b824b094e106435a847702e610aa02ac12b020a001419881410496091c01380e302aa00bc02a847703f223e202ac331000a106427d824d09ae0fe4234815d04ee0494093813300aa05cc47c842d0916120c144802d054a23a41c3892d057a0104087850f075a10441f187d50c061e143f08158821f13ec2fa85fb0f5216bc29187d506721f8424e863703850156099812708d213ec35586af0c321acc49686bb017a01542ae85f5077a043c0ab856702fa267a02ac6ab0d6624b435d80bd0c3210cc3c585b302ae0154451415d883213ec26b83310b1616343c587a90f0a148c24a89b1087a05e40ab817311f210b42458483051200b43f082a5125a0566340862500c2028416e41578d561acc100892d017a1aea0aac24d02a7117c0a8c6850d7e01844a140e3820a091c013824b049a001411288f1137e00ac234867b0d6602840714141849a041412a8257004e092c19d824d000a0cc422f8141044a00be26b87bd123e058c017414184a2135c3428225042e063405682ec82570614094c24b049a029c33882310649041608280f682471e143f04105820a044e126824b048e10c4013410588a60934343824b048e1b04077802681ef1aa4229876a81df03bc45940d1849a032647888b302c2092c3604085810a1b12061c1450bc5030607686a8817f01fc336405b8b22016a00fc09f003d015e44a80570c5226d205bc4510ed102960b881610bf102660fd809f0065021e3f388c8810b23c404f8940810327040b1842280d31e9c0fd809900560a1202fc76d1192141c0a3823c80a7195433685070fee00ac11e8097028e180201ac66f02d6178a019c16d00a5008626f887e803f007c0b3815d02d6176a00fc68d02e205842ee4005800a08cc332803500420cc402f8761003e054401986a100d21d7c273808101fa179c3c285e50f521e2c385863b0e6607ec110839f0dad0206124868280d308bc0fd405f849600d2010c00500661a84198825104ae1b5c010822100be1d8446881b280bf093416c4035800a00cc35082330cca18ec35e805f0ebe139c2f285ef0bce1e2c3d485950a861e1403480350ec217f4095825d0dad00d6002894f000a00d2034c2570bfa1b5a02fc005006606a43504037820a2232019c0050066119c3af4033800a00dc01981590eb60544478819704961d84229875d09ae23e420c8481090e0a8c04285050f4e1fcc1d4843d0fee09040f386fe8067001402f87610d7a00cc2838069075a24ac47b4033800a017c3b086bd066200dc0a888f10dae00cc1198665004e07cc38a80fd12b6114c3ae810912a2049413b858b0b1e1e2c2b0883d0c2a159c43280b502f21d4442d872480d3001402f87610d7a141c229875d00d203f4279895a80d3135c002803702a223c436b803304661994341890704ee162c2c6858f0f0a158445480890ea21c944b1837507fa048c1ac83f480bf00144ee80fd12b600144ee86bd00c20b9a01bc331000a007c3b082e7000a0cc400f8761049600da022c165106500de1988005003e1d8401ac9dd01fa020435e40338066001412a86ef04ae1b5c12d825904a208cc33280210ebe139c2f785e70a861e1401a86bd105a055c0a9850710560eb449485850a6d00d6119800504a2095c36b82550dde008433281ad049a04ac3b04033800a0cc400f876104aa1bbc1268683010220b2010c22511e2136c4478217005602540a2801a800b001401b82e900be01140028033006e00d409b82c90e2e1cf43538689059605043f482210dba1e542c5858f00d21ea42b083af0766036406f80b7004214d42d284fd12b901a609b827a80bf00dc00280c2806b00140198037026e0b2420183ef075e0ecc01a87950b16163c3d485e910821c5c37a8501052500d60028033006e00d404380c907dd00de1198005006619ac01a866d006e193c22a864d09ce17bc2ca85e50f52017c1108653017e0eb44f486550a020a3c2924037846600cc233866a806702940198027000a0a2c1218068806703040528005044a08bc01b868f01ee00d435481370a0e0cd413b80b50b1e00cc2b0836f062e037c1d6804b0a36034423b811281870edc1454037814a030406180270a0204dc1128005008a00dc3ca858b0b1e1e2c2b086150332037a01bc4030c3a1b243ca858b006e1ea41d783b30525030e06180a5000a100c09480330f2904a605280c1000a100c0618507026e089430f87950b1e00dc2b083b7114e219406f867305f613b43668043014202b403087f4818700d406080a5000a089436f81370e3619241b0830b0e82100c1f783b304ca1e52052c23301820894329822f0c9e00d40028045014a193406180270cda0544198893f025209dc12181250ca22544084c109079a01c42ad81b703a104a62c5878b03361852061c233018208bc32780350cda029432684530cd201140a88331127e02b4279865102b2199c47c848100e2030a052c0c1045e08941db81310466193c01a866d06620aa433385ad0f6e196c3318375025101a605283af0766098a00ec9c30d15001e297878c800b00d4022823304aa234400386550dea00fc3108221000a1a42003c233008a)) (q (ReplayFast.packedGroup 6 0x35c002801f0c9a0f5c227845b0246057c0d5866704d206fc251421b883e086a12dc4df0a7109662708062849f137c2e3421b85c227da10cc70f08f5085e27d82ae83df13441fe41e1899a225a0eac5070959019616b806483a7137435b4039807223120e8c41d0b4d0126270804883930f441bb41b389be1c7a081c3310205066e15d84748317078437f4087814e088c192401f803a09240438197003e017a043c123010e119c00f4169883205a2091c1230cd502661f88410810f021c361401f8446007a043c223010d017e2fe865080a7095c04c80530ce6029c32940538336017c02980d682bf141c32686690356199c1eb89890316137c3f9815f10f5066e04c82550336200c32a419b8132017c12880d7000a03ae283846708b619bc35183d7047e0e4c0df80ea81c3029c0cd409981ae026412b82550d8e194c12880e104921aaa070c507116a038204cc05f01ae06cc029c25504a2014c1138021032e026405487e9013e178422485ea80a7088402941b384aa06cc32a822304921ab40dbc7e703f6027c25241b381fa017c12880d70246066e28387f7044608f404f88af03f602a40a382dd01f201dc06387010efd048e233864e81d30f4c07440538a1a014c0fd405f81ae007433582550dea095c36e82510a1a088c02f81fa81f70abc29289210335035e00e80fb0eda06cc27385e70f0a17bc2a185950bca1ea43a0871b0c92048c06b81b70dbe049c0e1c925000a0fe409681ad136e02f405c854f0b8a24c429280e7077e2222093c4e70bde16544928543000a0fe40e1812712bd070e27385e70f0a17943d4878b03dd06de09180fb0366035c00e876d09ce17bc2a180d3044206dc3b5818b09be086c05a81ad0d16070c1a380a1034d070e00e876d09ce17bc2ca8277024e24942f387850bca1ea438d8649000a070c29280e7095e0baa0e1c7590ed60f8c35b84650e5906de07d801d036d06b609680d881af00743b6819704a2095c36f80d7035906ce09180fb0cda00743b6844f0ed616a4124824503661bda0dbc44f0ed906ce36288230c7906b6010844f0ed506ae33487270ccd03ee27d81ab035a03ec27385e50bde179c3d485950a861e143c788f50faa148c1de8497093a24944908395110506b60918255049606b401f85fd0d5906b6091824b049a095c19d8197044203b20ccc24d033106ae09181a9032e08b407641a984fa091c32a401f803e07ea091c01d02460a44354419b8a46149424e85be8333092c0ce412382460934125843107fd064601686f28247119c07dc01d0496091c12682ee8127114c34f407f849a092c03f80a7013e0c02017c02f01f5009e0918602803b009c048801c80b708bc0b6805a812308bc403405782da23c2013c02700ae02443b14057800a015c29589d700390246013800500ae007411787cf107d009e0028057003a111c013852b045e275c3e78728804f001400e8027012501560968334804f0014295801d045e275c2ef87550f1a1b6c05e8055004e20f4048857a80ab14ac4eb805513161a1c0c2c2490d81024e295822f13ae19a43ee80a701260924343417d845e1f3a0b1c4510cb504163c2827e81271b04049865080af015c00e8005020a08bc27283f902aa27143b5868b01021ef409686df02b207220aac22f032e03b2082c22f032e04140aa838712da238407687590d161b7c0aec12d02b3095c0ea4105845e03f44e2824b015a0f9202bc01d00ae0012049c38b0f79015e117833101260e1c02b80be812708bc0498105014e1ef40cb8a0502ab1144076872c828309343624105845e02fa049c38b017d00760498005003a0414198852b0282193c0aa802704aa044c1c387c50afe25d4352869f0d1e03ec0f9896482ab141c3dc851713a20f14240811c828314ac11884f7022504160498005003a14ac0a08027048a090c337868d07ae076c082835312a5050628380550282145c28c89d1078a05520a0c507114204142428519078a0472049c005003a14ac0a0815910ce21a425c880d0126076c3f64159803a00142958141070e1f144f0415789b608941044155892211bc120809706650506002801d13b604ce19881138a56044c04980270fda090c1eb81db037e1474282812b890e1c42049c50700aa024a089c48902e604143ec848f085e140c28288da81c71fb408281130a32038c28b41138a061414404410587a6123428e40ef84a200fc28387f7047a146428b89d1074211bc47f40e9878a1cba071c485078a2022049c5170a32274424083c510120924388405587ae1eaa017c79d107900b634380ef0d81007607180550d52041426b84e5000a0fe41988113021e1b7c0998767005a162c3c585b30f5200bc049801d004e14040f984b50a4614942b380e9092a0f8c0e481908127106436f86a903d211a4156872d125a1df43ac402f86620014082805501c61aa4089810f026600b42c785610b161e2c3b386df01121cb41c3892d025610a43ac402d8ece00bc0698277024a04b4345802d0706000c36283c707aa05cc4a4848311f100b60fc801d8d161d9c20c86a909ae23e421682f7005a028400e86ed0f36024c261892d09260b84197413380aa117c354401d8d16028400e412b8b1e15842c587a90f161d0438d86490a46149424e83e307fa1d6405e856707da267a087c331021d) (q (ReplayFast.packedGroup 6 0x7436e823504ae114c3b480510eae1374032868907ae01a437a89510a02049413b858b0b1e1e2c3d485610c2a14942918179018101a634484dd0a0e07ec28d82cb0fe610840a284691235019600e84530ed2137412b801f025a09dc2c5858f0f161ea42b080890e560acc1b881ef06ca0c52028c01d003e012436e8257017a015434480d3032e08d405081fb08d60be2024c01f00d2019425584cd099e131c3b4807d00921d7c46c87950b1a1e1415f868908be02fc078404980fa01a403284c7099a1da4425801f000e1434069833100a21bd404083d712a21dc4323813b031e0b94207840b0092029416584210362053a040c065098e007c0038069109613343b4807d11a6014632383310a0e014203ec065098e01a426687691096001c00f833104a2095437a8507010214c40ea87be80cb119c042800500d2007c003850d01a60cc4323808709be019437a850100fa02cc34483d712a2049409d8277031e162c2c787a90ac2149429180c187c6125406088650e55030615983710aa502ce032832280fb1bd4280800507f2007c003850d01a60cc43ab831f048a1a241eb8951024a09dc2c5858d0f52149429184970209019604380690c8e02140028007003e0cc4283806500a30204135826900fa02cc34483d70276146c3f980bf09a6137c323831905660dc44b3841110a2111410d84c108420a1c42c87ff0532014416140bf831a0b2a059c2690a0e137c07e812d04ee163c2b080890e560acc1b8896710a20ccc05985170a360f4c20388590bae107c23882128167141c3f9846f10b212342a38779037901960038507010e137c0348085000a1d5c032868907ae146c0ce87f301661064165818d087902ce0e085070a36137c19884690e560b2c0508421031a086c3d3849105aa0cba032c01f000e04b413b858d0f0a0be409c88cb00c9021e03484530ed1021612a80bf010a09440028069003e001c06084670103141c26f80d306620be420c8081010e1e9c196832b01661bc43d840c188ce021426f80070a0e0cc412887f7013a130c20c80c0813b02743e540c180d20be2042c255010a02fe23386f4810b0944002806913be119c003850701021a24042851b07a60f141248859115a1b0a042c4890107092436140818a0e0f5c1dd8393037e2162034c01f000e139426d801d044a12ac26684cf00d21bd412a80810106048c1f580850e4a1e542c68785057e090c33d82250d66028447887e702f5021626d8225000e020c09184e5003e007426684cf00d21bd412a824511b2090c0ec86bc8107007c00384db003a089426684e5099e01a437a82550102034c127880b048a2042040c6d102461d7446c896d0e5101a626d822511ca065c0fd808101060fac4ed84190dc201a2041c22503f600ac25580d3049e1ecc3c6880b012a14ac408888f0ea20afc12883c08103141c26d86d11372048c128875d026e0cd405a88ec800f001c06b84d1098e1b7c0f580d709a2001c1ae86de800f035c26380070eda07ac00380d7098e017e0cc876c800f0894003805f00a60302003c05f021e001a02fc0d7099a034439c401f8106007c26384d100be1c3c37e86dd06f213a202fc0810106007c26384c5044623940538085109614cc062805e810b007c04182230102131c26780848103020c00f84c709a2020436e822301d10206041801f09a2151404182310102007a041c01f098e134432983cf0cd6047400f84c509a2194c263866b044a1ba405f8083079d02fe00f84c709a2194c3358225017d0216262833111ca0214053813d018a197a042c6f5014e0914042413d93ea0824115411d81ca193a041c4ab023a1bd412280830c99048e1b98208823b239404181fb00560cc432680b3002a1f6c0348439132a26941f185490cc903d62cf89c081d3020403f876c8103029c0408085898a0b444084081849a09240424053810214bc4eb401f803e03a407a80a701ae03a4029801d003e03d408e866b0c9e1944227845b0cd205a4333411d8486029c32a40f58c9a03d43374053823a029c029411d803e03a4337805301eb08b4054809f0fd2178a029c0d7003e193400283d701d2193c00e80530a0e146c3f9844f08b6119433486670cb610640b687bb085a198c14487d681d3007c00e84670a6619aa00fc01f01d2091412486550d221f7c35640e988ce007c191408789ba106428a846a80cb1064407842d0de2002c235401f80ca04f4124801f01ae119c227845b0a0e048c34686a50d4605cc08e406581ae0924328813d0a0e03f400f800508ce193c043816703da00a4074851b091a07143978241047a03d4139402990be00a4032413d849203f400280d7003a19ac361805305f2141c495809f11920f140da8332824708b405487dd013e1fa42ed411d813e02a42ee81b508421842043c01d01ae014c28380050c9e19440b381cf01d224ac22d866680a71a9c40d866a803f014c00f8087044e1822043c11d003e014c05380870fd9047600f805301ae007400285070a66119c227845b08ca03ac33786170d4a1a8c34b826b04d204f41eb84df08320e2403e81bf0726130c18c811d0746104202fc0fd048a1fb411181b680a7001402980d7003a0cc4335812302be19341eb84e70caa14342f7859502b6090c02f415b82b6000a0afc123048a1952091c01d0cd6) (ReplayFast.packedGroup 6 0x216118822f0c9e0e04452407f846208bc22f864e80d305e44f840398462093401d40018072001c00087d280bb01444e34001807202ac003803900020174382869c80bb1b4c268823302521d3c11d84d700ab114c3a540398002001c330866b00721e043274039807219a426b84f50ca6095c1be836d07021994331865b07ce165c098803b815e193201cc43309f1000600380390fa600e4000800700aa02ac26d869d0e9e03d411d874b099a00ea02ac0ed0003001c01c87d3007201fc0cb800709b6017402a823b000202ac3a5881706f2157a02ac00700fe015401c405d89b61334119823b00ab02ac3a74039800e01fc330866b0cda136c01c866900aa0c9c05780490fce11343f64055849e012605880a30c0100e601c88e08087052440240398702058a017c37d02ad001e0178039008601240038255007e017433a4049808600e401780490d2209540034043807200bc263801f09ce179c3c285ef0a8616542f287a9009204b41228937125e1a4437387190bfa00fc0e186c6807300bc0218039000f131c00f84e70bce1e142f78543122624bc00f84c709ce17bc2ca89250bca1ea418185e70f0a150c00283f9000e143407d4039808600e4003802f098e0014128825701d6015433983d7077622dc3ba405584420082021c02f098e007c27385ef0b2a04b413b8257000e007c01784c709ce17bc2a181ad016a0944021804f0072092435581690ee9010e00382510a0e095c00f802f098e139c2f78543035a02d401c800500921a3c10f84df04921a3445684151256116c3514039800e00bc263801f09ce17943d4878b000a012428680d30662010c02a8303007201a4110877b0992113c389812680d31fa422788b280ab141c272825104ae1fdc075806900fa19cc3d183d700aa146a03ec22100fa13840fd87e9115e032c015893280d3141c11e87f701360274027867309c60f5c1dd87a7116e11cc0a68424809f141c11e87f70442013c0fd87e9115e00ac04b82de808700bc263801f09ce179c3c285ef0a8616542f287a9025a24dc497804304ae0c0c0e14043805e131c00f84e70bde04b42ca8277008601a400f802f098e139c2f78543035a02d4128877b00fb088441b4069803e00bc26384e70bde04b42ca82770086001c2838251047a007c01784c709ce17bc2a181ad016a179c3c280050492015428d83ad07a60f14454862503721aea02ac507047a09bc3bd804f8bfa08842a38214808700bc0248039889e1a92017c007009e01a402486a70dba13440028027005e010c344807d00aa1bd41eb84dd010e182c2c187730c2a05a40bc8765010a1214246885907e2074c01c40858a36021428185050596077c2774087800e013c03480490d4e1b742688005004e00bc021868900fa015437a850109ba095c2918495010b267416540558d120f5c3238507033a146c0e087f300aa04fc080844a80ab07e41eb85070a36015426e82cb0842061c3d3844513020d5c1a8849105e61042021c323005e009c027806900921a9c003805500861d92041c1ef062a0f8c26089470951015626e841902da1e9c1e5842a8087001c283801f025a009c01784dd009e01a436e84d1000a095c02a8277016a16343c280430a2e146c1d68407081a0e3a021c01f009e01a436e825700aa02d4013802f09a2001400382490d861214246885907e20cac41a803988ba1caa017c0070092013c034802f0d121b74268800507ae1da435380390ee6010c22387648087059c4914039800e013c03486dd09a20014017868907ae1da424d802704ae141c28d84770072182c30385950aa209dc2538125016e111c187872b0eca0dc404c86f080731a2424d84a9088e0f8c3b280ff0de100be0278069004e0d1c36e87690e7a1c5c00f812d0936134400283f904ae015413b80b90b1616343d48785118e12a425784fd09fe24c417582ce804f013c03486dd09a200141fc8257003e012435380070eae02f40138433005e1a241eb80430dea07cc41e89730b021e2c2be83ed0b72162c30288a3124a1dcc1308169007211743b240438a1a141c28d87f30d121d5c05e831f09a21cf438b82cb030e10fc156834d0b6a1e5c3c28605042e2724292402f82ba007a013c04f00d21b7400f8757017a1da415c8027005e1bd2013c007009e01a436e84d1000a007c05e82570ed2126c040855d035a1a241eb85070a3611dc2ec85ab07f21cf438b821701b6231c02184a7004e02dc1878289058a1caa03ec07d0d4d0206268878b0f5226142b340698092001c00f801d0956133c26886fd0d1e08bc2138677134a04b436680850dad013e02780490d4e088403e80690d1101f6050874280d3013c02486a70bfa020a027c049000e007c26d801d044a12ac26684cf00d201f404080fd014223c4019808707d6013c1f940878d4a022c4594081844a241c04083eb01ca1a5c350866f010b0c4c3f182be81031a9434385fd030901f634f80e50da101a629584f080cb094412a80d48093119c024405184a2095c01f87f70a0e07ec11e802b012e0c6a024c049003e065c028800509a21c3c37e86d700ca2364366892d11d50196003804900a2001426886d700ca1b741288119007d019600f84ab057e15242d8851f07610146024800700a2134437e89a50db90146024801f032e001c28680d30662)))) (q (q (ReplayFast.packedGroup 6 0x9c1a3802f0c8e000406980070e9a0d6c1e8836901ae0d1404581bf00721074150825907e219643d186fa811700bc0138347008a001c1ad874d06d202bc34483d1068a0a9c17b851b0a0e0c8a042c0af0ab101fe12b80bd00bb0c1c2b3838504f1014e122805a804f01440178001004e1d34029807f005e1d5c000822102b21b72028c02f09a61a9a026c087005f00bc0268035845e065c4c5808b015e07ec051816b0a9a00d2026c02f1316022c00386b9035e010e124867e805f00bc0218045009a001c34e800101a602bc02e83230cdd01360178043008a013400080d3015e014402e808511560adc20c880d0fd902161b68225019a1ef415b405d864e136402e405186da0242026c4690099010e4ed8001008a00bc30b80d3000e1a7402180930de9010e19384d90a0e014402187a680a30db426c832706c6141c47888ab100a113415b404d800e1c82017c051008a000402680850dea00bc34f84cf003a1a74049c0af110d02461e889a1007312fc2818505007100be0178091018200bc049809181aa0372017c1a3022600bc057828d0122114c3944091848a038a042c50701a6021404c872301ba1c941f380910e1a1b3204cc0850346034c06a8091051a03b2042c52b134204cc28c89d10a2e0f142408634809b01440228001010a1bd404c804d018302bc122867a809b0134060804d0132024e0578092809b02640578085009a221a071c4590d0d0136026852b0a8204b407141018e6a00743a340d58112007406a874481bb204c00e87208133022404c4093809a241c2a040858a0e02144d080d30122024c06e87230e4a03be1f3870c81bb141c04289a101a6024404986fd01de1a843a8804d017a037407fc0af120d03be09b84690d3e02f41f3830704f214fc10840ed93ca046422981371276165a049c6cd0daa024c36b409189b6089447888e512160514402408581a6021437e801d0d3a1d143698721017a013404880d58e8e024e09b859c8123141c0ed867f025a0372042c50709b6089447888e5121600ac0a2893302ee071c470852b0721017602e88ab056e10643d340518002011412a80510de90176193836d09b2141c3d38419056e043c1e8810080a30144286822f00ca0172028c0d3010a095c12880650fee0244028861f0f4614ac2768529000e1bec19386d28123095c03280ee810b068c283825704a201940778051047a13ac0c58195088210fc23981e480a7028c3a14045808a014c40f407f825a016e057868880a7017c022c00100a6024439680450ec2024c02d807f010a1cec00e874f045e1b92042c2290dca096c3a78739003901fe09b875912320f9c46b405b80b6136403f873b003a021203fc4d905b605bc03f405b8ec2034c398875901aa1b7c12b80bd060e016c0bc8200812702440a186a8810b08dc3a7407f8e7200743a7836d021d011604880070e9e011403f822f081101fe0488053008a001c3a781a300fe02143b5407f86fa135c20c87bd133223a421d819f00fd0216228872c808b0244003874f06fa014c3548093010a1364229876b08321f1402280af08261bd2042c6a90e5a068c22c80850ed5024e048800701da1d3a048c0530122024a07dc3e71221030e05880a30035024e07f80fb0126030a066c4db064e0d8c3d7898d019a032c1cd83a50209043e26d832706c60adc3d7898d019a02541cd850b020b26cc1aa84c3083a0a02061c99b049a02bc47e409381fe03ec0298001012607aa060c6a10d3e04dc1f386e281270db40d180c3020a034c0878219018613ec049824d0181024e1b680930ea9046639284590eb9043e1b681a304ae1a3c36684590db6041626b8419087607a447c833d085a11b4261850b0541030e1b680c281730df405c4045864e130c2848045080e0f0a080c32710a21b2c31640ff80a6024407f40eb817a03aa07fc1eb01f6014c125824d01fe00b4229843081ff0df426b841901fe02bc33840eb8f1616cc07540ff82e610b419f8343008a130a07dc1eb000e092c12680b30d7103d612586b881d3001c34e40d58e5a14bc3da89ec80a7014c00080d301aa03a41b680ed11560adc07a86a9045e1ef207ac0d50ece118c39640f18f521e2c2808527107903b6057868b049223c405189410d8903a606a805301da1aa404580e881db0354000805301da1b7c3968759017a095c02680dd025a02bc34540dd863a0372076c0d500a6000406984db044a07ec05180b11396242a074c0a30162186a06ac0d501d103ae458856681d3091c125824d02a21bd206ac2470dea0354126824b01da08bc21840d581aa014a06bc355108d030605786730cf61a0c02680c081ab093423180af0cf5030e06984db049a089447880af0146069c05880c281a3136c41840c5815e1a0205cc4d90b6d025e057868280a7025c05c84cd09a2001c3a580530da502e605c80968183095c05e88de812f001c04b40bf800e1d2a05cc01d0e9e08bc12587dd0d7102de05e878b0102047c10040b38cfe027603081ae8133007404bc19b0e4102260038816810f001c3a6408589ae1064474843b03d201fe23688f8808b12fc284850b00730a841a24001800e000401c874d015619aa01cc2310cc201fc11880390cda08bc327808509f2135c20c87c5009207e402287fb085a121c28885bd098501fe118807f0ccd) (q (ReplayFast.packedGroup 6 0x17b42e885e50f16006c04880330082189c317803d004e190c26e83db06cd02460098033099600bc27389a30bdd0236009802f0012004409b801a80bf00cc2658013005e139c2f287a90b661e2c004801100be006a03ec1350221017e01980bd07ce017c1a584b3095e081c4bc8437092a26c432140298066132c0098087005e139c03e808900260024008801b0c7200a4019407d80260024008807f008200f41af83e30bca1ea43d7807d0113095c0194087811200ca01cc0af0bc500ce30f80330002119c01c40338c3e137c26d8087041e00ca045c24d0bc500ce3238077002207ec224864108ce00ca043c61f09b6191c45784df00ee088422b8616810b01d4009879f047a0eec137869b05c5020e0098009002201fe003861280fb13744d48077810e02143b58507017e01dc1e483d907ba17dc34382490d8206e4051833280ef02143b5808700ee141c00e882a80ef020c34382490d82020c04380850ed6141c03b80070e9601fc1e880b1014607e44d6820b0bd6123403e88b5036a046c139806f03ba1fc2042c24d010902262658232810f1bcc122808581061a1a03fc0a30fce02c42f5407780ee001c051874a80ef02fc05885eb034a00743b480830d0e02c42f586a500fe021420e824504921bcc36081d111de06d403b814f041a08f2042c4610ec501fe03f81848107001c057874a80ff05c40b085ea80fb1bb44d68241111a06d424840778a1614242fb406985c60064007801705020a141a2406584be03c2031c4dd00c5017e1f3834e80bb001c330401d89ca007202dc3dd0a39016628e85190a0a156a02bc509066501561b489b280a721540b281750505013e0f982530acd01363d285c30a2d011611f807d0136013a01fc4d501d5009e0258047004d00e647282210c2d00d61d387c0805f00440048600804b088c45780a70fee038404f87e9015219e402780c701f1000600e8035004a00041ec818907a20c24026884d0d85009e1018205030606044244001806a009400e80270002011436e84d104ae00bc3af80290eae0dac4d98295061220aa017c035004a009c00e803f0a360dec022800101a602bc3448249048a1b0c37a8485091a00e442c802f046a0ca40068161036a22d4139806f03da1fc2022c025006a0074013804505360134361848902e619f40c48416809b00740428024808b0074012805b003a1d9412486c30bfa117c353403f86f60f4425f884f061100e605180a503f500d600e876d03d6007402f402f8c8e035c25d84bf10090096043801d804e009400e84d906ea2252014c0bd007d007600e80350049007601786fd003a0004369874504ae02f40148039020200fe1f3805c8073009c0be8024805300a40aa8024805f00940728027004a136c11486230da200743a58057088e1d22012c027007200bc1c084d9064e0d8c012803f12da15fc0f881f90a26028c14f403f800200bc0138039007e034c45582b313c100fe01780270702238201cc027005e0e0401c800111c20134022843309ae188c01f805300b2015407788e280b3000409b802705761b5436786c907ce1e542c585930b661ea42e883490952209c06782b1092e13fc44e40538002009c017838111c200e40268045007e1d4436b805301fe09da029c0bd0b16117c3c580810eb6080424a841900d100fe0178039004a009c000825104ae052c01f82970c3e08f40c5805312c2107c23889f080a70e0402889ad0fe627c2026c6fd0d421a7c34783e700fd011600080d3004e00bc15c89df07020112017c0530072009c0268375000203a4003802f0e8e1b4c12b84d10f2a162c3c587a90105014e013804d044a25b2026c001004a00e4080804d0dfa00743a286d307ce095c386404d826e03a406984db044a23c4032890b08060514044801d0e8a18cc38181af0f2a0cd41f3867f0b16164c05d87a90ba20ee40734039804a009c1c3852b0f8a00e401780e880730e1c1e889a1097e140c282802d86aa0d1414a85fe804b009c01c804d005a009c01c800101a6001c3a7802501ed00b6016802700720136297857e804b0dd426c832706c60acc3ff8025017206cc065829c805b009c01c800101a6091c125824d0dea013402980af0d0a19bc02c8453005a0acc05c4059844a111c1f580c8809b001c126824b0d7219fc4bd804d0da5014e26c896d0afe07c420383c303f22182026c4d10099011614d8025858e0b04046802500b100e601380450072014c297881480a7009c02283810072034400080530dfa1d8435487590ed61b7c0bf8257017a0c1c10040538dfa000427d824d018a159412b80bd01f6025a01cc027008a00e44df805300ab07e442a405380a61aa4123824b049a10c437a405393e6091c125824d02a61bd2028c4c10842035a01cc00101a6009c01c804501ee13ec00082470496093437a85650322031412b80bd03c210c201cc4db11e208944df890b00720e5a022c029008a1bf4026c01d04961ae4123824d01661bd2022c02909f6009c00080d309b623c4112802b1216051401c8193137e01143a281af0c2604bc04a8238808b007426787b3049a02843404039844a136c485807703ce2424447402f800e0152014c74f0e620072013c02f009a00e40268051004e0114017850700b603f412486c302ce20ac01481888073014c37a4027808a) (ReplayFast.packedGroup 6 0x2004c0010486091400484e5001a1d3c2cc800b0089006e0578008802b04b4004c009003a113c3444009800e19fc01c80090496005400482430cea001c33f868b003601e40818042803700241218675004e26b428386810052001c33f801d0d121fcc00f8673004600c400d81a308b6014434240278052001c33f8027064e1e9c02a4009803a1a2402d88410bca1e2c003867f009219bc11682210c9a19cc2658059007a19d4123825303e6013c34582050d0202d419380750072010403d80570b32002201ec03d0071012600e84670d1100e605580a3016200e4024405b803a1a24003867f0156028c32680b100721b8422d868480b300743448027003e1a02019c0070e9d002e019800a807b00f4005405780b2002a02ac1c10fd9011e244800a807f02f406c855d007e0ab4023403b82e6002a01bc1a90cda00dc02e800109ca00ec12182490caa19342cc81ca807706a433680370002139402e800b00761954122864d07ba166402d873f0a3100ee00581a90cda00dc00084e500ba141c01d80610792166402c403b8092017201bc03b006e0874336403b864200de01b850700a900de02e80530cce00dc244803b001500de01b805c80770cc4124803a80ab195402e80af1199014e22d8000806f01dc28d4009864e02140044033802e01f4495402f806e009c017400b800e1ae405786710282001c35c80330d5a141c03380690a36014c031800b01621acc02b80550bb501a600083c907b21c4423286b3053619f4051805680cf000422d86be80670914019867080c71194000402f864e0dac017405f864e12ec11080ab110201aa02bc16512dd015620e87fa8067001c05786b8805f00bc01987910242021a029c4810255007e00f864d017a21042f2878b04ae00fc0408201055a10dc023401f81a602ac00f867e807700ec330404d8b321462021c1bb00ad003600686b900a6015400686b9009a005c4e8804280ab013402a874f002e0ad202ac00d01e9014e125874e808718d402183cd0a3101360228000801b0034029874e801b013428b851d0a06141431a83df00190136029874f091a121431a8505009a003633f800d048a1baa029c00d021900de013802f0739003600080370e9e003428287d9008b116c3a44037849a02ca00cc467000100363a785070e9e145c4e884850c69000e07983bb0a160034001805f0a41000e00680030d72092c3a78045006e006408540458e9e0904037807f008a06f403889390a3101160228240801b000c35c82430dd6092c3a7850704820034022c1bb035d003600186b904861bac125874f0a0e09040f181bd00e200340a389ad03f60bf4033806d04e60884233869c806f148408583df0c69000e04e86eb048e1d3c05680a7035e0b340b0810904da08840018063022e041c0e681b104e100160028083001d00ae0258052803300dc0d740178032005c2838173000e22f200cc4bd0032121c21540198a0a140c00740178a0a140c25e82a1008a005c0158165014601a200bc5030a0a00ac00b801900a901162178487001f005c00c800f00a9000e2868002804b0094022402d80ca00b2043c3f907ed00161e28004810b0da4002408387a6001203fc13f000901f61eb800480ef0f44002406586f60012016c4bf0a0614140164005800a001c0578746800b2774002405181460142002c001000a1bbc03280af0e2900160328761000a1af42728507018601841e489e8800b13943b084c7000a0bd43a3407586d600ca016c1c9005901ce01184c280cb001c3a34061802a06d4030833280130024032404b8012012a035c009100901a600482d280c70024047405f8012112a02ac0090072180416982dd05be017c119806300fd00e6000884109ca00e402a83ad00d1015600480070c2617bc2a18285050e0b4c14082dd05be06bc2f1812d048a092406c88c10bb61e9c4f4820b00aa17842f88447017a008c2f940698012001c30985ed0ba217bc2a182df0506072409b84010f420f8c2f88341034100e630d80070c26093401c406387f20dfc0e4806880bf131c000405380c601da028c05300ed012e0288076808f02dc03b4021804201da020c30d00ed00f64118076806b215403b40338ffe01da018c18d00ed00be15980768053108403b402789ba01da011c4df00ed006e2228076802710cc3bb4011883201da004c00100ea01cc03580230f9a0024055860e801301ac03a807300461f3401984cb09ce17bc2a1801b0c7202f42f2878b009e227c00480270c96004c008808b002606ba013c03303fa01d40398013001200442838273010a06b42f1401b803601ac03a807300461f341b48011015e010401e835f006a0f8c01981fd022a09cc27d85010c961fdc44f40238662020a00dc0870066009c0fb81f5096612c402f86390996004c01784e70bda17442f387850bde150c2f287a900520024008801b0096075c292826703fe01f4018807500e601ac06d8047004618ac19b836b0f99012e039806b00ea00cc013805f0c72132c009802f09ce17bc2a185e50f5200a400480110036010401e83e307d2001c3e6832706d60d9c31584dd00ee04dc01981f703ea12c400980090022036406f81ff008e012c29184a10061009e0098009002201fc044801300220024019802f0996139c046805f0c7200a41b5862b064e))) (q (ReplayFast.packedGroup 3 0x42728137108217b42e8800f04ae0a5c00686d50f420eb40264013844200841288003015600dc002800f826e0c440004005800600040328077005a014c009804b001e0014039400f80060194016807700561d4c00d86d904ae02ac01b812d007d00361b5802f0055002e02980190d4500263f48038800f22640004005897e017a001c00700021394001850d0a5a0032001c0030b1e17a4420800080071d3c00486eb00a61d2400c869d001600140df89ad090e003c3828037003e09dc00a80090dd61d3c0018000803f1d3c00486eb00321a74283825104ae0094369400582da00340028513083610aa005c00d1272) (q (ReplayFast.packedGroup 2 0x440024009885e0012003c009000d002e124801a800f001c3b6400580060014004c24d0035001e232872d08ce1aa422d8767089e00cc0b68034800b00143188000800b000c005800504420022002c007001600340008449000a000c00a86d904ae003c01b400d800a000c009800d006e00561168008801b) (ReplayFast.packedGroup 1 0xc22780008007000c003800b002200340028009000a003c1a1851a800f00740034005808e0012008c03b0009003e00b8004801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450866 : (runProg 6 (evenMask 217) (s2450866,get4 s2450866 0) p2450866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450866 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1362 u28 28),(R (R Z2458 u44 44) u64 64),Z3881⟩,⟨(R u7 Z335 7),(R u101 (R u65 Z1692 65) 101),Z2784,Z3972⟩,⟨(R u74 Z679 74),(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3118 57) 63),Z4084⟩,⟨Z932,Z2263,Z3578,Z932⟩⟩,⟨⟨(R u1 Z38 1),(R u90 Z1422 90),(R u121 Z2529 121),Z3907⟩,⟨(R u90 (R u74 Z472 74) 90),Z1755,(R u63 Z2824 63),Z3992⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),(R (R u63 Z3232 63) u64 64),Z4105⟩,⟨Z1001,(R u101 Z2311 101),Z3651,Z1001⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1498 u89 89) u94 94),(R Z2644 u116 116),Z3928⟩,⟨Z519,(R Z1865 u116 116),(R u121 Z2942 121),Z4012⟩,⟨Z811,(R u74 Z2156 74),Z3335,Z4128⟩,⟨Z1076,Z2353,Z3746,Z1076⟩⟩,⟨⟨Z287,(R u63 Z1568 63),(R u52 Z2662 52),Z3951⟩,⟨(R u74 Z574 74),(R u101 Z1901 101),(R u121 Z3041 121),Z4051⟩,⟨(R u90 Z895 90),Z2219,Z3434,Z4151⟩,⟨(R u71 Z1167 71),Z2377,Z3837,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1366 u28 28),Z2469,Z3885⟩,⟨(R u71 Z361 71),Z1712,Z2797,Z3977⟩,⟨(R u74 Z696 74),(R u101 (R u71 Z1997 71) 101),(R u121 Z3149 121),Z4088⟩,⟨Z948,Z2267,Z3602,Z948⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1429,(R (R Z2588 u116 116) u122 122),Z3914⟩,⟨(R u90 (R u74 Z480 74) 90),Z1762,(R u57 Z2919 57),Z3997⟩,⟨(R u32 Z768 32),(R u121 Z2096 121),(R (R u63 Z3236 63) u64 64),Z4109⟩,⟨(R Z1021 u116 116),(R u101 Z2320 101),Z3670,(R Z1021 u116 116)⟩⟩,⟨⟨Z158,(R u32 (R u30 Z1514 30) 32),(R u52 Z2649 52),Z3935⟩,⟨Z529,(R Z1869 u116 116),(R u57 Z3002 57),Z4036⟩,⟨(R u65 Z847 65),(R Z2191 u44 44),Z3382,Z4134⟩,⟨Z1112,Z2361,Z3757,Z1112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1590,(R u56 (R u52 Z2666 52) 56),Z3955⟩,⟨Z597,(R u37 Z1907 37),Z3084,Z4055⟩,⟨Z903,Z2250,Z3443,Z4159⟩,⟨(R u71 Z1174 71),(R u63 Z2392 63),Z3860,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1375,Z2483,Z3897⟩,⟨(R u71 Z369 71),Z1729,(R Z2802 u120 120),Z3983⟩,⟨(R u7 Z714 7),(R u56 Z2025 56),Z3186,Z4092⟩,⟨Z964,Z2271,Z3617,Z964⟩⟩,⟨⟨Z88,(R u90 Z1436 90),(R (R Z2593 u116 116) u122 122),Z3920⟩,⟨(R u90 (R u74 Z486 74) 90),Z1788,(R u57 Z2925 57),Z4004⟩,⟨(R u32 Z774 32),Z2117,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4117⟩,⟨Z1050,Z2335,Z3715,Z1050⟩⟩,⟨⟨Z180,Z1553,(R u56 (R u52 Z2653 52) 56),Z3941⟩,⟨Z541,(R u101 Z1889 101),(R u63 (R u57 Z3012 57) 63),Z4040⟩,⟨Z864,Z2198,Z3388,Z4140⟩,⟨(R Z1127 u94 94),Z2367,Z3762,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1603 u96 96) u127 127),(R u101 Z2742 101),Z3961⟩,⟨Z631,(R u101 Z1932 101),(R (R Z3100 u116 116) u122 122),Z4059⟩,⟨(R u90 Z907 90),Z2254,Z3515,(R u90 Z907 90)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2409,Z3866,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1390 u89 89),(R u121 Z2516 121),Z3901⟩,⟨(R u74 (R u65 Z422 65) 74),Z1751,(R u56 Z2810 56),Z3988⟩,⟨(R u71 Z742 71),Z2055,(R (R Z3207 u94 94) u122 122),Z4098⟩,⟨Z973,Z2299,Z3632,Z973⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1473,Z2636,Z3924⟩,⟨Z499,Z1817,(R u121 Z2936 121),Z4008⟩,⟨(R u32 Z778 32),(R (R Z2142 u10 10) u58 58),Z3324,Z4121⟩,⟨Z1058,Z2344,Z3722,Z1058⟩⟩,⟨⟨Z188,(R u63 (R u32 Z1562 32) 63),(R u52 Z2657 52),Z3947⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u101 Z1895 101),(R u121 Z3028 121),Z4044⟩,⟨Z877,Z2209,Z3427,Z4145⟩,⟨(R u71 Z1158 71),Z2372,Z3826,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1659,(R u56 Z2755 56),Z3967⟩,⟨(R Z647 u69 69),(R u101 Z1938 101),Z3105,Z4079⟩,⟨Z917,Z2259,Z3572,Z917⟩,⟨(R u90 (R u74 Z1328 74) 90),Z2435,Z3875,(R u90 (R u74 Z1328 74) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1363 u28 28),(R (R Z2460 u44 44) u64 64),Z3882⟩,⟨(R u7 Z338 7),(R u101 (R u65 Z1698 65) 101),Z2786,Z3973⟩,⟨(R u74 Z683 74),(R u37 (R u7 Z1973 7) 37),(R u121 Z3136 121),Z4085⟩,⟨Z935,Z2264,Z3579,Z935⟩⟩,⟨⟨(R u1 Z39 1),(R u90 Z1423 90),(R u121 Z2532 121),Z3908⟩,⟨(R u90 (R u74 Z476 74) 90),Z1758,(R (R Z2856 u120 120) u127 127),Z3993⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),(R (R u63 Z3233 63) u64 64),Z4106⟩,⟨(R Z1018 u116 116),(R u101 Z2313 101),Z3663,(R Z1018 u116 116)⟩⟩,⟨⟨Z141,(R u32 (R u30 Z1502 30) 32),(R Z2645 u116 116),Z3930⟩,⟨Z522,Z1866,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4014⟩,⟨(R u1 Z817 1),(R u74 Z2161 74),Z3339,Z4129⟩,⟨(R Z1099 u24 24),Z2356,Z3752,(R Z1099 u24 24)⟩⟩,⟨⟨Z293,(R u63 Z1569 63),(R u52 Z2663 52),Z3952⟩,⟨(R u74 Z576 74),(R u101 (R Z1904 u69 69) 101),(R Z3050 u127 127),Z4052⟩,⟨Z897,Z2220,Z3436,Z4153⟩,⟨(R u71 Z1169 71),Z2382,Z3854,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1367,Z2471,Z3886⟩,⟨(R u71 Z366 71),Z1723,Z2798,Z3978⟩,⟨(R Z702 u94 94),(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121),Z4089⟩,⟨Z952,Z2268,Z3614,Z952⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1430,(R (R Z2589 u116 116) u122 122),Z3916⟩,⟨(R u90 (R u74 Z482 74) 90),Z1763,(R u57 Z2921 57),Z4000⟩,⟨Z769,(R u121 Z2102 121),Z3302,Z4111⟩,⟨(R Z1022 u116 116),Z2325,Z3707,(R Z1022 u116 116)⟩⟩,⟨⟨Z159,(R u32 (R u30 Z1515 30) 32),(R u52 Z2650 52),Z3936⟩,⟨Z535,(R Z1870 u116 116),(R u57 Z3003 57),Z4037⟩,⟨(R u65 Z849 65),(R Z2193 u44 44),Z3384,Z4135⟩,⟨Z1121,Z2362,Z3758,Z1121⟩⟩,⟨⟨(R u71 Z319 71),Z1591,(R u52 Z2667 52),Z3957⟩,⟨Z599,(R u37 Z1910 37),Z3085,Z4056⟩,⟨(R u90 Z904 90),Z2251,Z3458,Z4160⟩,⟨(R u71 Z1175 71),(R u63 Z2394 63),Z3861,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1384,Z2485,Z3898⟩,⟨(R u71 Z370 71),Z1735,(R Z2803 u120 120),Z3985⟩,⟨(R u7 Z722 7),(R u56 Z2028 56),Z3198,Z4093⟩,⟨Z966,Z2276,Z3618,Z966⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1440,Z2594,Z3921⟩,⟨(R u74 Z488 74),Z1799,(R u57 Z2928 57),Z4005⟩,⟨(R u32 Z775 32),(R (R Z2138 u44 44) u58 58),Z3319,Z4118⟩,⟨Z1051,Z2340,Z3716,Z1051⟩⟩,⟨⟨Z181,(R u32 Z1554 32),(R u56 (R u52 Z2654 52) 56),Z3943⟩,⟨Z546,(R u101 Z1890 101),(R u57 Z3014 57),Z4041⟩,⟨Z865,Z2203,Z3390,Z4141⟩,⟨(R Z1128 u94 94),Z2369,Z3763,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1604 u96 96) u127 127),(R u101 Z2745 101),Z3963⟩,⟨Z635,(R u101 Z1934 101),(R Z3101 u122 122),Z4060⟩,⟨(R u90 Z908 90),Z2255,Z3524,(R u90 Z908 90)⟩,⟨(R u57 Z1248 57),Z2412,Z3868,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1391 u89 89),(R u121 Z2519 121),Z3902⟩,⟨(R u65 Z424 65),Z1752,(R u63 (R u56 Z2811 56) 63),Z3989⟩,⟨(R u71 Z745 71),(R Z2061 u120 120),(R (R Z3209 u94 94) u122 122),Z4099⟩,⟨(R u52 Z974 52),(R u101 Z2304 101),Z3635,(R u52 Z974 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1494 u89 89) u94 94),(R Z2641 u116 116),Z3925⟩,⟨Z500,Z1818,(R u121 Z2937 121),Z4009⟩,⟨Z788,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3328,Z4123⟩,⟨Z1067,Z2345,Z3724,Z1067⟩⟩,⟨⟨Z189,(R u63 (R u32 Z1563 32) 63),(R u56 (R u52 Z2658 52) 56),Z3948⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u101 Z1896 101),(R u121 Z3029 121),Z4045⟩,⟨Z891,Z2214,Z3430,Z4147⟩,⟨(R u71 Z1161 71),Z2373,Z3829,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1666 1) 37),(R u56 Z2757 56),Z3968⟩,⟨(R Z651 u69 69),(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63),Z4080⟩,⟨Z919,Z2260,Z3574,Z919⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2437,Z3876,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1364 u28 28),(R (R Z2461 u44 44) u64 64),Z3883⟩,⟨(R u7 Z339 7),(R u101 (R u65 Z1703 65) 101),Z2788,Z3974⟩,⟨(R u74 Z685 74),(R u37 (R u7 Z1974 7) 37),(R u121 Z3137 121),Z4086⟩,⟨Z945,Z2265,Z3591,Z945⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u90 Z1424 90),Z2537,Z3912⟩,⟨(R u74 Z477 74),Z1760,(R u56 (R u52 Z2865 52) 56),Z3994⟩,⟨Z758,(R u57 Z2076 57),(R (R u63 Z3234 63) u64 64),Z4107⟩,⟨(R Z1019 u116 116),(R u101 Z2316 101),Z3665,(R Z1019 u116 116)⟩⟩,⟨⟨Z155,(R u32 (R u30 Z1503 30) 32),Z2646,Z3933⟩,⟨Z523,(R Z1867 u116 116),Z2999,Z4015⟩,⟨(R u65 Z840 65),(R Z2164 u122 122),Z3372,Z4132⟩,⟨Z1106,Z2358,Z3754,Z1106⟩⟩,⟨⟨(R Z295 u69 69),(R u63 Z1571 63),(R u56 (R u52 Z2664 52) 56),Z3953⟩,⟨Z581,Z1905,Z3052,Z4053⟩,⟨(R u90 Z899 90),Z2221,Z3437,Z4155⟩,⟨(R u71 Z1171 71),(R u63 Z2385 63),Z3858,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1372,Z2473,Z3895⟩,⟨(R u71 Z367 71),Z1726,Z2799,Z3980⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),Z3158,Z4090⟩,⟨Z958,Z2269,Z3615,Z958⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u90 Z1434 90),(R (R Z2591 u116 116) u122 122),Z3918⟩,⟨(R u90 (R u74 Z483 74) 90),Z1765,(R u57 Z2922 57),Z4001⟩,⟨(R u32 Z770 32),(R u121 Z2106 121),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4112⟩,⟨Z1023,Z2329,Z3708,Z1023⟩⟩,⟨⟨Z161,(R u32 (R u30 Z1516 30) 32),(R u52 Z2651 52),Z3939⟩,⟨Z538,(R u37 Z1875 37),(R u63 (R u57 Z3010 57) 63),Z4038⟩,⟨(R u65 Z856 65),(R Z2194 u44 44),Z3385,Z4137⟩,⟨(R Z1123 u94 94),Z2365,Z3759,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1601 u96 96) u127 127),(R u101 Z2729 101),Z3958⟩,⟨(R Z620 u5 5),(R u37 Z1911 37),Z3097,Z4057⟩,⟨(R u90 Z905 90),Z2252,Z3510,Z4165⟩,⟨Z1209,(R u63 Z2401 63),Z3863,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u89 89),Z2488,Z3899⟩,⟨(R u74 (R u65 Z415 65) 74),Z1749,Z2806,Z3986⟩,⟨(R u7 Z723 7),Z2029,(R Z3205 u122 122),Z4094⟩,⟨Z968,(R u37 Z2278 37),Z3619,Z968⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1445 u96 96),(R u52 Z2604 52),Z3922⟩,⟨Z493,Z1813,(R (R u57 Z2929 57) u58 58),Z4006⟩,⟨Z776,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3321,Z4119⟩,⟨Z1054,Z2341,Z3718,Z1054⟩⟩,⟨⟨Z184,(R u63 (R u32 Z1557 32) 63),(R u52 Z2655 52),Z3944⟩,⟨Z551,(R u101 Z1891 101),(R u57 Z3015 57),Z4042⟩,⟨Z868,Z2205,Z3424,Z4142⟩,⟨(R u7 Z1148 7),Z2370,Z3764,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u32 (R u30 Z1609 30) 32),Z2748,Z3964⟩,⟨Z641,(R u101 Z1936 101),(R (R Z3102 u116 116) u122 122),Z4062⟩,⟨(R u90 Z910 90),Z2257,Z3528,(R u90 Z910 90)⟩,⟨(R u57 Z1250 57),Z2415,Z3873,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨Z35,Z1392,(R u121 Z2523 121),Z3905⟩,⟨(R u65 Z431 65),Z1753,(R u63 (R u56 Z2815 56) 63),Z3990⟩,⟨(R u71 Z746 71),Z2064,(R (R Z3210 u94 94) u122 122),Z4100⟩,⟨(R (R Z991 u24 24) u28 28),(R u101 Z2307 101),Z3644,(R (R Z991 u24 24) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1495 u89 89) u94 94),(R Z2642 u116 116),Z3926⟩,⟨Z503,Z1845,(R u121 Z2939 121),Z4010⟩,⟨Z797,Z2145,Z3331,Z4126⟩,⟨(R Z1072 u69 69),Z2346,Z3733,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z269 u5 5),Z1565,(R u56 (R u52 Z2659 52) 56),Z3949⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1898 101),(R u121 Z3039 121),Z4047⟩,⟨(R u90 Z892 90),Z2217,Z3432,Z4148⟩,⟨(R u71 Z1163 71),Z2374,Z3830,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1672 1) 37),Z2758,Z3970⟩,⟨Z652,(R u101 Z1941 101),(R u63 (R u57 Z3116 57) 63),Z4082⟩,⟨Z922,Z2261,Z3575,Z922⟩,⟨Z1341,Z2439,Z3878,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1365 u28 28),Z2464,Z3884⟩,⟨(R u7 Z341 7),(R u101 (R u65 Z1704 65) 101),Z2796,Z3975⟩,⟨(R u74 Z689 74),(R u101 (R u71 Z1988 71) 101),(R u121 Z3138 121),Z4087⟩,⟨Z947,Z2266,Z3599,Z947⟩⟩,⟨⟨(R u65 Z65 65),Z1428,Z2541,Z3913⟩,⟨(R u90 (R u74 Z478 74) 90),Z1761,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3996⟩,⟨(R u32 Z764 32),(R u121 Z2093 121),(R (R u63 Z3235 63) u64 64),Z4108⟩,⟨(R Z1020 u116 116),(R u101 Z2317 101),Z3666,(R Z1020 u116 116)⟩⟩,⟨⟨Z156,(R u32 (R u30 Z1504 30) 32),(R u56 (R u52 Z2648 52) 56),Z3934⟩,⟨Z525,(R Z1868 u116 116),(R u63 (R u57 Z3000 57) 63),Z4034⟩,⟨(R u65 Z843 65),Z2170,Z3373,Z4133⟩,⟨Z1109,Z2359,Z3756,Z1109⟩⟩,⟨⟨(R Z296 u69 69),(R u63 Z1572 63),(R u56 (R u52 Z2665 52) 56),Z3954⟩,⟨(R u74 Z588 74),(R u37 Z1906 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4054⟩,⟨(R u90 Z901 90),Z2222,Z3439,Z4156⟩,⟨(R u71 Z1172 71),(R u63 Z2388 63),Z3859,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1374,Z2480,Z3896⟩,⟨(R u71 Z368 71),Z1727,(R Z2800 u120 120),Z3982⟩,⟨(R u7 Z713 7),Z2011,(R (R Z3179 u58 58) u64 64),Z4091⟩,⟨Z961,Z2270,Z3616,Z961⟩⟩,⟨⟨(R u65 Z71 65),(R u90 Z1435 90),(R Z2592 u122 122),Z3919⟩,⟨(R u90 (R u74 Z485 74) 90),Z1773,(R u57 Z2924 57),Z4003⟩,⟨Z771,Z2112,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4115⟩,⟨(R Z1046 u5 5),Z2330,Z3710,(R Z1046 u5 5)⟩⟩,⟨⟨Z179,(R u30 (R Z1525 u26 26) 30),(R u56 (R u52 Z2652 52) 56),Z3940⟩,⟨Z540,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3011 57) 63),Z4039⟩,⟨(R Z859 u89 89),(R Z2195 u44 44),Z3386,Z4138⟩,⟨(R Z1124 u94 94),Z2366,Z3760,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1602 u96 96) u127 127),(R u101 Z2736 101),Z3960⟩,⟨Z628,(R u37 Z1912 37),(R (R Z3099 u116 116) u122 122),Z4058⟩,⟨Z906,Z2253,Z3512,Z906⟩,⟨Z1220,Z2404,Z3864,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1389 u89 89),(R u57 Z2490 57),Z3900⟩,⟨(R u74 (R u65 Z418 65) 74),Z1750,(R u63 (R u56 Z2808 56) 63),Z3987⟩,⟨(R u71 Z739 71),(R u56 Z2031 56),(R (R Z3206 u94 94) u122 122),Z4097⟩,⟨Z970,(R u37 Z2291 37),Z3620,Z970⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1447,Z2613,Z3923⟩,⟨Z496,Z1814,(R u121 Z2935 121),Z4007⟩,⟨(R u32 Z777 32),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322,Z4120⟩,⟨Z1056,Z2342,Z3719,Z1056⟩⟩,⟨⟨Z187,(R u63 (R u32 Z1560 32) 63),(R u52 Z2656 52),Z3946⟩,⟨(R (R Z567 u10 10) u28 28),(R u101 Z1892 101),(R u121 Z3027 121),Z4043⟩,⟨Z876,Z2207,Z3425,Z4144⟩,⟨(R u7 Z1149 7),Z2371,Z3823,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z2753,Z3966⟩,⟨Z644,(R u101 Z1937 101),(R (R Z3104 u116 116) u122 122),Z4063⟩,⟨Z913,Z2258,Z3534,Z913⟩,⟨(R u57 Z1251 57),(R Z2432 u127 127),Z3874,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1393 u89 89),(R u121 Z2525 121),Z3906⟩,⟨(R u90 (R u74 Z469 74) 90),Z1754,(R u63 Z2821 63),Z3991⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),(R u63 Z3230 63),Z4104⟩,⟨Z998,(R u101 Z2310 101),Z3645,Z998⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1496 u89 89) u94 94),(R Z2643 u116 116),Z3927⟩,⟨Z515,Z1846,(R u121 Z2940 121),Z4011⟩,⟨Z799,(R u74 Z2152 74),Z3333,Z4127⟩,⟨(R Z1075 u69 69),Z2347,Z3742,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z270 u5 5),(R u63 Z1566 63),(R u56 (R u52 Z2660 52) 56),Z3950⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u101 Z1899 101),(R u121 Z3040 121),Z4048⟩,⟨Z894,Z2218,Z3433,Z4150⟩,⟨(R u71 Z1165 71),Z2375,Z3833,(R u71 Z1165 71)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3971⟩,⟨(R Z674 u10 10),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3117 57) 63),Z4083⟩,⟨Z926,Z2262,Z3577,Z926⟩,⟨Z1353,(R (R Z2456 u44 44) u64 64),Z3880,Z1353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450866 ok2450866)
