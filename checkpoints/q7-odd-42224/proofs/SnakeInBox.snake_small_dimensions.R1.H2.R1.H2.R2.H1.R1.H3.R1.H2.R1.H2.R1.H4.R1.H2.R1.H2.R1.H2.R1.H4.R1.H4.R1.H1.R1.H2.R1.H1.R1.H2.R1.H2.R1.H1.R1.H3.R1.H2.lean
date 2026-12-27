import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2104851 : Store4 := (node (node (node (node (node (lf 155653) (lf 1564735) (lf 139104396091627) (lf 1597620)) (node (lf 117110136316053) (lf 14832738445) (lf 2023543) (lf 117110136316053)) (node (lf 1318945) (lf 53332287348761) (lf 3195139) (lf 1318945)) (node (lf 7449600047) (lf 106390194929471084095537232) (lf 3375461) (lf 7449600047))) (node (node (lf 13221798021) (lf 12953575585) (lf 69826438324327) (lf 14362869846)) (node (lf 10330573015638421454868) (lf 16174948557) (lf 2056315) (lf 10330573015638421454868)) (node (lf 6644097059) (lf 16846151899) (lf 3473689) (lf 6644097059)) (node (lf 132503030849709) (lf 811043) (lf 3359091) (lf 132503030849709))) (node (node (lf 95118293049477) (lf 12027664488512300269574) (lf 62129722499121) (lf 139653010145376)) (node (lf 120409073868947) (lf 14430134419) (lf 16846119099) (lf 120409073868947)) (node (lf 1368103) (lf 123709890977949) (lf 3473719) (lf 1368103)) (node (lf 12550824099) (lf 8781695141208057757862) (lf 3408255) (lf 12550824099))) (node (node (lf 11879587985) (lf 1794253) (lf 1007667) (lf 11879587985)) (node (lf 990878240020267148) (lf 990910679573217476) (lf 69827243663423) (lf 990878240020267148)) (node (lf 32438747504683) (lf 1826911) (lf 3424597) (lf 32438747504683)) (node (lf 1581225) (lf 16846266603) (lf 123155503644696) (lf 1581225)))) (node (node (node (lf 1335429) (lf 8523341871) (lf 139104396091565) (lf 14362771542)) (node (lf 7822122132367603810436) (lf 778319) (lf 7986798679) (lf 7822122132367603810436)) (node (lf 53328528744465) (lf 1777879) (lf 3449251) (lf 53328528744465)) (node (lf 12819226795) (lf 106390194929469984315408416) (lf 3506533) (lf 12819226795))) (node (node (lf 581639) (lf 811075) (lf 140203907735783) (lf 16913006716)) (node (lf 10268876937) (lf 16174948497) (lf 8389615675) (lf 10268876937)) (node (lf 15235080355) (lf 9224371956933029675162) (lf 3522845) (lf 15235080355)) (node (lf 132504104607917) (lf 15772442787) (lf 3449251) (lf 132504104607917))) (node (node (lf 1433745) (lf 15637995717) (lf 111225898279995991730552880) (lf 139654083887216)) (node (lf 85837127663781805736280084) (lf 51132995625029) (lf 68726792364093) (lf 85837127663781805736280084)) (node (lf 6912598055) (lf 123709890928845) (lf 3244349) (lf 6912598055)) (node (lf 12148056213) (lf 1908841) (lf 3539327) (lf 12148056213))) (node (node (lf 10134659219) (lf 1925339) (lf 13651140118577370775602) (lf 10134659219)) (node (lf 6375596059) (lf 990910679573102740) (lf 115457138711704186097745982) (lf 6375596059)) (node (lf 129204227498147) (lf 53332690001951) (lf 3359063) (lf 129204227498147)) (node (lf 94905178124558541550665754) (lf 16040943787) (lf 12886278184) (lf 94905178124558541550665754)))) (node (node (node (lf 1597587) (lf 140200686117051) (lf 1080994218401956012) (lf 16912908412)) (node (lf 2080579607) (lf 1827023) (lf 2023655) (lf 2080579607)) (node (lf 123708011454623) (lf 1843417) (lf 3326221) (lf 123708011454623)) (node (lf 16040583343) (lf 8302034753247350751392) (lf 3424615) (lf 16040583343))) (node (node (lf 1630343) (lf 1859779) (lf 9372026984762366017742) (lf 123159530176596)) (node (lf 50031738724379) (lf 6107603027) (lf 17114833147) (lf 50031738724379)) (node (lf 2751766563) (lf 68725718605909) (lf 3408169) (lf 2751766563)) (node (lf 1466419) (lf 1603338648525766692) (lf 3391869) (lf 1466419))) (node (node (lf 5435957261) (lf 1044953874766020804) (lf 1085498367650955440) (lf 5435957261)) (node (lf 121506572230805) (lf 12544182333624451366932) (lf 14020102025498287898684) (lf 121506572230805)) (node (lf 1035923583082487942) (lf 123709890863261) (lf 3227975) (lf 1035923583082487942)) (node (lf 1396149972701069334) (lf 7584161833) (lf 1572999) (lf 1396149972701069334))) (node (node (lf 1220629) (lf 5436448781) (lf 2023603) (lf 1220629)) (node (lf 10805829783) (lf 103367511405016791359471638) (lf 1148555360443547838) (lf 10805829783)) (node (lf 1417261) (lf 140202833862871) (lf 3490135) (lf 1417261)) (node (lf 1126004372998078618) (lf 7584194667) (lf 131952670539816) (lf 1126004372998078618)))) (node (node (node (lf 10000343173) (lf 140200551866527) (lf 69826572574827) (lf 1597632)) (node (lf 963853893275631750) (lf 62128917192721) (lf 16577781975) (lf 963853893275631750)) (node (lf 123708011454621) (lf 14832853203) (lf 3326223) (lf 123708011454621)) (node (lf 62125695672361) (lf 1013430876934635680) (lf 3408241) (lf 62125695672361))) (node (node (lf 22541666230281) (lf 14295867589) (lf 1974385) (lf 138552827412566)) (node (lf 120407194837147) (lf 14430150867) (lf 17114816747) (lf 120407194837147)) (node (lf 99517413499043) (lf 68725987057693) (lf 3522857) (lf 99517413499043)) (node (lf 3959840803) (lf 108203214755541699262988326) (lf 3506557) (lf 3959840803))) (node (node (lf 10805715085) (lf 1044953874766020744) (lf 974931) (lf 10805715085)) (node (lf 121506572181645) (lf 117112149942421) (lf 139105000063196) (lf 121506572181645)) (node (lf 10920940888539839889416) (lf 139103053652125) (lf 3178833) (lf 10920940888539839889416)) (node (lf 1396180759831953430) (lf 1974505) (lf 12080840728) (lf 1396180759831953430))) (node (node (lf 99516339626131) (lf 15906513101) (lf 1859795) (lf 99516339626131)) (node (lf 14966579355) (lf 9076798001593970114710) (lf 70927023841377) (lf 14966579355)) (node (lf 1062946280693907620) (lf 9371950412022486253726) (lf 3408225) (lf 1062946280693907620)) (node (lf 68723570860077) (lf 7584194637) (lf 12886310956) (lf 68723570860077))))) (node (node (node (node (lf 286725) (lf 4228341807) (lf 132507057873069) (lf 1474639)) (node (lf 99516339626117) (lf 15906480269) (lf 8523800679) (lf 99516339626117)) (node (lf 18144022470681) (lf 53332287332377) (lf 3227907) (lf 18144022470681)) (node (lf 11879702695) (lf 106389051217826615441096736) (lf 3391845) (lf 11879702695))) (node (node (lf 73735) (lf 12953460897) (lf 69826438291503) (lf 15033958496)) (node (lf 10330573011789929414664) (lf 132505178579089) (lf 8523849851) (lf 10330573011789929414664)) (node (lf 11208532131) (lf 14967070875) (lf 3490073) (lf 11208532131)) (node (lf 132504104607919) (lf 6913024035) (lf 3391859) (lf 132504104607919))) (node (node (lf 112711552966797) (lf 12027736546106338197510) (lf 111225898279995991999184976) (lf 131956831289446)) (node (lf 981871590655615122) (lf 14698569875) (lf 9372081034554964132026) (lf 981871590655615122)) (node (lf 2751782947) (lf 139103053766869) (lf 3506487) (lf 2751782947)) (node (lf 12550824083) (lf 9076843046387410583718) (lf 3441023) (lf 12550824083))) (node (node (lf 14027202705) (lf 1925325) (lf 811091) (lf 14027202705)) (node (lf 990879889489035404) (lf 990910679573217428) (lf 115457138711704186634747998) (lf 990879889489035404)) (node (lf 32438613270563) (lf 53332690034775) (lf 3473749) (lf 32438613270563)) (node (lf 1581209) (lf 15906726059) (lf 12080873500) (lf 1581209)))) (node (node (node (lf 1597573) (lf 8523341855) (lf 132507057627309) (lf 15033860192)) (node (lf 7822230218758660702340) (lf 909391) (lf 974951) (lf 7822230218758660702340)) (node (lf 10625756950164884652048) (lf 15101272277) (lf 3482023) (lf 10625756950164884652048)) (node (lf 16040452267) (lf 123709890961617) (lf 3539301) (lf 16040452267))) (node (node (lf 1122439) (lf 1614019) (lf 140203907735727) (lf 17047224446)) (node (lf 7969714099905612644488) (lf 8855446076609906966672) (lf 8523833451) (lf 7969714099905612644488)) (node (lf 15235113123) (lf 1810525) (lf 3522847) (lf 15235113123)) (node (lf 132503030833297) (lf 1053968771877191842) (lf 3187075) (lf 132503030833297))) (node (node (lf 1433759) (lf 14564335815) (lf 111225898279994892218925104) (lf 1433759)) (node (lf 85837127663781805736230924) (lf 51132995510293) (lf 14020102025499227553884) (lf 85837127663781805736230924)) (node (lf 127004935774371) (lf 139103322218709) (lf 3350935) (lf 127004935774371)) (node (lf 99517749035156) (lf 7584161895) (lf 1474567) (lf 99517749035156))) (node (node (lf 10403111059) (lf 1053962173398220994) (lf 2056439) (lf 10403111059)) (node (lf 4228112407) (lf 1761367) (lf 115457138711701987074490430) (lf 4228112407)) (node (lf 129205167038635) (lf 69825498701855) (lf 3408215) (lf 129205167038635)) (node (lf 138001528610971) (lf 15772442795) (lf 117659019165736) (lf 138001528610971)))) (node (node (node (lf 1597603) (lf 140200686117039) (lf 1135037413930401964) (lf 17047126142)) (node (lf 5838675991) (lf 1958095) (lf 2023639) (lf 5838675991)) (node (lf 106113677893785) (lf 1777817) (lf 3162383) (lf 106113677893785)) (node (lf 8781505959783715651750) (lf 1013431976714764448) (lf 3457383) (lf 8781505959783715651750))) (node (node (lf 1122313) (lf 1613893) (lf 8855513644349823500462) (lf 123159664394326)) (node (lf 10404369013426501148690) (lf 5704933395) (lf 16980599019) (lf 10404369013426501148690)) (node (lf 3020234789) (lf 53332555767885) (lf 3424553) (lf 3020234789)) (node (lf 483379) (lf 1603340847951675428) (lf 3416479) (lf 483379))) (node (node (lf 2214731785) (lf 972891882010476680) (lf 1085497268139327664) (lf 2214731785)) (node (lf 121506572230797) (lf 12544200349672429617172) (lf 139105000063196) (lf 121506572230797)) (node (lf 1384489) (lf 139103053717709) (lf 3195211) (lf 1384489)) (node (lf 1396180759832051750) (lf 16175145191) (lf 1597575) (lf 1396180759832051750))) (node (node (lf 46730922074131) (lf 7315628109) (lf 2056419) (lf 46730922074131)) (node (lf 12819112095) (lf 9076798002144061571270) (lf 1148555359906676926) (lf 12819112095)) (node (lf 95119232770189) (lf 140202833862815) (lf 3539287) (lf 95119232770189)) (node (lf 1126004372998013082) (lf 8389501035) (lf 138549740404776) (lf 1126004372998013082)))) (node (node (node (lf 11074084997) (lf 1144019871287689390) (lf 69826572574823) (lf 1572943)) (node (lf 963857191810515078) (lf 12396644407632502292496) (lf 2023641) (lf 963857191810515078)) (node (lf 123708011454609) (lf 16846135515) (lf 3375385) (lf 123708011454609)) (node (lf 62125695639569) (lf 1859683) (lf 3441009) (lf 62125695639569))) (node (node (lf 6198790635083801870468) (lf 14295801989) (lf 62129856946257) (lf 126458870415456)) (node (lf 102814874558611) (lf 14698586323) (lf 17114816731) (lf 102814874558611)) (node (lf 99517413531813) (lf 68725718556701) (lf 3359031) (lf 99517413531813)) (node (lf 12550840499) (lf 131407277777123) (lf 3539325) (lf 12550840499))) (node (node (lf 10805715081) (lf 1044953874766004360) (lf 974899) (lf 10805715081)) (node (lf 720662262378037388) (lf 121510599237829) (lf 16980476124) (lf 720662262378037388)) (node (lf 10920940892388331929608) (lf 9298167940976811344076) (lf 3211601) (lf 10920940892388331929608)) (node (lf 1581237) (lf 1908905) (lf 12886147096) (lf 1581237))) (node (node (lf 117110136283283) (lf 14832738501) (lf 1859763) (lf 117110136283283)) (node (lf 14966579351) (lf 1777753) (lf 70927023743073) (lf 14966579351)) (node (lf 1062946280693907596) (lf 1843297) (lf 3440993) (lf 1062946280693907596)) (node (lf 68723570860061) (lf 7584194605) (lf 12483723322) (lf 68723570860061))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228341791) (lf 139104127639725) (lf 1695924)) (node (lf 117110136348821) (lf 663631) (lf 8523800663) (lf 117110136348821)) (node (lf 53328528793625) (lf 14564384981) (lf 3252619) (lf 53328528793625)) (node (lf 12819243183) (lf 106390194929471084095537184) (lf 3424613) (lf 12819243183))) (node (node (lf 188423) (lf 106115624206496) (lf 132507192090855) (lf 15436611686)) (node (lf 10330573015638421454856) (lf 16175079633) (lf 8389615723) (lf 10330573015638421454856)) (node (lf 15235063971) (lf 14698569883) (lf 3522841) (lf 15235063971)) (node (lf 97318390276241) (lf 15772475619) (lf 3539315) (lf 97318390276241))) (node (node (lf 9961593105864873607174) (lf 15503909063) (lf 111225898279995991999184944) (lf 138553901154406)) (node (lf 981886983952621714) (lf 8043744303020015894674) (lf 2072701) (lf 981886983952621714)) (node (lf 3154452519) (lf 121510733455517) (lf 3522871) (lf 3154452519)) (node (lf 12148170917) (lf 9076870068535266164902) (lf 3473791) (lf 12148170917))) (node (node (lf 7674638256168252833928) (lf 1794243) (lf 811059) (lf 7674638256168252833928)) (node (lf 6375612447) (lf 972894631594852500) (lf 115457138711704186634747966) (lf 6375612447)) (node (lf 96218878664867) (lf 69825498701915) (lf 3490133) (lf 96218878664867)) (node (lf 105565197238424) (lf 16040943843) (lf 12886179868) (lf 105565197238424)))) (node (node (node (lf 1335431) (lf 106115691405487) (lf 139104127393965) (lf 15436513382)) (node (lf 1237015) (lf 1712335) (lf 974935) (lf 1237015)) (node (lf 106113677910173) (lf 1777877) (lf 3514795) (lf 106113677910173)) (node (lf 12819226791) (lf 123709622460577) (lf 3359079) (lf 12819226791))) (node (node (lf 1237127) (lf 1630403) (lf 140203773485287) (lf 15033983072)) (node (lf 32437673631771) (lf 1728595) (lf 8523833435) (lf 32437673631771)) (node (lf 8338730055520019054755) (lf 53332555817045) (lf 3178785) (lf 8338730055520019054755)) (node (lf 132504104607889) (lf 1603340847951921220) (lf 3219847) (lf 132504104607889))) (node (node (lf 927837191354318982) (lf 15638077639) (lf 1085498367919587536) (lf 927837191354318982)) (node (lf 88521223397525) (lf 12544200349672429731908) (lf 14020102025499227422780) (lf 88521223397525)) (node (lf 127005338427555) (lf 123709890928797) (lf 3547567) (lf 127005338427555)) (node (lf 4228276247) (lf 7047274537) (lf 1474695) (lf 4228276247))) (node (node (lf 14161240211) (lf 1679437) (lf 2023651) (lf 14161240211)) (node (lf 86441664369572614550798358) (lf 103367511432038939215151174) (lf 1148555360443678942) (lf 86441664369572614550798358)) (node (lf 1053937981860438178) (lf 105785658228184424664121374) (lf 3424599) (lf 1053937981860438178)) (node (lf 855786745484361882) (lf 9224444023324234498218) (lf 123156577386536) (lf 855786745484361882)))) (node (node (node (lf 873787397950718084) (lf 140200686117023) (lf 1957999) (lf 12886425658)) (node (lf 5838659603) (lf 1712209) (lf 17114783975) (lf 5838659603)) (node (lf 106113677893777) (lf 6376104027) (lf 3211535) (lf 106113677893777)) (node (lf 1450033) (lf 1013431976714698912) (lf 3539303) (lf 1450033))) (node (node (lf 22541129293829) (lf 5704884293) (lf 9372026984762365821102) (lf 126458199326806)) (node (lf 87421711769747) (lf 6107619411) (lf 16980599003) (lf 87421711769747)) (node (lf 2751766533) (lf 68725987057749) (lf 3457321) (lf 2751766533)) (node (lf 417827) (lf 1892455) (lf 3441021) (lf 417827))) (node (node (lf 5435957257) (lf 1044949476048404616) (lf 1007735) (lf 5435957257)) (node (lf 88521223348365) (lf 121510330785989) (lf 16980590828) (lf 88521223348365)) (node (lf 22542605918217) (lf 121510330736797) (lf 3244363) (lf 22542605918217)) (node (lf 1396180759832051734) (lf 16175145191) (lf 1695879) (lf 1396180759832051734))) (node (node (lf 46731190542357) (lf 14027432133) (lf 2056403) (lf 46731190542357)) (node (lf 10671579287) (lf 9076798002144061571222) (lf 1148553160883421374) (lf 10671579287)) (node (lf 130303739076749) (lf 140202699612375) (lf 3162463) (lf 130303739076749)) (node (lf 1126002723126591642) (lf 7315742765) (lf 139649252048936) (lf 1126002723126591642)))) (node (node (node (lf 13221568645) (lf 1144019871287689374) (lf 62129856897071) (lf 1695936)) (node (lf 1253401) (lf 12396716465226540220432) (lf 1908953) (lf 1253401)) (node (lf 8265006124671624741008) (lf 14832853147) (lf 3408153) (lf 8265006124671624741008)) (node (lf 97318524526761) (lf 843875) (lf 3457393) (lf 97318524526761))) (node (node (lf 9887797121270329483268) (lf 954875284410613892) (lf 62129856946225) (lf 131956428636256)) (node (lf 120407060603027) (lf 14295916691) (lf 17114816699) (lf 120407060603027)) (node (lf 99517413499013) (lf 123709890978005) (lf 3408183) (lf 99517413499013)) (node (lf 12148170915) (lf 9076870068535266394310) (lf 3359103) (lf 12148170915))) (node (node (lf 11879456905) (lf 12175328519692063703106) (lf 1007715) (lf 11879456905)) (node (lf 990879889489084564) (lf 121510599237781) (lf 2089087) (lf 990879889489084564)) (node (lf 10920940892388331913224) (lf 8265136760400524181660) (lf 3375445) (lf 10920940892388331913224)) (node (lf 1482921) (lf 16040960235) (lf 116558433779736) (lf 1482921))) (node (node (lf 99516339658901) (lf 15906480325) (lf 1728691) (lf 99516339658901)) (node (lf 14966841503) (lf 53332287348821) (lf 70926889525345) (lf 14966841503)) (node (lf 1062944631225090188) (lf 70925010329693) (lf 3490145) (lf 1062944631225090188)) (node (lf 68723570745373) (lf 68727060930605) (lf 1573044) (lf 68723570745373))))) (node (node (node (node (lf 1106053) (lf 8523341883) (lf 139104396091597) (lf 14228553812)) (node (lf 117110136283269) (lf 647239) (lf 1040503) (lf 117110136283269)) (node (lf 53328528777241) (lf 15101272279) (lf 3350935) (lf 53328528777241)) (node (lf 16040468655) (lf 106390194929471083827036192) (lf 3457381) (lf 16040468655))) (node (node (lf 319495) (lf 581699) (lf 140203907735787) (lf 16107700336)) (node (lf 10330573015638421438472) (lf 15101206673) (lf 8389615707) (lf 10330573015638421438472)) (node (lf 11476983971) (lf 16846119067) (lf 3326235) (lf 11476983971)) (node (lf 106114751766673) (lf 15504007331) (lf 3252619) (lf 106114751766673))) (node (node (lf 1302673) (lf 8486466157489704943750) (lf 111225344864161882050265136) (lf 138554572243056)) (node (lf 1286173) (lf 1744981) (lf 70926889492541) (lf 1286173)) (node (lf 6912548903) (lf 139103053766813) (lf 3391803) (lf 6912548903)) (node (lf 12148170901) (lf 9076870067985174806694) (lf 3506559) (lf 12148170901))) (node (node (lf 1204243) (lf 1925315) (lf 679987) (lf 1204243)) (node (lf 2080595991) (lf 990909030104334484) (lf 115457138711704186634616894) (lf 2080595991)) (node (lf 102815948431523) (lf 69825498701911) (lf 3539285) (lf 102815948431523)) (node (lf 94905178124558541550665770) (lf 16846282987) (lf 12080971816) (lf 94905178124558541550665770)))) (node (node (node (lf 1335443) (lf 106115691405471) (lf 1135039063399416012) (lf 16107602032)) (node (lf 1677910035) (lf 1695943) (lf 2089207) (lf 1677910035)) (node (lf 123705863954589) (lf 14564368537) (lf 3547567) (lf 123705863954589)) (node (lf 16040452263) (lf 1013431976714764496) (lf 3408231) (lf 16040452263))) (node (node (lf 1368199) (lf 1728707) (lf 140203773452463) (lf 117661971955796)) (node (lf 32437539397651) (lf 5839167571) (lf 8523833403) (lf 32437539397651)) (node (lf 1351717) (lf 68725987057755) (lf 3375401) (lf 1351717)) (node (lf 8855301943827497287824) (lf 1603340847951921188) (lf 3375485) (lf 8855301943827497287824))) (node (node (lf 1187857) (lf 15638143175) (lf 1085498367919587504) (lf 1187857)) (node (lf 86322065875085) (lf 12544200349672429731860) (lf 14020088513050138345532) (lf 86322065875085)) (node (lf 783718705347707014) (lf 139103322218701) (lf 3211591) (lf 783718705347707014)) (node (lf 4228177943) (lf 62129454243881) (lf 1572871) (lf 4228177943))) (node (node (lf 7748434236364146507923) (lf 5436448837) (lf 2023635) (lf 7748434236364146507923)) (node (lf 10805829787) (lf 103367511432038939215151126) (lf 1148555360443678910) (lf 10805829787)) (node (lf 1053944579064422562) (lf 123710025195735) (lf 3473751) (lf 1053944579064422562)) (node (lf 1126004372998078634) (lf 1941613) (lf 126455112319016) (lf 1126004372998078634)))) (node (node (node (lf 1089541) (lf 140200551866543) (lf 62129856929895) (lf 1572931)) (node (lf 711652314142883974) (lf 62128917192781) (lf 17114783959) (lf 711652314142883974)) (node (lf 123705863938193) (lf 14967087323) (lf 3244303) (lf 123705863938193)) (node (lf 62125695688745) (lf 1013431976446263456) (lf 3375473) (lf 62125695688745))) (node (node (lf 22541666164741) (lf 5704818693) (lf 9372022478413690945710) (lf 131955757547606)) (node (lf 102815008792731) (lf 5839151123) (lf 16980598971) (lf 102815008792731)) (node (lf 95119098552483) (lf 53332555767837) (lf 3506473) (lf 95119098552483)) (node (lf 417811) (lf 108203214782563847118798886) (lf 3473789) (lf 417811))) (node (node (lf 5436088337) (lf 1044953874094915720) (lf 974947) (lf 5436088337)) (node (lf 121506840682645) (lf 121510330785941) (lf 16980590812) (lf 121506840682645)) (node (lf 10920940892388331929636) (lf 139103053717661) (lf 3342667) (lf 10920940892388331929636)) (node (lf 1396180759026647062) (lf 1908967) (lf 15033491552) (lf 1396180759026647062))) (node (node (lf 46730922074117) (lf 14832771277) (lf 2056371) (lf 46730922074117)) (node (lf 12819095707) (lf 9076770979996205891734) (lf 70927023841393) (lf 12819095707)) (node (lf 792728653582860428) (lf 8265145767599913156766) (lf 3375457) (lf 792728653582860428)) (node (lf 33539064438813) (lf 8389533805) (lf 12081004588) (lf 33539064438813)))) (node (node (node (lf 13221666949) (lf 1144019871287591070) (lf 69826572574767) (lf 14228652116)) (node (lf 18143619768341) (lf 15101206733) (lf 16510681304) (lf 18143619768341)) (node (lf 1335331) (lf 14967070931) (lf 3424537) (lf 1335331)) (node (lf 106114751783085) (lf 876643) (lf 3482023) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 1630279) (lf 62129856716849) (lf 138553498501216)) (node (lf 120409073885339) (lf 14698602707) (lf 16846250171) (lf 120409073885339)) (node (lf 810740302977712260) (lf 139103322218715) (lf 3424567) (lf 810740302977712260)) (node (lf 12148170899) (lf 9076870068535266394278) (lf 3383707) (lf 12148170899))) (node (node (lf 14026940553) (lf 1679555) (lf 1007699) (lf 14026940553)) (node (lf 990879889489084556) (lf 121510330671253) (lf 70927023726655) (lf 990879889489084556)) (node (lf 11879653543) (lf 9298167940976811278492) (lf 3391829) (lf 11879653543)) (node (lf 1482905) (lf 15906726115) (lf 117657945423896) (lf 1482905))) (node (node (lf 117108525703317) (lf 15906611405) (lf 1126035161941164210) (lf 117108525703317)) (node (lf 8191210140627843104918) (lf 48934106603545) (lf 3162371) (lf 8191210140627843104918)) (node (lf 1062946280693858444) (lf 53332689952801) (lf 3514795) (lf 1062946280693858444)) (node (lf 1423171021246398492) (lf 8389500973) (lf 1474627) (lf 1423171021246398492))))))
set_option maxRecDepth 524288 in
private def p2104851 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x42a146c32d066609720cec4850339042e241841b09c9039604982af05fe14f42a186510a4615c416780a301420aac18a803901ca042c146854d0a591a562808551044d1a362458147079a0e741dc40a7807204240534685814e028401c84348d0700dc0ac468185660b3a32ac60509b6135c2008407096a09ae0098011001609aa2ebc0130022002c147454b89ae12d426d840d080a18742eb80130a9518b61eb83be8c330f5c300c309093d175e26b84db096612d4206800a8bab1244356429d840e121c0d9829d0b5a074a2e9c24504a516b60a285ac8b67161c155820106c213c20b0c1610a0916b60a184348b5718540ed85fa8b4f150c2b882f08b4b196c30945a38a66166a216c49107a6127a07ac48703a501ae24a842d077900b607a806b0059167e01f81768b3b059c36c80128b270a9c032457f8386070413241a7897a07ba0cfc19f034e0c76107804d016e07b2060c31d098203042bac1c103e9030626082650182070c0fa43c1878211b41e240c18182099209fc17b02ee100c009800b027d152e008828e8557123415540158bae0052147c5d10ae909ae2e6854a848f1754135403b851e00ea121c28f048d089e143822684830a1c1204227844e090a120c227048109ae2e9826a8027004c135400b801609aa008c01104d5005631680148aeb186400a454b8c020052132c265002908be117801484bf097c00a422b84560052118c2310029149e2a585268a23152c28845518b4e154210cc5ad043100162d68004808b16ac022454d8b5615d2076c54d01d914e62a685388a2716cc28945478b66151a2b8c57f0ae114ae2cf859c8a2f167c2c944698b4a11a2289c5a308d103b629580ec808b144c02245018a2e01120d4c1a90d9513d636384f4886b0094341443384561a32149c293086909d6340827486db0f3432a42ab85fe14020a4c48b029106a60d486d2853b06cc34a429b850a0a72146c28906d9090e0148242848300a4120422d850a0a6a0a8c2930d3500ee1168684805700ac01d409b851a0aaa016c02d0135025e0168096805f00bc0a84431852610ca0a7c02f029d0b1611782c487570a4c2184125846204921bcc23107550a46148837886ef0a441bb4247845a091a21bc293086d0266016809882db062c0b64667805a199a372c41b0dc70e741db46e18d62133236fc499048a0ef2280c2af01260bba002c501000916fe054806481e7018407945a18b7e168236ec1ab0342013236dc16703dd1b6625f81ee843b05a4096421b843a012c10d46d786360c5c27846d584fe0a040bd46cb8da612f410881a3035a02dc0f681f108e207040b684ee8d3f10b427741f388521a7c35c41ed83e611dc0f644f589ea1b2a11ec22b04791b4e10882248da30f5421484508d9f0854026819f04491b3615782ce8d971144229827f07ba09aa364c2010d4913d6115822d04a113ce27a846b09e51b1e149828d08a11b1615782f08d8709a41ad46c1811a0d8417a416d87d205b235fc13702ce05da35ec16702591aee25184f909cd13fe2d584ff00091ae624a8429077915b624a83a708fd14261c285090ad9134e20384d28aaf12a419c84cc84bb155c12e46b78376072a355c39d079a1a3c35583ae8d6b0b9423e81ca8d670cd416746b188be0b3a341c091011e14122d4c30905e9161e049848d03a9149634185868a3f16a428f450f8a1e149228ac51500891abe07c80c48d5b0f5c24f4535808605f2285c50b0a6914ce2d485328cb7076c31545558aaa0972231c4b108c618aa2afc65b0abd1aae2c1853088c7076c258861285a30ec423182d08d53010c0bf46a7828a080c0e945238afe148a352c48b028e074a347c3cd028e055a346c68d09aa09ec34745698b7e15a2351c40108991a8621283a507791a7e23984ee835b06b40d1804c8d3b0aa4026469b80c2061c026443587ba10d40c8818b03dd1a3626d84d70802101c34644eb855e0bba274c4eb08aa13a20f3c4af03cd1a6622d846109cd1a5e2da85618b52158234ac487040e07522a9c41b088508662a9825c842f085c10c804c861f059c0fa420f841a083a0cec36709cd02ae0ce804c80ff0c3c03f80aa8d270f6424f46918962135a347c4b30d1b12d4135421584260854026468b89fa0cd41c446898272072a343c24509320bda342c4910926091a341c59f0b6d1a06115822d04ad083e107804c81e70614079804c8a53143c29445998b32160e2d985828cff102426a427584b2095c13a823c8a1314242bd467d855e0b422c2c5a90b0919ee29d852e8cf30ea423f467781f2030a33ac41d082e19ce022825d0a2a16b42a94671869a0b8a337c35709ad19b625884d48afb15fc2be45b18b6216cc2bc466b8b7a165a2c8c5a90b21151628785448cd316042dec5bf0b79199e07a806b012d19961b383848cc7170c29fc5a90a7d19862e1865f8b5215b232ec2bb08fd196e2d9851c8cb30cec26645a18b4211a228cc0850395119624583b708ca075a283c0450a0e14622b2c3390709143628685648caf16cc2d8465589160e740998147075e0edc2c0858d8b7e163229dc5bf0a75049609283aa8a0b001402285010b5a1452281c0050a0a140a329c59f0b0d19462d9855e8c9f001412e85030b4e1552326c1190449099e13380148c971234049830105e105260a4841d076d) (ReplayFast.packedGroup 6 0x1afc2cf804300260ea4225818901ee01321abc00d001202fc25b835709b21af62068405002519c6237849b01a504fe0bd840b027d190e09c851881a7059c0068009017e070435e80130b3a0ea422584bf040203dc23f848f09260a4417280d30e0a05ec0978139080a100c35f80d301a208cc2498491091e196c321834d0ce203341c94643879605ec1f7861109461d141d985810b7a1d6c30540d381a6033c17142e5830a0b921e5c3cb079a0f4432143cb8be20f2c2f7474589f218f2382c167038200340c4817705cb067c10f40d185c2034417246c387ee0eca35ec23906aa0b82093c123024e05342cf831c8d2712c42bfc4d504fe135a07ac20701e90c3e13186c2817f02fc260857f061d1a0603b870489c701cc340443b895a0d94271843b0701069e10881a688a3114413c844e8bc3139c0c084e28aeb042401c80a489d7194432b86b0889712fc2ba442f898202fc0f843c5880213521c3c49507820ef423983a7085e053a1c2c4bd0b550bf60e083a7026e1af20b5c16b080610941f642ed8cb6127a14bc039052d027e27c809e84df12ec1c340eb89ee178202bc03b0d25011619a84f9094613342d785bd0e320bf42b482af090a0d9c17685b50ac20b342dc857d033a060427580eb051600941c2838100ae14042a8822704de01142ac841b05350a5e14c844a850b0a1414b409f85fa027a011c02307891b6627d86d8870f09a41c3450585161d32013c0270a091cee246873a8e63121c39841f3892a07ca2cec1c10b39155e0fd855680b70f6402d406b874a01aa018c0310e8900ee018803a848700c41214593807e164a1e2c039006e0f123b2c54508d11d8e29c81568ec30c34172475f82d607d23aec40509a91cae04983010e55196e2478613091e196a366c3670d9919ae33584e8849f0be412782f48eb706743044125824a11fa3acc0bb01c110de229843708a11d5e27e86228eab0b1423f40fd81fa0dda317c62f0c1d1b661e5841b0db1026e13c809a8e6b0cac26b427d84fa08f2345c2e305c201ec11545c78426170621584ee8b630fdc220c39d07960eba21fc4fd09460d9c2208719087e10f42d844418b82171c32b857d099611041c045e187ee128c2f0463189061b92317c6070c1618241fb868a8bc3132c24185e0886f0f7421b45e1883616bc2c683b7873a0f2c1db45df85fe18822eec5dd0bbe18c4180862e8bbf0c0c17f86328bbb17742f082fd0bbd190619d86748c7b190431f84f70c79063623084ce831306240c6812c8e0312ec24b87008e2708ec35a415582aa075a358c6b109951c1e1cf8706885f1254217821309dd134e1ac84d28d7305fc0bb840302dd043608a810d00991a7636880550d390e1e18b86d70e6a13b202ac429092a13b407e84ee80a7015402983868a430ae418282e2889704240cd80a5089614ac2904505828a050c282415582aa028a07dc0fb012d18662488618877314ec2c681d70772023411f82f687a7123c1e981f289eb0abc32543c58e3e145202dc311054a094412c801d0056016c02e8713072e0c5c27a41f3885207cc35c83c5074e06340a7475380e601dc002475180e6028a3a7c71f03ad1d3620f84190ce51d2e19582e08b63132c2d883808dcb0f2c372474984660eb23a3c491093d01a617b82f301f601a404b445f8a8614fc2b885c308bd1d1618482428e8312ac3a0474385720b823a0c4ad0ce51cfe1a182e28e7b12b4271473b81260c042c3846705dd061e229844d030e10da39cc3d90c01117e177845f03391cde1fd84448d5b124418686ac8e6b084c218455389f6154a300c4930c011cce328856a8e630f3c0a3841b03ae1c941db472f829210d2396c48f096211fa395c10701411b6636c87188db7070436d4729838602ec0f846cd8b0e1b3415546c18a4615f405086c107091c9e152825a8e4b145c2a0472388c21392390c13303320fec355471f836a06dc002408181021ada284c3030a120aaa335c66b08851c762458147076e105437b81d28e37147c2bd4719890a0d9c271471787fe1b1a38ac49107860ef40c7c18f029d1c4e152871186220e62366c5710a851a2e17f8335099616bc2da85b90ad215842be809f0c2519f617f867c8ceb0bfc366466386060a64084868a820702b408180c8852f112c2228299052e19d204fc335055e12141b386b305de027c1c2452d840e06cc29686630b0d1c3e1eb860c8e1b0c0c35943158366081c352866306291c2e10282030a01196625481fb0cb11a9e0d986a68dfb06cc04886fc8e13109c25c84ec8e0f15541d085028e0b160c3288237026a0b42381c10501220292098c3a102611c0615f847e8b5b074c2d681d48dff00dc09a815c8dfb08140ea46ef87e21bbc1fc8218845b09bc11646fb896612d42eb44078bae101c31346f9896612d4135454b8a9617e237bc20109dd1bd610582090a2904c609883ae8d5304e435480128de70cb41c243a387460ee2142c28505161122118c22f046211fa378c29706660e02377c3f1076608d410c46ed8836120c27143f187e20e7c1d746eb85620cb416746e9875e055c1cd8141077d1b9e0258047035d1b6633584448baf18742eb46d387920ebc1ce86cb87ae1892135c60504d51b1e09983ae8d370c0c03a8337059d15360cc85f88a5b12bc0ce4089801e00240444315895e)) (q (ReplayFast.packedGroup 6 0x1bca1aac1c102fd0a1e143869486430d141aa826a863b01ec043823085230a4430942fd897212ec00942f189721a7a174c4bd0e51018e2268063089d00561a9801480b3037407080f100b2047200ac0110016004c00a42e5848e0b66008801304550a4e21483d5089909f611d82e884b7189c200840681530cd427e80a8816f02dc1bb423d87de135207dc3530bad01fe07d82f280bf01fc02f400d80fe0032112c07f0d79088603f869c821b01fc086421780fe1aa2005c07f0015004603f8010842b01fc18e401380fe004a079c07f01e5083e03f86ce83d701fc10b41e580fe08520d4c07f0351070603f86dc835b01fc0d641a780fe10ca0cfc07f041d013603f804c833b122c3124193891a18820bdc3470bad05ae243862a82bf0b8400f82e2815302a43864137864211fa093c3a5097e05aa085c4570215044e1e883ae82170fec1e886c681eb18fc183863881a70d9c22f40cf819e05f2066c0830082038205fc02703ad02ae0a386e480ff01fc30e40a98d2e132a00ec01d0055026e0a381d0811706cc07a407f83b61812032c1b7011e075a02fc359068e004a016c3d70dbd0036006809b0bfa02fc006812704f2102c0048167015600b413e81c100fe026c1d3815f027205dc09f86b700ba077c038861f0bb60f5c069811304aa17743108623047e0abc35987330c95013e0d28626801b02fc131802d001a00240b380ab0382003c027819f034e05ec0bb86d5081609e409c83ab00be083c08a80e3044a022a02fc167015600340cf81770272048c05f817b04f21b540168009001e064c18e810d00ca038c054808a809f02fc00681670156013c066810b01e6079409b805f02fa02dc0ce41e5809e17a2085c6bf0bd103360278167015607b405b810a809f013c05f816701560794066817c83cb04e42fe40cd8816189a027c153017e057c016800d02ce02ac0e0811f08720f2c2fe813902ee05f40ca86e707de09fc13c802f025a11cc35b81ef03ea01c4066807d04020b9410b804f0736176c30f861b0c2e18940a386ab026a1c443ab8623066a0c0c275853d0b1e1cbc0e8402f830600ba05fc00d02ce02ac05f817d02f604e40f241898cf61a3a085c05f0bd102fe0558167001a042c09c8177033e07040b3800d001202fc00983a9021604e4096859d015605dc0c4844b016e017c20184bf005a08f409f805d00c61c1401781c1001e0882085c0ab02ce0034085812f03ca05da085c5fd03d6003400480bf07de059c2ce820102be07040d3809b0215087e19a80ea8217042c220860c821716042de860d0c26128c27b810a83d7003400480bf0026100c05581670c4e067c0bb81390c1d07661e88135046e1b0a0e8c1d908b6074209fc177025a060c0d741278156059c10f817c82270c441eb825a813707040b380ab001a002405f802d00fe067c0bb8139027e044c04d817b024e069c1d3800f0c9a078c04580db03d60a4c1064113813600340168009001e059c055819f02ee04e405f815f098a044c071808b02f60b6413c8225844a16fc10742d9801a00240b380ab033e02fc0bd8127074e004c1ee820d892218b2089c6d506b5026e0068009017e059c0cf807f015605dc09c813f005a05ec13e81c1034e057c26281190226043408a809b0056083436d84a105e2034c16c42f18e8a192426284fd0c790b6631785d885ab078c0454291890a1822129c585075d088606982c50ad9087e09c8167001a02ac0bd81e5833e17f20d2c4f70c55057e0068009017e059c055815f0d7a06940bb81390c210696004800d017e059c0af86bd033e18a20cec27f01bd0616157809305e1057e0068167015605ec0cf8629029712dc26a40d38612174a055c00d001202fc021821f0b3901fe0a582fc80bf003435f81a5015500b60e0864302ce0c34069847503de1ab401682210bf900b60b381c1061a034c23a81ef0c860b540068009017e0704321835707da0c34069847502ce07bc26c81f501ee087c23c815f005a04bc0c2817b00fe017c1008291033a07942f685eb0be617c42fa85ef09f2167c33485b083cb0c340068009017e0704321835707da034c23a816703de13640fa80f7043e11e40af802d030a05ec03f805f05220674019820103c909360a380ea83cb0f2c0978613049a18cc31c86370c6a13e425181e50215093630887450c1e128c0f2859f021618ea0f2c5c90a7218340a38158833b0d341c8405f80be094a03fc30d01a607040b3847503de087c03f800d07da07d407b818502f60fbc01681230ce211e400480bf0c8613641ab81e5052a09e400983dd049a095c1e383c904a6164c100819d05ab08442fe419d8c26067431f86470c7219141b3841b09f619aa0cec7450c12182c251819d0b8a14ac30685530c1d094e186821701360a441a68392849b09341df8242830b0c340798185009a0174031807f03cb096c12983d7048500b618680d308f207040b3847503de087c0af81f501ee0fb4321800d02ee0624079819f009a0174016407f85b20b54071402d805a01fc0f2415f82ce070409b86bf02be04b226cc1c102ce07bc0fa80f7043e003400480bf0dba136409f459f894606721f6c2b9060a034a10fc167001a002405f81c1008600fc009820f042e0ea422584bf01ee087c0c4819102ea0fb226cc167001a002405f81c1026e) (ReplayFast.packedGroup 6 0x189c003828f01c206fc036806f893611fa011c627081606ac131801b0ba206ec24d802300b100ae2fe801901f209741da81df003600c43138477039604f414781250056130425f84bd0bae102c02cc2a1030d00ae314812f076a18540fd85e5005601bc2eb831b00b101be0d984b907c20f9c315844f040e06540c4405988ea11dc2eb84bb017a01bc07080dd00b205d41c681868057054c2e8826104c606ac02184c3005607d407080b503820134215845083eb09dc13d8254824b189c25884090b3a1bec2598277030d03e631385f901f2049430a81f903ee167437d83590bc904960a384b7098212fc31485d707fe0e441b68195083d03e61da85fd0036006431380f90376072c24d81f509aa167412d8401063204920fac01b0bfa03e40dd849b0bf2051c313862907fe0e441b68195082a114422784130b3e0f7c0fa847f00da0c3418482c483d7189c2e8848f034e03e40dd8022834f12c425e81f881f317e4313861503f207dc26a859d0bca10040bd40cb89c2168200dc3c70035015e20a8429050e1892011c1eb0ada13c407c81f08037189c00d80570bf9006e2ed86270b9e186c30b8623003617f40ee842d0e72127c17681930bd21894310824308de0d9c0a380930602095c12c8233052a008c30f82ab0ae615ac28785450ca215d40eb809b0dea06d43a9867c804708cc18083670c4e10b431285e900320b8c195839d079a008c31484f90a5a0e0430a857901960d6a011c6270516096c0d3401b8bfa006431381dd085a127c238848f00ba00ac00d81ca8033189c00c83d9004617f40ef805703ba10b439c849f05da176c31186210486123c16f802b00bb017402482a9086d0b7e038825704ea021416f85e50b3a041c39586290a3e13e419c81818af60b92011c5fd0612188418985db0c4e024c0c9830d0c3e0abc188862305f601c430d8617003e15742b3853b0ad2163428782ab0c96028c1b383690c5607742f48023047e0f4c3124023828e026c14381d70302008a00fc2af0d6619d4314832b0b3900661f98623003e0064313831107b21c9a1f9c0710bfa077c04380830bb6187c2f2833707e6115e22b862087fb0c2431043f38e72189a198c55f0b8909c62f281fb000109760de868883df0cd424384a306ce0abc06980930a120aac1058209021215cc2b585150a8a194438680e980ee0482065c12f0d6d02ce37b809a8143066c0cb867280a304f4147403d894a0fcc2654001820e0c0c19d80750c36185c0f785790712159405085670ac214a42da84830196196419884d1099a03a40288271094a097410c85110a4e156c0598001007a0ff414d40a180ea0c0c19d81ef0d36154c08383030af215941b0851d00ea16a404680a08b53188424982ad0b5107be32886570dc103be25e81ef031613ba003c0070082033407780e28b8b01d439544db83de1852112c4db09ae12d411244658cb6124424986250c42024c23245c184c209a420845bf860a1d0a2cfc26104d2104a2cec4db09ae12d412d41578332055a232c58d0a76106c1e7814708c90cce03d86b6826704cc2f441f98c5217e40fc8614859719e411840f189760ca206dc4a90b55025e333809701e2036a0dcc333065a0b2c0dc428987be07d4144847e85eb0afc1ba82f48b27132c22e81128adb01340f585c088af115c395455f8a3a19442a9c0750c81109e233869a81fb109c38480fd09dd0b4e19982d28a331a94392868c8a0b15fc26a83dd0461062e1f4818b086108c61238230825304a40078754859f0ac41674231802208c20abc3d10266055a241c33701910a8e07c832306ed06ae15181ab090504863a9871f0242144a22bc55f0ce90e461e6839102661d8c2c5444b864619da1eac08307a905b625e842f0e5213bc0f782c502da04ac23f412188ae04840eb4331894e0cc20dcc2290761058e0dc816303cd07d625f81f486ab12fc3af4007800e010409e835485cb0c0433240d381260c041b380d282bf057c170823905c9015e0ee805681a7034c2c3844b0e7507d61f181f489d306ec28c44e78a360282241c40b08a510ee0af868a80430084115441f882a11421f6c39d0eca1a921f5c3eb02560de21d5c1650259029617f86c5014a00e4014428980da0eaa118c00b002608c20a2c5bd0a76107c0a283ec81cf16f429d80e901ce1a640ea428789160a1a07bc28901ed10ce27d843a845308a43834287879a10ca055c483015500a60148286892b13e42cf401586960052178c49505e1016e1ef837880af0c4402b805a89cb04f435b43318662133226cc39d079a1b1a220c0bb00b21d64037804308ea0b0c220405f81b20d1c02f822502d205f2225c6610d31063e0c7844a87b70f6c300440d881a175a0bdc35902f5134e25b84d680a7014c05242d3846a0b4a242c4ad06ca139a0c4c1890d490a2e15d873e85130a2c14484e886b7160c1d8417381b60374021817301820d6a22fc6ad0c49030e0f780c303e903de282874109c9030e07b80c288b70e743b2418f831e1952225c4d309ae13541a3840104d511060e180bb0ebe0042219c1470dc5101e0a3808a87db1c8c0e943bf826a0efa1eac13d039500561a18014879704bc34743c783be17f20c7c3590df1048e1e183bd0246063a1dfc237076103ee1a180fa87570c941624391873a0f3438b435786ca))) (q (q (ReplayFast.packedGroup 6 0xdec1af425586f60d72125c37b06ed057e1cb815e84930e540af42478726057a122c38f02bd090e1cc815e8237046c0af410f821e057a088c11102bd08ee1b7815e84730d040af422f867e057a115c33d02bd0886153815e842b0a940af421386e6057a107c37102bd08361a4815e83cf0d440af41ad869e057a0d4c29f02bd069e1a6815e822f045c0af41198696057a08ac30702bd043608c815e81870c2c0af40478096011c0f340738352046408681a7097a171c2388115018610ac03982a2802b11d425984b5002905d6188815e8297052c2d540fd810e1392007c493023a0584007807e80d303f408e806880ab01540d6817483e30504066416381f2042c32e80b682bf188c0ed860a802b00540af405182c601420cfc20101dd030e0cf81f08013002400781db05a902de0078167001a030a022c0b70089008605b802083f302dc21d41f5816e0c720bac0b702e9043605b810c83e702dc13241ef816e099a0f5c0b7045d030605b80c083d302dc12f41e7816e0852079c0b701e5079605b820e838b02dc0f241a9816e06a20e0c0b70381054605b8150835b02dc0d6419f816e067a026c0b7009901460fb8050835709041d1407f80fe0bda0d3c42b042613ca0d0c3b507d501761da805c83170ed40c540ef876a03ba02cc5d500b1016e1da805a8247048c02c419d85e201620cac29300b106361da819c805f0ed4017402d805a01620c4c20d00b1061e1c3805883030ed41374175844201620b9c6df00b105be356805880ab015402c416d8e8e01620b0c71500b1056e374805880d701ac02c414d8c3201620a2c6d100b1049e3438058824b053402c411d848a0162085c3a700b103f624c805881f3124402c40e187ae016206ec3b50861034e1e08058819b0f0c02c40bf877a016205ec42900b102ee1dd805881730e9402c4073842212f403940b78ba2076c2e640538212014a05ac5b90b12164a057c33507ee1ac2056c49f057216fc1248068813f129c19784ca813b08240a2409789f6034a039c49709dd01be2c1810a80c715840c040598c4a076c306405786461aba028c4af03d2079c05680af02c1011611d823905b100c630881fb0bc5008e00c85f8802311e41d4815e8017091c009800b002208ac11782e0803f066c0ad401b873a051c05c4007803617a42fe81df000e176a00dc1dd0bf90066202840c800f189c0a9861b0c2e0f6400d800705f60c2418683110c4a18840c9861f0c46124415780930062014400c85730ade194432b850f0a8a145c2e285750bca17f400f80230c520cd4359804509c601dc315805900da0f4c30a824b02da0a4c10083ef031a161a011c62700461a84212824b0d45007e31383d900360c24310830d0c3e0c4431185fd00a2194404980070c4a124417d861b0c2e007c03b807300b201b430a806f0046188431180190bfa001c31284910c4e173c30d86170c52022c31581a700ae07ac02a84ed00c6167c1bb408b89f207ba037c6a1084a12fc144824b0899006631383d900a2194400d83090c420abc34d85e5000e18940a98303013a0dec16380190ba2173c30d86170326024c01885fd0ae615a400f850f0a8a15dc03b807304ba15d402c81cb07aa0a3c0368615024e02ec220802302e60cac08082cd046a01bc0eb81d10e3e080437a82e90c5501be03980770606050c013875306d2156c14d838280db06cc37e80be80b3024c30d8617036206ec2c381d70c2a08140134051800e18940a9801b05f6189c2b5805102d600c41fe4051800e18942b581530036189c1e9823f09ea0ff2018c0930d8a0aac11f836703e618aa015c71d0c55008e2f2817b0b39001e01180070bfa051c1da819d03be176c00d8627061a0c44184861f0c461884049802b008217940188629008a18ac32d80510a8615142b882ab06c213b42ca805680a3075c0e881b10366080430a84f1085e02dc0f84041855e171428e86510d3500c60bd84d680570ed4313802b0c5212c437d84b504b60162015c4a1055e011431584bd0c2a06cc22d81d68047051c00d8023096612e425f86290c561854103808b0a7e170c18883090c46125431040238c4e0f14003801b0c52189c24d873904d2189c310830d0622187c311804501fa18aa003c5fd028e0ed40ce81df0bb60064313839d01f20974015867f0c52008c00381cb027a0a3c018806d055a0b041aa86210c2a024c0d984a9017100c62fe801901f2189c015867f0046001c0e5812f0036126c2018629073a0f340ef85db05f601bc1f2844d089e0a540ca86ab0d1e1324263852f0a6214dc2b486510b0615f41d8823300620b9c30f83110612188c3108381013e0d84384862a800f189c20186290032097400d81bb037e185414781c503f61794003804102fa0fa4226803187160c34187402380460ed42fe80f90c4e00ac33f8629003209741ce8147033a077c2ed801b00620de42eb805100de06c423881bb037e185414781c503f612a42f28041012e02d418b834505f2187c31082af012602e6234854503ad02d6020801904ba077c31385d1019a038c05c81c10d720124188811c80a3097423e82c300a2072a011c5fd01f2189c015867f0c52006412e83b50036098c2058379004618540fd85e5008602d413b8453089a061c0ca81a100ae05bc2ca817d0a720f2a05ac01904ba) (ReplayFast.packedGroup 6 0x106c05585950b1a143c2a285390b2e101c08b81570b56049425b84d30eba15fc11e826b068e08bc1a185e309f6181c0838075088a0c0c0988197005d00f61ce83cf028e17fc2e584930cb6182405580930b2a1cc42a28539036e06d404d801f022e001403e4031825607842f3860f0062124c32d81050c1100c630781e10bce04ac1fb839d079e122c0f185d9007a181c01f85830cae0eb411980310b56183c1fb81470086184c075810506561d0c30440438086084427884ef01de062c23e81c303da034422540318cae131425481b30a260ab4170832b0996133c27e81a70061010e2628475094212f425c82e10bf60cac1908031099d00fe1ce83cf028e122c2ff85cb0a7a163c29880650156052400f81170c2600fc0368385009100f630781e10bce04ac390839d079e051c24581e30bb217fc2e5804301d600f4309853d0b1e14c40328149003e045c024803f097a01b42fd404381c6010c309403d8cae0fdc262814701d6184c01e84a1097a12e425d84cb099e17ec13584fd006206a408681e7048500f601e830305fe02443044049873a0f3c0a3848b0a7a163c29882870292007c08b8415007e02ca021c12506560cd419d804d0bc60124025810d03c900f61e783f7073a160c1d6823502621a0432b86510e4217fc2e584e30a0600f42a4804309fa133c048860901260abc2a9801b036607fa01ec4cb094e00f2054c3f707a20abc17f84fd013e14f42b5864b0b66089c23081b50a9e1d4c054409f866a19442c1865709c6027c01e412b8e1e05b208ac4fb0e31041605585910b86106c251810109ee1c62071c147043e0402004c00901c503b61b2873c81cf0cb416640e5859a0acc15880ce817311cc05c84d50afe1042048c115041e03940af81c480bb04141058090809b0174123824304260132048c09101ce0dac0764043894a129c0214125824a17e2094c4a3087e1b62092c1db0bed04060a383f707a2128c27b80ab01d616342c8832b0b2e170c080411f82ea016202dc05b08fd002e0f781f303d2095c005411b857a07aa026c2210099032e29d81430742032c0e94095856e0254177411988ce0734177403f8126024401f80130aa206aa01ec03d0262132c22e83ad077e08d40674117826a1a0a00fc039003d0446381815d02b2065c0cd814300261d44013410f841e04541794035833600d40ae410188361bb42218361052a091207fc287050a105c05040f58a2e0a1a079c1db0c3d0176088811b00990076128825900ba0072072c497041e13c206fc22f035a175a06cc1db0bd1035e0f185d880a30464028408b8232022a050c119014101b608c806c81ab04640dc40cf8232193a063c1190451031608c828c804f046401340a782321c2a04cc1190b5901f608c86f480d30464339406182321bba02fc1190431015e08c8506809f046428a40438232155201fc1190a0100be08c8684805b046414e4013823210d2006c5f903ba04642f4807901060a3c00686150272047c30b807d0bb6173c03881af00be18a4254825f0c4e004c1818335014d004e03c8083051e04e400685e9009e0b1c02f8629007e097c3138615095206f401780c7005a08740098169030605e2009c00d0026085c0218060805b17a4006802d00260a0c13c80df00ae0922016c62707a2003430a816907520f841ee812d08fe04a4156802d005706cc1ce818d04b611a428982070a8a163c01540618dce031406f402f858e03640f385d702d20ea40be8177025a0f841ee802f01f200b4094404f807e06bc03c8083051e04e403e85db009e097c18181010bd2003430a80710c4e018400c862909520cd427e80a909960ab415785af0b72188418484650d81013e06a803f0bd201e4041828f001a18540de8139021e045c026816502fa05dc00c81c101e60544314809908da11cc08584ef0c4e18ac0278314807f01e4041828f027200fc06b826904c208940038439081e018201fc119007e06bc2f4807901060a3c00686150272047c30b807d0bb6173c03880690606017c31484a9066a001c053c0a909fa116415984cb09d616d429e851d0b0a1bf435380a70a2a076400240698bd201e4041828f0472089412f8621047608e415f826904c201e4041828f027201a4239810b03420ca420780ce80d3189c310823b047201e4041828f037a1c0403481a5044a03d4123406980f2020c14781bd0e0218ac31382bf001a185403e8115062a01a2063c0c7091e0692063c6150cb60c5407c409981aa043c08b804d02ca04fa01fc07901060a3c006861503ee18a425482af05d609a413085e9037a04e403e85db018e01c40038099087206cc049840f003604ac07c810b00c205fc06f803f01ca04dc07f804d024a0eaa09bc31f026d039630a81b3055e080410d858709ba14f407286510e1905fe192832708fd018606a817f00c205f2095c071068e036411c831b063218a40be870d0256157423f8465000d097e21c8006835f06bc003421d821606841d48535002506be0fb83f70c51060e10e8169030605f401f81ae83ef01e4041828f0272017e02f822480c31b9c03081650099057e110811b02bd046630d81db0c05005600a811909ad01460fb8050801f0384007401b8916006a12dc48b07d902d61fb80b4813b121c04e4097890e025a073c48701cd0056061801484af)) (q (ReplayFast.packedGroup 6 0x18a40d28339061a019431080250159019608382e50e361caa02cc1db0c52001c2d5862b034a07742f4831502dd0146043804f0e2501160278051023500ae01582b90b7e11fc25c8044803701ac00d81ca805712ec32e4019896219b43488693068601541184011860a11e4008837505ea199c0784015861a07e423e8475023607d413e40138cae160c1ce83f70e9200aa004c1db002a137400484630031002600980f303b618a4004816e805706cc25481fb0a26133c156874a8037013c08d400983b607742f4802f000e005400d85810b1a0024039862080370e740ed800707ee07742f4801509ba030c17683c9091e16c41d6812f04661ad40e3808700f60a3c00d82e10456083417e82ca80370ab423a82bb00fe16ac254802a80130bac004401383ba076c02c80070c5217a408f80130c420abc049801b00ca154c2f2800d039604bc2d880090b010196004855c803706c40dd80db0035004e0ee81db0bd2047c0a3848b0c2e001c00a807300ca16542c7858d0362151429c85830b2e004c0eb4065879e051c2458439091e01cc2ca858f0b1a151429c859700ca160c00f8117002601b40e8819f0b5501ce107848f050e1a3420a823f09da11d4087405983be076c2ed401583b6005430f862b00e618a40ee85e902ea016204bc1db0c5607742f48059800e038c02c40738a96037c2598072802b076c04b80150c51025e0ed80c303ba17a4003862b020205ba00cc019024900f601e8124812b05c42e0409182e202e2047c163024901fe05b812480e71d74092406b84ba0492034c6db0249017e0b8854c80ab1014092405382e21042028c1390249013e09e8124805304ec09240278aea009c01481d0803319b426b822f0031013607680a08097066439b401d83b60072023c2af0126161c17f85a6804b124c3104013828e0f4408b801f073a023c01283f702620eb400984ff032e10742ac8445088e13f41164009828e163431885a50b1a0a1c20a81470c62196c29d848b0012075c04d81b3040216ac25e84ee8013024c00481db0c41010e24583b8807f0fdc094403d8d6e03f419982dd0016059c060825704fe0a040be403183be176c314800707ee12a419584cb0b6e14ac2dd85290a1e16bc2c683d10c2e173c2f2825703f6041c136827b061a1d84038807b0e5603240818621016203fc08e807e805f077c2ed4029890e082c03e80270e9d00760048613005e1844018801d061a181c0ba84a10e6a12ac25683090c120abc1b380290bb20bec2ff85cb01260aac2b9856b0ad2143c32885770d360b342f18235031e017c30784fb012e014c03e4031805e184400e830d0c0e0c2430482af02ea00243098367052200a42ec82fb0bfe172c04982ab0ae615ac2b4865f0a1e151432885770b861a6c2f1818f0c1e13ec04b86f1022a014c2f0820b00fa106402b8069018a039c1678237024100be00e83090c120c3430380290bb205d400486130bfe172c0454009801217f2014c3130039002606b801d02ea0bec2ff85cb061a0c243038609055e00f4049848d005208fc32585730ad6143c2a28651005e179c0048575094212f425885fb0c221bf4353870d01d2013a004c48d012617f4004860f091e17fc2e585e70062067401f80a90c2100fe24780470d2100a6387806b091a024c30382af0bfa0024307848f0bfe172c01486110962078411e85e7030e0f4420a804b0bf606cc01f85670ae6162c32582ef0b6604c411380430a9e0df43a98674807f024c28785450aea00fa025c48f0422134c023c6930dae09aa021c2af0a82150c29585230ae2110c22282ef06fe065c1b480a4807f06cc24680930dfa1a9c0eb85b3009e05040a185730ad603343a9850f0b060e6c0aa81128053123404982af0bfa0024307848f0bfe172c27e83f703c2179c1e880a9013e0a5c25e853d0ad617ec37e86a70052192a01ec309061a17f40f086090912181c2fe8009091e179c01e84150316024c0a380410bc600fc2d584bd0422011c0f684f10646092a01fc0090c1e06cc0eb85410a2e0eda01ec5e70c12181c15785fd091e00f42fd85fd0012183c24780930366006c39084a1095204940218610807b12f410884ee8063080410881d5036617ea004c01d0bfa07842f3817503c6176401e8153091e0c3418486070c120abc0498031066211cc25084bd097212ec2f185fb04d606cc150801b017a06540a2818904fe0a0c0d182230012053a01ec03d02ea007201ec611003a0c3418486070c1201040c785e28077073c00f8117002500be0f085fc803b17f401783d9003a127a018c5ff0b96024c157808b0662184c2f185c700e617ec25481b30036015200ec1e10bce078c2ec83d908d6120424980f9091e196c01d8609003a0a5410a80310bfe172c01f8541007a03d201fc3cd06ce0c04049814703ae026c08c85730a1e14e42ba81170e3e01f201ec421079a0d9c1808093028e17fc2e5853d0a82150c29f85470b06142c29185710afa170c08b857505560bbc04a860708ce0ad401e820b00fa137c0348005070209cc098403d8bfe172c35d86110cfe19bc09285e309b201441f7814a8063176404985e70412108c04d80f50a8100be0f085e70c1e04ac0f185d90062184401e803f0b0600bc309846300861c8409240438eba1a4c26b818104d500be1e781470bfe) (q (ReplayFast.packedGroup 6 0x47c002800f000100160068025000e00bc001800500160fec07c81c7023e13f427d862908c6024401084d5012a1412000c00d004a03e40178003000e00140048001012218a2004c0cd017e050420a81570b46004a000c3d107f6185c2e78303013e0004298800902ae042c0f8400f804a04740c98018801b006c0ee81cb08f606c423e81bf037606f430a828f002e000c2f4802f004a077c00386170b9e04cc1e880e1001e05843108193047e008c17f8093002a15cc2b582050406143c2a286510b06047c2ba806d001a015c06284e28037000c00281dd004a077c003801b029a064c01384fd09f618a4231857f09aa007c02940278bd2001c0178003004a03e409783fb01c2009c0ab814107a2006409180d307361054363859900250066003802f0006001400583fb004a0062013c5e907a20fec298806f004d006e012811e8033006401180130ade105400d40278bd214bc29885690b06008c363839b024500662cb8569004500260048019051d00060fe8000804b000c00381dd0e4217a2011c11d0bbe08fc08e81850c41007e0b7861f07c60f741ef83e10bb603840c48173028218840c98093003e15cc2a281d103ae08040d881b309b5008600d856f003f03e40708173023e02fc310823f09e9006e00383d101f2142c32986cb02b500260418008803301e4004400f8612003a00ac48d008d004e1e8804a8023077406c400d873e0fd41d7400b80be189a004c01d0bc9001621c801d000d000e0ed800b01e6000c004800d005e001c30b85cf0bca0c0c008862909fa07742f48013000a196c31583310c4218040a683c907ee027c024400580120044314802f001603cc001800d000e13f40ee85e5020e0cdc0388004802700240088629005e002c0798003001a001c27e82710b5607742f28107066e01c425e862b000b001431085e9000e13f4079802f06060fdc275858f01560532008c009005e002c0798003001a17940838337000e01c40088463096e13ec2d580050c420f6c0a683150bd1004600580f30012001c017854b000600342f28107066e077c04480710afe135412a8319002213ec0028621004a05340e3805a80230024003802f001603cc26a80550a9618ac001800d0afe095432d86d7062e13b40c8843901ba0c640e3872d0176004a002c0630ce9000e0ed800b0012001c01786170b9e187c03581dd0bd20054097804f051e0f4400c8629000615742b385630a7616342de850f0a72194c1f880050c5605ac27d805d0156007c00d83b30dfe0fe421e804c800b002c30f8009005e19b425883ef0da6004a001c00b0c3e013c004802f0006123c336869109620154011817b00260c642f284270021000e033800707a2187c09783030b9e185c315816b09f600142c0858b0a7616342de809d00ba143c29c80ab0036000c01b8077006a1bac16980a3007603da00dc0670606173c30b801a803f019c18185cf0c2e08dc00dc027011a024c31083090582049a002c00709f60f4430f812f0606173c30b83f10042006c2bd859b0b8600a411a8005028604c40da801f0056018419684328057001c1e8861f0b9e185c2a7807d0d9a026431082410a820c2428c850b01c204740ac803304e9007e0da814309f60f44181819b0532042400f8449071214bc16480ca800b0c0c00280cf090a0d5c084807c80530fc41d982d107620fe406a83a101c9008611b807705a1006e0038591015614fc299851f07a204bc30f83030c2e044401c802d01c216ac25b801280330024003802f0016187c0358015009e0a3c09781dd0bd20cd427e80b50a1a15f4331801b0c420c2430080e1012e16c42928018803713f419a80b50afa198c2b8850d07ee019c1e883030b9e185c04582af0cea0aac31582cd00ee0d8c00c82350b6a031c12940198b9e0f4418184fd0c2e0fdc04f853d066a02bc265807500ee118422a84a90bca02642d5820105d100560048007005e002c30f81dd0bd201ac18185cf0c2e1adc2d581b3039611ec238847708fa06fc147801707a20054314833509fa12a41fb809f099614f42bc85b50cc615842c284e30262140c05385870d4a1884070811d02c100560d985e90022004e2a584d5065601540bd85e500ea180422b4011800e0f44181849d0a96135402a802302f60c5c2f28075020e03841ce8147008218841278043011a139a005c029091e1374004800b0022021416e82d703b6001c01786170b9e072400a85e5007a18a40ee85ab05da13f42f483c902de0634009803109760122008c0110032006c3b04019802211f43b04015802a00a2008c1dd00d6002c16d81db0bd200440e581bf00a20a3a00ac66d00aa03ea008c02903b6173c30b802f000e08cc195848f001204bc01081bf07a20064314816f09fa0fdc36185850b0616d402484a10995002e0058029091e01ac00a400b80521a440ef848f001201c4043807b010a071c18681db0016001c01786290bca077427e85e907ee00fc3958621002200aa01fc3390a36147429d86570aae132c2d584610942023c3648068805300a40ed854b03b600a41a1835300461bec26a402983b601640228029001218ac0178629039217a40328621007e0cac18682e2807f0c04003803f02dd01960e480070a420cac126816e80b3002402c84e901021adc01e81db0bca01c43158007005e) (ReplayFast.packedGroup 1 0x3a17f40088003000e1c84000845f0c3d00062fe81dd004a000c2f4813301c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2104851 : (runProg 5 (evenMask 217) (s2104851,get4 s2104851 0) p2104851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h27 h32 h50 h58 h60 h92 h94 h100 h122 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2104851 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1553,Z2781,(R Z4021 u26 26)⟩,⟨Z482,(R u101 Z1940 101),Z2999,Z482⟩,⟨Z758,Z2230,Z3319,Z758⟩,⟨(R u7 Z1149 7),Z2456,Z3775,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1638 92),Z2817,(R Z4071 u32 32)⟩,⟨(R Z569 u28 28),(R u100 Z2049 100),Z3105,(R Z569 u28 28)⟩,⟨(R u1 Z827 1),(R u101 Z2316 101),Z3436,(R u1 Z827 1)⟩,⟨Z1212,(R u57 (R u50 Z2497 50) 57),Z3833,Z1212⟩⟩,⟨⟨Z290,(R Z1787 u36 36),Z2875,Z4152⟩,⟨Z644,(R u121 Z2106 121),(R u121 Z3150 121),Z644⟩,⟨Z917,Z2359,Z3577,Z917⟩,⟨(R u121 Z1279 121),Z2643,Z3882,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1891 101),(R u57 Z2925 57),(R u71 Z368 71)⟩,⟨(R Z703 u94 94),(R Z2164 u122 122),Z3226,(R Z703 u94 94)⟩,⟨Z1025,Z2382,Z3710,Z1025⟩,⟨(R u124 (R u92 Z1438 92) 124),(R u101 Z2734 101),Z3953,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1571 27),Z2794,(R Z4026 u26 26)⟩,⟨Z488,(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),Z488⟩,⟨Z776,(R u124 (R u100 Z2257 100) 124),Z3333,Z776⟩,⟨(R u71 Z1169 71),Z2461,Z3782,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1678 1) 37),Z2837,(R Z4077 u32 32)⟩,⟨(R u92 Z586 92),(R u100 Z2056 100),(R u57 Z3112 57),(R u92 Z586 92)⟩,⟨(R u65 Z853 65),Z2325,Z3458,(R u65 Z853 65)⟩,⟨Z1223,(R u121 Z2532 121),Z3861,Z1223⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1847 100),Z2884,Z4164⟩,⟨Z675,Z2122,Z3178,Z675⟩,⟨(R u27 Z935 27),Z2366,Z3601,(R u27 Z935 27)⟩,⟨(R u92 Z1328 92),Z2647,Z3886,(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58),(R u65 Z415 65)⟩,⟨(R u7 Z720 7),(R Z2169 u122 122),Z3235,(R u7 Z720 7)⟩,⟨Z1056,Z2389,Z3716,Z1056⟩,⟨Z1470,(R u101 Z2742 101),(R Z3984 u32 32),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1583,(R Z2802 u114 114),(R Z4032 u26 26)⟩,⟨(R u27 Z499 27),(R u101 (R u71 Z1999 71) 101),(R u124 (R u121 Z3027 121) 124),(R u27 Z499 27)⟩,⟨Z794,(R u124 (R u100 Z2266 100) 124),Z3380,Z794⟩,⟨(R u71 Z1175 71),Z2483,Z3787,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1704 65) 101),Z2853,Z4133⟩,⟨Z609,(R u57 Z2070 57),(R u121 Z3132 121),Z609⟩,⟨(R u50 Z868 50),Z2335,Z3509,(R u50 Z868 50)⟩,⟨Z1235,(R (R u50 Z2565 50) u58 58),Z3874,Z1235⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z1865 100),(R Z2910 u128 128),(R u7 Z338 7)⟩,⟨Z685,(R Z2141 u58 58),(R Z3184 u58 58),Z685⟩,⟨(R Z968 u91 91),Z2370,Z3645,(R Z968 u91 91)⟩,⟨(R (R u27 Z1362 27) u28 28),(R u50 Z2660 50),(R Z3910 u32 32),(R (R u27 Z1362 27) u28 28)⟩⟩,⟨⟨Z440,(R u37 Z1909 37),(R u121 Z2938 121),Z440⟩,⟨(R u71 Z736 71),Z2194,(R Z3260 u128 128),(R u71 Z736 71)⟩,⟨Z1076,Z2414,Z3722,Z1076⟩,⟨(R Z1496 u94 94),(R u50 Z2754 50),Z3995,(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1595,Z2808,(R Z4066 u32 32)⟩,⟨(R Z543 u91 91),Z2031,(R u121 Z3039 121),(R Z543 u91 91)⟩,⟨Z800,(R u101 Z2307 101),Z3390,Z800⟩,⟨Z1195,(R Z2487 u128 128),Z3827,Z1195⟩⟩,⟨⟨Z158,(R u100 Z1749 100),Z2859,Z4145⟩,⟨Z629,(R u121 Z2093 121),(R u121 Z3142 121),Z629⟩,⟨Z895,Z2345,Z3515,Z895⟩,⟨(R u57 Z1253 57),Z2618,Z3878,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z362 71),(R u100 Z1869 100),(R u57 Z2921 57),(R u71 Z362 71)⟩,⟨Z696,Z2152,(R (R Z3209 u94 94) u122 122),Z696⟩,⟨(R Z994 u28 28),Z2375,Z3689,(R Z994 u28 28)⟩,⟨(R (R u27 Z1366 27) u28 28),(R u124 (R u100 Z2690 100) 124),(R Z3942 u26 26),(R (R u27 Z1366 27) u28 28)⟩⟩,⟨⟨Z472,(R u101 Z1934 101),(R u121 Z2942 121),Z472⟩,⟨(R u71 Z746 71),Z2222,Z3267,(R u71 Z746 71)⟩,⟨(R Z1124 u94 94),Z2434,Z3759,(R Z1124 u94 94)⟩,⟨Z1509,(R u50 Z2765 50),(R Z4002 u32 32),Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u27 Z1564 27),Z2783,(R Z4023 u26 26)⟩,⟨Z483,(R u101 Z1941 101),(R u57 Z3010 57),Z483⟩,⟨Z759,Z2236,Z3321,Z759⟩,⟨(R u71 Z1161 71),Z2457,Z3776,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1649 92),Z2824,(R Z4072 u32 32)⟩,⟨(R Z570 u28 28),Z2053,(R u57 Z3106 57),(R Z570 u28 28)⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),Z3437,(R u65 Z840 65)⟩,⟨Z1217,(R u57 Z2503 57),Z3835,Z1217⟩⟩,⟨⟨Z293,(R Z1788 u36 36),Z2880,Z4158⟩,⟨(R Z647 u69 69),(R u121 Z2109 121),Z3155,(R Z647 u69 69)⟩,⟨(R u27 Z919 27),Z2361,Z3578,(R u27 Z919 27)⟩,⟨(R u121 Z1280 121),Z2644,Z3883,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1892 101),(R u57 Z2926 57),(R u71 Z370 71)⟩,⟨(R Z704 u94 94),(R Z2166 u122 122),Z3232,(R Z704 u94 94)⟩,⟨Z1028,Z2383,Z3712,Z1028⟩,⟨(R u124 (R u92 Z1439 92) 124),(R u101 Z2736 101),(R Z3962 u26 26),(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1572 27),Z2795,(R Z4027 u26 26)⟩,⟨Z490,(R u37 (R u7 Z1974 7) 37),(R u57 (R u27 Z3014 27) 57),Z490⟩,⟨(R Z782 u32 32),(R u100 Z2260 100),Z3335,(R Z782 u32 32)⟩,⟨(R u71 Z1171 71),Z2472,Z3783,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u65 Z1692 65) 101),Z2841,(R Z4078 u32 32)⟩,⟨Z594,Z2061,(R u57 Z3116 57),Z594⟩,⟨(R u65 Z856 65),Z2329,Z3467,(R u65 Z856 65)⟩,⟨Z1224,(R Z2537 u114 114),Z3866,Z1224⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1849 100),Z2885,(R u71 Z330 71)⟩,⟨Z678,Z2135,(R Z3179 u58 58),Z678⟩,⟨Z947,Z2367,Z3613,Z947⟩,⟨(R (R Z1339 u94 94) u122 122),(R u50 Z2648 50),(R Z3903 u26 26),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),(R u65 Z424 65)⟩,⟨(R u7 Z722 7),Z2170,Z3236,(R u7 Z722 7)⟩,⟨Z1058,Z2392,Z3718,Z1058⟩,⟨Z1489,(R u101 Z2745 101),Z3991,Z1489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1588,(R Z2804 u114 114),(R Z4033 u26 26)⟩,⟨(R u27 Z503 27),(R u101 (R u71 Z2000 71) 101),(R u124 (R u121 Z3028 121) 124),(R u27 Z503 27)⟩,⟨Z796,(R u124 (R u100 Z2269 100) 124),Z3382,Z796⟩,⟨Z1177,(R Z2484 u128 128),Z3789,Z1177⟩⟩,⟨⟨Z141,Z1712,Z2855,Z4140⟩,⟨(R Z625 u5 5),(R u57 Z2074 57),(R u121 Z3136 121),(R Z625 u5 5)⟩,⟨(R u50 Z877 50),Z2340,Z3510,(R u50 Z877 50)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R u50 Z2567 50) u58 58),Z3875,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z1866 100),(R Z2911 u128 128),(R u7 Z339 7)⟩,⟨Z687,(R Z2143 u58 58),(R (R Z3205 u122 122) u128 128),Z687⟩,⟨Z970,Z2372,Z3663,Z970⟩,⟨(R (R u27 Z1363 27) u28 28),(R u124 Z2678 124),Z3914,(R (R u27 Z1363 27) u28 28)⟩⟩,⟨⟨Z444,(R u37 Z1913 37),(R u121 Z2939 121),Z444⟩,⟨(R u71 Z739 71),Z2217,(R Z3261 u128 128),(R u71 Z739 71)⟩,⟨Z1108,Z2418,Z3724,Z1108⟩,⟨(R Z1497 u94 94),(R u50 Z2758 50),Z3997,(R Z1497 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1601 u91 91),Z2811,(R Z4068 u32 32)⟩,⟨(R Z545 u91 91),(R Z2033 u36 36),(R u124 (R u92 Z3088 92) 124),(R Z545 u91 91)⟩,⟨Z804,(R u101 Z2310 101),Z3432,Z804⟩,⟨Z1201,Z2488,Z3828,Z1201⟩⟩,⟨⟨Z188,(R u100 Z1753 100),Z2862,Z4148⟩,⟨Z631,(R u121 Z2096 121),(R u121 Z3143 121),Z631⟩,⟨Z901,Z2348,Z3572,Z901⟩,⟨(R u121 Z1268 121),Z2621,Z3879,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z365 71),(R u100 Z1870 100),(R u57 Z2922 57),(R u71 Z365 71)⟩,⟨(R Z699 u94 94),Z2154,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z699 u94 94)⟩,⟨(R Z995 u28 28),Z2376,Z3690,(R Z995 u28 28)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u124 (R u100 Z2693 100) 124),(R Z3945 u32 32),(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨Z476,(R u101 Z1936 101),(R u121 Z2943 121),Z476⟩,⟨(R u71 Z749 71),Z2223,Z3272,(R u71 Z749 71)⟩,⟨(R Z1126 u94 94),Z2435,Z3760,(R Z1126 u94 94)⟩,⟨Z1510,(R u50 Z2766 50),(R Z4018 u26 26),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1565 27),Z2788,(R Z4024 u26 26)⟩,⟨Z485,(R u37 (R u7 Z1962 7) 37),(R u57 Z3011 57),Z485⟩,⟨Z765,(R u124 Z2252 124),Z3322,Z765⟩,⟨(R u71 Z1163 71),Z2458,Z3778,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1656 u94 94) u128 128),Z2833,(R Z4074 u32 32)⟩,⟨(R Z571 u28 28),(R u100 Z2054 100),(R u57 Z3110 57),(R Z571 u28 28)⟩,⟨(R u65 Z847 65),(R u101 Z2320 101),Z3439,(R u65 Z847 65)⟩,⟨Z1220,(R u121 Z2525 121),Z3841,Z1220⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u100 Z1799 100),Z2881,Z4160⟩,⟨(R Z651 u69 69),Z2112,Z3158,(R Z651 u69 69)⟩,⟨(R u27 Z922 27),Z2362,Z3579,(R u27 Z922 27)⟩,⟨(R u92 Z1316 92),Z2645,Z3884,(R u92 Z1316 92)⟩⟩,⟨⟨Z386,(R u101 Z1898 101),(R u57 Z2927 57),Z386⟩,⟨(R u7 Z714 7),(R Z2167 u122 122),Z3233,(R u7 Z714 7)⟩,⟨Z1050,Z2385,Z3713,Z1050⟩,⟨(R u92 (R Z1441 u91 91) 92),(R u101 Z2738 101),(R Z3965 u32 32),(R u92 (R Z1441 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1581,Z2799,(R Z4029 u26 26)⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),(R u57 (R u27 Z3015 27) 57),Z493⟩,⟨Z787,(R u124 (R u100 Z2263 100) 124),Z3337,Z787⟩,⟨(R u71 Z1172 71),Z2479,Z3784,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1698 65) 101),Z2843,Z4090⟩,⟨Z602,Z2064,(R u57 Z3117 57),Z602⟩,⟨Z859,Z2330,Z3469,Z859⟩,⟨Z1228,(R (R u50 Z2562 50) u58 58),Z3868,Z1228⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u100 Z1850 100),(R Z2906 u128 128),(R u71 (R Z333 u69 69) 71)⟩,⟨Z679,(R Z2138 u58 58),(R Z3181 u58 58),Z679⟩,⟨Z956,Z2368,Z3620,Z956⟩,⟨(R u27 Z1353 27),(R u50 Z2651 50),(R Z3904 u26 26),(R u27 Z1353 27)⟩⟩,⟨⟨(R u65 Z431 65),Z1905,(R u121 Z2936 121),(R u65 Z431 65)⟩,⟨Z728,Z2191,(R Z3258 u128 128),Z728⟩,⟨(R Z1072 u69 69),Z2406,Z3719,(R Z1072 u69 69)⟩,⟨(R Z1494 u94 94),Z2748,Z3992,(R Z1494 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1589,Z2806,(R Z4050 u32 32)⟩,⟨(R u27 Z509 27),Z2011,(R u121 Z3036 121),(R u27 Z509 27)⟩,⟨Z798,(R u37 Z2278 37),Z3384,Z798⟩,⟨Z1182,(R Z2485 u128 128),Z3792,Z1182⟩⟩,⟨⟨Z153,(R u50 Z1729 50),Z2856,Z4142⟩,⟨Z626,(R u57 Z2076 57),(R u121 Z3137 121),Z626⟩,⟨(R u50 Z880 50),Z2341,Z3512,(R u50 Z880 50)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2594,Z3876,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z1867 100),(R u57 Z2919 57),(R u7 Z341 7)⟩,⟨Z689,Z2148,(R (R (R Z3206 u94 94) u122 122) u128 128),Z689⟩,⟨Z973,Z2373,Z3665,Z973⟩,⟨(R (R u27 Z1364 27) u28 28),(R u100 Z2679 100),Z3920,(R (R u27 Z1364 27) u28 28)⟩⟩,⟨⟨Z453,(R u101 Z1932 101),(R u121 Z2940 121),Z453⟩,⟨(R u71 Z742 71),Z2219,(R Z3262 u128 128),(R u71 Z742 71)⟩,⟨Z1121,Z2420,Z3750,Z1121⟩,⟨(R Z1498 u94 94),(R u50 Z2760 50),Z3998,(R Z1498 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1602 u91 91),Z2813,(R Z4069 u32 32)⟩,⟨Z546,(R Z2034 u36 36),(R u124 (R u92 Z3098 92) 124),Z546⟩,⟨Z809,(R u101 Z2311 101),Z3433,Z809⟩,⟨Z1209,(R u57 (R u50 Z2490 50) 57),Z3829,Z1209⟩⟩,⟨⟨(R Z270 u5 5),(R Z1763 u114 114),Z2863,Z4149⟩,⟨Z632,(R u121 Z2100 121),(R u121 Z3144 121),Z632⟩,⟨Z907,Z2356,Z3574,Z907⟩,⟨(R u121 Z1270 121),Z2641,Z3880,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),(R u71 Z366 71)⟩,⟨(R Z701 u94 94),Z2156,Z3211,(R Z701 u94 94)⟩,⟨(R Z996 u28 28),Z2377,Z3707,(R Z996 u28 28)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R u101 Z2729 101),Z3951,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z478,(R u101 Z1937 101),(R u121 Z2944 121),Z478⟩,⟨(R u71 Z751 71),Z2224,Z3278,(R u71 Z751 71)⟩,⟨(R Z1127 u94 94),Z2438,Z3762,(R Z1127 u94 94)⟩,⟨Z1520,Z2768,(R (R Z4019 u26 26) u32 32),Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1566 27),Z2793,(R Z4025 u26 26)⟩,⟨Z486,(R u37 (R u7 Z1971 7) 37),(R u57 (R u27 Z3012 27) 57),Z486⟩,⟨Z771,(R u124 Z2255 124),Z3328,Z771⟩,⟨(R u71 Z1165 71),Z2460,Z3780,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1672 1) 37),Z2834,(R Z4075 u32 32)⟩,⟨(R Z572 u28 28),(R u100 Z2055 100),(R u57 Z3111 57),(R Z572 u28 28)⟩,⟨(R u65 Z849 65),(R u101 Z2322 101),Z3449,(R u65 Z849 65)⟩,⟨Z1222,(R u121 Z2529 121),Z3854,Z1222⟩⟩,⟨⟨(R u71 Z320 71),Z1817,Z2882,Z4163⟩,⟨Z652,Z2117,Z3173,Z652⟩,⟨(R u27 Z926 27),Z2365,Z3591,(R u27 Z926 27)⟩,⟨(R u92 Z1317 92),Z2646,Z3885,(R u92 Z1317 92)⟩⟩,⟨⟨Z387,(R u101 Z1899 101),(R u57 Z2928 57),Z387⟩,⟨(R u7 Z716 7),(R Z2168 u122 122),Z3234,(R u7 Z716 7)⟩,⟨Z1054,Z2388,Z3715,Z1054⟩,⟨Z1469,(R u101 Z2740 101),(R Z3981 u26 26),Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1582,(R Z2800 u114 114),(R Z4030 u26 26)⟩,⟨(R u27 Z496 27),(R u101 (R u71 Z1997 71) 101),(R u124 (R u121 Z3026 121) 124),(R u27 Z496 27)⟩,⟨Z788,(R u100 Z2264 100),Z3339,Z788⟩,⟨(R u71 Z1174 71),(R Z2482 u128 128),Z3786,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1703 65) 101),Z2850,Z4132⟩,⟨Z605,(R u57 Z2067 57),(R u57 Z3118 57),Z605⟩,⟨Z864,Z2332,Z3508,Z864⟩,⟨Z1233,(R (R u50 Z2563 50) u58 58),Z3873,Z1233⟩⟩,⟨⟨Z334,(R u100 Z1852 100),(R Z2907 u128 128),Z334⟩,⟨Z683,(R Z2140 u58 58),(R Z3183 u58 58),Z683⟩,⟨(R Z964 u91 91),Z2369,Z3644,(R Z964 u91 91)⟩,⟨(R u27 Z1358 27),Z2654,(R Z3909 u32 32),(R u27 Z1358 27)⟩⟩,⟨⟨Z436,(R u37 Z1906 37),(R u121 Z2937 121),Z436⟩,⟨(R u71 Z733 71),Z2193,(R Z3259 u128 128),(R u71 Z733 71)⟩,⟨(R Z1075 u69 69),Z2409,Z3721,(R Z1075 u69 69)⟩,⟨(R Z1495 u94 94),Z2753,Z3994,(R Z1495 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z1594,Z2807,(R Z4065 u32 32)⟩,⟨(R Z540 u91 91),Z2025,(R u121 Z3037 121),(R Z540 u91 91)⟩,⟨Z799,(R u101 Z2304 101),Z3385,Z799⟩,⟨Z1189,(R Z2486 u128 128),Z3826,Z1189⟩⟩,⟨⟨Z155,(R u50 Z1732 50),Z2858,Z4143⟩,⟨Z628,(R u57 Z2080 57),(R u121 Z3138 121),Z628⟩,⟨Z891,Z2342,Z3514,Z891⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2616,Z3877,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u7 Z343 7),(R u100 Z1868 100),(R u57 Z2920 57),(R u7 Z343 7)⟩,⟨Z691,Z2150,(R (R (R Z3207 u94 94) u122 122) u128 128),Z691⟩,⟨(R Z992 u28 28),Z2374,Z3670,(R Z992 u28 28)⟩,⟨(R (R u27 Z1365 27) u28 28),(R u124 (R u100 Z2681 100) 124),Z3926,(R (R u27 Z1365 27) u28 28)⟩⟩,⟨⟨Z455,(R u101 Z1933 101),(R u121 Z2941 121),Z455⟩,⟨(R u71 Z745 71),Z2220,Z3266,(R u71 Z745 71)⟩,⟨(R Z1123 u94 94),Z2430,Z3758,(R Z1123 u94 94)⟩,⟨Z1508,(R u50 Z2764 50),(R Z3999 u26 26),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1604 u91 91),Z2815,(R Z4070 u32 32)⟩,⟨Z547,(R u100 Z2048 100),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z547⟩,⟨Z811,(R u101 Z2313 101),Z3434,Z811⟩,⟨Z1210,(R u57 (R u50 Z2493 50) 57),Z3830,Z1210⟩⟩,⟨⟨Z287,Z1765,Z2869,Z4151⟩,⟨Z635,(R u121 Z2102 121),(R u121 Z3149 121),Z635⟩,⟨(R Z914 u114 114),Z2358,Z3575,(R Z914 u114 114)⟩,⟨(R u121 Z1271 121),Z2642,Z3881,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1890 101),(R u57 Z2924 57),(R u71 Z367 71)⟩,⟨(R Z702 u94 94),Z2161,Z3220,(R Z702 u94 94)⟩,⟨(R u92 Z1001 92),Z2379,Z3708,(R u92 Z1001 92)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u101 Z2732 101),Z3952,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z479,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122),Z479⟩,⟨Z754,Z2227,Z3317,Z754⟩,⟨(R Z1128 u94 94),Z2444,Z3763,(R Z1128 u94 94)⟩,⟨(R (R Z1521 u26 26) u32 32),(R u50 Z2771 50),(R Z4020 u26 26),(R (R Z1521 u26 26) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2104851 ok2104851)
