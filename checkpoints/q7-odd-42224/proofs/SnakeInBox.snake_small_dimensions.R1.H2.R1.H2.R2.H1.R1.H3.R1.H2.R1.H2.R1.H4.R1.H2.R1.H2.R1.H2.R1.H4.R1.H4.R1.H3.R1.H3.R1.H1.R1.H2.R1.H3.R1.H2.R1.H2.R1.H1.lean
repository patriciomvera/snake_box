import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2480233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 1925325) (lf 128108608430249)) (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 121510599237843) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107875993) (lf 16846135515) (lf 17114833147)) (node (lf 53328528793625) (lf 17248559295) (lf 6778806307) (lf 3227927))) (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 14832738445) (lf 16040960235)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 122610110882003) (lf 8892402629997261095088)) (node (lf 119307817394327) (lf 1532077) (lf 139103053766869) (lf 69826438225983)) (node (lf 123705863905425) (lf 55531042086981) (lf 486445941139456036) (lf 3195205))) (node (node (node (lf 581639) (lf 12886310976) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 5704458261) (lf 17046683715) (lf 5704458261) (lf 5704458261)) (lf 12282388643) (lf 53332287348761) (lf 2023651)) (node (lf 102265185853586) (lf 69823350956079) (lf 105784551419033653416149022) (lf 141304359002305)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 4353900032388126785574) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 6107619411) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 17046683727) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 119311441764505) (lf 8523800631)) (node (lf 6375858207) (lf 140200551866527) (lf 123710025212121) (lf 3252619)) (node (lf 125905692598437) (lf 110514274869385) (lf 62129454243881) (lf 1409031)))) (node (node (node (node (lf 1106053) (lf 2064391) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1053962173398220994) (lf 132506789159081)) (node (node (lf 1433735) (lf 131953878499386) (lf 1433735) (lf 1433735)) (lf 62126769446929) (lf 121510330671253) (lf 508967238281003056)) (node (node (lf 13745439023113) (lf 131956697071716) (lf 13745439023113) (lf 13745439023113)) (lf 106115288604825) (lf 14967070875) (lf 17114816747)) (node (lf 6509830169) (lf 565315) (lf 106993846205060452603936802) (lf 3277083))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 468400752277372936) (lf 778319) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 13423370312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 8191327264458147414166) (lf 1007735)) (node (lf 6789122479188201341064) (lf 2072769) (lf 139103053717709) (lf 572024230268092478)) (node (lf 1008911880453079192) (lf 117111747322053) (lf 130307497681093) (lf 3260743))) (node (node (node (lf 1630343) (lf 1409103) (lf 1630343) (lf 1630343)) (lf 1342130966160039970) (lf 101553901350691461298487312) (lf 132507057627309)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 1515685) (lf 53332287332425) (lf 2056403)) (node (lf 6241345557) (lf 69823216705567) (lf 140202833862871) (lf 141304224686305)) (node (lf 1351717) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 14295916691) (lf 110621361578709332567638062)) (node (node (lf 84022336846697872777953286) (lf 126458065109076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135801968320663) (lf 123709622493385) (lf 17114783975)) (node (lf 14966595743) (lf 9371810785588751548590) (lf 141302345490641) (lf 3178761)) (node (lf 11611185285) (lf 7969930299079227113608) (lf 7584161893) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 11543969816) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 7315529805) (lf 1080992018976014504)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 132503030849709) (lf 990909030104334484) (lf 141303419363565)) (node (node (lf 396334361072549896) (lf 16913317990) (lf 396334361072549896) (lf 396334361072549896)) (lf 549473243359494186) (lf 6510321755) (lf 16980599005)) (node (lf 35736342700049) (lf 1614019) (lf 15772475619) (lf 3211559))) (node (node (node (lf 10000375941) (lf 11274936360) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 1827023) (lf 1639371844329750604)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 9076798001593970114710) (lf 1007715)) (node (lf 7969822190145161576584) (lf 1564735) (lf 1826911) (lf 9445881521099734106334)) (node (lf 2617548835) (lf 125907571875973) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 15033794656) (lf 40134925950981) (lf 40134925950981)) (lf 11879686315) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 14295441557) (lf 16913072200) (lf 14295441557) (lf 14295441557)) (lf 1499191) (lf 48933972287513) (lf 1126035161941164210)) (node (lf 50579682525196) (lf 106115691372703) (lf 9371954918371161129118) (lf 1157564759124345056)) (node (lf 95119098552483) (lf 44535120453641) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 8043744303020015894674) (lf 132507192058031)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 9076626847213796245654) (lf 1008925627905638600) (lf 16577781943)) (node (lf 12819095703) (lf 35738356162593) (lf 8302034753247350751392) (lf 3195149)) (node (lf 1368103) (lf 8560262142083443753096) (lf 7584161865) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 15906513101) (lf 7315742763)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 97318390276241) (lf 4353854988144777773126) (lf 141303419314385)) (node (lf 101715094462613) (lf 4501284809600976371738) (lf 6510321741) (lf 1153060609606910172)) (node (lf 106113677910169) (lf 1613893) (lf 1876069) (lf 3309867))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 128104447402121) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 1677893651) (lf 15436636262) (lf 1677893651) (lf 1677893651)) (lf 1532083) (lf 5973401685) (lf 811059)) (node (lf 3959644179) (lf 69823350956091) (lf 53332690001951) (lf 9445881518900173848766)) (node (lf 3615787041520735256611) (lf 8412634141899923931268) (lf 61029808365639) (lf 3244369))) (node (node (node (lf 40134926082057) (lf 2064556) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 1728595) (lf 69826572574827)) (node (node (lf 30238247673875) (lf 15302516836) (lf 30238247673875) (lf 30238247673875)) (lf 531458844581576742) (lf 6510288921) (lf 974935)) (node (lf 2080595991) (lf 105015911309487) (lf 436900847076180048) (lf 3162371)) (node (lf 125905692565667) (lf 3837319128084159971336) (lf 57731273498697) (lf 3219847))) (node (node (node (lf 112709673787525) (lf 109963645616186) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 414379549934632980) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 16913186902) (lf 100615985488019) (lf 100615985488019)) (lf 12416639145) (lf 6376087579) (lf 8523833435)) (node (lf 1318945) (lf 35738289045536) (lf 9445746396616225063072) (lf 3260687)) (node (lf 56628540153895) (lf 876635) (lf 128108608659657) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (lf 100616656707747) (lf 1794243) (lf 132506789388489)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 117112149942421) (lf 62129856946257)) (node (node (lf 7896026205551422750854) (lf 16913268832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953526441) (lf 14832853147) (lf 16980599019)) (node (lf 53330676293663) (lf 141300197744817) (lf 7181492323) (lf 3277079))) (node (node (node (lf 4630585349) (lf 16912678936) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (lf 132504104607913) (lf 122609976631495) (lf 9445818464107209818288)) (node (lf 119307280507017) (lf 2072763) (lf 123709890928845) (lf 572024230805094494)) (node (lf 123708011454617) (lf 55531042021381) (lf 468429893160960036) (lf 3227973))) (node (node (node (lf 1122439) (lf 1409091) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 17047249022) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 5973401673) (lf 2023635)) (node (lf 119859250970779) (lf 69823350956063) (lf 105785658223678075989245982) (lf 141304358904033)) (node (lf 15235080355) (lf 98531217785703672605851654) (lf 4353927054535982366758) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 109963377180726) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 5839151123) (lf 69826438324271)) (node (node (lf 30238650327059) (lf 117661971955796) (lf 30238650327059) (lf 30238650327059)) (lf 105015642841255) (lf 123709622509769) (lf 7986798679)) (node (lf 10805829787) (lf 140200551833775) (lf 123710025212113) (lf 3293443)) (node (lf 11342749829) (lf 128107668906181) (lf 7047274569) (lf 1409159)))) (node (node (node (node (lf 1204357) (lf 2064519) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 1679437) (lf 1080992019110461640)) (node (node (lf 1433759) (lf 16912957498) (lf 1433759) (lf 1433759)) (lf 11216124826914795094032) (lf 990910679573217476) (lf 508967238012370992)) (node (node (lf 18143619768329) (lf 16913301604) (lf 18143619768329) (lf 18143619768329)) (lf 864792845495894168) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 4362346513) (lf 581699) (lf 15504023779) (lf 3178789))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 468400752277356552) (lf 909391) (lf 1941613)) (node (node (lf 1204243) (lf 1597519) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 9076798002144061571222) (lf 974947)) (node (lf 7969714099905612644488) (lf 16980123821) (lf 1135030266232520916) (lf 572022031244836926)) (node (lf 1008911880453079184) (lf 125907840344261) (lf 130307766132933) (lf 3342663))) (node (node (node (lf 1122313) (lf 1695916) (lf 1122313) (lf 1122313)) (lf 1342130966965370923) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 14295408787) (lf 125357748158536) (lf 14295408787) (lf 14295408787)) (lf 1515669) (lf 6510288981) (lf 1859795)) (node (lf 6241394709) (lf 69823216672815) (lf 123710025162911) (lf 141304224686273)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 125356540198966) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 14698602707) (lf 132507192090855)) (node (node (lf 84023517438318590189256710) (lf 131955623329876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7010591510958326464662) (lf 123709622493337) (lf 17114783959)) (node (lf 10671579287) (lf 9371810785588751548574) (lf 141302345474209) (lf 3227913)) (node (lf 15369347237) (lf 8560226109437932765320) (lf 7047258185) (lf 12885426183)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 6241755205) (lf 1925227)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 396334361072533512) (lf 16913399920) (lf 396334361072533512) (lf 396334361072533512)) (lf 549473243359494170) (lf 6241869909) (lf 17249050861)) (node (lf 53328528744465) (lf 1630403) (lf 15504007331) (lf 3227943))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1958095) (lf 1639370194860933196)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 1777753) (lf 1007699)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 2885984291) (lf 125908377247941) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 15302230116) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 14295408773) (lf 139651399532616) (lf 14295408773) (lf 14295408773)) (lf 30239992635415) (lf 5973385241) (lf 2023543)) (node (lf 2214846487) (lf 140200686117047) (lf 9371954918370892693662) (lf 1157564759124213952)) (node (lf 11342749859) (lf 3837319128084159971396) (lf 1908841) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 105565599039546) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 1744981) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651826838) (lf 1008925627905540248) (lf 16577650871)) (node (lf 14966579351) (lf 35738289045536) (lf 9445746397716005191840) (lf 3162383)) (node (lf 30239321546787) (lf 630851) (lf 7584161833) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 14832738501) (lf 7449960547)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 4353854988144777773078) (lf 132506789224625)) (node (lf 119307280507029) (lf 12819325099) (lf 6241820749) (lf 2089087)) (node (lf 123705863954585) (lf 46734412161093) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 73735) (lf 16912810024) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 46730922074131) (lf 16107724912) (lf 46730922074131) (lf 46730922074131)) (lf 1466531) (lf 48934106603545) (lf 679987)) (node (lf 6107389979) (lf 35738356211759) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 11208532131) (lf 8412670172895966150788) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 79790579942186610048679940) (lf 17047060606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707655931444491223180) (lf 5839167571) (lf 69826572574823)) (node (node (lf 47830433718291) (lf 16107823216) (lf 47830433718291) (lf 47830433718291)) (lf 531458844581576726) (lf 5973286937) (lf 974903)) (node (lf 4228112411) (lf 105015911309471) (lf 436900847076180000) (lf 3187075)) (node (lf 15369281699) (lf 3837319128084159954952) (lf 57731273498665) (lf 10201653272))) (node (node (node (lf 112161729912964) (lf 12482895930) (lf 112161729912964) (lf 112161729912964)) (lf 1450033) (lf 396363501956268052) (lf 8855513644349823500462)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 6107586587) (lf 8523833403)) (node (lf 2214846489) (lf 35738289045536) (lf 1859683) (lf 3293455)) (node (lf 56628540137507) (lf 12175328519692063703106) (lf 128108608659625) (lf 14362001415))))) (node (node (node (node (node (lf 286739) (lf 16107044871) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 1925315) (lf 132506789388457)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 121510599237829) (lf 62129722499121)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 14967070931) (lf 16980599003)) (node (lf 2214797329) (lf 17248559281) (lf 6913024035) (lf 3326231))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 663631) (lf 16040943843)) (node (node (lf 11879587985) (lf 16913006656) (lf 11879587985) (lf 11879587985)) (lf 132503030800529) (lf 122609976533143) (lf 9445818464106941382832)) (node (lf 119307280490633) (lf 16980074669) (lf 139103322218709) (lf 572024230805094462)) (node (lf 123708011454609) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 3211591))) (node (node (node (lf 1237127) (lf 1597612) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 101553310987325458780586000) (lf 139104396091597)) (node (node (lf 5704425477) (lf 116561655005256) (lf 5704425477) (lf 5704425477)) (lf 12550824083) (lf 48934106505241) (lf 2023603)) (node (lf 2214813717) (lf 69823216705591) (lf 123710025195735) (lf 141304358904001)) (node (lf 12013887651) (lf 98531217821735768159698950) (lf 128108608643239) (lf 3178861))) (node (node (node (lf 110511187370117) (lf 12214460470) (lf 110511187370117) (lf 110511187370117)) (lf 7449468971) (lf 14430150867) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 123709622509721) (lf 7986798647)) (node (lf 10805829783) (lf 140200551833759) (lf 123710025212065) (lf 3326211)) (node (lf 15369314469) (lf 128107668906121) (lf 7047274537) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 17046683655) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 5436448837) (lf 1049465172316979368)) (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124835161333678096) (lf 990910679573217428) (lf 508966138500743216)) (node (node (lf 396334361072549908) (lf 139653278580836) (lf 396334361072549908) (lf 396334361072549908)) (lf 1531963) (lf 1810525) (lf 17114816699)) (node (lf 6509830161) (lf 680003) (lf 15772459235) (lf 3195173))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 1712335) (lf 62129722712165)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 9076770979996205891734) (lf 974931)) (node (lf 7969822190145161576596) (lf 2072749) (lf 1135028616763703500) (lf 141304358756543)) (node (lf 1008911880453030032) (lf 125908377215173) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 14228488276) (lf 22541666164741) (lf 22541666164741)) (lf 837765199746654370) (lf 132505178579089) (lf 139104127590573)) (node (node (lf 10268876933) (lf 126457259802696) (lf 10268876933) (lf 10268876933)) (lf 1351829) (lf 53332287332377) (lf 1859763)) (node (lf 17593931038732) (lf 106115691405495) (lf 140202833862815) (lf 141304224555201)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 14430134419) (lf 140203907735787)) (node (node (lf 84023517546408279781031942) (lf 16913170516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653869361651925158) (lf 119311307448473) (lf 17114783927)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 123709622460577) (lf 3326217)) (node (lf 15369281669) (lf 8560262138234951729288) (lf 7047258153) (lf 12886007872)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 7315628109) (lf 7449976939)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 132503030849705) (lf 1761367) (lf 132507192107185)) (node (node (lf 88520954929301) (lf 139654083887216) (lf 88520954929301) (lf 88520954929301)) (lf 549473243359428634) (lf 53332555767885) (lf 17249050845)) (node (lf 53330676293657) (lf 1728707) (lf 15772442787) (lf 3309863))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 1712209) (lf 132507057873125)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 53332287348821) (lf 1007667)) (node (lf 1269787) (lf 35738356244527) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 2886000675) (lf 125908377182341) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 15436447846) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 132506252353681) (lf 1957999)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 6510288969) (lf 1040503)) (node (lf 4228128799) (lf 140200686117039) (lf 9371950412022486253726) (lf 1157564758318907584)) (node (lf 125905424130211) (lf 3246987285079943315464) (lf 62129454243941) (lf 3252619))) (node (node (node (lf 1207006482650996740) (lf 12482797626) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226791) (lf 46734814781461) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 1794139) (lf 2056315)) (node (lf 14966841503) (lf 4362584112) (lf 9445746397716005126304) (lf 3211535)) (node (lf 56627600613411) (lf 876621) (lf 7047028777) (lf 1105999)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 15906480325) (lf 7449960491)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 4353827965996922093590) (lf 9445818464107210014928)) (node (lf 88520954929289) (lf 1581243) (lf 123709890978005) (lf 69827243663455)) (node (lf 123708011454623) (lf 55531042054213) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 188423) (lf 12215222326) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 53331750395921) (lf 130307900350637)) (node (node (lf 5704425491) (lf 2064451) (lf 5704425491) (lf 5704425491)) (lf 1466515) (lf 53332287348809) (lf 549504032302579762)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 69825364451415) (lf 141304359002353)) (node (lf 11476967587) (lf 1630279) (lf 4353927054535982596166) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 102266795671606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 6107603027) (lf 62129856897071)) (node (node (lf 30238650343447) (lf 2064463) (lf 30238650343447) (lf 30238650343447)) (lf 531454995955236886) (lf 123709622509781) (lf 8523800679)) (node (lf 4228112407) (lf 140200551866551) (lf 436900846807679008) (lf 3195139)) (node (lf 11611218085) (lf 114912455614661) (lf 7584161895) (lf 11274616839))) (node (node (node (lf 385041) (lf 13893058618) (lf 385041) (lf 385041)) (lf 35737416622121) (lf 414377900465750036) (lf 9372026984762365821102)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 4501428942933745877018) (lf 8255266875)) (node (lf 4362346527) (lf 4362469408) (lf 6913040483) (lf 3326223)) (node (lf 56628540203047) (lf 1679555) (lf 132506789404873) (lf 14362402902))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107233392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 1925339) (lf 128108474212521)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 62125695639569) (lf 119311307415701) (lf 508967238281003088)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 12416524441) (lf 16846151899) (lf 16980598971)) (node (lf 4362346521) (lf 9445602264933327044768) (lf 7181459491) (lf 3195163))) (node (node (node (lf 4630683653) (lf 11544100904) (lf 4630683653) (lf 4630683653)) (lf 468396903785332744) (lf 647239) (lf 16040943787)) (node (node (lf 14027071633) (lf 139650862661696) (lf 14027071633) (lf 14027071633)) (lf 132504104607889) (lf 9076798002144061571270) (lf 9445818463007429755056)) (node (lf 101715631349897) (lf 1581229) (lf 139103322218701) (lf 572024230804963390)) (node (lf 864779649745617040) (lf 97926681079912863791333380) (lf 130307766132963) (lf 3227975))) (node (node (node (lf 1368199) (lf 13423181896) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 10268876947) (lf 117661166649416) (lf 10268876947) (lf 10268876947)) (lf 1466517) (lf 5973401625) (lf 2056419)) (node (lf 6241394715) (lf 69823216705583) (lf 140202833862875) (lf 141304358772929)) (node (lf 8338730055520019054755) (lf 127008023060679) (lf 9076870068535266394310) (lf 3195245))) (node (node (node (lf 110512261111941) (lf 117659958689846) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 14698586323) (lf 110620845065368920025317422)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 135802505322663) (lf 119311441666201) (lf 7986667575)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 123710025179345) (lf 3350935)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 57731273269289) (lf 12482723847)))) (node (node (node (node (lf 1597573) (lf 17046757502) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 6241787981) (lf 1080992019110232232)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 396330512580509704) (lf 131956831289446) (lf 396330512580509704) (lf 396330512580509704)) (lf 279255615845777434) (lf 53332555817045) (lf 16980599021)) (node (lf 6510092321) (lf 811075) (lf 15369789603) (lf 3309861))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 1695943) (lf 62129722662989)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 9076798002144061472918) (lf 974899)) (node (lf 7969822186296669536392) (lf 138551351525548) (lf 1135030266232471756) (lf 140203773386943)) (node (lf 1335331) (lf 117111478853765) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 14362706006) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430763) (lf 132506252353737) (lf 130307497500845)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 101167016476820) (lf 5973385289) (lf 1728691)) (node (lf 50579682574356) (lf 106115691372719) (lf 8265145767599913156766) (lf 141303419248833)) (node (lf 1315106069256880132) (lf 1646665) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 16912924726) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 14698569875) (lf 140203907735783)) (node (node (lf 87421443301523) (lf 139652204838996) (lf 87421443301523) (lf 87421443301523)) (lf 9076653869361651925142) (lf 123709622395033) (lf 16577781975)) (node (lf 14966579355) (lf 1581121) (lf 9445746397716005191888) (lf 3178765)) (node (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 57731139051561) (lf 1597447)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 14027432133) (lf 7315742819)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 52232641372183) (lf 132507192074417)) (node (node (lf 84122774184073) (lf 17047715966) (lf 84122774184073) (lf 84122774184073)) (lf 549471593488007194) (lf 6510321749) (lf 16980484317)) (node (lf 53330676293649) (lf 1859779) (lf 8634112179769926238370) (lf 3195179))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 1499315) (lf 48934106603593) (lf 811091)) (node (lf 3959676955) (lf 35738356244511) (lf 69825498701911) (lf 9445881521099197104318)) (node (lf 6644097059) (lf 7822338331541218279556) (lf 1892455) (lf 3211601))) (node (node (node (lf 40134926016521) (lf 16107536496) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 17044108140563) (lf 14362001487) (lf 17044108140563) (lf 17044108140563)) (lf 279253416822489110) (lf 53332287234073) (lf 974951)) (node (lf 6375612447) (lf 140200686117023) (lf 1843297) (lf 1157563658807279808)) (node (lf 11611185315) (lf 3837319124235667931144) (lf 7047274597) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 13087752250) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 414379549934633028) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 12953526455) (lf 6376104027) (lf 8523833451)) (node (lf 8191210140627843104918) (lf 4362584096) (lf 9445746397715736690848) (lf 3244303)) (node (lf 30239724216359) (lf 876611) (lf 132506789404901) (lf 1695879)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 15906611405) (lf 7181459499)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (lf 132503030833297) (lf 4353854988144777674774) (lf 9445818464107210014896)) (node (lf 101715631349911) (lf 16980123835) (lf 139103322218715) (lf 69827243532351)) (node (lf 106113677861009) (lf 46734143692805) (lf 486445941139456068) (lf 3178821))) (node (node (node (lf 319495) (lf 12483657786) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 1677893637) (lf 2064579) (lf 1677893637) (lf 1677893637)) (lf 12550856883) (lf 6510288983) (lf 2056439)) (node (lf 102815008776339) (lf 69823350956087) (lf 69825364418591) (lf 141304359002337)) (node (lf 15235063971) (lf 56630687899719) (lf 4353927054535982596134) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 5704933395) (lf 69826572574767)) (node (node (lf 47830836387863) (lf 2064591) (lf 47830836387863) (lf 47830836387863)) (lf 531458844581478422) (lf 119311441764553) (lf 8523800663)) (node (lf 6375596055) (lf 140200551866543) (lf 436899747296051232) (lf 3227907)) (node (lf 95119098552453) (lf 119310502125765) (lf 62129454243913) (lf 11275395112))) (node (node (node (lf 647199) (lf 116560715481146) (lf 647199) (lf 647199)) (lf 62125695688745) (lf 414379549934518292) (lf 9372022478413690945710)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 14967087323) (lf 8255135803)) (node (lf 35736342749209) (lf 12953575601) (lf 7181475939) (lf 3211543)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 132506789404841) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2480233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf261c983c88cff10cc33f43cb87260f2a0b7c43102dd02ce02280b29543196c54fc57d0b7d1de63bc8080953b117c35e4a9b8d8216ca3aec75d000d2a661ce83d6952f196c3924a9583f2089a549c6550b7d09b61ce85a4814b02941364a918b1e071a3e6c6b90b411ebe14f829101190dae298872686d30dac045836887f70fec33387af0fb21f32547c6f301fa0bba546c045008e203c37682f4951703dc2544a898c8616d2543c45d0d792a1629f853d12b92a0e32181e10b6912be33a8732895312a436184ae95031adc23c478d8fb21e323e7c6ef078e12ba3bcc7cf0ef129fe24b85c0932319bc4c88a6c94fb132c25c88f090cf1b6436d886694f7220c4468537110129e632486a287770e441dd49bb8dd6152427189bb0e6926ae22d84b908ed11d635b84750b450d4617782ed01e626aa1a7c351069e02324a2c39907cd20e64a285f50bc620e24a2c945105d25e6150897894ef0d8c1b2808c94eb11442bb49f381ee04c239cc06901511cde39c86bf0e6d14be22d849c8a5714bc1ff852a80cf019c4f94a738b1629b2538c2e504811186230853309311d663eb8759000d1e8e3ea87a294df17e42e3476b8faa1daa536c6e90cde171a535c6e90b261b424bdc2fd12f511ae25684af08d61542192c333111a0c9442d47b38f660fea534c6c30915299e290850a94cb11041ec497d85e20bbc13a897c94c70c9c42d4a618642216a52fc33306ed08b6175822d059d2976302890c94b70b3c367848e94b3116c25b8a57873a11ea52ac5830b0a24a2529c6b308f1294606e80d90ec128861ce8a20949f10fc1ed4a4d83e208a2525c2030201292607086e705b5291e1df85c09427135c5094a4586661f12521c0e102191dd63ba808094830efc51fc57d0b7928f61cc83d694771c045124a3983f20ab419986db05b128de156833305b128d610582ec9467063c1be4a318a2e11e2517c45b08f128b619882ee945710fc2af4a2983ba216a513c0fb05e11ec63d883fa8f8b061c1bb47ad87f61f143d64a25865a216a511c45b08ed28862be859e943f03dc2564a1d899a06540864a178a2e285a50dc5a30d6e11ea50bc4c9142d28661ce8972942f0e7423f4a1581ee0bba509c189141d28462688a0f80b2044a506c0f706020bba505c5fb0b5d2826453832b10b5047608e823a940f18243534a0584060bb2501c05909b6043a495c6c70b1a24ac38c4a0185e227fe06a810c93fb1ac42d049fb93da079c11f85af0b62107401783b6928f066c4a349f981ee0bc24a1c6e5128527de2fd823c93e314844f849f5833e0a84184838693e7079c11f49f188ce12424f7c58b075a17e42d849ed83ce0ed42d849eb8cd616442e349e981e602324f3c17906ed279614a808c93c718d42c685ac93c3033c24749918d8e1cca153c70113210a5e153829701191d6e3ad87ad07f5277e32d85370e5127762be85a0924b0f3430083c88bc305b40a041ad8dc20cfc32d85e1124906a60d480830359186e30a861b0b3d05be0b785090aa1276e22d849a8e570f5c04a83d28e531cac354872893b31bec18849d78d5e1ad439349d58dc20d1416d49d38cc21c8a4e8c4590955273e1d685ac939b1bcc17749cb8b1e16ba4e4c7af07f5271e0f282ce938b1bb417749c38c3e0c621afc35f06c202324e0c73f137f15243758734937b0d1445349bb8d9212aa4dcc5370e4d26de1ae82ee936b081c1ac82ea93671b2c24649b1889e13bc2bc49af86aa0d5c04649ad848206ec12149ab840e02324d4c1d5047d269e23286eb0959269641d89a3865a209a4d0c6410b5d267e0ee829b04852676376836505dd266e20e841b0e312666105823e932f208c4cac32d1021264e3808718932319bc39947a98f9e1ea24c7c469091d26361d685b09317080c16082f09313080c11d49878afa175c2d149858036260e1c8839307d925ee103897b069e260636282f292ff080c16082ea84db09b44bec167011925ee1a782ea92f30a4c046497788ce123220bc3ef07da105c1dd49678d96163c4b3848e92eb12e44b9c45b08f51e1e3ec878690ef032c43b497192c622624b7c4ed019204ba4b6c517099611fa3cbc7d90f2d25ae0ee8852915b22b400d4969889e0fba4b3c0c9003521de23480b48fd321dc3f4801a92cb1cfc44e496381a213b409749618c0e0c1c0f2823e92bf0a8c352495d81020fec3ba87d90f5d040617682f102e204024adc4650959256628b8957831e156a4aac7070da102ce0b580b301fd254e23284aa92a30adc10582ed0b9a173c2c882790cf9253e0fc85be929b131c463494b88ca129a4a4c0c908d212324a3c1a1011925162f288cc8d2f09ec34b8695044a07242d7405f8102017c3b987d70ed11df637285bf0d720b723b3c0810ece1df24a1c1f905b125061cc847a927f190c0f585ae927b1b94492493b832a0dda49cc4550ae91f163ad87c50c6124de1998935831e0dda499c32d108d24c6005801503dd24be0df85968ec3001c040875d0fb21dd23afc0070ec21d7a496c0d505b524ae28f8527081124a600383fb0ebe1f543d8428b81020a2c3b987d70f35249e2ff820b04811016202801a924b07e42df86b905b1248e0fe865d0b7d248624d86bb05b5247e28885330ab5247647184bf11c9246e1d6848a9233246448385dd121124662f485d7121d) (ReplayFast.packedGroup 6 0x2844089804b009a22ec27e856985660ad43ae44fd8ef21e0c3b9879f0eea17cc34084d315e20ca43aa84fd01da1d744c18975150e2b7227ec89301aa2bc4002845f01b62b7c23d86bd11360e642be84e311420f1c1f4856909510e7e26986d506921bec56c8ac115ae1de43c187bf01021e543ba85f315e20ca409d8ad509fa1ae435d82ad05660ad423c847b0eba146c014839f009a1e845758227021e19641008723092e16f227ec4d30daa1bec5608af115b217cc09d8ad5113e0d2457b8af910be1d74026810f01da116c4c186bd0a36051c3d0861f062d04ee22e813b0a262b8c27e485f90be1b542698ad90b0e116c44d80ed08ae1bcc50187231126195432d88a10b160f1c537458795e211e435e851b0b0e1e8257ccaf108be04e423c86bd062e144c28d861f0f412bde37d834514921c9c57acae308ad2a1e5788ad50b022a1a579c6810e36155c194875495e30e341c4847a95df0654576c28506f905fe0bf833706ed2bae56087730ef21e7c3c183a700020134076810e95d309f419a837495cf2b9c453873d11452b9e3a0874b12290d2637d8adb06920432572c28303220dea571c45d09ee11e24a8c33906de1bec56c871b0aae065455d8a1d0eaa2844089837b0d02013413e87790f0603b400282b508be02bc56f86bd0afa2542570c45d0a1e14d427e43498df6057c1a44adf8ee61dd43cf875d08be11e423d8add88260e9a56dc15502ae1c9a56cc42b08521c8a29dc6fb0a760d2256bc6fb068e197c3924ad595aa1aec15982b508f60e8c3ae4ad58b362b2c56a8a1a8b37072c0e6875d08be1af42cd847a95ab0e843d04ad386721c9a568c339155d2b3e1938858959b196c36e8722959718b42bf85a08bf31174287847886930d2439343ab875617e42d641358182133428b8ab5029e156c22c81350a62142a401c00f10052b2619c87c4958b2144562884e958f07c406a82f48bdf225c4da44d189a217ba562c45b15692b0e22586a6958300f401d810e957f0d041a18762957b111c3ad87b495771bec19c89b8957318842194ab7873a0f6a55ac4cd018228c2559c27504292ac637d89b8955f1bec54b4aad865a2142555c39d0b452aa628a87b293731b7c4dc4aa78a2e063c2af4a978dba2a5a552c7630f4e0f0a551c6e503f2176c53ec57d0b8117be2f7839d1435299e0df86d09173003c45c4a55886a1a320c9c0530326044a528c84b10ae1914461c00f118528ae00b87d89393117c23c49b58032005c00787f292a31bec392831904ca187404087d10a85253615d87f4887710ec4ae4925800e1e6412448c3802e00643e348bf8d96129a45dc3450dc20ab433d88b391660b6245cc019002e1fa2401c019100522ce0fb88b2916f14c42ad48b383e627ea458c5b10b5e10741db48ad8dc20b62455c6c9091908d60958235025922a633a85910c51224606480f101de04a448e8069011921863ed84c70fdd21163fb84d90fb5207640e894d1031207626184db103920b625484ab0dde0f2a40bc41f083a1242162c061015104fe2c086bc81df0b1423480ef027e02d2407c6c9091d201e36784908b97172c36085ce9007005c3f84801872212423fec6f112a11fe626a8a2a8037201c00d47f78ffe22a23fac80b11211f6e3ed88168fcb1f9443047f38fda21123f8c7f911591fbe3fe882c8fbf200c3f747d990021f623ebc80f0fad1f563ef87d48f8f1f8c3e347c38fe61f0a3e0c705136910be217892488131fdc204479d8fea1f0201cc0390f390e4e0248392879b10bc1e643c9885e0f221e5c42f07950f1621383c48787109c1e143c1884e0f021e2c38b07890f0e1c583c287830e2c1e044098fe2102200cc0190811003e0078408802f005c204401b9176006a454c8b30035224645f801a902f205c00d486190c2006a422c891003520b6458801a8fdf22e400d47d9916e006a3ebc8c300351f56416801a8f8f211400d47c39152006a3e0c8ab00351e763f7801a8807100c00d43938726006a1cac39500350ff61fe801a87230e4400d4397872e006a3b2c79d0ec91e163ce87848edb1e743b640818f820202003c7c1000d1e4e3ea87928f031f543c047a78faa1e9a2c4c7d90b111e863ec89c88ebb1f643ae477b8fb21f1a3bbc7d90f411dc63ec87708ee71f5c3b945898f861622040c77b01011dce3b980808ec71ddc04040078ec6001a3b2c765000d254617c895086a30c041a849fb807a29424eec00f13f50fee21583fa93ab0e3c52a4983897228ba4b3c39712cd105e4c1841680bf00ec02f492b872e24aa491c6e5124526d62338a6692c3175c4ee49258726249248ec2bf136919ee15689d48cd301bc4b04201807e0802074c03d01d107fe01f81fe8b130e3c2c44667885619a2223c425088d0e9e1c483a68a8710ac33345418852150a22bc4290a810e961c483a480bb00ec02e405b8076016a1e2c04107890f0e02083c2878301041e04445884a1112224c425089103b601e80ec81d700f407543b787220eda039c04300e501c60218070885b10b422b4103808a040a07fc04501fd085e0238216842b011c10a4433886619ea109c0470425086602382188aa329f448e443188621542238c39508e10ee61c883b88cfb10cc33e492f872e24ba2cbc3970b2d155621885548a9f10c42a745538862154a1e6c3930799)) (q (ReplayFast.packedGroup 6 0x11bc15e86d0938b162c49f49c3818211e24dac15302be156a09fc2b3027d25b615a8a9c9283073c11349398afe167a3acc6b70b810c663ac83188f631ec42c0875e85ab0b5411448d984fa0d041ba48d58f2e1dd2460c3a3039a286a406c3450e491e6e04b81128f232034460895c8f170a0c0c8837c8e8b136c46246fd86a62712369c4250852156230ac2bd0fc917e61c6838908ed166e2c087908b0f2b04578895c8ad302dc4a04005800a26921e1c33106ed05ee19c837680fb195c2de4005800a05ec002807d12c90a363cd828c86331e2c0e7407d800a23b403e82478182208a03ec0051046222c0bf80051046222c564800511da208c445807d0dfa091c1e18ae9063113f62c785b2863323b441184d3063201340c38112863322f446e84d310121aa43b383190ef21e0c3ba8187027628440868adf0ad20acc2c344d18c060eda1e1c80911ba222c2698681048e13f448189170d5213442ba854911f225d41d18ae90785134621a844f11a2016455b43c391ba22f440487670ec61dd43d583190b361344468844f0aea14c42a488f908b612644ed80db07861d7c2be82b30d7913f63548195143a2844089804d09fa09f430a424789a6202c46f86d30d5a1b5436c86db0dae026448b88f910de24443378247142206544818549127229dc39b4247922e19bc47c86a90d02237440488d10bfa0f1c2e386c70e62152448181950bf2091a37ec8230693060448943198d661bf437f80990f6505ee2f6890b0bca24442c585f31226174c46a407d800a208c476888b00fa05ec0bf88a482f7134c060817b0692043446c891680fb25944b68913136a030448984d311ba20243548745063201f24dac37d06ea065419c89030e86245a4b6c18112cb2b3c45243498daa0d224a8c61d0491236e2fb858b11ab24fc42c474592061d3c3a188a51592245a03ec193032a287413e807d14221d140894615832a18522cdc1cb11aa166a3a2c04d09f90c6626985f91226237440486ad0daa1b6404c891706321d1445248d981aa037c06e88f910de1bac15b82f706a60bba46ac2b50ebd22ee46f8019001e005c3fa4005800a200e196884c826b23544014005932a001409a87549167190438c4135916604d2319c8250c6522ce194832d112f2b24420418580a60614089485f94a2194632386510f6d2096320864b0f6f236c00c800f002e006a319c90911b2191400c800f145506260c486470c6504d63db813490431b644ed418990ae1904429413594761c641968329026a21041968a3b0f8a0cc4199883d10b6215c42886ed0c6e1cd42a38a50826b0ca441088a3112e18dc3228189026a26d2410c32d032a215c42586370c8a04d4461481f8936035417747bd86621cca3dbc329065a06044204005800a1d523cfc32910e51e460e585a08ef7061c0864755865a20fa354c0530d5100160028755102a0cac40847558eaa0ce43bd88210e9224d440f477b8eaa0ce43adc28506e91d5641287410e7e1cf440a881f10420a145194021844a0084114400581820012346c059044d01fe01e803b02210016269800500fe014c34686630c9a1aa60c881128d1b134c0c9407f80fe145433181810c99198e3a0874d120919364b288a68a2b080448a87491209080639f873d120106060c38aec80ff134c100807f0d5e1aa428a8181021a05740ac83128c6719344844201840206542c4451589a601fc35680990db217e41cf819515da145418c459d809a044a28ac80d0e7a201218cc19509a62844123c61f0ee61de43da87bf088e15042ae40d7872a0e5c368407f89a617e45788ac10b3a01fc0c08a11021a044c0ae815f01ae0564026855d0ab61454319837b050a111c3dc87b70ebe1e8415986fd048e0c62319caf115ce17cc31986b50d621acc37e847b0f661d6c3b2879f074e072c2d08685044a06d418746338c661aec189463395e211ec319866305661d643cf83a7159618b418a82230c3a1a22331c9c30d7918ce3d9875b0eca1e7c159813f074d16761cf81950b3a187e13e8615866a0dea2cec4d3032a1624089804d142228745608aef09f9162621284290ab913f60ca85f915e21dcc3ba87790ec61e7c3da87bf0f0615a404c84fd0dfa1e822b4c6bb08b6117c0768333116513f62fc8af108f602643d08447074e15742bf85410d7a036c159875e873f0ca4115c32d108108064708741112900165648004813311e4209847a80fb0ce45728af106922b0437d8ad9032a2544089804d117500162698005032613f426986d500a6044c04c8097021e064c03e8af106922b042f9868d04521a2c11586150cb606c41cf86bb055a0ad423d820100521d743c8439f83622bc437d839f0ad21dec2cd875d005211fc20a86328ad31e443de8af704010e7e0d8845f01b211ec35e82010b3a16243c84005873e001427ec4fd113a1d2445144fd8e9a1d2c480400589a61b54578834915821bec56c85f9031228440868113009a22ec00283470e4a2ac4132866309fa0c6435d82b3056a11e43b28aa889fb17e457880af01da1dfc3d0851512da10342af400595e21bec56c87750ad22b643b187a70ef21e0c2fc800501da116c29b84990d7a1c8c2dc83c2800b1dd4578800508be2b7c23d86bd074215fc3d0439f89a61b54578834915821bec56c871b15ae1dd4579839f021a) (q (ReplayFast.packedGroup 6 0x1232567c48b091a266c56740718b16260403380708a0f141c3684bcd89be246a5e5c18910b2190c4894bc9875a124a207c55b081e15725e3c0d5178b0afc17848df873611da425c8df10952f0e1998374941b1bcc15f8a0c978302543454bbf83e22ef606a82ea977706342ae4bb98a6e276a5dbc6b315992ed62348394976714dc4ac4bb18b0206e25d7c1c104252eb606a849e97571b242584ba9856e0bec1674ba781e20bc25d2c6b10b7d28563798a1497470c8c2174ba1867e24d246fc32d11bd22fe45f85d0973f065c3b34b8183f20b5a06cc2b101b20b72456c2ad11592c5e4838b8111f90b7e5b68b790119042e085822885af0b7c35782d682331bc41078b1702320bb25cec6b90d560b625cdc33106e9299631e864f0031272602b8a64915b0d1445648c18186230205dc0bb13912e6622c8478900f0ed44034b97879612c231ac6350cda1a8a5cac5eb0a6b0e74267853496e719b439b4615857618525b7c72704d21c8a268c0810fa1106e2d985af083613425b0c7790f0603b25a7c90d067e21aa581cb6d05da071c139836c95ef075c0f487f495c3275c4a14ad78c9218e445d4a85861201a40944a41871a2902448c0111121238600988e094971c34384870b085d290635b8ad68cb31b7c5b7443b88561962212c425087514ce214853292431b9c4904761807e1d82260c6e70981037e01e80de8dff10a4542413b8dfe04ea448c301112127763718b028b9f1ba42e748e1802a2bda3c8c8e10f2125f65b1897c80cf019c4ee49818bf62602513c013149528863038b4e8bab175452049918dd226422ecc5d91441287e3768b6091871bcc50f48b98df22b821d5c58b0755208625c8820904b1bcc51346518de62dca2d6c6410b5918fe31f86508cc718ec412464d8cc61932454c709115121f642588c2885f21f445c40ef819203ba024c049085d0f3602483cc879701241e54b938d7e1b0413982790c5101f622e845f0eca1eac3d983c100f92e461428224955715f42ec8aaa971f02dc0974b8d8d8222c25c5c0cd1713078c1674b87965a040a5c2c09f00e52e0e1d6848e9703232c5bb88f296ff177c1df8b03960612725bec6c10b5d2dee10586f115e1019e303806695e317ec578410196c604021e4c04907912cde1a78a8f011901c659b8071047d2de615f820706b20bb25bbc5df0cb62cd253ec5d914f9292e00a8a4a96eb0ee42484b7388da03ec25844418882065c2af4b718bb2291e2be8a4696df14dc4dc86b309312db6178817105d92dae23886d096d311a45b386cf059d2d9e0e981e307292d96247848d08360ee25b1c045008e0bc25b0c20706c60bb25afc6e30d6217025aec23d005a09025adc6250da1292e1608a4a83bf077c1214a05858228125acc6cb09211d663ac849c96af082c17842ab85561af25aac6dd0682199439240f981f226725a9c1e704852d4628b855a969f07944c64b4d83a6078c3eb441d8f6a111a1ddc41d07752d2e29b8b490cb607c45884b498cb61b7c5a24b47891a122c065839095431b74550467f8c4219fa5a2c57d0baa16fa5a1c06f04852d060ca84d6967f151c3858734967b0b0410782f0967704b4015813096730b041c94b37847a028411f4a278586289a4c0c58b03ce07541c985cc86bb0d7419742eb93020baa59ac3bf0dbe14dc2de86b10e452cce10986f10429135e02c84d702250c2e1678327061514d623d86b70b3d144628885350ab51ec60f8823a85e715fc3d842a186120a84149834f011a03cc1794b3181ee1bcc270895a93d31bc44f4499986022662597c30101e604c2596c13302ca04ba595c26304be16fa153c73d0dd20a9a2d6c5f70b1616b24e2c5f7138929ce2fb8a7296530254048855c964f1d6424c4b25877e1262536c29b0d3d1d860fb81f30ec1173e337899114da173c2c9827504252c8e05d80c30eb90b5616a81109643196c4444b1f8d86123a32fc283032e0df2299c5390a66257232cc65f0cb2257258ec02b006608fa58dc1f10b8502b605680e88e5b03dc50f84a90d9e1cb41774aa18baa2a8258cc0d103d62b8a520c6df0cb6290258bc2c10de2083c17a44ad895a129c0b980b101fd2c5654b86b10b7911ae25484ad08d61b3c0ba8a8e96270efc2e14b1185da0cc43944af995f216b2587c0d109192c1e37b8b06961b116c24c4b0b86820a041bd4b0988ca122a583c6f912b92c1606a84a896071adc2de4b018b221b4257fc52109192bf61d789e08877110c21d44c181c2130452486bb09352bee353869d04de19fa57cc037076d28be28b8a2e95ef0aec17c8a4a95e7078c2024ae3859e296c15e82bb15c52bc62c585cc95df0354298882c95d71b3c2464ae78eaa222a4d0c60513412b96276848e95c70ed41c84adf83060dda56ec27504ee1cca56bc6ad08b6117c2e089e58eba1e941e04771854a27920adc3d10d1505460a7815102b601d43b8877495ab059407f43f1889e0fc2567c035077102fe02680bf02252b2e35a872493d30bfc1a782ed05de08444f44ac1856e0bec1784ab785820b0c1c840df81be036c3b04a79855e0ac43ae429f853e113453c4aa9875a16c454ec6cb091d2a260fc8228950f1b7c29b872294df07ac5444a518b3e1adc23b493f8b1e24fa508c0c1030e2842515c1ed0f8d25ce25d897294370ab41a289429407) (ReplayFast.packedGroup 6 0x50437984e109ce262c5b182ef0796110429884b10ca22d9c1ca8ad3819a0b3a220c33108821c9c47686fb064621fa220c4410e4e1bec4888323110d110625987270e521bec2158ad3064621e43f3887508812b4e394842b117a202446884418a2e1102559c4990d661adc3938bd50b81274e1a0809b160e274c4ae4511881e16243fd8b070ece144439186610f65255e400850d12ad26d639386fb10f2220432cc3bf0cb120061ca880082df0b0c0b748038c12200c29b8a7b15a223da45ccbd917ea0baa401c6090e4e1ca437d8b2086d71164359836b09611fae37d8ad2815b02b45124427856e30ba056c141084e228444e882b096602b444c84e109da226c449818d093f21cc231c323114906362f28b350cca14dc1df87eb112a0b44082853b0932127c4e48463185502b60a08427113a229425987eb111e225416881050a2e200c44d853708b620842ad855908f211dc4da80ad031a0514206877f0f0622e43d087790dee2dba401c2fb056e12cc37980f709ce0c8c56082ef079609d41b68c1d02ea02dc5cc84b08da72acc5604427955a109c618883a884f109c3698803092a30fa401c4270da623e427088ec8da730e41918c4909c2200a213c1411862312c29b849509660b440828b0d184a208421385170da5109e2138910989730c417d82b711f230be3798c2e986330c461cc495187130c661886f3188d30c61918c311893305c4404c47865a213a622c2bf178a2acc177438d87160e34457853709311106220855b0ab21c9c3948183086e19945834c2b8ef21e0c0744c1b91b230aa55ec03d0082127a213c4270716116c29b89df13721ca437b86f90cca306c213837b081e2af413e83bf07f5306e0c18197160e1de404c878301592af61bd840f0aba0a0c55e4bff80862ffa369c6d3068614dc4c188210ab602b40cb8781157d2bce32086030b5d050637882b705f62d8c0a0820b15820bb45b680f701e2046c09186791836012413c867d188a074c5794c458de2082c560811b175130ce15b82ce9837164c5c483968aa71bc41058ac101e203dc15b82fb16da0bb45b182cf0646074c0f1836d041f0e5c13c80488283306c4528c1b113a229c17d86f1056e2d8c2598c33113614dc62180d501e203cc08d88210936154c167889908b21acc1918b011372050419887c105da17bc107852907fa00dc2484c4385f60adc37882ef06620c8c558887298670bec37880f709ce2b0459e82111866310606380cd0fe5306e60d8aad955a240a60dcc1b144b289448b4c1b983630e461fcc3b184130f629b882098770c8442c4bb991f22ee44764c39865a0c8c60f4c3785f60adc3788c0e986b24d44824c1b8de203dc560821109ce30c460d890318670bec15b82ef064630741b64c3185f60adc617c0f7181f303c1774c1d983a0b3a5e3c0d51041235644d853704161bc461686b30df6126c5e38872862f1af418983170afe0cd446a8248985b14dc10586f113721c8c198865505da1b340244c2b98520df41bb8283157d30a60be818b0ec5143e2ad840f0a1e1e82613c34315bd2c3629b8b0c954b109c5524c25807a010429787fa98471484294848116021b44204800f0032005c1cb4c2191f22aec4454c1f909e2aec41f4b3d8de22cf260ec08302ce04a4016807298371bc406380cd02361fdc1078ac098330c0410586f10bfe173436682f116da048c33c4c17867224d20b7c46d01f602d40b78650982b0b3c0f18b6498270be410582b70b26074c5814b018e062c025f1c01517c5304606580d301ad303e1988934981b00d42d84c0b86621d6a1eec73d07b92c7631e85b295e30c041058b1d15e22ce41784c098602082c17549e1876a27824cec0f313390a8610582a0895f1c24257424184160a841204199833e06640464a6d8bfe29b25f0c12d026603d4034808c94e70cec14083748cf31dc449345ad8cf201221eeca730c8216b41e483dd17c1301e0468a77151d30165b18a7706a126a610189a8980702140d544c9980612d426488c69807238c25e88c498032d8c53b82ed05de0844079808c97ff01ac0464b1d80c60c0410582eb05e22d7458e80a502511d160318b3b025e0294019823a876f00bc1db45c989a61d12024c5d1009217225fec6750b2217425fdc63b0b652d76366820b0b9a2d7459c4bf980960f5a1efc48d07be12425f7c52917dd2fde315859e97eb081c0464bf388da1b4259cc2c316712fc6007801700321fba5f7c017001e00643fb43b3876a0ecc5f6c40917d7005c00c839097d314a4325899297cf163c36845b58766193c2da49b7857e26da5f2c73f0e86244a5f1c20f02012f8633785fd0d392f7e38682bf0da12f7639e88b297b719cc0464bd9808a011c1754bd782ba04420f0c58b03c216c25eac1f117a70cc41754bd18c56264a5e6c66f0b91264629485ee85c3264433782e10b9513de2af84f70a81212e2328bcc85bf212c16f4979909625e2532c84b14c90a8642582a0966f212c59b446b909611aa4f4c84b13d11dc64258770801f212c00740179096005a448c84b112100664258018869f212c1a740a59096029253bc84b14ed0d7e425835e935f212c4d7435190960d423d7c84b0f5d25f6425897c852f212c14b492b909624aa4a3c84b128d1ff642587fc811b212c04640718bf601c25e7c48b006a)))) (q (q (ReplayFast.packedGroup 6 0xc040b78537077616e448388e9120a23322dcc4c9086b10d4235c537112910d629b83010a750eee0f28605059e0334458416f8de60c0448f82b706f2223c16788f3019a18145c6401b879602b40a08301123e063400d88ff11ca23244788551077e14bc06a812f131610d200dc0ad02820c041e5818d010e247c15b84c90776006c0b7888f0a6e16e447488cd121e10fc23545b98b722d2c467488f91ea175c2be888e80370adc18081e5059e033400d87df840628142c78b030636071a1ddc4c90602247c15b83bb123a090c4d681e303ca0de43ef87d90b721f0a48fc0c701e204ba48ec3010ee20a94079897d165d0eee18086050776241c47a88e9119a14dc482c39d104225d406a8b8e877718142e9830110f215f444785370776225625a88c487770c0444a80c7120a03cc5b887710775241656081f1148d22561808b2d025e1dc40788b71077707c411d81c915560eea447c2b70602238c463839d0b46072443dca17016e0b3a43cc4c911e60db4465401b8fde1f0c00d87de90e72edc24d482b92de033c1c9481f8a6e126c3598c2c8fff082c37885fb130226623f3c06f075a181c1f6436d8bc60db222cc60908b1110622082ea8b73175c1b6c3bf0a6e1442044c06f0602181c4d483ef07da0ec44c28ab701e204c4053897c810f0114023808701122f645e2836c8a77178c1df8510896b12d44ac4511975a2aca235c5170ab1116622983ee831b03dc2354141955a0504056818d1142143c44d88a50a76226415b80d1097e1bc42dc84590a2116e6580848d0a42264229dc8a508b6132c288c53709360354621450f85f60adc37880f70ea611ac59e8427818e0f860668392831b06340a080ad056e0bec06380cd01a20f8448886f1084e15445dc80d5181d0f8619182fb07c2109c2a88c47186e14dc55d80d513b621fa213c6f101ee11ac59e839287c3305c443418d90ea02b415b82fb0ea61ffc6104141955a0f840c681411136083625f80b701a228bc44c4141831a02dc1f082fb0b6e02b437980f708d60ef41e5820d056e034456082ef113209d4265851706da05d40a0420d81ee1bcc05b882b0bca16dc15f8bc5188a0bbc0f8820d06b62ffc4b884cb0a2e2a042e0418d87c220ac447889505f616dc05682d1084e21cc231889b0a6e143c25f8899056e0b3c0c681c91126144444f8ab1130e0cc41cc848f08b21b0c40f451183da076c1d6898f0fe5143e29b86fb020a132c29d8b0d10422a1c2dc80d50cc225b409680e902f2143c3bf44638de603dc2358753025e1f9c1e5442788c60f8621380d110ea109c2db80ad07c214421f3c3ad0c060f9a43ac3231875109e17d887510f2109c610487990ea0bec21387fe90eb0c8c17d80ad10ea154440188ec90eb0afc2db86f301ee11ac5e282ef188a0f2c106833106b62ffc4f3813090072ecc47c47ff865a307a3f3c06516711d4e37980f7013f04bc096809f12f90f8607b83e08a23063c0bd887b0fce21d4288888087c31bcc4ad8465079612ac246848f09fe0f842188169025514460c78537097e0df461383770aba103c48f89d28283274423c40ef8d9e2ce446140ad81de050405688a70ea623ec482830109660adc40184ed11de116c28880ad01de0c0415b87fe900713c406887ff94520b3a147c1b10b8107460e8823b051e0a640464753920a0c0425986f301ee1384273898b11de0f2c15b89590a6219443eb8b4d15a511060b38c0306d9006e5bb801a82df2c5c48440ef815a0c0407782b702de03c408d8659059d05be15b80ef028223fc056830102de01bc22080c7019a19643fb820312fe262c11f83310d8218240e389010636196c44186fb0e49110607780ad06021104619465983a6078c3fb416f856e0c041e5816f09e20344167844183ba21420b7c3010de6262c0b780c7086b03343fb416f856e05bc5c487f6845f0c0448e87ff00c601a43fb808d06b625fa077c0ad06020adc077822f01e2046c16781d303c61fca117c0ef0282228405684b3045e226c29b843509da226422d84410a2302dc518444189da22640378537060212cc094817916a110d644d82b7060212cc44984f1077e034416781e5113e126453e86b303e22f4c393422f82820adc056830109661bcc27084e705de22641e588930662145c1b5847908ee02dc1ce89c7113d03be05680ef01aa011407b80f102360adc180822f09da100461e83bb059d10061bc82ce8777074c0f187f086f3074c0f187ee845f0adc18084b309e20b3c0e981e30fde14dc4ab40ef8282110407784ed06f223d429b822e86f302b403784ed028211041e683010966100429b88e30a2229ec19c8803031e145c19c86fb15a21c941bc855f11ee195413d843504861a841f581e303ca0eea288c32311f11006276822f896610041178abb12b221fa200c4b306462564476422f92b2238a077c441056e02b4180814109e2034416781dd10aa03bc29b884e81df02b422084f1056e0c0406882cf03ca12cc07789b506620ce4175888110f222140f88b7081df12cc220838d015a0c0427882b701a20b3c0f2814103c6074c0e483230ea61964198834306822f6417582ef12ae08bc361889101de05e40d580a70b12103c2ad808f0a1a14442488abd07320ee458389870802205c5668afb12111966468865911f1110615b80ad0602) (ReplayFast.packedGroup 6 0x1f1a0ebc82703d2075c3ea405f80be2ab2266c2630515110e0ed89ca80bf017c49d871b06de006c4cb405f80be1c6c1b7801b0672110c2c48813031a0be426688288b130dbc38d801b00be110c19f85890646167643782f91075162638d805f0b3a13360608195099a1624089459d86de006c191882288870cfc19c83310b3a2b9c1918823088620ea2cec33f06720cc457382b90646208c266859d10de035417786f310051676266819502221626111837c80bf1c6c1b7805e888f00f45b040c381861672221c4cd10de200c17c82b70de60bbc06a80c114390fd619c83d590b20c84445422190220c84409405f803608841ea88230a2e0654221805e87ab006c110893b1045092e208855e844308843f683231592220a110c7ed0a2e0654221805f06ed06e6144837a81770f541ed85e30789017e26681950abe017c04d837c80bf13340ca855b0a6e157c2c480bb0bf20d041a18339067e2afc04087750f021e640768a1d02220df4591805f0516111c11083f5081a092c23b86bb0d6e06e202fc19515da017a223c7670f760a2c02c84468887133403f405f86860cfc0ca8b0b099a156c2af80bb0ff214dc2218abf0f0203b4088810d003e017a3fbc94508ed1fb600d89948fbf0c8c409476d8eda1eea1bcc58d0b5d006e1bc801b122d1f3e530888c8f5b031c06687d68ec3033c4b3432580ae1d8200dc379114e006c438832518691af632d8b148cf30af406382ce836f06dc35e46658b1a2fea117c46715fd01f6068822f00fa11a42a8465993ce04ca2dcc307045e01f22a8c2cf03ca3052287c5d7147d12f606387c6885310ac214872882df0cfc2f282b102dd10f625e85e7077e2c9a212caef0e4d0fee212854307f61f4c21e87668883196c220443b8e521c9c37c843a8993116c22f80ea896b03d4254446b8c6e217a231c1f90bca170c3be83bd160910d60fc8a9e841f097c1318acb05b107360e6820e80bb008402e441783b628aa16bc3c70f9e035437782d705b607c435a89d70e4a14c432a88be882b25844c383a10f5910062908bee87db07e45b8437986f22ab21f0c28303160dea1bcc379045708ac45243bb83062e7a1bcc01b06f224d419f886e86f32e841bc43b1807a00fc16b437980360db6196883c85bf0e844d584150b490ac60fc85e515c22e045ce8a7e855f07242d14299857225520b7c33f03f2250c5708b81127a0abc158815f0cca03ac3bf878302de1d72128c2d905b603943b0420f8746168a106c853073a211a0d5c1ed03b61f520c6c33f067221720b7c779050600820a0c33910ba0c8441e40ad96ca00dc247401b944a02b40a0801b00870adc180822f123e01f200dc01b113a050418080ad1132132c021850f11a9010e00d889d1132132c0a08301015a2284021806f11260f2c1b6889b0de60632021c01b113a0adc0a08301015a247c02186f31716226c3f981d3041a0b3a021c0ad02820c0448f801b1142227444c84cb056e1fb40b783cd113614dc29d889307c202242318b4b1145006e15b8141060202b400d804300c601a411781ab0de2143c105835115822db416f80f1011a304c107422f80de018c02180d1059e074c0f28bb516c906ae0a0801b00d20adc18080ad04a21b0c11780c701e202d40968163035508be379806f009608bc1f683010762132415b829906f22ecc47443798a6e14ec235429991c6231c1bc887a845f1bcc360806f00c60adc18081e5171a0eec1678239022e0bac198829911fe24041178aaf11050a6626485b884a3050400d8069056e0c040568251018e03c44be812c84a302b40a08301003601bc1e5818d0096094414c83ed91fe239446488f111fa15442eb83bf15310a6603782990a6e132421a43b190f2241a14cc063056e0c043f7898b022e1002128c06f00c6010c15b830103ca0b3c08b87df15820e5c11c88b080370adc0a08301015a247c03e801b0de2082c0438b6d0cf2094430087fd1332074c0f1839284a30c0415b86f104160bb448f87ff0a1e01f412888e5119223c432c88fd0aa208ec0528133016e2862128c301056e1bc4105850f15820354176891f0ffe01f4264881f11c6231c1bc88f30476029409980b7142d01f6068812f059e2e2c02281d316ce0e44247401b815a0504180891f056e006c14c86c10de62e2c03e87f70cb2080c11d81c704a2214203ec3cd06020adc5c580470c0e182403e84bf07da0ec447443ed8a6e0c0448f83b111d61fc44ef887304060cc45de43b18a6e12d2023c301123e0fb420b83010cd226a41d8804707210a6600d80ad02820c0448f82b7010e05bc1e6808907c2223c47e890111fe196432d8b4515a207c4441823b05be0a64428488f80fa14dc447853708c60adc1808b4b15762224191891288c70adc18089091232196c58881f1088316fc3588acc87c3022415b83010c12247420b81e3048501f61e683cf0602247c15b88d70ff622bc47a88e311e615442be85d7080202dc066818f0a2e105c3f7847f0c1206bc23c855f081a0e8c03e88f682df0c0407b8463031a262c1f0401b815a0504180891f056e006c379816f11fe239446488f10cb2154422d83bf059e03343fb8203093a240c06a8323088204c20b7c6f3099205bc2dcc5b90a6e10d621a888f896a23a22dcc4c911c6231c47b843f154d05be37986c1056e)) (q (ReplayFast.packedGroup 6 0x237440488bd0daa024446d890b0bda21d444583390df62ba41f08377183605f404087d10c3a1ae415982b5039a1d7a043c0cd03da0b3a015c6d5036e017c048836f1046055c01580e8808f178c2eb88ca805716dc36a871b0df620ec4458427010e0f3447c802b11a2178c1df839a8057200c27786090056011a074c6d5036e0adc1b788751076222c19c80e90c0a079447e82cf065e031c49f87f4810f0adc25984b9099e110c07b86f3084e2854043882f06b20d6c5ff8510888720cc463806f102510560f1871c81d31b5402f871b06de109c074887082af1eec20a86d511b206dc15b809115b2202442c88df064207ac44582cf067202dc06380cd0e4a1c9c1f083770fea19840ab8081035e110c2c787990c0616cc12488d107320c54267814708fd00fe020803f0b8110563dd86d50bca024456c88bd1012242c60d857d039a21d4445833912da1c943af8661027e072c22e841484430ce41104957816a1b0c4be461d8e4a150c30e89d8897b23e407b882282b305640578446887706044134091897a10ec048894595921d5249dc2f907e1247e17c86f116ad1c8617c89cc8aa7003c00c80d6897b0c8c048c6810daa024221dc6d50875054e0a98adb0d6a0b6a21dc4bd08761a04390809106ee29cc3aa8553097a1a0439083b1085230a43c98ad1036b0ab437d81b51159154e34087210eb512f625e868106da024221dc681087512f648f893b0d0210ec3408091065a1c6c1b7883f15a20adc42a88fd12aa12f42a9493b8d021c841ba868101220a144d1491f8d02265404844638dca118a023c06f008d10f6183843c84831bc4120426d8bd609b2450c6f1128910d6372843491071bb449d46df8de2247a128c6e704a10b5e37082d687f710ac1fd42b18dbe0ac2356c1711839011e0218046887b1b04441436b8dc610f217ec6ad06d5090617e82408d7b13bc450442785f6109a220c6dd08810e3e36e86bc80fb0c1c03e42f3871e0bca4aac6f118251d160048744928b17ec578472d8dc62dfa2edc6f30e5910d62ed843487db1b9c1f641d18026074249dc30118090a8637882a0923f0b045f1491d8de2300248cc6c516b922560d08894896f1b8c25b490f80822a92483c4ed15f911660368458920b1b8c5b848ff85f6247a47ec307171523d63768bde83c317ec0f0411985820462478c19f15091006292840091d31bb44db44af8dd212ba472c6e917f9237e2cc8bca91af191c56b427184e22eba30ac2b70c292336034823a88fb1adc23e403b807600fc3ee82850d1317cc11444458d121a2c20884448e43024421d871f86721d5221dc3230121011602280fd0119064614480db83160df2048c1b71226024438f886f101222f446e84d301b6064402f8557030e030429e8b0b01c203743bc87bf15ea1c9c21d851b14a51c7e04881b709a60adc17c88cd1222082c37882f101aa14f60c380c10219036e26988dd1012086c02f855706620ce419f83410686222c437859d05720fc4488865b0bba1c8438f87230a7a116c2698187018225d408681130132036c24b802313aa16f2390c3f11222196c40588dd117a202447c86f3151e2de4176808d03e2023c2df84410ef21dd42c287bf16462bd20dbc09112261c8443783f511ba202402f855706ea0ddc539828902fa30a43bc87810f261efc0db865b0bba2a5c39486bd0d6a1be416d849708ad06de10d887511161bec33d88ad055a13240db81fe90e7033406387f48e43208c18383f500be1c6c1b784270e421c943ddc6fb07a91c8615b83071016195432d891104161bc4560804901e2220a38fc65b06621ac438f85bf177e21ca0dcc7bb177e1aea0c8c1910371056e06a852e812320ec48981811076244c14288cd10460dd42f98285122220241988339067e0d041a1888b10de0ae417d86f105de0bb41be80d501ee07c447c82290972208429780910e42056c55248d5958e0442466c91311932b441ea48c38de627e2311c6230b2d22fe325887c916b005c3e141b5862206d40ff48af87120e3c2cf48a780b208a2157c1e5055d228627283c91831200e277806f100604bc07b83cc8557116c4ba82ab0a7a11dc06280bd0a360bca3eac3cd10050abe3a487d48557116c15582ae913b01a40994511928e04c21cdc6b10736144244ac4ef14e9223e488832d10a9220e36385931716035a157c45b12ea11dc05b80c5017a146c28982cf05e60aba43dc32d10f30c8c41f471d83a61fd2213c2b709ca1bcc07b87530e3a262c21348718b6e017c1e68871065a211c277806f10062a5c42b43a18a360e8423b48718b6e0f3446884ef00de200c54b89128e3b0adc27286f301ee1d4c461808713160334063839481d3178c26782b705a230943bf853b077e03a4358839b8e3a16f2074c53f0a7a0efc22d84cf093a10a43928b550cc20efc2678b8b01d221c416740e9899e178c0e481d3155622d43ec80ab073603a2438c0b714322176485881f865a214a3bfcc4711f10e6e3bf87830f421de41cd872a90270f3447b88038c1225a23fec4e515151fb61c5838f0b7912de22d84b716491f56320892b13411bfe22d86ff096e237a3ddc53b0bc60efc39089dc8d7714ec2f183bf0e42170a0d5c1e503550fc63788a34805700ac01a83f089f713ec22f813c8bf321d457341d783ae16260ee81d303c6) (q (ReplayFast.packedGroup 6 0x202c25d845b066211cc03c8ab5120501e615b86ed092a030c5f280850e6a1ccc59f85310cde126c06a82ef05ea0be410a8077838600545b5406190de038425d853c800b134c0308c4700c217e41998335000a061c19880e900ea28ec4e08aed00f220c403b814c81d301d451d89c110d2219403bc0c1032a28cc086828902b2051a002c18706620ccc03b807900ea28ec4e086eb061a11cc1b7810503520014286832d0e2a1cd4298855b10a1024e00b855280f30adc03a8a8d14761bac39082f9140a035407d80d703c6024c167407780ea28ec4e086eb10da21a439e81950e6a145c45b40618bf20ccc19888f910de01dc0308079030220ea03cc2b70e420be406a80fb082a0b3c05b877a80c30c34199886f0e161c2445d8337066a0cc40308187066211cc1b7810502de244c2a48be50e6e19bc06089ff01d1018648982b70dd6202c39082f9140a287c0ab80fd01f61fd402281790ee201e4030844d015101de47c86eb0bf20ccc198836f02a2155c0ca818b0d021d5c03b873283170c3419a8337066605440ca855710de23e4198847306de04140ab816f835214ac0024157856e2374404821b0e420be450f8045011e0a2c1be415191f21bac1988903137e15245f287430e76061c03bc86f056e1bac4058aed10761674390893b140a287c60380fb08661fd420a86270c420df442c827b00ee096a0a6caed1069051e28b814e828b1c04386888a828305e457640e98a921afc36489bb172d030e3a187350e6615345ed4093816e043203ac7c500ea03a419c888a80ff0bcc2d14075861a03a42698091030e03041bb837d00fe044c46e83430682024c14584d3030e03041bb834300fe03a446e834106fa044c04987790f12050429e80c300e9050628d809909f6053a03ac7730ede1de43c4815100ea144c0a680af027903a6191894480370244074801b06b104ae0a3814508f1038e19188888037006c00380e902561d2419681b7031619044958141132e1b5421488d901b60dd413d893302ae17dc1e587550df61c9439386550a621a8c22587e1108621540b78661107a1ff4071887d109e1c0c37f850d0c39055e5618156836f03a438f818b864603a20abcaf90b5d04ae0a0821b01d2265c003801b0e360dbc35e84ef0c821d24071844f0c0624ac353869d15e6094c13782a901060684035889507de155425282cd02550506074809106b203a436a8091000e006c19182af10621f7441483390df61c941ba837704c6025c0be828a81d3265c00381411076216440488bd11ba1b540db89c5122205bc074886e82831b54048821b02822374404885906ea0ddc04b832111161bec3928adb0999050600d89970daa06dc19c833f06621b54437888b057e0c04506844307e223e44688911097206e2071c7050a3e187202fc3070c120882003c0070057213419688ec800f2174071805f0056001c048842907621b541ba8377031605f4107828a81c700ac1b6886e800f006c4cb81410daa17b421480910aae0f841b683b104da001c39287290d6a1ac437b86f905b60b640e6815f03ee1de404087bf0f92115c12883f30c6222ba003c1570daa17b41d883e10852024435a86b10dee0b6c16c81cd03ee07cc2a187d30fa21d9c0be80e306f6001c10e83890b45055e36a85570e4e17b41d883e10852024446c837702fa1de404087750f7e1f442a183f707f215fc22b81cd02ad09b636a816f07162a8a0a0c6d5101210a445e886f02de24441f081b70122155c46c8377028205e40be88d101021dd4277844f0fa209b429887270e521bdc2a1426d901222f421482d70ae223e42868983018a055e53c825082831b541ba8429117a2024437816f04d900ae015881f028200ac02f801b102621c4048837702ae11ac49941578bd60bec38d836f10fe055c191832d0556109c413426d84fa0e7426783e10bda02441bb8c1b02fa1e9c43f83c507a60f5c3da8223082209b243fc39d14b2052c4d54871812211ac43882fb0bda24cc267839d065a1f84443887f092a03dc214837702f2306c3d383c517f204c243fc7e110fd221e3f082fb09ca21fe19182ab873a133c21486d5107e210c42786fb05561c9a438c09110e211ae22784ef0e920dd41bb827b02f226c42bb851f0a621ca432a846b0d4521c62db821b0e921b54306893306ea09ec2be85ed0bb22aac315821d15261a7a409c02b0d7b02441acc32d10ad05064ca802b9046006c0a0871b06de0adc17d80e90056244441d891f12aa03c447e87f482830afc36a81b705f603a4015880b107624442ff86bd06b224ea02fc141067221ea00dc6d50e360dbc00d805f103503a617d802b01d1110e15f8442844301bc4cf4141867e050419c822110fe0c844264221856e0ce4198822105f600ac0748875110e24ec4144803856e0bec50a44c18a6e130220ecbcf09160ea45f6440f881e10742ae47fb855a292227ac4f507651ed63b987b508911f562c185bc8147028c21647bb88d22d92212c6fb084a19ea3cccaf710b11d865e78b468e3b0eb4303898d0ec22aa230ec74911650d6e1da861c81b70a0c06d435986020d6c1ac8771128e02340348a710261187606784928a2300dc1c8444389de0c040378a0d07e21f52192c05106490e6e037806316c90ad606980cb0fb5055e3ee84270ff503a636a81b71222) (ReplayFast.packedGroup 6 0x17741df8b1b071d0d0e180820b06850f86079808c874f0f841d3412187c204820dcc3e103710bce1f082f285570f84155451187c2144216bc3e105ad154e1f08552884b0f84212460b87c21d8221ec3e1087918061f08b6881130f8404445b787c22002150c3e1054106661f081988b230f845f0424187c209022a1c3e10b2115061f08c1089f30f844bc445387c22cda217c3e1163110161f0854288070f84571439187c20e421cbc3e1072d0ff61f08402872b0f84202435f87c20e521a8c3e107f90d3e1f0882c858f0f841a740a587c2029214cc3e114ed0a5e1f0835e84430f844d7416187c20d420acc3e10f5d053e1f08296827b0f844b3408d87c2023206bc4df094d02be1f087e50c2a1bb406b40398fea0a643eb80af020a088405b8038815f0f8400287f107fa100c202880117460f8420280050fe2100438080af0fde1bac06b89370c2902be1f08405000a1fc420081590dda24dc3f2403987c21e7420280050fe20a641638401032a14342ad87d706ee058401c837d04c2157c04d87790f7e1dd43c3814f021a02bc27c8541027a114c0ac42c787c200143f887d7020a16dc400830d058d0a663fa83e107fa100c2028ac9174505661f08395072e0a643f481590c2a035c3808ac90fad0b1e1f087db000a1fc416380b70fae0e541cb83fd080610142178a4b030e304447a86eb0fca1fbc4308a428b6f0f843f4870107fa100c20283290fe600143f8880108a60b1c2a944538dda1bac3f281590fdd01d6304845300e90e3e1df85e30cb61cb406a8bd3071d08861f087db07220e5425984d3108a08843f841458b6e05121b3c5b706cd07de0fb888e86830d0444743438686223a18dc31b111d06f60de888e84a3094444745ff8b6e2ae22fec9eb111d17ee2db8622887b10f444745f7923e223a2e8c93b111d0fc61f8888e8b9f2dec44745cd9846223a2e5c7ff111d171e59e888e85430a8444745c58dbe223a2d6c91d111d165e536888e8b2b302444744af895e223a2c9c8e5111d0f761ee888e85c30b8444741e183c2223a120c241111d1646450888e8093012444741198232223a038c071111d162e4e2888e8aff173c44742a7854e223a2a1c9e9111d0eae1d5888e8a7b22a444745398b6e20e2295ca6b111d13ee4f7888e89a327dc44742118422223a102c205111d0f1e1e3888e899b19c444744bb8cea223a254c66b111d12962c9888e8417082c447449b8dd2223a245c6ef111d12262fd888e890b1804447446b8b6e1832230c6f1111d115e2fe888e842f16dc10b42158b6e0852219c5b7086508662db8218889b174444744438b96223a21bc5cd111d10ae2e3888e885319bc44744278b8a223a20dc5b7125d10662db859688231644447440b8b16223a1e6c5b7079910262db860a879716dc1e543f9924e223a1fbc5b70c1d0f861f0880a87e7016454a43eb83d6163458e43e1865a1f8a1e2c3310f890e9e03780f7074e25ec0cc43a9890a122409941d583aa2622090c199024225ea1d3c4e713e5051622980850c121a9433f81448717018c5a9438988ca138424643798e7a264a1b6c2bd10ed02ce05984a886d7124440b83b88037001400d436785f60adc00a80f10da60bba1a3c3010582080c466888284d3299427e40518bea1b640fc83bf06d606dc23085c30a721ae42c28583173a0b7413480e500a10d0e0378601047d0d062c58a0a864301bc27083010de603dc598898b105604ba18dc5ff12320fc2028c9c912ba1dd421b875d00a20f62075c2dd05b2057407542f5801a076c20d41158e122d6c39940b1822a02c456a42f3875e0ea45f542d78e3a181c3f389ed03aa0e4a15fc6cb0b2a1072157c28704510aae1a2842485531bec40642898bce229a0e3c24f038d09ce259848d0926119423483af10c109be32b87d484db2d642d94265856e0be44e341bd915212bc0de8263863609cc126425b868e0c44132872484a31ba45e642218a4a122a10ec49b0932039c48741d184060742104c0b9022508065c3812e83ef08242d641f383b61f1a0dcc1ed03b60e520dbc6d9077e178c2e041a9856e0bdc176418b82aa2f5a0b7c42b09a2199a0acc2ad066629220abc63d06f10546366858d0125004e50287c680231c045ee400983ba2d9c008800900261f1a0a6c63f10be18dc42b414796560dca0a2c453140d04fe2ec88d0800b061c002410b883210b2074c6630c6618dc484407982ce0d9a03ac06d07d500161bb800500ea289203bc73f0a9d0186199886e800b00140308495066203a403b8079065a2b1203cc2b700ea1bb451d873f0e6a14c4196882101aa0bbc17c843a80ef1bb403a8a3b092a0cc4239807702161cd43998531027e0a9c3398bc7056e0bbc17a82f900f104fe25d89591201042e22d8ab5040101de19880750dda28ec239873f0e6a14c441086ed056e1cfc1988b3f0e660cb424a80d505de0bd417c827700ee0854153885681d30db4199887a818714c45b940938812024a03cc215002a070c368850508e1018600284bb0662018437680790a7a0adc16880d505de0bd42ce81f1050a2bb42f9810a80f3018437684bb00f21bd43858709028a22ec29e840b066e0cd415b82d1117a2374404833101aa0bbc2ce80c1030e1b6425d845b0d521dd43bb8a11017e25cc1d3813f01bd01e648980610db2))))) (q (q (q (ReplayFast.packedGroup 6 0x155c15086c90e121c2c40b88ba85431b4439d84670a9d090637e855709d623b20fbc533152d078e489891711a2096c47c404986020904230820b05420c6c024823b09a204740318069080a0b1c36686cf05860b042ca87d9072a1f0c1fe835101aa03cc07b811702462fc4216808d0736130c0fb87f10b9615541ce845b08ee30f424c404985420c6c1058461060214bc04282b70ba2189c0e981e311860d4c1ca83970cfa0122297c2b708090ed6180823b023a01a430a426d89ba1194375878683cf079c1da826c8a3706840cd808c898311a41af44998a1a15c2221c00508e628ec0198006882711cc00d40798dd613943ba87310dde01e42b94297829a1e8203cc299052e09e403c43fb834211442bb43b189d2113c2bc438d87fe112c2ba81750aa90c7627585251291000e0738003068a016e19f805a85270a4c0cc428d913e0cac42942678e8e0a32073c003067e0d14073421d863e22120ffc06f09da04ca073c3230f3d016e452831d1115000e2608537097e125436d83b1071a24844dc872913ae039c07286b30df21bdc32a82d9093207c413383bd0b76110c1fd85d30ab2146c3a38081043a1d8c3b4879508260f6c192805b000607fa28dc5370db612fc4dc86f9076212541c687290dee248407389d705b2099c35984990b760fec5dd447d8d7e068c1c343a385062a22157c2bd17e5073606283a308fa0732029c053055d12de03788d283531bcc0d4438b8d7e15b20b7c3bf0afa0e7425b852f120a16f42ec872b07a6057c133861b0d0605ba14ac4cf0bd60e742cf85350b4a24e435b8581004a02f423b87650a26146c3a8421983ca0c1c00680630716021c11f82950431189e06380f10459172e2e586268deb0c1c37a47a18a4a1c622e5c2c105861f5a2a1c54301e2172a3cec54706f504d628f852702691e2615b899c871f130c29b838e828305042ba4337866e2b7a3c3c549094d1dee070877c834b0564351419d833a06940464669806622ca1e3c461078d019e20581e5091219a403388b08ef3113c1f7477788aa15da2b6c4550ada1852373c6090dcd1dd637585490e6910c628484308bcf1afc0d2819d0bcd183e233851d1235122e15b84610da10e263d487be86f7126c1bd40d78a62122c23280d684030e244a48200812700cc5f485250c1e024a3b9c75f0e851dc632a842a878f03c45604051878e01423b7c3c712511d9e1e387b480ff0f1c03f4325878e0c92145c3c70515111e1e384468ec70f1c58343bb878e0eea18bc3c7062d1d861e38c2881bf0f1c06f4757878e25722c3c3c70b0d1d561e387a08ea30f1c3d9474f878e1d9a3a6c3c70ef11d261e3877481030f1c0404747878e1dca3a1c3c70ec51cfe1e389fa842b06ec10a472d889615e2387c5cf041620941e445c180362132019ca3b00660cb4426832900362102019c7050e061b1c1d985c10e061c141d986c900661c3c294849103b6032c1a8470f8e061c1438740338e0a1c0c3648033001e14a4248470f83d621f22e0c70f0b650b4e35c82d30b811c7e4c189750a2e0e64277850788a20fa2087c053021e044c06a8097149a0bc2282c5050a0d1c76302893e8dff2044002884088a707944b541a988a60b1c10381a8823f11440d285768163047c05882ce8deb079433c46f18596123235dc44b0a4615ba1e3c6bb11b9035e1e380d68ddf15cc053856e8dd314942b7844f0c821a4c56786c30e611b9e22786a68dbb152454546bb865a21222f3c08d029e1334352453b89de068c2bc45338dba1aea212c6e1084906d61a281b4871f1b7429d425b8dba0e3a10ec6e70439055637d825a82a705540a943f38dc614ca184c5e707e50476184811c86370c2418d43a78dc62c920cfc309033d0aa637082a885ff0bfc1d3440189d2100236fc6051505155e2ab875089e3155c27844f38aae13ca218c5570861153e2ab854e8aef15dc55645718ae22ab22bac575155915ce2b98aac8adf15bc55645798af22ab20d0c1a1155906960d28aac8337066c556419d833a2ab22a2c5451559147e28f8aac8ad715ac556451d8a3a2ab20d1c1a31559137626e8aac89cb139455644e389c62ab2277c4ef1559159e2b38aac8adb15b4556445588aa2ab2228c4511559113e2278aac8acb159455645638ac62ab22a5c54b155915362a68aac8a8f151c55645498a922ab2225c44b1559148e2918aac8a4f149c55646d38e862ab22b0c56115591afe3a78aac89d713ac55645258a4a2ab235ec74915591aa639f8aac8cff1d1c55646758e9a2ab2274c4e9155915fe31d89ce8757192c1d544018d921c0c3828400886f122c1e384368a67130c59243f98abe156c04d853285c30b842bf413d875a13b409e411d8332081c08e897a86370c6c1fc46718c122d0a337c2c3174d19ae1e28a048ccf0adc17c82ce890b1954226419f833e2272116c2b705f625ec4788199058e08b40944241890a01bc12045df8bbe0efc5af46638b1e0e5a330c40b0da1195e3768366810f0bec15b8086883b13843a9437b88521cc2140c28106760dea200c401083918fe36081c305d918f603481308c671c541c34627858e058216bc4ed05ad188e252846105821b42190c32107962cc230ec33702fa0dda18dc31b00d20b1a30ac2c7070d183e31d899287070c241c184f90c1b03cc175438f8cb6) (ReplayFast.packedGroup 6 0x23aa08dc3cf079604da03dc07514c500c603a8a630602012403a8035019a06641018161028a04c409482a30ce20e1c121860507960b9c19880b7096600c40fb811b09e204dc4624031860201d401a80cd02c205140988129011e0a8c1c382c709ca0e2c39c803102be01ec19588f882370f2c05b84b303ee13c408d88e7026f145c17e847882370bf452b802a811f03340b08301028a04a409884b3033207c401a8075056e012408d811d09d606a41bf82430276023c4698915120a2972047c13b0602012415b803500ea03340cc8161028a04a409884b30236047427581a9069a04dc444808f119d04de0a28301006a033402482b700ea06640b08129026212cc08d811d09d606a41bf82c7092a07c41c587390062079c0af890500f60cac468408f8df601240cc81f1060205840668145026212cc01a82b700ea04a408d811d09d606a4482813b058e023c19886e3036e1ae42c2858303ce2764189813702aa20143a487970491079e0a28301006a033402482b700ea06640b08129026212cc08d811d09d606a41bf8243058e12541c586050e72242c018832b00f6057e210838c827705141808035019a012415b80750332058409481310966046c08e84eb03520dfc12185d306621b8c0f8813b03aa23ba09dc301019a058408d811d028a00d402482b700ea06640948131096613ac0d4837f0486174c163808f069a0cc437180b703e20754469888d077e116c37181e3074e09bc2e1813b0132057c32e879083ab196c5d28a96835307c41c382ef054608cc0cf81a903aa232c12d890c83ab24140f341a9919e2414484419f8d820a820a2c199019a00d418080690462185208ec06f09de04c208dc049006a033403a8301023604740a2838705460ca4489414586620b1c1a6837f028a24545588888823b12540b080cd060204740cf82c700d213c4098419f82c206640668035060227d41c388b9046213c4597411d823a06620b0c199040e00d40b04199806a0c041da84f906fe183208ec035019a01d40248301040e080c0fb811d00c604a40b0c0f305ca27d4046411d892a046c08e80cd00ea00d40248301071e075446780f1054623c430a411d819a01d401a80490602245415183b5070e080c16382e500d223c411681308237033403a803500920c0408e83b5070e07c410182c705ca046c478411d819a01d4024830109f20dfc079897f05d607c41188129023717743d6853708810336149811c80eb00d415b888306a627d201ac049056e046c1c18207033205841e68075006a033447d4161860203dc31e81a8819b0c043a085db11f100d603a8161006a234c3a088d0806b046c1c18207033e0adc0cc807502c208e408b830101e613e404680f10092080c33880350e8203343fa4035892a0f3401a87d684730c0437e84b70261058603a80490dae046c1c18207033e066410181f1056e0c041e785e30986078c01e80d50dfa04c459d806904721f5c1638161019223bc5c6816f1219078e26183bf0bc6022636b875880eb012436b811b0706081c0cf81f1060209040f180d501e6045c27c82430ba601d41df84c30eb101d61c1820703c603cc046811b033e0ba40788241040607c40248075019e0b0a03ac495079a0e441ca83fd06a21f0c03a87b701122d243ec42c382360e0c103819f03c6045c18080f309f2066404680f10092090424a83cd0e36080c0f882c3118a1fc433880348587035436b80b7020a12e44ed8c3d130614c433a850d0ae2114416141e382360e0c103819904060c040988b3b00de078c31387c283c70e0c10381990602046c0988069058e01bc120871b00920adc2618381071e1afc0f142418e360b1408d8383040e067c0cc8203056e0124180838502622cbc07880f7011a0f3446387ef08b200d601a83e9048211421c2c30100de01a40d488c6858b1c6c024811b0706081c0cf8199040607c415b8301079e0b140988b3b00d208e416381a902c21fbc36080c9116223e43a58120858b01242f183cf0dae046c1c18207033e066410181f10602041407880f301ee045c27c808d0fde090c06780350062238c16284cf0d32102447b865b058616fc389857b0b65067e0cc8301033e0f840964383856e0c041c1823b00d20b1c1758117059d0e061c78674854330345c6422d89e207de06783cb166207da090c8f7045a23ea08dc2b706020e1409084ef0ce2090437e811b059d09061948556845b2a844794121856e0c041c08a15070a12cc090847309e219fc23e867503c70c0450a81e3009104861808385009212cc0828121045a048c11d824303e210243a582c2845b0adc1808381142a0e1411684f108fa19d4120422d856e0c0437e838112fe285402484eb045a033c0fbc0c903a9079e46788cb1542234a0eac7ef0f860e3c3eb4121870a0c040908243024604941164121856e0c041c08a150242181415081d505de0bac1208a9b047219d4094848709e107561508605056e0c041c08a15070a0484259804901e203cc091811b047607540f8820705d2079c46288eb09e2238c33f85df03ee23ba0f3c4eb03ce0ea42d9831b0c661b1c2c6855708661cea18dc4ff0a9d079e0f385b68587035436b84bd11a20efc0db86b709390a8630282b706020e0450a838500921c4c2d3824101e6048c08d823b040e0ba42ff88ed09d6)) (q (ReplayFast.packedGroup 6 0x2b2442d40a1830e143429285290e2a24d443e8ac90ab60cc4061885a8137209c23480cb059e24c41d689f1092214a4576887d10ae1634301857e811f204415b821b05f20c8c41f8187011e199c30081c903a6114c050809b09b21494139409b8fc2261c4b08399091e1244274850d126a28cc19b855f066a026c342828a81430f141f8408f9022032c06980391022061c191883f011e1bb40bd885a811f080c17c82b707860bb203dc4ed00862164016c827064600b441f4013908211cc37f82fb00f6006c42d878900260cc40478935013f13bc04f408f908211cc00d885b0dda1bfc56080d5056e0bec461884f0cde023c3c4801306c62ffc14c83310142209c0b5875b0a2e208428a84ef0a620fea050c2b705f6230c427821b03ae0b3c1a180b7079a1c7a047c84108e6006c42d835d0027216442084730036216c42086ff0dda004c22182b705f60bbc06a8803109e11cc0b588210a2e14c4354873480270adc17d82ef01e223f4009407b80f6209c420808f08e6006c42d86ff059a0282047c84108e6006c42d86ed00f6209c37f82fb056e2b4c33c87c7011e213c07b8a150b8e0cc41e589350199023e56986790f8e0b3c05b84730036216c42385f5099e116c4c1847b0a1a145c1cc820d073a216435484fd0b1e00443158163031204ec2828a55028101ee42386ff05f611cc15b8841043600c424a83c90826216c50f888311fa01a443a81290cf21f1c101807b011e057c2048a9102da093a094c2fb03ae0b3447f80f109e2146c094416d90b61bb401886d9092a133c23982b70fc2101c384816d0bc605bc429858d0dea2daa0b6c20b0b2505ae15b884d0dfe0bec4208827130602dc16785c10142216a0b3c1670a52148443e84110915059e311860a82c718ec45f40378e3200dc28f852710f901ce290870508ce2b3a01bc7170e06101c24d84af097614f4398817504c6071400a852b0382164c251831b0a4a11c2016c2b705f60dbc10d830d01a21074167884f0db200dc42d86fb0672059c3ad803506ee215c0bc81330e4e26e4016853100e611540b1416789da059a01bc21b006d059e36c836f06ee05e41ba872713720a142988857089e058e19785770e2a15c20a1c607048503ee26e895a80ef11a415b86ed0e020c8c368841b080e18940a1836d05ca03ec08a80770e7505860b5850a81df1824077415f894a164c0e34155865a0c8c0a2c937107d04ee1428358815f1c04376832d056e0bec16782d103ca021c0ed80af0cae03c420582ef0106122c157826308d211bc09d81450a7a1aa400b83ab09e1051609d8993037a005c1d584f10a4d04ee325863b002d029e2a3851f0ae902860e480370dda0bec15b884d10b2110c0508853014e230c17682f1109e0cc414c80d5126a1d6c0d086a906b21154410853106f615dc55584ef108d029e42684430142214c2f6893103921bb40f881bb03de00b45c883590e7a029c56e8214814f1cf437682fb056e16b4153842906f60b9404181290276029405384270d4904ee15b848b0a0a128423840a18dda0bec15b81550cae03c43378211081604ec157833107ba051201bc6ed05f60adc06882cf006e07ac0aa88590cae11a40198660806f028417d82b700ca21d406882cf083a1bb40af803703d2056c078836d08d2020c0a184ed07fe140c5ba4037837621640f787010e7a048401b8add13e208542a7837a82bf0bec15b80d1059e06ec376815f05de03c40ad885710b20a14519812082bf0cc40a2832d0eb6244a050c2fb056e019406882cf083a1bb4176866f06620a641b18155014205140adc32d15ed05163ad88568143034416780a1028a1b1c36584a5072e241c28881e9015a12442e6885882ab021c0f581f281430cc4068837702f2063c27586d308aa04cc2bb8bff01421cbc23586a4828b0944214845707921132090c4eb063a1494288849282370bec15b84e50ea5031e0468bff0342141c09883bd02b5027e1728275011a2ffc090408385f60adc04f406581e6022c17d82b70236019409d80c7059d019608d80c702ce046c04180f305f60adc08282cf0d5a04a4096806509da006c00381db0fe104ee17582ef042a118208dc2fb0f122892063c0d1016b006c015408385f603cc04182b70016031c08d8129025a01cc2778c0f002a022c3618b33016a05b4175411b8106058c4ab40ef80de13bc3bc40cf861e1ad418a403181de033c1988935006103be067877f0de603dc18084e5023603bc4618207041604dc4be808d023a05d41e58a8a826f01a4090c1a10261046e3bf84e5019e1bcc07b830116761d140d082e312f9033e401877e80631dfc18086f301ee262c01882b70bee1c84620875309ce0f2c06788fd0fe5033e180875309ca03dc23680b50ca205b4284843111d2050a066c4e50db9023e1608347054a220a03dc20303a608fa03ac06303bd00c63138589006101262768042806b2ac4275403180620c040cc81f1056e012436b807b006a01d417f8a15119e0cc42ee81d480eb023c19488f8806b01ec02486d70062023c1808161019a05140948199040607c403a8035056e0f3c2f1811b11ee033c0ea8331070e0bbc0908233033d033e06480cf0fdd046e02485e300f600c406681610602051409480b7026212cc0cc81f1056e0c8437984e5142a0cc408d86d703aa) (q (ReplayFast.packedGroup 6 0x4414288270d021aa4380800d107a0ccc1bb81790af215cc2988549109e208406a83070e32047409b810a80f30044039c07b050a209c006883d06661f1440880d1063a13ac57585b880231aa438088570022214c042814d0a8e01e442680730dd213a4423407986f6175c38d800d107a0dbc36d87e10dfe01e442783cd097205bc4238a3901de209a042c6a9132501ee0068bc310790156220853108c5013e02780550e7d01ce43c807300f6204203ec073112e204203dc00d107a0ca4522884080e72164039885300f603444f8849102c61b2c23484170b6501ee03988530066026c42b8085109e0f3c006883d01a201ec42d80e709d608bc0b1807d0e3101ee068807b00e6214c006883d08ce058c4c980a10d5101ee03988530732026c42b85f1079e02141e4884f00f6003441e848d09d610fc1e983bf093602bc4c980a18e820282057c62b0b5616a43b8868680e701cc194884080e702bc42d809b00e615f40618399018d030e42b85f1019a2f442cf40738136215c2f880af10b61c042cc83cf010a0f2424d80c7019a01cc4c9899b087e194c20380c2819b003441e81550d51031e006883d01a2124c0aa84ea81871c0431587130d0e1954398873302ea153a057c5990136215c1e780850792213c006883d01ce13ac2ea807300fb19d4420833f01a21d6c24688270d9e01f2039c4eb01a222ac24987a1159e1b0c3658073001a120c4cd887d07721884017844d0856080411b8610813702144278859015e026c42940af801a20f433480110d7a000c42d409b81a221641e7800d107a166404d832901430c8c0a2884081371a0427586bd115601cc14b408f8a620fca042c4e108ca2c3a03dc4d500f6149442c407b8986213c23284db102212cc58740258dd603ea00fc01f004a089a03bc6db0bca253a035c44f09de15da016c5f50d19005622d84ef010a01ac063856902650036006801386522162006c85900262134420800d0e021c1c42d883f067200543e28811008600d40184015805a1f14408400d80f6211c009884d108200342338465109e130c004802d1022209c420818706460332004c46508d21b0c15b82f900120b3c0688a270a8100364208013109a01ec423800d10b6005423086f3109e01dc061881080ef0adc17d80d1005a0b3c0e9808e802b2104009884d00f6003442d8847056e1b4403b881105f603440168015059e00c40df808f871e048203bc013109a210403d80f7001b211c15b86ed0da215ec047800d0c46059c33085410b9a214c24885eb0732005427986a917ee1e8200ac2b7005a10f410583c6801b1bb415b800d10220bec068802d015e1e24167821b03ae01dc337400d908e023c42784c3056e1bb43688105030e0054279809b001a163c4708b65104e02dc509409b8dda0adc2a0860b045e1434294855b10fa14c409d4015856e1bb436885250d521e8400a85410bf616a42484015856e0054006858f03860404165836a811f1bb4423808f07962cc4408809b09ba1e1a04dc18709b61bb415b809b016e150426b810d104e035417c898a8137178c24a82b70136028441381d705f2099407c8077104902860e4818709b61bb415b80590222089c06a81f105920bc204dc4db030e0b4433388271426016406d8a3306ee02e4088818b04fa111a047c2b70dda1b442bd862302ce19842a084e10b9a214c40884910bd60e642d1859f039218ac33383790876215a03dc013109a216403d86d50dae1b6442d884f0e02119426f816680f72104009884d00f6216404d808f104e20440c380a101be13a40878323107e305c576885b10ae04542338481029a0de208ac2b70e02150439e882701be13a408a8379002218dc368849107be10641f182e0822b0adc294852110fa0c8c38a883f0f8a305c198885b0dda045206fc0df056e061c094860b0a1a1494294852110fa156c29880f702771c0c15b86ed0da2189438a873082531b0c364846908ce0d7c2a083af09260c8c29285290e2a2bb441f800f10ae305c42d83770cda1ef206fc4b309b2131c292884f08ca182a050c8410026213403d88590136204405084b309b2131c292884f08ca1bc2050c8410026213403d881110b2061c04d808f104e037c23284df15da215c19182cb107e123411780a081bf06bc4208013109a01ec40888590136023c413812901ee2104009884d00f621640478827109e2044380818710861f8419182cb15da20fc42b873d027628cc13e828301be04340bf80b90ee504ee29284e90f4225dc0a64129830e02fa087c8410026213403d885910221bb407bc85b01872b2443c409b909a023c4138811056e061c04d80f7059e0c8c05b80d3107e00e40948141109e171408786ed0185043e2f2818715da215c0d78323107e0adc421813b15e6214c2be810f017e043406f8335028d050615b84650de6137c09d86d10e061c1438882f3161104ee15b81c3140104a625984d9098e1494200884f08ca1bcc368863f057e17842a287c081ef204442682b701ee12cc26c84c70a4a100442784650de6299c30540f7909a0adc408808f104e061c04d80f7037e06ec20b885303920c8c1668aed107e215c09d8987073227c405081288277115c21b85c48253124c24884df0d86040207bc1870a221f1c069832313e2033641f8aed10ae053405083790187) (ReplayFast.packedGroup 6 0x13ac3d086e90c6e19142a38bf08003000426584b303f2179436d8077086a170c3be86b1077a035401e84630a621c8c00f88e7134e243200fc0010966132c00f85e503f21df406a803d09aa004c10d8025005223b2020c269001900f60fc85e5000212fc03b86b90db6004c08284d50b860f043d5878501d602ac21a801f099612cc479889b11c6231c1d6830501a2296c0dc848e805300941948898804b11944f080d11706224c18280908043179449e401f8bca24f40fc85e50db6170c00084d5097e0f043d5833d00820cec3a7828307760df2000c1f90bca1b6c3be87ed00ee170c49e803d02ba161400e833b000201440728497003e0a1414183710e8e103a00fc02104521d7c59487428003179449e801d00ee161435c81f90efa057401e86db0b8610d4009810506760cfc0fc800106e2028c11280210f1a073a000c1f9004a1d34040874f0f7e1e0c3c787ab003e03ac1e0800107a22502012c3a3012a015c00f83890781007e27b855c803b0e7c4b2401383f217943be81370db61fb4026801309b2170c06c803d01ba01dc2c2893d021209840a383c1061201640128599003e00745278029019901360fc85e50ef5007e2f281f9007a042413080dd00a60f043d287ab0eba1d3c026801f0f35014e13080dd007a07e42f28309003a041c1338371141d007604b8a0f003e0c62009c1370026007426d805a803b004c02a88bd1012179409b81f900a61a04012821b00b601dc3be83cf00b20a24184857b0b0603741fb827f03921d0c00680cd0f4e007401480bb087222c42d8815709ea1d5a02ac5e5026e07e40298681004a086c36d805500b61fb403b83cf05120c242bd83f704fe0724458801d0199016e2f281f900a61b6c06c87ed00ee170c3be8585008204241e080dd04fe030a02ac52500b601541d6807309d2246c4258a690d9e01e447d86a9012501e60d68a1b11360c7c44040558796231c13684dd00aa234a02dc1f905120a141cf4013804a166409b821b05a2004c09a83cf06120f2c0e4805b0a4a00cc09488f707ee119426e8079095a2df4074854501661f0202dc025002604d447c83cf079609b448b85e51436016c49e40138bca07e409b802501c21b6c00988bd101223b403b86b70b0a160c06c893d0efa170c06e810904c203040c284790132144c2c340138bca07e409b802501c2004c0a186bd0cd2143403b86b7138600aa0a1c025026e086c46783f7061201dc0e4857b11be16ba009c025006604dc0fc85e5028223ac47b8005114619d40098a0914360c7c444414180661af432086690c06113c34e85270a3e1a9c34b86c102a1038626d80e1026b05042928033025204d20a0c8d111f2244c30183ad00e6212c4f18523117504d647b884b119d038626988eb0b9223b435e86410c06113c33486a70d3a04d43128696804b04dc0a281f90bca1b6c168893d0efa10d42e180d501c20ef44798141000a2d3c01288e6828304dc0a284351216050c48486bd03f201dc44f8141115a08720a2c4d903f2179436d80d9127a1df43f680770b8600f407080dd0b0a04241308147028a0f020a3c7a50f561d743a7801f0325051621a890b001a0514141832b113d05160fc877d127a041c50941438bca1b6c0a1828503f201743f68053004203320a1c435051a242a0a0c1f90bca1b6c35c857d121a2e7416e85c30662035407083bd11e61dd4375854917550426144802113c9041e0848107003e0b54130873e826f050440a8137104505061948822827722b439281f1090904de51c87de821f0efc087412f8c920032096c29f001904a635e88b282430fac006411f865a003208ec27b0d4e0456321800c821f1b5c28740df889e037a085c6470019040e0d2800c820307ac00640fb89fe15da07cc44f0a7503de0ec800c81df2e0c5e486cf08d2119c20f855281cf006400780170725037e28d857681b70ab41a289d880e31c3c1058070819b07e4372894f0efa161439f40c7853a0032061c7a70e8502be193800c81431194050403f8afa00fc239801b02dd029e26e894a8147060c0cb874881431374155409b88ba144c23b4091825a2e1409740558be6196c0fc80548027138c2a48775023e0882006c00d00262102042c46908ca040a03dc3af01a6123a006c00d10b101e623284dd091901ce274860e80bb248c0fe833b1739009e02e868880470e940138023022500360068878806f034418381fe801b003442c4011860e01bc0a1400d801a20f40aa807b04f60dbc008850d0a3e149c292887d109a1bfc00d885b0d5200dc0398857029a19b422786a280e701ec006883d06660ab436d828506ee209c0bc8307125a047201bc84d0036216c354836f0dfe1c0c309827b001a20f419982ad0db601cc31d803705b228e40f88827060e079433283b7047501ce42384cf001a20f415686db10861f84429820d0bd60b6423b847f04be1acc22f80c508ea0c440d889248023004442d807310ae1af43348079109a01f6002800680f301cc42b86bd0022216c006883d06660dbc03e884706ee05e41d840738022216c04880731099004603d827b001a20f419982ad06de1b6c42187e10e021aa40088681050a209c03c884d0dfe02141bb84ef02f2211c16c81f1060e1c64315829510a6114c0b1864b0476028c053408586de01e442686ff00f6)))) (q (q (ReplayFast.packedGroup 6 0x39c0ac81a5094e12c427281d502e207b40de80fe8247045408f850d0c56048c092c8d1121623b42f584cf073a2942091c51d014503ee0ac81a503b5029e0ac81a5014d031e35f856503de067202fc5c9099e2062023c0c70d4900860238021060a0c0c17b86930c421a443478655083e18ac08f8823117601a428e85e7005607a4060815511a22e5408a890a8043011c3108655083e047c02f82fb060e003c45280690362006608a807c801f147427580d1001e006400b835f004102464cb80051149011e057804700be0244068805517510246115811500be047c348862b005601f40dd81b11216028c27f80df027d017e08f8621083e017a023c621083e047c02380af00bf07b428e8142808f1a543478655023e011c13b84cd012201a2023c6950d1e146c023805f012300cc11e405f815e045434986210d22107c315811f00be15dc27f88ba80bf047c32a84b309d61394277802b10ce017c0d88539184a024400088630bb221aa048c837106605bc4174069907600044374047815e0454310841f023e011c1098217003206c428e805f80fa2292023c1f10a3602bc08a86930d221a3c20f811f0122017c034808d01f604f443a8867008e15840b98234808f047c34986910caa107c2bb812302ee0cc40ee81b1008e16fc2be8b9d10d503ee068812501f614b20fbc1c5038602320f9c609089e1afc4af41eb82b607aa0f7c1bb03a907b604c85ee83d7067c0ed41778aee05dc27585030a5907a601583050a1a047c1238161930623e208bc17302c103ce07981170185065e23284dd034a05640cb834e83cf0efc26283d683cb09ec3d841e180ae040a0efc4e90ace1a8c0ef86a6821f195408781b083bf11ac0d841dd8e360da20edc7311449076639a8a2483af1ccc51241d58e6e28920e9c54d1449074625d8a24839f19dc51241c786c228920e2c3571449070e1aa8a2483830d8c51241bf86ca28920dec353144906ee3398a24837319b451241b1885228920d6c49b144906ae3858a2483531c2451241a58dd628920cfc6ed144906663868a24832f137c4a940158a360052013c5f3004d00fe371803e82df1b8c0b741938696083a038c17500e1054e370815281ef18042a8409f892a027a006c4ed0019037e27780de802703dc00941898c0a0862033c30700cd061635782d280230794008418389de0fea004c6c9001105ee15b85d08193136c0a6407d80fa00aa00dc01b019105d601885cf092a0f220b6c523013105ae206876682cf151c51240fd8de603f42a584aa82c7147404c415f8d5228920aec6d50fd5056e3698a2482b31524512415788ce13ac28e848c82ab138c2a2857682a309c4314413b8d861b2c37d813a829b047c46840a18db602820a3c345084905162c2828e828703bc45241418ae61bbc0d3413d8a3613942c84041875a01cc0204137816e145c4c1413583560b3a098c79d144903261d682d7019211a457240f989de01bc07c4129978617e208ec2bb17cd042e470803981a2032c0698039056904262258102820f0cf43ab40f9965e005600a808c813f0adc17d803100ca200c04f88c2808303dc02040ef90460014476409980320262075c45f017a11e204cc017001e00e43ed4013813216ba006c013001901d603a800c81d3056c00640e386160032070c71d001903760f0800c81b3162c00640cd8b2e0032061c1d1001902ee0ab800c81671b7c006405f80be0032055c5b50019028e46b800c813329940064095885e0032049ca6f001902464cf800c81030a44006407984b2003203bc2550019016e327800c80af18e4006405584ae0032029c2530019014614d800c809b0794201404b81a200f6333803383ba0032014c359122500861c8848e802707ac06883ad0036203c1f58b1f01de16ca003c11f14722592000c1f9000200840148007147222b43268916800f001c29880290db601dc35887230f9d001e00980010066001a014c0130002001c27280288043000400380210a92004c019c4e508c50086019803d0096008419f849e80971f3c01ec033055a250c19989bc8067004c18280010346001c27281f90bca0084198838704f608a4025813101aa1df2014c54908c5001e00385e503f200a401982288053001c0008013020a07e42f286db007a170c014868b07a2009c3b68444807b001c019c285003900a61438bc0804b0564006401f889e180c353401b8d96241c09e4007879a000400981f90bca1b6c00388f912262c4c46884ef089e10d448583e70c0623b41f7801f00962294114801b0239007e35f84b908b62c4c46884ef089e03e4301850d0fed006e00086d300420cfc48b4007800e0ca44518a3901c5001e00f843500021af400981f90bca1b6c00380330c821e84015801b004a0ca444d8b131125009600081f90bca0502003c71b020a23cc58988cb004a001c1464025889e13bc35e852501a20ec42b7822f0336155200fc01f11f600040fc85e50db62c4c46984350282243200fc01f021610d401480010d7a19a428f85270a1a28ec3d081f90bca1b6c015845b097201dc0a0857b0b8611dc1df83990b660bd401281ed116900a61948323113e28e4442401f8026000435e8a3b003e042c21a88f30cd2149c28f8bf1004b163435e8a3b0cda18a4191832d05ea0934131826b0e6e158c31a401f8d7a) (ReplayFast.packedGroup 6 0x11dc316887502f602f406281490ede222c198807f0366033a041c51b00620c0407c407990ce23e44378083006b00a401a805180a213bc22780790dcd020e45e880900af00cc183805700f70534037887500d3222c5e181e5146d015e53981910972116c1d0839d052a21fc04d862d020e0dda01ac8d10bd612e4087803f019a02c40514021833e0082012c159034a066407d80ad03b10086103807a802b26940108997045600540af815b0691005642e8021132e08ac00a811f0302244c06d88f9006a06e40878025029900d61158021023e265c01a81811226067c02b4035845600844cb818710ea047c01a405780d2008400a822b03ae075404181d300ae148c396812d034d020e0d581a901310096274844f004a1aec0b1856e80d307040df808d08aa031c0b380c0804b059c0b6809c80430054041811f045600540348913010a056c16880d102ae13ac42e80a3002e23e401080250336074c04586bb0aee05341e488bb0d360fb40d685fc8043056c351869f089e112c1e4846b004222ea034c0690107047c06884eb10de067c0418ba901e203a2034c285025101960be833d06ed003e291800e802b08ac0158005132e00ac115806902be056c42e801500520a14032809f025221ba032c85d117a2024468839d099e026c14a862d0c5e2bb43ad819102fa0cc43ab8803067621ba00ac02910120a1447c837515da064443f88d1012a0a141ba833109721b6400282b705f6067c00a82ed04ba07c43b0876b004d005617d8065002901a6015822b01ca047c01480ed002e13940ac8655037606c40348a8b01be0f2a00bc0d709ca05640d280fb0d9206ac25580a3002e03d408440ed90ba23e407688d109de113c04580ef00f2040a077c4b90db202140dd886f05f6005203cc0790146059c2b740ed8bda12e422d83a1117a20241ce8a59007e043c511809b016e02f406281ad029601fc0e481cb0ebe1ee407683730506088c22483da81db0cc40eb81991752014a072c28501ca06940ac80ed14762e6c0ec40ed82b21d6c073c1a50662200c0ec819900a50396072811f050a23e436c84b906ea0cc404a82b705f601940cf82ef05da005406a8277104214c40ea40e590ba0534576887f0efd02761d8844f02d2069c0b3809d018e06e40f682f3025e108a06dc159032e119426e86bb01ae07b40d5851d022e050206bc1a9037203ea063c1e1025a07b2060c1eb03aa06ac0d481bf018d015e0e98167004a077c02b80c0818f040c060c12f03d9028636480fa80431044010408b81160282058c1ab026102b613c81c70119020604080250143074c06f409782b22a2a042c655000206c203dc1c105d9012636c86db006221ba01bc4e503a612d200dc30700de012401b801b12c613b4068816512160214247807b073201844c381c90161024e468833101de024c04ac87500a5024e04986c1033e2884001409385f2281401c803c812300cc43a8053033e0be43338a05007101f6076875f077e07d40a2822680d7180c1d6809280c30af44a6405380c2222a023c2b70572047c021c187006b222c52f886e804306b40e881a902a2113200cc0af0285000e08f807d006a20ec00188d100420064017886f05f6011a017c93707a9006601788f901a2055c2fc86d506721bec39283750caa09ec1428913089e006405182fb0d4221bc1588456805f034408d886f10ea222c0ae8a3901ad008e56485f88043010c029400b804616942d186170c61000e2fc80031592208a001c3cf0daa008401a883b121622f403e80d1000613ac005802f05f621bc19f806b11f20f2426183ed10ea222c0ae867b115a04ec29f80e5092e123c1928a3c80d7000c03e80d109d6002c01782fb10de02841ea400380fa01ac17d886f000623e42708465028e0f52035c07d01a2011c437800311f213842328b65028e02b456982b91115011e06882b7083a30fa01ac03507ea0dd201ac03500870ce42fc4035808e1b5410d880900fa0ddc0bc809700a60c1c068803510de064c0a987430e921e4c3cb804311160ae407b818f09d5010e45680db055206d40fd8950806b034433380430062105401a88911115014e1bb81871045013e05b8039022604340d7804e808f01f402383f506ed0086485807d0bae17b42f5883b11a2011c0108376808f05e40c3803710450086198833f02f621ba00cc11f003200844854019823e02d427580d10b3200bc2348679001625242478523001e0e6400c844f0392261c22b84a900a61a82017c0b501a213ac02386cf056e0ae415d848f031a1fd40178658808f03443cc82ce8017002c3dd4021816a13ac04a4019814601e408f851d0032008435f88a48043008403c851d003213fc08f88a5008e068c03540478a3a18ac286811f008d008628e862b0a1a047c0108047822a0492010c51d023e23b408f80911046113c315850d018200840f9804709a6047c41d8809089e0f3c2e984570c06242c0b0896102aa23040e58179022611e410f8a408153265c002802a80f300840ad841f00f203ec36481ab0352005a03cc12302b6143408f80a309fe140428e813103b60f34362877f00f200ac25c8a2313060e6405b8143089e13bc2bb83e9024e015416740798246028c0ad84ff03aa113c06381c503ee15dc0a786a507ca01e405440c7833a070c0634017802e)) (q (ReplayFast.packedGroup 6 0x12003c0070029009e095800c802f005c013405180ba0052008c0110009013600280850029012e04180048093078c00a404794720052022c0790009010e0028367002901064018004807f005c264800c806b145c006403388b60032018c4cb001900be36b8014805b018c002402b860e0012012c4cf0019008e23f800c80430f2c00a401f8bba005200dc2fb0009004e002815b0072020400f400f800a139404b400b801602d2006c02b00170054002802100161a04068801b001a022c00983f700a2003a010c00501a2006c27580248017047c002801500420014068800b1349004e00280150036055c2758023009612344d983f70026130200dc11f00350096183804c8037005400280af01a222940c7802d1076009400d8033060e234416787f90a1a00c2016c005002a00860388875004221ba012c00b1075008e00284ed00b5002e00a80050052020c0428033005e0c1c001808d0016011a00bc105000b02bc0168997002a007400b818700460014012811f11a220241e580a711f200d441d8875111600545768059077e178c1be8ae9050605fc0f3816b07b100d600a811f002e001401183cb014e23e4045801d007e21d4445886f00a61fea00bc997003a047c01a88d1031e008c1bb8331012202bc00a801d0bc6063c1bb8a3304c222f440484d90dae20ec00b805916821e2c05f82d10316044405c87430f0201f201ac11f003a063c1e7806b122600745768377012620ea002c0af011600d403984e90082021c0028a9d008900de00a811f119100b6054822a8047265c011801c800300540fc80010caa00b43bf8159034a139405084a6805b00542f186d7077e130c044818505b206dc19886b7011e0752012c0150796207405380c900be206a00ac11f0029006605b82cd008611ea00ac015003200dc05789a5114a00940458029175221cc6058118803300b400c4037812a01bc03f4015823e02bc01b8025114a20ec00a8028806f02bc034806d00ca00cc0238037005a0c1c0338083040a01241c84069805a050a021c3990085012603b8074806f00cc034402d805a047c45e402d823e00b2017c037005100b601780af004a244c0168049011602640688ba8813320ec4528181104501c6068808b1751012623082f900e100160698004808b01240f680450085001606580048007198c001406b80d6000a04ac1750005023609a800280830104001404d809a000a006c00d0005022e0808002803f007c00140138026000a043c121000501c603880028023004400140858312000a039c0730005020e37a800280ff150c001406780ce000a03dc0e1000501e6043800280db122400140698682000a032c40b0005016e5e4800280af2a44001405589fa000a028c0bb0005013e059800280970d6c00140498766000a023c5b10005011602d8002808716cc0014039822a000a01bc605000500d61d68002805f00bc41180af114a00944898035002a20ea01ac00302020344205848913da0c1c06e86f500160b3a017c0af00062294023886f020a0364080891309f6061c06488d10502013c43a80e311162b2401740318006201c030402f800604040d6840b091227b406e80ab017607b40d58467140604741c8402d8006040427d402581b2000a002c0390fe5000e002800300390086003888a800b02bc002400b85760e42002c11f0009002612280ce800b002c10d88a5001200140158033006a21bc2ce819f0cce19ac01c4009914a002c0048823004200bc025886e804300ac00488230016229418380330bf224dc43782b7006204dc167400b823e269401088a50012065445e880910ba136405f8017033e17e4576837d06ee1e2c0bf8ae906621d0c3a787490f461f2c00581cb044608243ae400b8bda13640ca80bf008e0014012802d00161464125402d80b2235401640258bda2ba430e874913fa1f342cd85a1004a1d7200bc0171149009635586b702720c5a010c8a5004a002441180d10042067c15b82fb175203a449a80f11459009641d8025114a00ac004885d02860bec45e88090bda132c15b819f0a2e063c0e680eb10ea222c49a861d0c3e0cc41be865f0e92200c176875d11f207c40e5859b05662ec416f861907f1009645280218012005e017886e802b02543ad4009815e047c00b822b002a086c012803710de16740c38047004200240828033007e199c0cb84dd01fa011405b803901aa030c03680c9021900fe0cf810b0ccd00de1158025006b0b4443a8042804b208c00b84eb002a0c1c068860107361234099800f0a3615ac2b281a9039e07540ed80a504ea2e4c02a823a802f047c115802b000a265c42e8015045600d424a802b00620124437801702b600a4019830700f6202424a803110de22f41ce84cf052a026c316862f0eaa064453980650e91005e2728159004a00a40288017007e06ec0d8808d079600da012c495006221bc024815900660c1c073805711a201bc0c1802500d1015e4048495006221bc45e839d099e0a5404d862d0c5e1d540c88a7306ee05f43a4403f83421dda01ac02b000a00d40ad8029132e015c180803108b612e436c85e9184a22f401f405790ce202445e88f900ae21ba01ac02b000a265c0158079006200d445e8809006212e436c845b060217a401fc3a1056e0084041814d073a0a5401f8a590136) (q (ReplayFast.packedGroup 3 0x1d84198801b056e067c176876b00820bbc0f8801711f203540244001823e00740148039000a022c41d80090016056c0098021029a0094000886f008a00540cf800f0086000c47c803300190026002883b003a00a401c808b006200d40048875002a222c023886e801302dc02d802307320152002c11f005621d40028029003a00dc0458009007a067c02d80591315002600f802f1116064430e88090056012c4378053055a01445e18a3705b60ddc3a1827b03e21e04008823b007e2344016802500c21fd4013800900ad0016025807b009e01341c8400180020012006c0190019016e439800480b303cc00240159752) (ReplayFast.packedGroup 0 0x47c000800512ca00dc01d88751076222c142800715d20dd41be819110de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480233 : (runProg 6 (evenMask 217) (s2480233,get4 s2480233 0) p2480233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h26 h28 h58 h60 h62 h64 h90 h94 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u101 Z1892 101),Z2683⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4057,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2144,Z2859⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,Z1428,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨Z765,(R u94 Z1636 94),(R u57 Z2497 57),Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,Z976,(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2197,Z2908⟩,⟨Z579,(R u94 (R u90 Z1531 90) 94),Z2361,Z3231⟩,⟨Z802,Z1729,(R (R Z2563 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,Z2029,Z2790⟩,⟨⟨(R u14 Z453 14),Z4101,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z1276 121),Z2230,(R u121 Z2936 121)⟩,⟨(R (R Z646 u69 69) u78 78),Z1562,Z2404,Z3294⟩,⟨(R u65 Z849 65),Z1787,(R Z2618 u179 179),Z3756⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2817⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,Z1372,Z2253,(R u57 Z3012 57)⟩,⟨(R u7 Z725 7),Z1595,Z2462,Z3322⟩,⟨Z903,Z1848,Z2654,(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3935 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R u101 (R Z1904 u69 69) 101),Z2692⟩,⟨⟨(R u71 Z328 71),Z4061,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1202,Z2161,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z548,Z4154,Z548,Z548⟩,Z1437,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨(R u14 Z771 14),(R u37 (R u1 Z1666 1) 37),Z2511,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2748⟩,⟨⟨Z386,Z4080,Z386,Z386⟩,Z1229,Z2218,(R u57 Z2919 57)⟩,⟨Z593,(R u94 (R u90 Z1539 90) 94),Z2372,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z807 u78 78),Z1749,Z2573,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4006 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1046 u5 5) u22 22),Z2035,Z2795⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,(R u94 (R u90 Z1325 90) 94),Z2234,(R u121 Z2940 121)⟩,⟨(R u14 Z659 14),Z1569,Z2414,Z3304⟩,⟨Z864,Z1813,Z2642,Z3816⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,(R u7 Z1149 7),(R u121 Z2100 121),Z2830⟩,⟨⟨Z514,Z4135,Z514,Z514⟩,Z1387,Z2260,(R u121 Z3036 121)⟩,⟨(R u71 Z740 71),Z1601,Z2469,Z3351⟩,⟨(R u90 Z907 90),Z1866,(R u60 Z2658 60),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3941 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u37 Z1908 37),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1212,(R Z2168 u122 122),Z2887⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4160 u62 62),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1469 u30 30) u157 157),(R u14 Z2333 14),(R u94 Z3194 94)⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1002,(R u101 (R u71 Z1999 71) 101),(R (R Z2777 u22 22) u62 62)⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1251 57),Z2222,(R u57 Z2923 57)⟩,⟨Z597,Z1553,Z2382,Z3258⟩,⟨(R u1 Z814 1),Z1754,(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨Z157,(R Z4010 u22 22),Z157,Z157⟩,(R u94 Z1104 94),Z2055,Z2799⟩,⟨⟨(R u90 Z482 90),(R Z4112 u62 62),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1341,Z2238,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1585,Z2432,(R Z3311 u124 124)⟩,⟨Z891,Z1825,Z2646,Z3824⟩⟩,⟨⟨⟨Z189,Z4049,Z189,Z189⟩,(R u71 Z1167 71),Z2112,Z2839⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1391,(R Z2270 u124 124),(R u121 Z3040 121)⟩,⟨(R u71 Z748 71),Z1614,Z2483,Z3373⟩,⟨Z917,Z1870,(R u60 Z2664 60),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,(R u101 Z1934 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1220,(R Z2191 u171 171),Z2902⟩,⟨Z575,(R Z1473 u157 157),(R u14 Z2344 14),(R Z3205 u122 122)⟩,⟨Z790,Z1712,Z2541,Z3524⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,Z1006,Z2023,Z2783⟩,⟨⟨(R u14 Z441 14),Z4094,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u121 (R u90 Z1268 90) 121),(R u60 Z2226 60),(R u57 Z2927 57)⟩,⟨(R u14 Z605 14),Z1557,Z2389,Z3262⟩,⟨(R Z833 u145 145),Z1761,Z2606,Z3691⟩⟩,⟨⟨⟨Z161,(R (R Z4015 u22 22) u62 62),Z161,Z161⟩,(R u94 Z1122 94),Z2064,Z2808⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,(R (R Z1363 u28 28) u155 155),(R u60 Z2242 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z716 7),Z1590,(R (R Z2456 u64 64) u176 176),Z3317⟩,⟨Z897,(R Z1843 u164 164),Z2650,Z3868⟩⟩,⟨⟨⟨Z286,Z4053,Z286,Z286⟩,(R u71 Z1175 71),(R (R Z2140 u58 58) u170 170),Z2850⟩,⟨⟨Z531,(R Z4145 u62 62),Z531,Z531⟩,(R u90 Z1422 90),(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨Z758,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2487,Z3386⟩,⟨Z926,(R u37 Z1885 37),Z2676,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3930,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,(R u101 Z1898 101),Z2685⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,Z2152,Z2862⟩,⟨⟨Z545,(R Z4151 u62 62),Z545,Z545⟩,(R u90 Z1431 90),(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨Z768,Z1641,(R u57 Z2499 57),Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3958 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,Z1957,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1226,Z2207,Z2909⟩,⟨Z581,(R u94 (R u90 Z1533 90) 94),Z2366,(R (R Z3232 u64 64) u191 191)⟩,⟨Z803,Z1732,(R (R Z2565 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4003 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z2031,Z2792⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,(R u121 Z1277 121),(R u60 Z2231 60),(R u121 Z2937 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1563,Z2408,Z3298⟩,⟨(R u65 Z853 65),Z1788,(R Z2619 u179 179),Z3767⟩⟩,⟨⟨⟨Z181,Z4038,Z181,Z181⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2821⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,Z1378,Z2254,(R u57 Z3013 57)⟩,⟨(R u71 Z733 71),Z1597,Z2463,Z3325⟩,⟨(R u90 Z904 90),Z1858,(R u60 Z2655 60),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3936 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1905,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z4063 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1205 u22 22),(R Z2164 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z551,(R Z4156 u62 62),Z551,Z551⟩,(R Z1445 u124 124),Z2325,(R u121 Z3143 121)⟩,⟨(R u14 Z772 14),(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2753⟩,⟨⟨Z387,Z4083,Z387,Z387⟩,Z1235,Z2219,(R u57 Z2920 57)⟩,⟨Z594,(R u94 Z1541 94),(R Z2378 u78 78),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z808 u78 78),Z1750,Z2579,Z3651⟩⟩,⟨⟨⟨Z141,(R Z4007 u22 22),Z141,Z141⟩,(R (R Z1047 u5 5) u22 22),Z2051,Z2796⟩,⟨⟨(R u90 Z476 90),Z4108,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1326 90) 94),(R u60 Z2235 60),(R u121 Z2942 121)⟩,⟨(R u14 Z665 14),Z1571,Z2415,Z3305⟩,⟨Z868,Z1814,Z2643,Z3817⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,(R u71 Z1158 71),(R u121 Z2102 121),Z2833⟩,⟨⟨Z515,Z4136,Z515,Z515⟩,Z1388,Z2262,(R u121 Z3037 121)⟩,⟨(R u71 Z742 71),Z1602,Z2477,Z3353⟩,⟨(R u90 Z908 90),Z1867,(R u60 Z2661 60),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u37 Z1910 37),Z2700⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,(R Z2169 u122 122),Z2888⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4163 u62 62),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1470 u30 30) u157 157),(R u14 Z2336 14),(R u94 Z3199 94)⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1003,(R u101 (R u71 Z2000 71) 101),(R (R Z2778 u22 22) u62 62)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2223,(R u57 Z2924 57)⟩,⟨Z598,Z1554,Z2383,Z3259⟩,⟨(R u1 Z817 1),Z1755,(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨Z158,(R Z4011 u22 22),Z158,Z158⟩,(R u94 Z1113 94),Z2056,Z2802⟩,⟨⟨(R u90 Z486 90),Z4113,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1355,(R u60 Z2239 60),Z2999⟩,⟨(R u7 Z710 7),Z1586,Z2433,(R Z3313 u124 124)⟩,⟨(R u90 Z892 90),(R Z1839 u164 164),Z2647,Z3825⟩⟩,⟨⟨⟨Z190,Z4050,Z190,Z190⟩,(R u71 Z1169 71),Z2117,Z2841⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,Z1392,(R Z2274 u124 124),(R u121 Z3041 121)⟩,⟨(R u71 Z749 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2484,Z3382⟩,⟨Z919,(R u37 Z1874 37),(R u60 Z2665 60),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,(R Z2193 u171 171),Z2904⟩,⟨Z576,(R u94 Z1475 94),(R u14 Z2347 14),Z3211⟩,⟨Z791,Z1723,Z2551,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3997 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,Z2025,Z2784⟩,⟨⟨Z444,Z4096,Z444,Z444⟩,(R u121 (R u90 Z1270 90) 121),Z2227,(R u57 Z2928 57)⟩,⟨(R u14 Z609 14),Z1558,Z2392,Z3263⟩,⟨(R u65 Z840 65),Z1763,Z2613,Z3696⟩⟩,⟨⟨⟨Z162,(R Z4016 u22 22),Z162,Z162⟩,Z1125,(R u57 Z2067 57),Z2811⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2243 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z719 7),Z1591,(R (R Z2458 u64 64) u176 176),Z3318⟩,⟨(R u90 Z899 90),(R Z1844 u164 164),Z2651,Z3896⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4054,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1182,(R (R Z2141 u58 58) u170 170),Z2855⟩,⟨⟨Z535,Z4146,Z535,Z535⟩,(R u90 Z1423 90),(R u37 Z2294 37),(R u57 Z3118 57)⟩,⟨(R u14 Z759 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3388⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),Z2677,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,(R u101 Z1899 101),Z2686⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,Z2154,Z2875⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,(R u90 Z1432 90),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨(R u14 Z769 14),(R u94 Z1647 94),(R u57 Z2503 57),Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z368 71),(R Z4077 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1227,Z2214,Z2910⟩,⟨Z587,(R u94 Z1535 94),Z2367,(R (R Z3233 u64 64) u191 191)⟩,⟨Z804,Z1734,(R (R Z2567 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,Z2033,Z2793⟩,⟨⟨(R u14 Z458 14),Z4105,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1280 121),Z2232,(R u121 Z2938 121)⟩,⟨(R u14 Z653 14),Z1566,Z2409,Z3299⟩,⟨(R u65 Z854 65),Z1791,Z2624,Z3810⟩⟩,⟨⟨⟨Z182,Z4039,Z182,Z182⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z2824⟩,⟨⟨Z509,Z4133,Z509,Z509⟩,Z1384,Z2256,(R u57 Z3014 57)⟩,⟨(R u71 Z736 71),Z1598,Z2465,Z3327⟩,⟨(R u90 Z905 90),Z1864,(R u60 Z2656 60),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3937,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R u37 Z1906 37),(R Z2697 u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4064,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1206 u22 22),(R Z2166 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4157,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1447,Z2329,(R u121 Z3144 121)⟩,⟨(R u14 Z773 14),(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z2754⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2220,(R u57 Z2921 57)⟩,⟨Z595,(R u94 (R u90 Z1544 90) 94),(R Z2380 u78 78),Z3247⟩,⟨(R Z810 u78 78),Z1752,(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨Z155,(R Z4008 u22 22),Z155,Z155⟩,(R Z1070 u69 69),Z2053,Z2797⟩,⟨⟨(R u90 Z480 90),Z4109,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2236,(R u121 Z2943 121)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1580,Z2418,Z3306⟩,⟨Z880,Z1817,Z2644,Z3820⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R u71 Z1163 71),(R u121 Z2106 121),Z2834⟩,⟨⟨Z519,(R Z4138 u62 62),Z519,Z519⟩,Z1389,Z2264,(R u121 Z3038 121)⟩,⟨(R u71 Z745 71),Z1603,Z2479,Z3359⟩,⟨(R u90 Z910 90),Z1868,(R u60 Z2662 60),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R u37 Z1913 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1215,Z2170,Z2889⟩,⟨⟨Z573,Z4164,Z573,Z573⟩,(R (R Z1471 u30 30) u157 157),Z2340,(R u94 Z3200 94)⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1004,Z2011,Z2780⟩,⟨⟨Z436,Z4091,Z436,Z436⟩,(R u57 Z1254 57),Z2224,(R u57 Z2925 57)⟩,⟨Z599,Z1555,Z2385,Z3260⟩,⟨(R u1 Z823 1),Z1758,(R Z2593 u122 122),Z3689⟩⟩,⟨⟨⟨Z159,(R Z4012 u22 22),Z159,Z159⟩,(R u94 Z1117 94),Z2057,Z2806⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,Z1358,(R u60 Z2240 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z713 7),Z1588,Z2434,(R Z3315 u124 124)⟩,⟨Z894,(R Z1840 u164 164),Z2648,Z3854⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4051,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1172 71),Z2126,Z2843⟩,⟨⟨Z526,Z4142,Z526,Z526⟩,Z1393,Z2276,Z3105⟩,⟨(R u71 Z751 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2485,Z3384⟩,⟨Z921,(R u37 Z1876 37),(R u60 Z2667 60),Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z971,(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,(R Z2194 u171 171),Z2906⟩,⟨Z577,(R u94 (R u90 Z1527 90) 94),Z2356,Z3225⟩,⟨Z794,Z1726,Z2560,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4000 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,Z2026,Z2786⟩,⟨⟨(R u14 Z447 14),(R Z4099 u62 62),(R u14 Z447 14),(R u14 Z447 14)⟩,(R u121 (R u90 Z1271 90) 121),Z2228,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z625 u5 5),Z1559,Z2394,Z3292⟩,⟨(R u65 Z843 65),Z1765,(R Z2615 u179 179),Z3752⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,Z1129,(R u57 Z2070 57),Z2813⟩,⟨⟨Z499,(R Z4128 u62 62),Z499,Z499⟩,(R (R Z1365 u28 28) u155 155),Z2250,(R u57 Z3010 57)⟩,⟨(R u7 Z722 7),Z1592,(R (R Z2460 u64 64) u176 176),Z3319⟩,⟨(R u90 Z901 90),Z1845,(R u60 Z2652 60),Z3899⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4055,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1187,(R (R Z2142 u58 58) u170 170),Z2856⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,Z1425,(R Z2299 u173 173),(R u57 Z3123 57)⟩,⟨(R u14 Z761 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3390⟩,⟨Z935,(R u101 Z1890 101),Z2679,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,(R u101 Z1901 101),Z2689⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1201,Z2158,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R u90 Z1434 90),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨(R u14 Z770 14),Z1657,(R u57 Z2506 57),Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z4078,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1228,Z2217,Z2911⟩,⟨Z589,(R u94 (R u90 Z1537 90) 94),Z2369,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z805 u78 78),Z1735,Z2568,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4005 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z2034,Z2794⟩,⟨⟨(R u90 Z469 90),Z4106,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1320 90) 94),(R u60 Z2233 60),(R u121 Z2939 121)⟩,⟨(R u14 Z656 14),Z1568,Z2411,Z3300⟩,⟨Z859,Z1799,Z2641,Z3811⟩⟩,⟨⟨⟨Z183,Z4042,Z183,Z183⟩,(R u7 Z1148 7),(R u121 Z2096 121),Z2829⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1385,Z2258,(R u57 Z3015 57)⟩,⟨(R u71 Z739 71),Z1600,Z2466,Z3328⟩,⟨Z906,Z1865,Z2657,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u37 Z1907 37),(R Z2698 u124 124)⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,Z1209,(R Z2167 u122 122),Z2886⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4158,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1468 u30 30) u157 157),Z2330,(R u94 Z3193 94)⟩,⟨(R u14 Z774 14),(R u37 (R u1 Z1678 1) 37),(R u121 Z2523 121),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),Z2765⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1250 57),Z2221,(R u57 Z2922 57)⟩,⟨Z596,(R u94 (R Z1550 u78 78) 94),(R Z2381 u78 78),Z3257⟩,⟨Z811,Z1753,(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨Z156,(R Z4009 u22 22),Z156,Z156⟩,(R Z1073 u69 69),Z2054,Z2798⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,(R (R u90 Z1338 90) u122 122),(R u60 Z2237 60),(R u121 Z2944 121)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1584,Z2430,Z3310⟩,⟨(R (R Z889 u22 22) u26 26),Z1818,Z2645,Z3823⟩⟩,⟨⟨⟨Z187,(R Z4048 u62 62),Z187,Z187⟩,(R u71 Z1165 71),(R u121 Z2109 121),Z2837⟩,⟨⟨Z520,Z4139,Z520,Z520⟩,Z1390,Z2267,(R u121 Z3039 121)⟩,⟨(R u71 Z746 71),Z1606,Z2482,Z3372⟩,⟨Z913,Z1869,Z2663,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 Z1932 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,Z2188,Z2892⟩,⟨⟨Z574,(R Z4167 u62 62),Z574,Z574⟩,(R (R Z1472 u30 30) u157 157),(R u14 Z2342 14),(R u94 Z3204 94)⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),Z2537,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1005,Z2022,Z2781⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,(R u121 (R u90 Z1265 90) 121),Z2225,(R u57 Z2926 57)⟩,⟨(R u14 Z602 14),Z1556,Z2388,Z3261⟩,⟨(R u1 Z827 1),Z1760,Z2594,Z3690⟩⟩,⟨⟨⟨Z160,(R Z4013 u22 22),Z160,Z160⟩,(R u94 Z1120 94),Z2060,Z2807⟩,⟨⟨Z494,Z4116,Z494,Z494⟩,(R (R Z1362 u28 28) u155 155),Z2241,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z714 7),Z1589,Z2435,(R Z3316 u124 124)⟩,⟨(R u90 Z895 90),(R Z1842 u164 164),(R u60 Z2649 60),Z3866⟩⟩,⟨⟨⟨Z285,Z4052,Z285,Z285⟩,(R u71 Z1174 71),(R (R Z2138 u58 58) u170 170),Z2847⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,(R u90 Z1421 90),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨Z754,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2486,Z3385⟩,⟨Z922,(R u37 Z1883 37),Z2674,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,Z973,(R u101 Z1939 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z365 71),Z4073,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1224,(R Z2195 u171 171),Z2907⟩,⟨Z578,(R u94 Z1530 94),Z2358,Z3227⟩,⟨Z801,Z1727,(R (R Z2562 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4001 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,Z2028,Z2788⟩,⟨⟨(R u14 Z451 14),(R Z4100 u62 62),(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 Z1274 121),(R u60 Z2229 60),(R u121 Z2935 121)⟩,⟨Z637,Z1560,Z2401,Z3293⟩,⟨(R u65 Z847 65),Z1773,(R Z2616 u179 179),Z3754⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2815⟩,⟨⟨Z500,(R Z4129 u62 62),Z500,Z500⟩,(R (R Z1366 u28 28) u155 155),Z2251,(R u57 Z3011 57)⟩,⟨(R u7 Z723 7),Z1594,(R (R Z2461 u64 64) u176 176),Z3321⟩,⟨Z902,Z1846,Z2653,Z3900⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4056,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1189,(R (R Z2143 u58 58) u170 170),Z2858⟩,⟨⟨Z540,Z4148,Z540,Z540⟩,Z1426,(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨Z764,(R u94 Z1634 94),(R u57 Z2493 57),Z3424⟩,⟨Z940,(R u101 Z1891 101),Z2680,Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480233 ok2480233)
