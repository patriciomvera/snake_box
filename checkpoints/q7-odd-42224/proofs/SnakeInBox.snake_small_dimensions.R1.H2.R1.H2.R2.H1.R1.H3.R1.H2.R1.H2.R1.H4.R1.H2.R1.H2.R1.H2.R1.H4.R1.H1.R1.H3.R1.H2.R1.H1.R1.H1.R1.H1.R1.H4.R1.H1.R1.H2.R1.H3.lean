import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109964048269376) (lf 155653) (lf 155653)) (lf 1044931881915957384) (lf 51132995510293) (lf 2089087)) (node (node (lf 10805715085) (lf 139653412798566) (lf 10805715085) (lf 10805715085)) (lf 106114751783081) (lf 53332555816989) (lf 3277079)) (node (lf 102815008792731) (lf 11732417495893935505438) (lf 15101272225) (lf 3219847)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 1237127) (lf 16107044931) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 531476438915366934) (lf 17114833121)) (node (lf 46731190509587) (lf 417811) (lf 123709890977949) (lf 3211569)) (node (lf 121506572230797) (lf 140200551833775) (lf 64878098825254) (lf 13422878792)) (node (lf 1351843) (lf 5436448837) (lf 8855513644349823500462) (lf 126455112319016))) (node (node (node (lf 110512261177481) (lf 15033172047) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 136904298930391) (lf 16711950529)) (node (lf 17044108140563) (lf 8254873627) (lf 9298167940976408625308) (lf 3227975)) (node (lf 12819112095) (lf 46734412161093) (lf 136904835670185) (lf 16912539772)) (node (lf 95119098552483) (lf 1695823) (lf 8892402629997261095088) (lf 131952938975276))) (node (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 8265118743802991411352) (lf 3350935)) (node (lf 13745371906056) (lf 8389091373) (lf 140202699612319) (lf 3195229)) (node (lf 53328528777241) (lf 963883583378350214) (lf 8389501035) (lf 131951596797976)) (node (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 16712007896) (lf 16912924796)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 414377900465750036) (lf 69826975096895)) (node (node (lf 11879587985) (lf 138555109113976) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 68725987057749) (lf 3277083)) (node (lf 119857371906203) (lf 106115691405471) (lf 1925283) (lf 10470088732)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 1957999) (lf 139648446742556))) (node (node (node (lf 13745036271621) (lf 13893173320) (lf 13745036271621) (lf 13745036271621)) (lf 130304007577741) (lf 119311441649815) (lf 17114800321)) (node (lf 46731190542357) (lf 417813) (lf 139103322218709) (lf 3244349)) (node (lf 990879889489084564) (lf 1581121) (lf 128108608413863) (lf 14227767303)) (node (lf 1351717) (lf 6241755205) (lf 62129856946225) (lf 139649252048936))) (node (node (node (lf 1155085) (lf 16107044943) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 136903762043033) (lf 1144052860462039232)) (node (lf 10256524826167014998022) (lf 12752216234) (lf 53332690034719) (lf 3244363)) (node (lf 14966579355) (lf 5704884293) (lf 1117024664621220008) (lf 92369177608216)) (node (lf 25841275035683) (lf 909391) (lf 1007699) (lf 12483739706))) (node (node (node (lf 1695919) (lf 131955757547606) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 6241869907) (lf 3260681)) (node (lf 119307280507029) (lf 8389140525) (lf 1843297) (lf 3244383)) (node (lf 53328528744465) (lf 44535120453701) (lf 7584194605) (lf 92369446043676)) (node (lf 22542605918217) (lf 123709085524113) (lf 8389615675) (lf 109963645616186)))) (node (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 990910679573102740) (lf 572024230804963390)) (node (lf 1812111379) (lf 132503030833297) (lf 68725987057693) (lf 3277089)) (node (lf 2214830101) (lf 140200686117047) (lf 884772) (lf 11543830572)) (node (lf 123708011454617) (lf 1695949) (lf 69826572574767) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 1062944631225090188) (lf 118761685827734) (lf 16980582641)) (node (lf 5704491029) (lf 104465886920854) (lf 139103322218653) (lf 3244351)) (node (lf 1302559) (lf 35738289045536) (lf 132506789404873) (lf 15033171975)) (node (lf 303139) (lf 15906513101) (lf 62129789829168) (lf 11543273516))) (node (node (node (lf 139271) (lf 16913129596) (lf 139271) (lf 139271)) (lf 16040452267) (lf 136903762026697) (lf 3162371)) (node (lf 118209782161559) (lf 104466155389082) (lf 69825364451415) (lf 3178833)) (node (lf 8191210140627843104918) (lf 13691846853) (lf 549499634927362090) (lf 105563317338136)) (node (lf 10847144907794593103878) (lf 1958095) (lf 8523817079) (lf 1491023))) (node (node (node (lf 5435957261) (lf 126458870415456) (lf 5435957261) (lf 5435957261)) (lf 62125695639569) (lf 4501428942933745877018) (lf 3162383)) (node (lf 972865490711134356) (lf 1024029) (lf 53332555735073) (lf 3178861)) (node (lf 87046200935750735069642768) (lf 43985364631620) (lf 8389500973) (lf 105563585773596)) (node (lf 22542538801160) (lf 6107603027) (lf 8255266875) (lf 117660227125306)))) (node (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 1761367) (lf 17114587327)) (node (lf 1220629) (lf 132504104607889) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 88521223397517) (lf 105015911309471) (lf 7248314404) (lf 12483354682)) (node (lf 2617548835) (lf 1925327) (lf 140203907735783) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 139651399532616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 119311441764553) (lf 16980517057)) (node (lf 116558702772373) (lf 104465886920854) (lf 139103053652125) (lf 3178821)) (node (lf 4228112407) (lf 565315) (lf 128108608430249) (lf 16107044871)) (node (lf 335909) (lf 15906611405) (lf 16175177961) (lf 116559775957036))) (node (node (node (lf 385031) (lf 123159530176596) (lf 385031) (lf 385031)) (lf 8781505959783715651750) (lf 123709622395033) (lf 3252619)) (node (lf 1253401) (lf 8389140539) (lf 123710025195735) (lf 3227987)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 1925291) (lf 116558433779736)) (node (lf 127005875314855) (lf 53331750395921) (lf 8523800663) (lf 15033876576))) (node (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 122060556427418) (lf 3293455)) (node (lf 1269787) (lf 69823350956079) (lf 53332488618016) (lf 3285391)) (node (lf 123705863954589) (lf 110514274869385) (lf 132507057873069) (lf 13892812828)) (node (lf 792726454291169416) (lf 102157552558725185994768402) (lf 8389501021) (lf 136351925076026))))) (node (node (node (node (node (lf 286725) (lf 12885549120) (lf 286725) (lf 286725)) (lf 1044931881915941000) (lf 50583239802948) (lf 69827243663455)) (node (node (lf 10805715081) (lf 136355548954736) (lf 10805715081) (lf 10805715081)) (lf 132503030849705) (lf 68725718605909) (lf 3326231)) (node (lf 120407194837147) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 10200743943)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 139104127393965) (lf 131951865233436))) (node (node (node (lf 1368199) (lf 16643981379) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 531472590289027094) (lf 17114833089)) (node (lf 5704425491) (lf 3959840803) (lf 139103053766869) (lf 3244337)) (node (lf 121506840682645) (lf 140200551833759) (lf 531485236082032678) (lf 1695751)) (node (lf 11476983971) (lf 6241787981) (lf 9372026984762365821102) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 15034081376) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 123709622509721) (lf 16175079617)) (node (lf 47830433718291) (lf 4501284809600976371738) (lf 1826911) (lf 3342663)) (node (lf 14966595743) (lf 5167980613) (lf 1117024664621465800) (lf 17046683655)) (node (lf 11275640994) (lf 663631) (lf 1007735) (lf 136350985551916))) (node (node (node (lf 1695889) (lf 139652204838996) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 9150593986187708924056) (lf 3178761)) (node (lf 17593863946248) (lf 532525) (lf 8265145767599913156766) (lf 3244381)) (node (lf 53328528777233) (lf 1035941177416278150) (lf 7315742765) (lf 136349643374616)) (node (lf 8486322024707295297670) (lf 101553901283135817486237712) (lf 8523849851) (lf 17047142526)))) (node (node (node (node (lf 1327238) (lf 123158187999296) (lf 1327238) (lf 1327238)) (lf 102816082665643) (lf 50583239688212) (lf 69826438225983)) (node (node (lf 14027202705) (lf 139654620758136) (lf 14027202705) (lf 14027202705)) (lf 132503030833321) (lf 53332555767837) (lf 3178785)) (node (lf 119859250970779) (lf 140200686117051) (lf 15705358498) (lf 11274616839)) (node (lf 123708011454621) (lf 745549) (lf 62129856929895) (lf 94569274638376))) (node (node (node (lf 22541129293829) (lf 116561655005256) (lf 22541129293829) (lf 22541129293829)) (lf 792728653582860428) (lf 122060287959238) (lf 17114734817)) (node (lf 1677893637) (lf 303125) (lf 123709890928797) (lf 3309885)) (node (lf 990879889489084556) (lf 4362592305) (lf 16040911015) (lf 14228185172)) (node (lf 2751766563) (lf 7315497029) (lf 62129856716849) (lf 12215222316))) (node (node (node (lf 9887797121270329483268) (lf 16107823216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 123709622493385) (lf 1144052859925168320)) (node (lf 10256777031044682629126) (lf 12752216218) (lf 69825498701911) (lf 3260747)) (node (lf 12819095703) (lf 5704818693) (lf 1925227) (lf 94568200896536)) (node (lf 56627600613411) (lf 1712335) (lf 1007667) (lf 12886392896))) (node (node (node (lf 927837191354318982) (lf 136353804124246) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 8255152219) (lf 3326217)) (node (lf 119307280507017) (lf 8389140509) (lf 53332690051153) (lf 3277151)) (node (lf 53330676293657) (lf 40136939708425) (lf 68727060930637) (lf 94568469331996)) (node (lf 26940786663433) (lf 132505178546321) (lf 8523833451) (lf 12482895930)))) (node (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (lf 129205167055019) (lf 120960776315028) (lf 572024230268092478)) (node (lf 3422740499) (lf 106114751733905) (lf 68725718556749) (lf 3326241)) (node (lf 6241394717) (lf 140200686117039) (lf 7248314404) (lf 1490951)) (node (lf 123708011454609) (lf 1794253) (lf 69826438324327) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693858444) (lf 999917878962077846) (lf 16980582625)) (node (lf 5704425477) (lf 12752183462) (lf 139103053717709) (lf 3277119)) (node (lf 2214846487) (lf 12953575601) (lf 132506789404841) (lf 15033491552)) (node (lf 3020234789) (lf 14832738501) (lf 62129789599792) (lf 109962706092076))) (node (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 12819226791) (lf 119311307448473) (lf 3187075)) (node (lf 118209782210711) (lf 532539) (lf 69825364418591) (lf 3211601)) (node (lf 1318945) (lf 14228750533) (lf 1941739) (lf 10201096216)) (node (lf 100616656707747) (lf 1712209) (lf 8121147495) (lf 1695926))) (node (node (node (lf 2214731785) (lf 131956428636256) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 14967087323) (lf 3211535)) (node (lf 972861642219094152) (lf 11658900736126495326236) (lf 53332622934096) (lf 3195245)) (node (lf 87046201075363972919820304) (lf 40136872591368) (lf 7315497005) (lf 10469531676)) (node (lf 26391030841352) (lf 5704933395) (lf 8255135803) (lf 123157785346106)))) (node (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 1417261) (lf 52232641470487) (lf 140203706269886)) (node (lf 15944596496403) (lf 8855301943827497320592) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 121506840682651) (lf 140200551866551) (lf 1892455) (lf 12885426183)) (node (lf 225203073663139875) (lf 1925339) (lf 140203773485287) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 14228774996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 136903762043093) (lf 16980385985)) (node (lf 14228324501) (lf 104465886920854) (lf 9298167940976811344076) (lf 3195205)) (node (lf 6375596055) (lf 581699) (lf 136905372803273) (lf 16107233392)) (node (lf 2751766533) (lf 14832738445) (lf 16175177937) (lf 117659287601196))) (node (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 1450033) (lf 136904298930329) (lf 3285391)) (node (lf 13745439023113) (lf 483373) (lf 140202833862871) (lf 3277139)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 1941613) (lf 117657945423896)) (node (lf 100617059360931) (lf 62128917192777) (lf 7986798679) (lf 15436529766))) (node (node (node (lf 5436088337) (lf 131956831289446) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 1810525) (lf 3326223)) (node (lf 10404224882845128286226) (lf 69823350956063) (lf 15101321437) (lf 3342703)) (node (lf 106113677910169) (lf 128106595147913) (lf 139104127639725) (lf 116558702215196)) (node (lf 1044931881915957412) (lf 1744981) (lf 68727664902236) (lf 138550948364346))))) (node (node (node (node (node (lf 286739) (lf 13893107776) (lf 286739) (lf 286739)) (lf 1400875) (lf 50583239802900) (lf 69827243663423)) (node (node (lf 11879456905) (lf 138554572243056) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 51133398294557) (lf 3195163)) (node (lf 120409073885339) (lf 106115691405495) (lf 1925351) (lf 10201653272)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 1135039063399416012) (lf 136349911810076))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 95119232770189) (lf 531476438915268630) (lf 17114800369)) (node (lf 15944596496389) (lf 3959840787) (lf 121510733455517) (lf 3309873)) (node (lf 121506572181645) (lf 9371810785588751483038) (lf 15638257863) (lf 1105999)) (node (lf 1368227) (lf 7315529805) (lf 1974385) (lf 136350717116456))) (node (node (node (lf 900803498022609030) (lf 15435874383) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702699) (lf 136903762043081) (lf 1144052860462170336)) (node (lf 47830836387863) (lf 105015911211163) (lf 53332690034775) (lf 3162443)) (node (lf 10671579287) (lf 5704851525) (lf 1117024664621465768) (lf 17046757502)) (node (lf 11544076450) (lf 647239) (lf 974931) (lf 138550008840236))) (node (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 1794139) (lf 3211529)) (node (lf 17593863929864) (lf 532509) (lf 9371954918371161129118) (lf 3277149)) (node (lf 53330676293661) (lf 1035945575865442438) (lf 8389533805) (lf 138548666662936)) (node (lf 1384489) (lf 132505178579145) (lf 8389615723) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 126456722931776) (lf 872488965) (lf 872488965)) (lf 102815948431523) (lf 121510599237781) (lf 572024230805094494)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 68725987057741) (lf 3211553)) (node (lf 1286173) (lf 106115691372719) (lf 7315431461) (lf 11275395112)) (node (lf 106113677861009) (lf 876635) (lf 69826572574827) (lf 12215189544))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693907620) (lf 999917878962077846) (lf 17114734785)) (node (lf 46730922074117) (lf 3355738132) (lf 139103322218701) (lf 3326269)) (node (lf 990878240020267148) (lf 4362592289) (lf 1071984270166769830) (lf 14362001415)) (node (lf 2751766563) (lf 7315628109) (lf 62129722499121) (lf 102266124582956))) (node (node (node (lf 95118293082253) (lf 16644694136) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 136904298930389) (lf 1144050660901912768)) (node (lf 100615985504407) (lf 104466155389082) (lf 53332690001951) (lf 3293515)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 7449976939) (lf 12215058456)) (node (lf 56628003282983) (lf 1695943) (lf 679987) (lf 1491011))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 8255168603) (lf 3178765)) (node (lf 720660063086346376) (lf 368669) (lf 53332690051105) (lf 3318163)) (node (lf 53330676293649) (lf 44535120453641) (lf 68727060930605) (lf 12215091228)) (node (lf 26940786647049) (lf 8855446076609906966728) (lf 8523833435) (lf 13893058618)))) (node (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 129205167022243) (lf 118761551593620) (lf 572022031244836926)) (node (lf 5570224147) (lf 132504104607913) (lf 68725718556701) (lf 3211559)) (node (lf 6241361941) (lf 140200686117023) (lf 557092) (lf 1491079)) (node (lf 8265006124671624741008) (lf 1925325) (lf 69826438291503) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 122060220711062) (lf 16980582593)) (node (lf 117108525703317) (lf 12752183446) (lf 121510330736797) (lf 3326271)) (node (lf 4228128799) (lf 12953575585) (lf 136904835915977) (lf 15435874311)) (node (lf 3020234789) (lf 15906480325) (lf 62129655382064) (lf 11543371820))) (node (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 16040452263) (lf 136903762026649) (lf 3195139)) (node (lf 819742003801809030) (lf 4362559533) (lf 105784551419033653416149022) (lf 3244369)) (node (lf 53328528793629) (lf 1630279) (lf 15906726059) (lf 109961363914776)) (node (lf 127004935774371) (lf 53331750395977) (lf 8121147479) (lf 14228570196))) (node (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (lf 91880723694654925561987088) (lf 14832853147) (lf 3244303)) (node (lf 972865490711134344) (lf 1564735) (lf 53332622934048) (lf 3309933)) (node (lf 88521357631641) (lf 43985364631560) (lf 110016824881924623630434348) (lf 109961632350236)) (node (lf 26391030824968) (lf 6107619411) (lf 2072701) (lf 126456320278586)))) (node (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 3288703013) (lf 47834326425623) (lf 17114833145)) (node (lf 1677893651) (lf 483379) (lf 123709890978005) (lf 3309867)) (node (lf 86322065875085) (lf 140200551866543) (lf 64878568857670) (lf 12886007872)) (node (lf 11208532131) (lf 128657491869900) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 92919001391241) (lf 14362001487) (lf 92919001391241) (lf 92919001391241)) (lf 4228243499) (lf 119311441764505) (lf 16712081633)) (node (lf 14228357269) (lf 1531963) (lf 9298167940976811344028) (lf 3227973)) (node (lf 6375858207) (lf 680003) (lf 136905372803241) (lf 16644104312)) (node (lf 368677) (lf 15906480269) (lf 16175177905) (lf 123156845821996))) (node (node (node (lf 9961593105864873607174) (lf 131955623329876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 136903761928345) (lf 3293443)) (node (lf 18143619751945) (lf 483357) (lf 140202833862815) (lf 3342675)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 7584194667) (lf 123155503644696)) (node (lf 127005875298467) (lf 53331750363153) (lf 2039929) (lf 16107618416))) (node (node (node (lf 5436219409) (lf 136354877866086) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 53332555817045) (lf 3211543)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 15101321377) (lf 3252619)) (node (lf 123705863954585) (lf 128107668906121) (lf 139104396091597) (lf 117658213859356)) (node (lf 8560081976655523119240) (lf 51132995625029) (lf 16980484317) (lf 139650460008506))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 46734747664404) (lf 69827243532351)) (node (node (lf 14026940553) (lf 139654083887216) (lf 14026940553) (lf 14026940553)) (lf 106114751766697) (lf 53332555767885) (lf 3244315)) (node (lf 120409073901723) (lf 106115691405487) (lf 1892515) (lf 10469212167)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 122610110881943) (lf 17114800353)) (node (lf 1946361877) (lf 417829) (lf 139103053766813) (lf 3326257)) (node (lf 720662262378037388) (lf 9371810785588483047582) (lf 15638257831) (lf 1695879)) (node (lf 1400995) (lf 5436448781) (lf 62129856946257) (lf 138549740404776))) (node (node (node (lf 900812294115631238) (lf 15436734566) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702695) (lf 119311441666201) (lf 1144052860462170304)) (node (lf 47830836371475) (lf 104466155389082) (lf 69825498701915) (lf 3195211)) (node (lf 12819095707) (lf 4899512325) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 1368103) (lf 778319) (lf 974899) (lf 139649520484396))) (node (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 6376104027) (lf 3227913)) (node (lf 84122774184073) (lf 1024065) (lf 9371954918370892693662) (lf 3211615)) (node (lf 35736342700049) (lf 1646665) (lf 7584194637) (lf 139648178307096)) (node (lf 26940786663461) (lf 132506252353737) (lf 8389615707) (lf 12482797626)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 120960776315076) (lf 572024230805094462)) (node (lf 1543675923) (lf 132504104607917) (lf 53332555702301) (lf 3244321)) (node (lf 18143888236565) (lf 106115691372703) (lf 884804) (lf 11543085063)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 69826572574823) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 123158724870216) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907596) (lf 122060287959190) (lf 17114603713)) (node (lf 5704458261) (lf 105015642742935) (lf 123709890863261) (lf 3211583)) (node (lf 990879889489035404) (lf 4362477601) (lf 136905372803303) (lf 14362402902)) (node (lf 3020202019) (lf 14027432133) (lf 62129789829200) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 16912449615) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 123709622493337) (lf 1135043461647171776)) (node (lf 118208171548823) (lf 12550750362) (lf 69825498701855) (lf 3342667)) (node (lf 14966841503) (lf 117111747322053) (lf 8255299691) (lf 102264782405656)) (node (lf 10846892702916925472774) (lf 1827023) (lf 67078128812082) (lf 13423263816))) (node (node (node (lf 1140957193) (lf 139652339056726) (lf 1140957193) (lf 1140957193)) (lf 62126769446953) (lf 6376087579) (lf 3244301)) (node (lf 7969714099905612644488) (lf 1024045) (lf 53332689952801) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 44535120437257) (lf 8389501005) (lf 102265050841116)) (node (lf 26391030841380) (lf 5839167571) (lf 8523833403) (lf 116560715481146)))) (node (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 120960574849172) (lf 17114718399)) (node (lf 3025491222364862709779) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 3394345040695296950284) (lf 105015911309487) (lf 7248314404) (lf 12482723847)) (node (lf 1335331) (lf 1794255) (lf 110620845065368920025317422) (lf 11274936360))) (node (node (node (lf 79790579942186610048679940) (lf 138551887888456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 123709622509781) (lf 16980517089)) (node (lf 10470228117) (lf 12282282134) (lf 139103053717661) (lf 3350935)) (node (lf 6375612447) (lf 106115624206496) (lf 136904835915945) (lf 15436144742)) (node (lf 2751766533) (lf 13758931085) (lf 16175194289) (lf 13892943916))) (node (node (node (lf 253959) (lf 117661971955796) (lf 253959) (lf 253959)) (lf 16040583343) (lf 136904298930377) (lf 3227907)) (node (lf 963857191877664902) (lf 4362559517) (lf 105785658223678075989245982) (lf 3342673)) (node (lf 35736342749209) (lf 56630687899719) (lf 16040943787) (lf 13892780056)) (node (lf 100617059377319) (lf 62128917192781) (lf 8523800679) (lf 14362787926))) (node (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 91882494582086001678942224) (lf 14967070875) (lf 3260687)) (node (lf 972865490711117960) (lf 69823350956091) (lf 53332622835744) (lf 3211631)) (node (lf 106113677910173) (lf 43985364615176) (lf 139104396091627) (lf 10469629980)) (node (lf 128104447402121) (lf 5839151123) (lf 8389615709) (lf 131953878499386)))) (node (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 531476438915366982) (lf 17114833137)) (node (lf 46730922074131) (lf 417827) (lf 139103322218715) (lf 3178801)) (node (lf 121506572230805) (lf 140200551866527) (lf 64878568857638) (lf 13422362631)) (node (lf 11476967587) (lf 1679437) (lf 9372026984762366017742) (lf 123156577386536))) (node (node (node (lf 110511187435657) (lf 14362992726) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 123709622509769) (lf 16712081601)) (node (lf 1237015) (lf 8254873643) (lf 9298154428528259072156) (lf 3211591)) (node (lf 10805829783) (lf 1613893) (lf 132506789159081) (lf 16912449543)) (node (lf 303109) (lf 8707854109071898083468) (lf 16175145137) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 136353669906516) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 9150593986187843240136) (lf 3326211)) (node (lf 17593863946260) (lf 1024059) (lf 140202699612375) (lf 3178845)) (node (lf 35736342732825) (lf 127008023060679) (lf 68727060930667) (lf 126454038577176)) (node (lf 127005875364007) (lf 62128917192721) (lf 16712016089) (lf 16644489336))) (node (node (node (lf 9731940489) (lf 138553901154406) (lf 9731940489) (lf 9731940489)) (lf 132503030849709) (lf 68725987057755) (lf 3227927)) (node (lf 10404369013426501148690) (lf 69823216705567) (lf 15101305049) (lf 3187075)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 139104396091565) (lf 123155772080156)) (node (lf 1044928033423917192) (lf 46734814781461) (lf 16980476124) (lf 12885450816))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1724545c2331513156c2fd4a878e2a29e2542c28f030e22a2541c5d10fc52a062fa83fb14ff294c19b4a7d897a255408f8915922a002a4aaca7512aa29ee1dc84ba94f30c2453bc2df0f91255653984bd14ea12ec1dd812712aa08ba53ac475059529ce1c88397097529c62ea87d694df1fcc3fe84cb0fe122a61f588a894db1c24184876e94d70bc43b54a6991721dba4a5c021003e1c244a5870494cf0bc43b64a6583721442531c7e514c3083c1644a5f83720ab252ec2f10ee1296e09082ce87ff0ffc28a4a5987a20f342964a578e6e002a52ac04114920aca529c183032212f2528c0bd01ed293e239842a935317444d44a4d817e1082525c0bf05712926187830d00d5291e01180250a59291645c8768948702c44e848f9852623e2520c90d05650c8e190832300d528fe06880f4947b00f4046489b872a226a51dc1bd0a2128e62e4840288470fbc2114a37856a28d6010800a89830f6c2da44bd89820e4c25e4a338566075c518c06b145f033415a4a2d83b20ae2515c0d11453076415b4a278e3201aa512c0bf1447130c2174a21868a145250fc1c1041a08aa50ec297143701041004a1987ea131420f4a178bc6184250ac04d030204ba328c6ff0ca2001a35ec6fd0d79284e05780b102dd199e37e8666942311742a080430711283e1558510941b12dc20b4a0b85ce2052367c6cf071d282629d864a940f06e40fa4a05838e0aea501c2e30f8d280621c892893ff0b4c3fe49fd894611e24fdc3dd06e9241615b82b504a624124fcc0af01c927de47f89f5817e037a1c2c043070927ce244840493cf009c4f349f18b9210124f7c3450a1d27b615689eb8b9a10124f4c4c30869279e0e381f293cb074c46849e382020b1a4f0c3570a41277e146827d00d5226613a889900b927760b084f88ce719cc02e49db86ae14724ecc1490215275e027823093ab160c4cd49d383b20aca4e8c3ef0809273e05489ac939b18cc43c49cb87b60dda4e4c3db09f11b26364838e938f09bc4e2c03503e9270e1f784029383034421849bf868a14624dec02703e926ee0b580de937302c44dbc48b136126d62b4851093670d1447749b1868a102a4d7c2f5056526b60b089ab806a03924d4c5d31101269e06882b4934b06a415649a3815e101a4d0c3bd025d267e0e982b28d971b9432dc38f0cb61b2a4cec1c70a41266e0278232933305140854997806a03824cac20f046122de0be88b693270f6c1ba499181a20ada4c7c4a3082d263618282ca93170ee42aa839c931311d4084498780ba0c0c359c6770df21aca4c2c0cd00d5260e141806a93031c2414cc50700150a1614c828500d525fe2be839c92fb034421746c586be10aa329c6530d8a0e3a4bdc58f0996170a4bcc7010ca925de13983df0b6925d616584770c3525ce03a8073066125c60a4847709c918561f784208c27175c28f45c38c2a170c309496f8b8e172c308496d83060614405425584aa092c1004953850e254a4a5c459129525ae10682c892d32564035896782020c641654959841625624aac20b12a925962c785ae92c70a7415649618ab617fa4afc35f086925761638177041601aa4adc6c7071d256618b82c892af0b543fd4955820201aa4a9c1c103f1254608082ce929f0834167494d816a24a24a5c18501dd2526218872e928f0c6415a46618cc21b3a184c307061125162658610928722bc164424f85960b3c0a0824e928309ec035421184220b22459c8b300d50c7618e82c8927f075c49ec317056124ee31a883692730bd415a493785c60b4c3d6493586260c540354933840206741014931860a0ad2497c2e70ec924b618d82b492570b8c17387c4925312dc20949278a120e72492c2f50595248e1738888849f093c035492185c61f0a48fc6350f4d24762e985d50f420d7c3ce491b834a002a48cc28b0405245e2838542922b0834168491386be10c2488c3110569235e10088d70405243e22885e0921b074c0054309861201aa485c023001523fe0eb88fe9213074c1584907849224160a0806a9207002c480c1d3056d23fe18682b091fb02f407648fb8502075c10048f9850201aa47bc00f002214520e2c203040206740e248f588ba23ce2a085e091e311742f04353870e0e141d7835291df0fbc20348e78e3a239c3d746858e021a1239dc73b001523b639e800a91d723ac143828b101d23ae3d782950f8123a6388800a91cf070400548e58916102a471c72b107601aa470c71d0015237e38c800a91bb188440548db88ba111c43548d9829204221d9c3b306a1235e0ce800a91ab01741c7867311a71c0436348d185660adc0a580d6919f0cfc20a48cd8956104a465c4a90825232622a85e0918f122c0b284f4918b069c00548c385ea149c15948c1820a11e245fc58f0b6122f626584f4917712dc2ff48b9895e12841ce48b7831e01aa45ac05d007619c437f86629167040416548b1845622be106800a915b013411948ab8d8619ee02e86610cf522a6026808c83c7068c0f148a7867e101a452c3ef0b9d067e119822f033e0862451c00700ba195438086729143001c32cc6590cad227e003838f0cae227637e86c891370e6c25f465f800e198432f48998ce21bfc34f4897858a08ba44ac18902f201aa299c53303b20802449c3450805224625384b90739223e1eb848f09f1) (ReplayFast.packedGroup 6 0x297438e8805030225a2349ca5d0e3a250c3e5871d100a019418b831900d601343498a9f02491b1e05d812e84ff0a4413f806a8d27013454246598e3a068400544bf844e0b2225ec03f1151091e07e80070cb21a1a10ac3e90a0505461c785970d8e1c0437b412582560b14115406585de1a4c03287af14d61edc388812505be1eb410a812502a20fec2fa82df0f5a29d415982c90976091c0d18395042d054609287b70e2212f43a580af097e05443c544ff898610aa25fc33702a6061c0bb89f700d512f60928a80842b22e416482150015054623d8ab10e95049618288b280cb1a4c032812502a22a6a1cfc0d3056905462fa83fb097a13fc13e828d02a20a3c1438a2714ea12fc1cf889b0c5e2a6244dc2f10bea0fec548889b097a11ec38387730eee1e0c5228747015e2acc539415187f617d427f827d14a60a345138a9102a228c21ddc3b9077608ba27fca9b11fa13fc2fa83fb08f629d425f83b9077608cc0d48aa505e21d1a47ec5f507f6294c19b84ff860a2a6a0a8c021003e23f2092c06514b9046e38e8a4080cb1a4c08d891505be11ec0c58125051e0a1c12d806510961e640a8862f14c5054640b8723078211ec31784ff10aa29cc2b5855f02a229f2216c0d10859054604c82ab137a03da032c18b024a0a3c143827d051a289c4c5810d0c5e13fc27d8a6900ca054454a874f015e2662534caa700d505460668151023e03c2513c305061e0b7c3f68a26824b062c092833694c70f043918817109621543ab8799015e294655a8a72933311ec3f387170fd61ff43c78a690a9629cc2b58a7c931729443fb412585be0c14250847b0fda1c64524804d024a1d3c05789ed035208cc4c5822a824b0c143f68719149201340c584a109fe0494093899901e1245608d88051172298c48a82490d2611ec53c8291101e2a8c18d8a8d102929e638e88050d2601ac18c8aa2922b046c40288b9122a298e16f8a62922b046c349847b122a156c539881506362a8a539c5e30bf524564028a791545046e3498915023629fc547828d04fa0a1c2fa83fb14e611ec0358a49158228bc55c4ac1851a17d41fd8a7312d12afe0dc874894ff24543498a7f151f2aec5474abd86220ae255dc02300420c1415d4ab9956e0b7c3f94ab7955602bc16f87e70e2e1fac3c789f30b9217ec55ac56b1567157c53e4aab85be1d3a08dc9150d26046c5478a7f051e2ab2547c2df0e3129fe3498915023617d41fd8a73151e2aac16f878f14fe11ec3a78ab1815e2abe0dc89ec955b0b7c3fb4aab87f617d419b815314a6061c0bb806b11fe02fc16f874f155302bc06f4a8f8bea0fec5398a8f1491046e182811b154f008401182b0954b02bc4f6411b8bea0fec539811b051a25a208dc5f507f60c1408d8336922b24542fa85dd0c91245638e8693122a2a8e16f87e4922b0c6c4a1469385de1a4c3d548b385be1eb2349c69311661f2c3e78a7714ce1f4c38a89150fa622e41078a5b14f208ac2ad81a9137d2a861158a9f8ab62a760d4851095130c2c1644a7d93da10140db81ab07e60fc444f4a7b89a6134446a4915851a09f40358309122929e645c820f14b608ba4a4c3ff08051a4e17789490f55198626185890c35048e1c786610d25046e0c38123023525264a48a768d171a2c02e495d89e60da420f49498f96252438a85f507f60a3413e84bd14e6257453c494991661f2c1fd85dd14fa118c53d8021004a1ccc38280af13e60fbc4a44a7b8bea0fec25e812512ba29ec08d4a7d8f961c542fa83fb097a294c4ae8a7d14ea013425d83b9150b002c106822e92bb17d41fd8a73151e0c2249ac05d02de1a2e33886ff0d1522be457822c91670bbc23d87cb12ba22cc49a8a890f822a143a54a8988f62a241788747150a1e0a544c47b0e2a1f4c3a688b9015e0b7c3e489ed15122a56146827d00d60c2408082cd041e22e2544c20f080a06a411685c915112a1e2c787f4950b02bc4a5c4050b922a1249ac7ab14ce11ec4ae894b126a29da4a5c84b0c5e2a5249ac93504fa0a3419980d914f204344a54935926a2a1a54dc2f105be1dba543c95d0c5e2a1a54cc2f10f112a1e23d82f10f062a343c44935926a2a1a4a5c94b1172047c10782cc950f18bc4ae8a86952f0b7c3f64a8788f60b7c5434935926a18bc4ae847b14a2212c54aca8d10a929b62c7851e94a3298445c493592ba24d2219c35f086524d62fa83fb14a20b7c1788935152229b249ac2f101b224d4092894a95230e441cb84be926b11ec16f85f507f629443e9893506122a1e3fb8a8d0ff9294622c8a5307d200fc046804d14a122ce17787cb11661eaa4aac0af080922ce5438a9105be17d41fd84bd14e6255413e871511661f22549c6530d7125565438a910e2a2552548c5f507f612f41468a7a950f17d41fd8a73150e2a3e2fa83fb097a01840c3828d009a0494093847509760e541dc8897033d2a362f18a858aca17ea53cc06b122b040448a46b38d66017233bc6f90ced25761fd85f50c8612f43d5828f150a007c53c895d14f7061c19b4a798c861eac542801f0bea0fec5398a790c861eac2fa83fb097a0a3c0c3804d14ee0494093847514f6225a542c6430bea0fec53984bd150a2a1c38a895d851e25562fa83fb097a0b7c09287c9023712f4539895502362572092c47b013204944f684050352)) (q (ReplayFast.packedGroup 6 0xa8c58a4b178bde133c5794b15835a2c4e1ff85ce952b16d42d883d715292c462f782fd0b22183a584cafd0a2a0d2436d4a9d953a1e9c58487a4961f1e641ce4b0996121e3a586c5670d912c2e17b8610961318d41698790960f06fc28a4a9d953a2bd2582c1c705652c0e169881295eb1fec3b28adb10c12a7654e8af50ff12bc657883e29603163c2eb860c95ff13dc2d585c295fb15742884afb87e211f42024af98b6613bc2e14af78b1a15742d84af590be2b6c3b14af385fe1842578c6830dad2bbe2bf85fe95bf141c4764a9d953a2b7a576c2d30fdd2b7e3f78adf0eb12a4e549834c95bf18d4319861d0c62201c42c886310ba05ac17b8a30953b2b7c54e4aeb817e0ada214c429056d2ba6402839c95cf0b4c3fb4ae58032005c0704adf8c6a18c456f87f705a6203a56fc63515be2b6c3f24ac9959210c2571c1c714952b6e14e8ada944b289406f4adf8c3a18cc05782d30e2e1f9c3f587f30ffa05ac13781b9140e00b40178adf15c3241c1564adf86622b7617c82fb0cb92b6e0578a5e8da30f8c32986d095b317bc17b894495af02fc0704ad585660adc0a580d695a705ac0af877e95a31f4c1ce4acf82d60cc2566c3db0b652b2e0ee88de9593034c272842a958f02a42458404958b0f6c1a283769587094c0f04ac18bde251255cc9610a212ade2f78a8a956b11142f04ab38bae163c2f782f70c1d2ac619f8514953b2a743a74a9f88fa121c3674a9d8c6a0b4c3a84a9987ba0f545404a958b1a1b6a548c33f06aa0dc24a2c5d912892a3e22285350bc12a2e2eb858f0c1d2a160dc8a209503131c26788d494ff00bc53ec16901c929e601681f092ff1edc4bf87c094d70fcc2024a698c6a187440a4a6785a61fea531c87f14bb141c3924a2394461842529c75f14a3141c3824a4587ae2352104c0070d3a0822520c16b146309bc1984a2f85aa1eea512ca2509e9264e01a899288df11bc1234a278c6a2876319880a836b06d428849e384ce16d24dec3c511560d724dac1b51369266613485b4932b2074420873111451bbe33d86ee93170a2413d8a6892f307040e982b70566033418b806b007a0a240fc4971860a0cdc51789de92b70a1c19b43eb807e0fac0464915820a2632483c29f05422282083c107131923f608083190599234e18d82c884fb09f414688b49173131c265865b0cea173a45ac30913c601aa459c1b90ed122c61068708915f082c10686b700d522a6117857907391cbe10688e08e571ccc00547258e82002a382c70500151c8638a800a8e131cac00547018e5e002a37fc70900151bf63a2800a8df31c3400546f38e42002a376c72707391b86392800a8dbb009400541e38046078a1b2c3cd06c90d861e6836086c70f341b146b78e4e002a1aec3c506b90d6e1e2835a86b30f141ac435d86760d721adc33b06b50d6619d83588d6b1adc35a46ad8d6e1ab2353c6b70d4d1a6e35b869a8d071adc341466b8d6e19aa1c7c6ed071d0176376805c800f1bb400346698df219a21fcc6fd07f11a5e37e86968cff1bf433f46c18dfa1b0236dc70112b516ee38085ba8db31c0437946cd8e021b8235dc7010d7519c637f867087f31b641fc46798dba0fe233ac6db07f10e3e366838e80bb19e402e46718ce2017232ec67500b9001e32e800682a30f240a8489d802e22d244dc53f143922562bd899483a3006c0e841cf8036073a064c01901910fe619e83f887c70f0c1f145978792165a26bc3c709ad13561e384d4869b0ce41a6403b802e00ea01cc017007100de00b803686bb00741ae435b803a0d6a1acc01d06b10f861e183e08197006406547118636186a023c01f008d011600f804487db0f2c1f640d78042035a06ac02101a9078e12681e283c3008c0f045a187a21682272c3cf09c9167e1e8859e8b470f442d144e3879e138a273c3cf09cd195e08f89888b0b0f3c4b8419f89122ada0a0c2df0fce1fac52885e30bf216142d84125824a2a6c0a0819e870b0d7c1c245858b1a195c44e85848cef19dc02e4693800e25e433e419f94ce04960cf8a97024a05060a08305066d067e092814107f601940cf8693066d1b1e30785b104c21b1a2c2c4830b09195e32b82ad036e06ac00386f787e6173a363c60d0b6204f413886b38d660c02349c6f7149104963e981248cab13541c788d30dcd16ee32a8006833f05040cf87d3066e0c1454b458589260e3a163c34506e5067e0a080650bea049419b8305061a0c3c524804d0256042c1c9839b033e0b1c3218584858f0504092833714920134186830500ca04ac187810b0736067c2ad83110bba17d432285bb097a28f416f82c6824b29dc0928942897f12242fd41258282019409242c78f1e1fa40dc89be824b29dc184804d0256225c2ad804d153a0492112c48913d90226044890682832a8c38e8943154605043e5871d100a17742fa831b063209fc323414195460bc43b882250f961c7440281410912202c0c4896882831a4c3a881410e3a2a940d488af097e22c20a0caa3044a0504349875105e21dc43e5871d100a0c6c18b881500d622542f180811016122455281a915150896349871d100a01941fd82f10ee21c445518a6111361b1c0278225073a0414163489b915e12fc36347118d261f2c38e880500ca0fec5518317063201ac37bc04d0d8d1a4e55186930f96) (ReplayFast.packedGroup 6 0x5ac2ef88bf17660f6c26384cf17ea2f643c783770b66009c12d826304062e543394bf58fd61f9c38b8bb307b6133c2658bf497ff0be45fec26306612fd61b885b304c626f25d9c3db0b221634540848709f122fe0188ac48c1718cc31a87e50c6218743fe87f70fe61c5c3f585e117ea182c3f485350a821fd43c7858f04de22fc2658bb307be16ca586c55d16192ece2eb858f05f622aa45fc6350fca18c43fb861d0c66178430587e90a821e3c13787fd0a6a1fd42c78bf505f20bec3f987170fce1fac5d98bfd148a157445f4bfd8bae2fc25d9c6350fca18c43fb826f0b652b3623d89608c1718d43f2861d0ffa2fd431987f30c621fdc2f08bb30fea14dc3c7860b07b613dc31a87e5065a2fd2049c0930191182e137860b15992ece1b3861d0ffa18d43f28bf50c6618c43fb87f30e32146c1b18bb30bae163c1ed82f905f61c5c3f387eb0c1a17ac2f68bfd17fe23525fec16d09ed2fd630e86330c6a1f9431885e10ffa1fdc3f987170fce1fac5fa878f0a6e15043fa87e917fa09cc1318bff1803163c54585c30bd62a025ffc3db0ace25925fec7e917f70f6c2c785b297eb18d43f286310fee09bc5fa833097f317b446a4bf58fd618d43f286330fe6056c30e87fd0c621fdc2f08bf50b221c5c0b681650ede05ac3a781530b1e1fd429a87e907b6163413787e70b6a159c46a85ed128a26f41b88375068a009c3f780b501ed2fde1a1837097eb09bc3fe87f30b862fd456687e897eb133c265826f0e2e1fac1b385350fea175c2d983df11552fce251841297e317b43064a4587be29125f7cb050a3d2fb612d85b297d7029c4d64be9884217244a24be78ad216c25f2c4cb09e526de05489b697c710ec4944007800e0bca5f0c57b07392f7e0b589aa97bb06942f081fb03fe1144042804497b7058406f4bd984de2b342c7861d0ff90ece1d9841297af0e4c1a840bd81ea03cc0c080bc97ab10ec2154bd38d7e0d624c1c24d13052f460df82ac979f003c1564bcd92d61c924c1c1a3042d0a5e14b8982944b28943208bcb85ca204a5e4c3590d821b225e3c1b90a2922ae28f851d039a22aa512c8770bbe058424580a9158e0fbc512886c978b159c5e1c55d113d22ae4558358978302d42094bbf86a2103a052c02d014a03924c2ca4905660ad40ef8984977b158c0da4bbb87ea0fdc44f48a3818a030c4514bb9869a1aec3324bb78c5219043fe87f3176b178c5d34bb3898610ac5374bb185ea2c125d7c5d9099618321a0c40b15f60d0446a41e78bae16c40f3851e975b20bc1af886497570a344564ba987e6101a5d3c565097d2e96099813b09e92e7e1fc85ce96e3056407149eb848208ec0f7456d8476054213ac7070ee623520a0c275173e1c643f782e70fca2dc40a087f705de1eb40cfc28f024905063f2874f015e1c5c38c856d033e1eb43f981250c5e096c3fe85d1028217e44f54b718e9e0b9c3f280af0fd61f9c38b87ed0e322e943fb82ef033e1eb43f981250c5e096c4ef87fd0b6a16c409885d114e62d242c685910282120c46a82a716e12e96321862d0fe61ff42448a7297471b2436088d509a60d625d0c34b037614525cfc2df04e92e76339805d0b761a9413c8b889737032c0714b99871e1bd25cbc3f108052e462c6860e8d970cdc1cf89de892f1b2c24b4b41892615ae2b585fa953b0f0c1e384f291ef0cf419c8402914f0f0c1e485ae8d3f2b9459888d485ab02644534275953a2bd43c7879b0f4e09d431c879105aa2bbc3c542758e921e9c3d182d30f22188c31d87a90f3e02bc2e88b1716221e4c385879715f60a7415682db04ea05a407288f700ea2a540d88b8084eb2bec2e88b17162217bc33986710d3e09d45a086db0b1a16cc30683db09de2e425cac1a916112e462e88b1101ca2e4406f4b93834e08aa2c5c58b0a392e4632e889d0cfe000400888ef01952e3e0b3865c971b00b40dd81f4971717242f885f3167a1b3a5c4c1f5033207ca5c3c24103e52bd65b58af4970b027c06080de97070c441594b818ace157428686cf0cbe0fcc04f840696ff21441ce4b7d898618425bdc83b07392de6574857d101d0576017815d01c92dde2bf858316eb212c1ce4b738baa18525b8c02f03e92dbe05f82b496db099c13787ae96d717fc5b4c55b14c92d9e48386c896cb06b42884b6382b22d8609c80de96bf241c52f4b5d85ea28125a7c02f169d2d6e0b184f8952b16d454a83df0ce52d6637b840516772cf459d4b57832e23825aac03503e12d4e23e84f496a3006400b80e28993132427a4b4f82ce03925a6c6230c7621e246ec8dd10292d2e1e183c90b652d261d183a108152d1e4b085b48d57098411f824303de14342d84007800e1aaa5a2c6cf0cbe0a8e15185ce96870f0c1e384f696830f5c24385b50756102a59fc3d7090e13ca59ec4050752101a59dc65b0dca126259cc6f70ce219dc36f86eb09aa0fbc47784050752126259bc69503a12cd631d863910e52cce089840496630cf419c8406965b2cb4597c8150c3e203a596c6230c72221a595c5ef16422bcc06f4b2982ae04ec06f46f787e2119c20242a5854a1bda593c4cb019511c61f8847d098e11c2592c29d14bd2c8e1f783f30d271a4c0654af38bde04ec5794b21826a04dc3084b1f8d1605ca58ec3c9078e183258dc33d0b9d2c662c6860c962b))) (q (q (ReplayFast.packedGroup 6 0x291e05880a70eb1234629b85e111a2095e12b85b783b214dc63a8c730b6e0802468c1d90a6e309c523836108ba23425e5c2f11795095629b85e108520764639820104aa16dc0ec8c758a0a0acc30b85a2885307642148c2698e7007c14c4c3d8ef20e725c0c3570bb214725bec53906be14b255ec5c916fa11e2376c6ed00152a1e0dc82a1013a0ab2467c50d17020fc420346138c261f22240c481098e13d2309c52f150e1d3c63a87f302c2029c072802701be02fc46782e50fca0bb43d6828705e21fec3098a29157a06a410186390a852af646782e50fca2a1c3a780a718ea1fcc0b080df017e039451487f50c261fa41788c730ffa1fec28a863906d630f2309c52f0ff20b943f282f105da1eb463987fd0ba2233c543874f18ea1fcc0b080a701ca009c14387fb0e2e1f9c1b386390fee223c30985390fea2af42c781a90a3e071c0fc4c738c461fea55ec0a70a2a0ab400885cd053e0a845638c76950f233c17287e505da1eb414382f10ff61f246408043190e18e43fb86130a722af43fa46138402184c0ec8a86957b2af46394c878ff6188c3fe4c8185ca1f9463a87f30f920bc43fd87e9190226e43f74c818fd21fcc31186390fee0f6c6438113190232246064c878fe6321c2798c89898625f45374c878fe610f42298a6f18261fa2642c5ff0ab6143a641cc17081d32063f9843d08a629bc60687e898ff02646144c7d85260a04524806b0573033415c4c738b1e147c0e3895311bd301e068843d08612af629787f90ba617542e887f50fe21ff40ec80d115792d9e2b48a3a919f233c3a780a70f1e06e438b87e718ea1fcc0b082ad135a02942e6829f0542144428a8ac7180d233e3c78c73119e1fa40dc82e50fca1c5c3f387eb0c76188c31c87f30ffa1fdc1ed8afd18f631f41568a650a2a159c1a38b6698fb044408a84f898f7120426384f2919f31d43f981b9119e11ec24587ef08a631e6558840e980f0eac63b48cf8372301c4678510980f02c44f648cf8a5e1fe40dc8c750fe60bc43fd82e50fca18e43fb85670fce1c5c1b38afd0c461ff42e887eb0fde114c46782ad0b960a7c150851518ee00440fa827104c216a460348cf8132233c28a4c778ca21ae41a64c7585ca1f9431d8c7385e21fea638c35f088e2702637c0cd01e931b607b813f01e531ae28a851107560d32634c23909f213d403e813d0cb9319e34b865c98cb08ec11b851e98c706c44504c618372146262fc4b90afa17fa62ec18718b922463f6889098bb05dc0354c5b887210aa62cc0ff022d315e03a80770b69315603b807309ed314e081847898a310ec2f04c4f84b60802626c43b0825312e1ab8424989305a40714c4782d6122427a4c458ac206b444f4c438b1231062b285b0987f027c05685ba8a5f14bc3e44c3d984a1fda61dc5370bc130e617a8153066d30de0a980ec898b133426288d4986b241c2e74c1984de182e0dc81ee8a5f182c3fd852f0fe6190460c4c3385f20bec46a4c29867e105a60fc45108252ede1ab85db0a412b2e2a0890e8a5f182c3fd8c29183e1f9431f87f7176e2b2c2974bb7976e132c2ec860b182a1fea618c5910b1a23524f9c3ef015e27ca617c3db12c92ece115855504312b2e2c78acb0fe91c665d982b68a5f14bc5db84190e322342613c5370a59303e1ea88d4976f182c3fd8bb7184e1fda5dbcc0f176e1fba607c60b0ff61fc460f87e50c521ff432087f30876178461787e907b6303c29b87f50aca2592607c7f10876178461785a5181e151a617c60b0ff630ac3c78c2d8aca29925dbc60b0ff6307c5db87e498571114479452f8a5e190460f87e48a5f182c3fd87f30a5e117422484550fd21fbc2448c1f0fca18a431f8a6f0fee304e1ed84f2811f023c064452f8bc21fcc30587fb18261fd429785350a6e1fdc2b28c2b05ce1f942fd847b092212243b787ef016a060c07b812f00fe011a615c60b0ff6178c614c7fd0c523062609c5e10fe6182c3fd8c290fee0b9c3f286290ffa178c6094c298c161fec613c63f183130962eb8c0498471764610c58f13b5307e30582e70ff5307621786190569306e1c98473177d306617387e48a9f153c2e74c138c52304c3fe858f01a22ebc3f84c17867e143a609c60b0ff6146c60987f10bb6190431487fd14de163c60ac5e30c19304e224860b0ff61c6432086290fe610c43fe836306f603d40c18a8d09221dba608c1dd0575303e28388de981b0f6c27b40d5886203542154c0b881e0d44604c5830bfd301e540860c81ab053406a4c058b1e1472601c5ab148a17ac3074bf5896e25825ecc3310b8625140ad816d0b2216342f688d5152a29141d684f29767074c46f48bf85660bd42e1460b8c1618cc31a87e50c6218743fe87f70fe61c5c3f387eb117e2ecc0ad816b02da1d3c22e844908aa1fa43f887ef07b62cfc5ec867317ea300c36d4bd985f22f62601c47d09e52fd62f5858d175d2ece27b83db0fd211143f885d908a21fbc22e874f07ae0f7c38b87e70fd62ecc30a80c517ea0d6c2c7897b175e0be45fcc5eb17f12fd636186c10cf62b745ecc5910b852ece22284510fe21fbc2ec8b9587de107a309c201038e076430987f4917f182c319861d14de111421d87e90fde0d143f587e70e2e18cc3f986310fee18743fe860b14de11143f4843b0fde18d43f284490e9e) (ReplayFast.packedGroup 6 0x14d41c44d43868a1f3a4a0cd17041a348c4a88be10ab629944a04d41888a0d7c29a83529a7f0bd44b544ff984a2c041aa84fe8497092c2d14d2d91ee028c2dd4d2b8ca2198a694c0af0ec52be657c833092a308346918d2a92831e9c4a889409a4b0b9c3e5494f929e25aa4a0c009143e0a244a04aa1954208ba4a7cd23041a34b44a78009041a348c692827d034208c42ad8d3f0a21253e6918009143e0a241248d29129d34fe0dc8d369a7b06e43d14d3b85ce2032690ccbb141511362558502823f3484226811e9a43348422a811e9153083416482cf028e348c0048d1704fe22a2690cd2112d534be3cf826f10e53486691820d1a4234ae0d082309a4334bc004894f028e09fc106827d04b60bd46908d251a56234c28389d71a4e34c46994d398bc62512699c2e710ed34ae004855b1a5e253c0a3827f041a09f412d82f51a4a34ac6988d329a5734ac4054d2188763482695c7dd098234aa698cd31066134de3d38d3585ce1e42699c87705ce202a695cd2b106d34c60b5892e9a5f348c1068d2d834208aa695c2e71001348e68b8d229a53051c03549d793ae21b2693c80f10022054611880c9a4b345c25b85ff17c3160c5f04d23809e249a454c22f0b0222a268dc7950f3a346c3d04d219a2e047c68f892693af0b9c404411f841a0ecc4eb840f023e0b3a4ebc20d06a20ed40d089d69a3f0d3c25a840e9a3b112422e836093f72054313880a806700cc4fd4d1b8f46308c3d44d19894612cc5684d17820a253a467c0af17a2233c156409f813e29aa68ac27104c22a02689c5a70b2213e4279816915012cde2f684c70c1a169c27948978b762cda109c3070599084610983351a2a1c543e9821304223172109cd13051e0cdc68a8d13051e084c38a87d3061201340958897020a16042bc8ad09a2b1f2431c82df0fc1344e3d5863905de1f82687c105025508461088720916b1844121860c8427344419487150fa618fc3ef80650faa343c10982df05de1f243d5828f0af2083c117804d1169084e68883290c7e1f7c03287d51a1e018438a87d305be1f2418482130591344631c87e09a1f12d42528ad0918b041416545558aaa0b22168c43117aa00842c288c505a1343666682988a7714ec4874d0b836e06ac4504d098996107c62a835b007219ac361468b8d1605c2683c60f0b1a2d62677c08303f932262c0857916fd22e658d88b898070f0c6014c49805e31225accb3116b12e8e19d8ba297b30cec6774b23867a2c8a4bcc00912f110a629b842891730f1c45c4b4589962f6258ec33916891b1e58e86c688130f0c644434188120d0259cc3c716712d661e38b5897470f1c5d14c69968631a25eec1a117b9335619c8cd4957b171455e4a99878e2a62669c5d919a530c61e48c30948b0f0c52244c5878e1312451c01911452f3e0598bce94f70f1c53d4a81878e2a02677c3c719dd31de19c8c7697770cf45dd4b2380322c8a13ac77704e92416666890493cb00244f24c9385ce2a8a238c5ed08e126f600e89bc92ff2d344bf4b779952324a5a6c57b16ed23765a688dc9a0b1edc1ce4d038fda0e72680c84d07392eb60118bac86cb00941b24363804a0d8a3fcc52f0ff1048607c8121058608141174cfd87e20fcc32f8cfc99ff068c0f04cfd8d861b3c67dc3590b1533e613781ee99ef083c1674cf587b60dc21a3c347160d33ce42a839c991316b46444ab58fc615046798ab510dd33ce06c87450832279437e4a5585be295418287f894ab0bbc19b82870f850a4e56f887c850329541498281073d33c60e988ec99df132c2638bc894ab076429c8a5499db2a343d384a3096614145874bd78ab616ba548c36708762f5c548840e97af10ec5648bd7081d33ae0108025086133a623d85fe919f06c44674cc3860a330a47dc1d915a90d860128360808b018402288fa873f29241cf806a99cf0c141594ce583ae0c5c1594ce38a3e2ec44bd4ce198a210ec29b836317aa306c5644cdf898613ca66ec351082d3346666800a810b021466844298852178266dc3dd02da13e266cc3dd09ed335e17a899f0e0933561a18347113d334e26589450b92107a668c04503fd052e15b814b0565333e48682b687670ecc20a4ccd8042008c15b429b83f6021414d4ccb8596332664382b4998f0b7c16d87c4998b0acc486c0231219330e15a8c87131932be09f80d694ab327452a4145860a0ad415981d7195e0a4c0358145131933062c78c40997f163c5d74cbd8bae0be42ca860e9977178c5454c9199220aca647cc8f056532e6442861d110d32de430863110b932d640482690f7532ce3e2861d0f8d22fe2658cad0b1e071c45f4cb1900e09a43dc4caf98ba0cda656c58f0bb2147a639c54103b231cc1004a5594aa0802655ccab0c7e18d44424cab901e18c44094c95992a2054312880e995318f4320880e994f21ec31f880c994b1a9c3674ca3901218fc4344ca1866e096462e4c9f900e18d44304a27944e21da64ec01f0046080264dc5650a2132662678610992f175c5364c958c5218fc4434c93901618fc4394c9183a61c02647c1d30e493236021820288130cf419c8408991701041014c89948a16ac2a84c87828a035a640c0b508a61042465c4371195309e02380f4975b14a41b148d1975a2164542879e810b07ec04281fe84ab076412a88d10565)) (q (ReplayFast.packedGroup 6 0xf341e7842c991308c40ca826f1aae322442188170e460f341e083cf07a21c4442a8b451aa5355e1628329032a169417a8d21915e1932644c195108609bc1e783d10eae2b3c17a861b058a06541948aa18b4a193235bc11113a10b163e98d210d6e0f341e78bd510760b14402863510a2322425f82c5100a18d45508850858b1adc52d8757079a0f3c5ea883b09d20b14057839717be20a42228ac8858b187431482c48d6f1adc41f4d498b922c025b8c0c516e11ade35b8d4914c9354617a8ace9a9311ec6774d4782d63032550c56503291ade6908d470d6e214464485fa8d6f1adc3ab8aa110aa132c31a880502d613d26a3c6b70eae06542b288510c6618d430e8843100a21540b588bc9a43210c319864105891ade35b845d08aa20a4542883a99df06542ad85650bfe2142550c3cf07a22a8235bc3cf07a21adc42a8aa18c3a18a43888c9310a122be1e783d10c351ade35b88510bc218cc4218195117e18d440286331086065413784cb102e1c8c1e088470a6a20a41ed84f7065a2d1235bc8af0bba065417382df100a1fe40c1830519ce0cdc12d8cc1108e07760ee86b694b70f341e78449085922be1c88397073230f445782f110a1284668586c8915f0e441cb8399187a18d417288049097132c46343b185c60b2445787b6832b06544258d4705ce0ec44284531817e10921d8c1950c62212a162cd4910a1065642583b115420f2c1e885c1032a214417382ef100a0a3c3db4195909618e4402819504630b4c3f6419587622a8442583cb07a2170431c880504b60e5c1cc8391032a0a2c3cc82e5187a14c417a833102a617fc12d83cd079611ec25b883b19de296c09382c5046206a44f681f507fe009c201833f1421296e1118a5a99df1c9c03380630cae22bc1674531909618e42df8195832a20121d8ccef10a20ec431b884a8763213467783b11aa214c43e945bf92d61ada298c85115420f341e78531035216fc2ff8d2108f60e5c1cc8391154a20ec25b82e5187916fe298884b1086187c42a883f0996355c27a816b0b7d355e5508ce89963132c578c96f055a257620085148b7f210c41f84cb07320e5c1c8884b196213d40b6816502b630f42df85c9065a18422dfc4f30352212c6588aa1084217fc25b883b13da270c04783a112ba2bc2298c399072e0e4442582d31a0616fc55085309aa306541d84cef85ce0ec260ac3cd079e10dc21545318e4e019c03188af04590ec6550884b100a0ec43cc82950c7221443cc839707320e4417782df0f6e340c393806700c61adc45781c104590ec642687d3100a212c1d8875719de210c6a8883f0baa18b442a84cb0c7221446448d39182a22d46ab809d05be132c40b87230a62014c0178169060213dc358807d1a1607d2298c4cb1096205c1e08d5902b2031427a84f701c611fc246803510520f8c29886d3108e164c36d4d598e460f043594d578e460f0453f82df16c61aca6a8c80507621d5c67788431aa220ec402884b015e355c3db81b3044a18e44284d57815e20144258727051e18e4428812502a60cd45b780de9aa3201440b8723079a0f041e7842b086a10e405f8829006a354442889971892038c0ac809d01560bbc5ce82ab1aab07d411b81f099df190c42543b19096190c42588430b7e18b431c885510a233bc41f85e3128a0bd461c83b1066d33be1e683cf19dd354e677883e9873132c4a28c3909e9354631c884a996317446584aa196d22a826a7c1a503c135360dc81f09a8f18fc4024c89872e0e641e7839107a217a42f18d030e222152550c84b1a8e0e5c5a68c890f320a2c10c839907220b7c17382f11a06201461e87d3060a0cdc16681191541352e42385070d6d352617388049a8f1edc51dc55b147534fe0ec87d29a431d5c677c0d1086932c630f885497bb0bd469c4a1187060d1441449bf8e221f4a10cc06907320864493c1a7042d08661de821891fb28140f843bd841a1ada1d8c39707320e440c881831086124461e421980d20e640d38218864f11ec25b8955107502ee0e38ce6810b23f404280bb0c6a201205dc63504fe2d9c3d7408591fa141c04289268113129c46040858c6602142ff847b096e12e405d86010652019c0348847108620ec19381d3117e20fc4c88c2b0eae20a405789b0810b02244238633108601a4033860106520214193c32712d6065617187b6810b16941c88399032a0f341e781d3010a22fc41f40858856264461585df010906560e085868113022405dc5091a41022613f84b90c6617fc2ad83bd076a0ec40d281a1034e0b2416781010112103c2ef845517b9022619489bf0012150450880bb025e06540448cee937f0ca44df858f0b6209a465889ef0f6526fe3df885b106206f44df4d2396ce1eec61187b29a430e7408281a7059d249e47e8d1704fe249a68bc61d10a9328617187be924f23f430e8a0291fb214413f87c5034e0b241718813060a1f822cfcc51121e0d821cac14b19ca01aa13fc507033b00241068d23124e328447e827f1a7e067213fc27f0b0208ba0cec20d1942234c49383951282167c0ce82e71a2d0676182819c9a2f2034690880e9943249c1ca8941001208346918d1704fa2a2411785810b3e067417a8d470fb906761068d23001209f4115819d1941345e6928940924f345c4934d478fb632ec3f14d4588ae) (ReplayFast.packedGroup 6 0xe8c27b427584da09bc12f826502d6171c17382e504ea0ab21d8c54d0a2109d62e885d9013202bc114847b058a152c1d884f5098e133c54082750e7e12dc39443b19046206c3b9881917c62092162c39904620b1442f439990c21e1c25a84a516fd0b1665b8231896e128c2598c3c845308a40ee8cb70c623134434422991121f0c577888283bb21b46268860832b0adc15980bf05ea038c1988027189d057e2838439146a244a034c3451345018e43e853d10f5011e0238069109a018c2eb822880d3011c1de8851058a17443f688550c46057a033cce909e9011e023884d04521f4c023884d00ce296c41f8063032a0e6461188f51051019e023884d00c6065403388050b1e0ef44288399102e1c8c3ab8633108605ac03485e103ba20a42228acb107e20ec5ff84cb175e25ec30a84f70bd617b409c8a4483bb0ef4428819507b616bc56684f880d305ac03181950732205c391854110520f6c60685b30b5e09cc131855d0ace2a02033c3bd0c6a2142031c3bd1a2e2142023c069100a0ef44288063008e12dc1728778808f0ef442885ff0ab60ec4033823100d220140ca83bd10a2011c39183c10c42215417c87d303ba211c288858f0362147c2d881cf04e61a5c56e40678462018c0348805077a21441d880670c4221521d8c23105ea01a40ca85dd0b4a34821cbc35719e9019e17b87d300ce1fb2118c7d3032a0ef44288069100a018c1728779096e0b4c3f685ff0ab617742d2872307960f3c1e8871110aa19340338367089611340a9833117fe09cc0ee88471516163c61285eb0bda170c2d7850f07422e8a0eec3990a720e5a033cc15107e0f441e7871110aa06544148c231a95018e03488050e4e019c03187990fda077417a83b083bb077441d8195102e1c8c1e08231079a101c2e683f107e60ab45e8850f03622f121e6c83b03ba08c40ca883f0f321fb440b83c1079e0f441a28349069620a41e682a70362249c2e787b7108e1f4c38888550bd617b45e48c24937f1b041ac47b787320f443db4927905220fc1cc8195102e1c8c1e083d119fa211c3dbcd3f16f90f3641d834b0692065440b872307820f3c1e882ad15fa1f4c2e589070e221b2442a86f70c2108c641f8399079a0f2c05782ab0eae145419f83451052111c021838083bb20ec0ee82310f6e22be15585148f6f08c419f80af0eae1e643f68399032a0f341e583cf07a21f4c3888855068a20a40218383070214e422c884712f6210a118c3ef0f321fb40348805079e0f4420382e5068a08c41f78b3d080a06541de87b70c22251468347b7877a065440b83c10bd617b436d865b0d7e1b9424c897b06b6334a0eec2f503b91e66034815f85a62012034c3bd10a2057c03446ad87be2d6a0afc1dd05ea06540af87ed156e352a0afc15f03b9195635682f28837197c36141dd8fa60654457885503ba211c2c78bee86d70dac07043bd877a2154173880505be106a1dec1950b4a0ef430085f50c8a2134173880507321c9c1e583cf0aca29cc17782f108f61edc3bc82870316140c092883b086e112c41f88290caa352a35bc287024919560ca858f077a21342e889da877b0b9c40283bd0caa190442143bd85ce0ef44024655832a08a42f1858f0caa2ebc41f4655879a0f3c21583cd079e2f5441d8195088a20a42b289ee8453211c11487d2877b18a442a4399808e1e621cbc0470f32076452c439186ae107a114c0470f32076429b8a58808f1f4c1148047072e0e641c88655100a0b641748d03077a1eda32ac229008e263454b43bd877a0b3a221c3490a1d10b619f851888370e641cb83911a060f3c1e8830b0c350c9e20d85ce83bb077415942c5879e0f442e88231937e2152114c39700ce042c02382290f6e0b9c40282310fa508a6177804682bf0c143e94047808e1f4a088c115022213d2034c62310a9011e03487ed02be201442881e5072e0e641c8862310aa17bc1938757088630f431d818310860a7459282db01321edc023883f15820bd419b82c5107612dc2ff8229025d0b16162884d0ba22292023c06301a210b40768447008d110e03482dd0fd90c9e428815f100a188c42a8195058a213403487ed0ba22c440af880510a2205c39183c1072e0e641c882dd187a18ec4218b17088611ec25b832710760fcc55280af1a1629fc32e4443837233bc288406982be20140348399060a0b2422189268b7f060c19b444382be2014118c3050b7d0866265861482bf057c1cc839707220bd4457885505ee340c10c82c882bf21443e98c8909d20b14426819504de205c1e0839707320f2c1e7839107a208c438888550ba2110c3ab8a3102a6055c0b3815f187a12c42818c6710761adc41f843f105200d40f98b89187e183c2d885b30b8617ac2f683a50ca930fe0ca8723078230fa633c1950e460f0422585ff1052156c01a85b103e62e2461fc58f0b22319c0e846b790a21f4c6448391072e0e6411884430eae0654518815f187a12c40b3815707a20f3c388885512c20b1442687d3032a2e842e88c8909d209bc40b8723078216c45b28591114619cc30a8c3f1671110e644819514621adc227844308b220ec41f88291aa60d14677850e966704445994d53872e0e641c8847b096227440888c3c8d6f054c1cb839907960f3c1c8842d0a0620fc23d84b1095230f435b883a885b)))) (q (q (q (ReplayFast.packedGroup 6 0x23e602388f897c3011c5f048a9808e22a208fc047023d254602389509283011c4a0494f808e253a627c04718f905160238144873f011c1cf4c4d808e31724c2c04713090a5e02382968d97011c36549df808e277a4c5c047131525e6023897884fb011c13e439d808e0e724b8c04712e129260238a488647011c1914a33808e28ca482c04712090a160238284916f011c45b424f808e093a4b4c04712d10c26023830880d7011c0354c3f808e09fc0054c1f85c61eaa60ac04704fe23825ffcd3b10fd224e2e2848911252fbe023827f0e492f8e69287e0979315ec6794bc591022e7628386fc97131f1c177888c96b7049c097847502152c964b58720960724ac40982ef0f5d2bbe2ee87f919262c0a566c2e717992a465e5878705ce1dc2505ca0b111929d653a86ec9287011c3c4827f0df923ee2ee82d30ff22a9c4a14851896e08c4107876a90870cfc2084723815e26ea2dbc2e705be2b3440841dd8ff20b8c17287c30f0a12c42ff857b0b06340426c88c0832b0cfc50640638e46065403185d90fae11143e7843b10861f520cac1dd0bae06543d088510b6e21fa428c0470bae174417382f105be20343c087f9199a05122dbc0470bae065403185d910ce1104438843b10b6174431a880d05a60b8c1e887f90f7e11ec24585ff0f0215ec0ce850a832b018c0ee85d901b2065422088fb0f39065642881d90a6e065403185d10c0203645488445085216dc3fc82d315de169416f8caa95df0764325804518e92a462ec85d110da0b9c5488808959b339c3fc4ac98a0e1c2254bc2e710d92a46673883a90a3011c0ca81dd0bb21e743d382e705e20b7c17787910ed21e3c3c58ce7060a33340ef8c5d0d95118616987f8832b0364031885103b224ec31a85d10b8a065423084450b6e1fe41698069100116de2148ce50b6d118602385d10bb2018c428863501b2076449d8461101231cc16982e30ff21eec6728289199a052c03541958a6e0764403885902d6065252dc55d11a924ee21d8ad490a3077403185d90f3a111421d879b03ba24ea031c5d710a2018c42d81dd0f42176443385c5185601a4418485183ba30ec031879b0b8a1784034885094b31e4450ec2d30f1d24ee3ca88438b8a01a2292c5070e41018e29281dd0bae174442187a100c61782421c1dd0a4a30ec3d186310c7e34da292c5d70bb207744218525127523d6172876c8a4b14942eb85d903ba210c30088f506ce28741b18bd508e613ec5644a3585ca1da250ecc3b0a4a11ec0ee8cec8a4b175c2ec81dd1086149449dc7db0f1a14dc628492785ce1f82292c5d70a4a1904493880d0c660b9c43f49278a4a19040ee86330bc214dc69b490f85ce1e9a292c6010bae07742ec884311ea0d9c29287a106c610c40108ce08a4b175c2ec81dd1086103c30088f506ce0d441c98ac90a4a175c2ec81dd18a2210a47ac8f50f422b2c41848f58bc2214629b85350f29210e3ce8c3b10cd20fe62480e302b22e7240bc2f105be1e143abc2290ff107762e881dd0bae0a4a2e3c5c704cb210c20941dd8eae07742eb8265102e2144653883f0c7e1f7241fc5d9107e328a428c5d90bae203440481b910a223461788771094a12d442ac50515d121462e38847989a210e04c82ac907f1744300864118a20b4441dc2df0ff1205e616826583ba32ac0ee8265102e19045134817943a204a132c1dd0eae175c3bc883b006a0fec1ed883f102e09945f5827484cb1d5c30085d903ba175c3bc883b006a20fc1ed8817108e10ec42184e90ba20b443fc82dd09d20fec3008265159221361aa899285a310ec67383050a520b42423c7570bb2174406c87d710da12dc661877d05ba1fe240bc8170876103c19f8376902f176440b484398a2205a41fc6010bb207743ab85d70ef220ec1ed84e90b8e1f2c404881303722a4425b8771014e0ab23bcc779101920ee41188298a6a243a411c93b1001205e31a886c900b0cd415a47798c6a21fa3abc7570fa61de40ee8c2d193d1de60ee87790fa6201a3f6ca8510011f4e05787b78b8e297a3bcc75703ba175c65385d90eae1de4434885d150a2a3c4194799817e24c23bcc63f0ead182630488328eaf06e42e8885f0b8e0f0605782ac8453011c13f88ec83bb0b9c2ec85d10b8e0f04114888903720ab404c80af03b908a639185d70eae08a431988708eaf08a431987278a0e1caa391c5d70ba20a4a1e0c2290bb217441e084a10e4621d425882e50f091c8e11485d90e46219421d844510b22a144174723888212c4257c2e50ef912864448877088221b21e0c5d707821c8c43f82e50f0e12bc250850516fd1c8e256849f0bae1744319887d0a0a3402304ca8510b911361728780878308a40f285d90bae180443888770fb20f04172877f096e21944688ac887a317144aa43c1894e0b16172877e84cb0e6c2518398845306e42ec85d70ba20f0404c80af014e0b9c171826504520f2c16283d1196e12dc1e743d18a0a21fa1e7c6310f0509d63f087d5096e1db2132c265078202bc04c827508f605ac1328acf0c1213d213ac9c70b4a13a419485d90bae180450380270c9a09d442b8c1f105909d6626885b1a8220aa132c27504ca0f361d283a10a2d0f2e42f8785096e22221e0c5c7055909960b5826504de0b9c2e382ad0ba2176404c80af045211ec27c43bd89ea) (ReplayFast.packedGroup 6 0x205e1a7839c8fa7160c2bd850f073a0cfc4c7473983ae01aa366c4df1181018e03183d111162e744d443738872347a098c13107a2232a098c13106e618bc36646d385de205c3e146cd8d9a0dcc09880630372190c64d88868d9b0dcc098862f02620dcc031863b11191aee16e878686e71f4c3668373026218b442e8c2d0c4621821b9c3730ba6210c39c86bb05e21e0235dc37310861ce461686cd02621aec31688728d7704c44fa82f10d761b4c3b6473990861b3409887390c5a30b4439473990861b341b985d302621ce4616862d10f51ce61b988430d9a04c442989f50d761b4c108c2110fb91b4e0988329062218b469e87391092208441982ef0f6e00d4055809d03ea07c40e38237149620fa35dc13106ce10e41af862d122610ac69e80bf09861edc0558c4918d6144435d856f0bf21b4c541c3e309e527d62ea862d10d1214e61688438d9a0dcc42188530f6e029c3c34853821a06e42e9887f0f6e026428a833f0a0a0e6420b48438c4604c2366c06310c6018c1b988791506214c413874302620ca4366888d108627d441c803503720bbc1a38a8703ea07c416f81c7046e1ff441f8305149527d603183730baa21bc0af89a89087018c3668c2d11191b3603181b90f6e029c506878886e71f4c1b944278c4622221b9c3d10262217c1b9806307a2188c445437391120bc416f82ef0f0a1fe436687c282630dcc3c882e706e6109c09886210f4d0dce4fa842702622de41b988070fda175440484db0ba6338440643738baa202426d85d3101a10dc215842f06aa0d7c05f8801006a265c04c80a70ee212ac421837299c310fc3624b798fa62de260cc8670a0e1c025bcc2e7084e04c43108b7910c127d61e888111246109c3108130884f109c4fa88590fa61e7a4fac42713ea201c3e9879093eb109c098816b18321e6c3c680af143a27d44964c19884e306417387d310c130661698131084e1f4c3ea87ef0636187c159885d038e3062665c7d50f721fbc45888d2996f09fc66848d18972129c65b442787a2109c465c7a50ba6171e3d085070df1109e2e381311196174c2ea8ccb1026203440487cb03721edc04c85150a220b7c19f85650fca203c18d88d10b320ad430d84270821332e2e38b7897bf02fc0714b7995220b9c169892b0ff6253c39248cb8b8e0f4449188108d9b253c47645c78262171c36687910f3e1e54465861f0f45232e0b589c9181a11ec26182e50ed20b8c16985ff0f161e3c2c1857b11822c3a366c5c702621b34405882f0372187c69789c48d9b04c42e386cd11952476407857716f1232e0dc87b7014e28343b846cd8c3e1b345ef8099014e232c69e8783032b065428a48cb8556271a366c2e503721edc28a8775013206522e3c3d10b8e1e443d2879f0baa24740b5879d087210c405f8cca8b8f04c446584390d9a174c67081b90b8e1edc25b80a70f01338609888cb08720d7c489842b017e137c6748ce10372171c25b82c499d306e42e3885589662152670c16b1997037c04c80a712521054558c8b315611b3609888cb07a2204421c86cc9197232c2ea81b90f6e029c3be8a0d896e2ae2465c3fb07a220443ef85f507a20b943c283cb05c60b4c2ff87c30ff2160c2bd831b118a3402366c1b90bea0fec1e882e50796171a098c0630f52338403181311416018c1e8888b0baa21bc46580990f6d04c603183d11116175443785d3102a036443c816b199633a441c8463006a2f7c0718099014e02743c48a0b017e0fec2fa8a0d067e0ddc1b983d506aa0d7421a86bf0d86130c366868309ea126c065846502621392674c06307a2222c2ea886f087233863e988629997018c40a887902d6332c41c803517be27e404c80a710c61e244948a0a9997018c1e8888b0baa21bc4d4835f086202fc031881510f205ac1e8888b0baa21bc4d4815f1552218a65cc88d10c621e44498838959b2a1443048fb98ea14421e8c06311f60f445664c8f91262002566c7e30c521f2a293c13901c50f4629385f507a218a447d82ef15222bbc4fdcc150f5d0f4629383d10bba018c3a288fb102a0b7c3fc82f1028a1e2249dccb9110123ee173852793f623ec0318527198624ec1e849fb80c6149c66183d113f61874314881305c632cc5778ab586362f324fdc0631277171455a80691071149e031852711f61f8a293c0d900c60f4449d861d0a4e21fc2ed886d15960d8c5ea8619191d24ee56589cd09d21d14670886f0bb62204293cc3b03b224ea1e8c5270c5227ec1e88d2493f70f4429388fb8c3a1f82293c0630fc60f4603188fb07a227ec56643d191f6149c24483d08a4f2b3431488fb199617d417382ef15de1ebc18d88d312b20acc2938cfe99970364566862911f617d41738aef100e0c6c6288cca959b23ec0318acc9973176c4374acd8bea177416f82f1171229a64a187f891f7018c4e688fb0c3a18a431288130f4e32e4520892b15de0bd456648fb80c623ec4e649fb8c520b9c4fd49cd94d227344464a698c3a189c43b48fb80c61ea4446863114d232e413782e30f8e354447d4cc390c618744304cb78a0a2dea653c4b315d1322640485db101931f643685db10fd31d60de81b90f1531ce13f872098cf09fc37c4c0b896e302a62ec40f0b060d421cac27f0df9011e023839484ff011c13f419d808e0672140c0470501)) (q (ReplayFast.packedGroup 6 0x24ee0ee85d50d9a274c3ce46cd8a4a2014366831114a22a9c49d81dd0baa269c4368d2105e20bbc3be87bb030625c249dc8050c461b36661893b0d9a018c3a88ccb888e200421e8a85100d330e40282e71986299c5818ab517c5330e49d86cd1986111c21e8ccb0faa2a143e74ccb837224ec3668cc3088e10f44028ccb0c3e358a665ccc3127603443668447087a0b4c402826f03de071c4218aed14421fa2661c2d305c62014031874d0e961d3c65cc31b151f25ac382493b83ba17544048a970bea07742ea880905ca0b8c1698a8f0ef9224e4498be28d9b35443668be30d9a2014449c2e711251b36366893b14a232e40dc87b701621db4288855b0a0a33b42ff4cb985a603444028c71037228843f488430c3e071c67c88328d9b294440286cd05ce0b946798be31522299c5818741016a0c6c53083991a953226259850507392e762098adf88f613d2366c5f51276201417282e305a61b3452882e5100a0b8c1698b9d15be187c3c14b9d900a294417182d301a209bc56f83d10c16071c4214adf929a332a49dca5103ba175449d88570f6e02c43be82d305ce0b8c547c7f10f762504380493b83ba175454b81dd14e220142ea82e505c60b4c3be87bb0fe202d425b831b154e352a449ca67156a2c0a43cc18101dd20160ee85d117390b4649988ec84af076462741dd80c6095c3b181dd05a2338443e85d7111620143ef437b86f61f0a402c311134d0dee114878485a3095c56f417b831a05ec035425783ba018c31482571a5e24ec1bd844901a210c40128363056a2014524803f01e9095e03181dd0c5218d4320825705a2112421d8a8f0ec90b466618c8910f2117422a8cb90bb2215c449882c84af077403186350c7e095c1688761110a1f746b482df0a5d2a3e3ae8759151e224c3aa4bad81a210c45d6899085a3190431a806304ae359c16f852f05a21d746b487d885a318d403182571ace0b7c29785e10a6e2a3c1688d69185a1e326b4c0d112610b4631486410e9a1d5416888930eb1359e2f08537151e018c3d38765106e06e43f08d531442218243cc8790bb221926b2c03f01ed095e31486351912018c661825705be0bbc2978ce7004626140c68971171217643dd4c89911a176443641dd83ba204417282e305a61e143e187f903ba08a2528c06314a130760c0806a925f171445784068a5702d41d941dd83ba14ac30e8be28a57018c2958763183a24bc0688cf1056d31f65848672983b14ac40881dd183a31f4031876301a23222647c291097b060425e4c8985ca0b8c16987850f861fe40ce895903c2210a63ec52b15bd3076295892f95be3382091c12302e1189e6668323146514ae0ee862703ba14ac63e861d125e03442248c1c98fb322430e82e718f914ae0ee80630a5635943a8880b089203446a988070c3a204c4898c8e9acb077430e8aef16060b9c55a4d6390ba28844194a2b807e28aa6b0c03f00d528ae0c080f68a57077430e892f15de2a4418d892d05660b2c06681050a56138c30d41dd83ba14941bdc7e30bae1f6a12bc7e30bb21f5a0eec06303ba095c44587630bae176443e8a2b10d5095e031825706f611246afc0d1086235762f08d1d8a6e15041b1437b80c609546974257927614dc0ec8cc3187634742968257056507761bd88111aba248c44585d910d60b4c0ee4d5d86f62044491837b1022356e32681c38bea1cf417282e305a61e143e187f9128215fc4b48291038622b21bdc37b102a175c6acc80d1aa3141c470437b86f635426abc3631381354e6a98c509aa32bbc5488b031a4b0b9c5f74cc38ece17643ad492f80c614a6497875086f7018c31885291a5e24ec22480d10bc210c42a3837b004a03d40318d2f1a4a175c40a82e505c60b4c3c487c719861ff2692c80d05ca0b8c16987810f7e14bc661c18112d114a66928d511986355c22480d10bc214a42184cc39a4a35442fa85d90f52330c0dc8d5b08ba35626adc1b90bc214d46acca211071355e42b879d0372356422e8d569ab306e42f085351aaf28844164d5188aa17846a885d91a82354e60385298a5226426a8c745102a0b9417182d30f121f1c3fe80b5096e352e50a89689a83202417282e305a61df43dd852f016a34fe25b8d3b942a34de66689689a4b018c692493b9276175c2ec88669a5f1d9c2eb875e9a4b1d4467ac2e505ce0b8c16987470e961d3c674c9410e0931ae2c184b90bfd299e6498a6710252aee581881305a633d2098c81105ce04c2213c42707a30b94169876e82632aec40840638262018c1e885d319d231ac3ed8311133e295a635cc6b19d1348643682df0fe1347e4308d1785be1fba674c3d10ba633a4683c80d1a030b9c17282e305a61e043df87f51282295a67acbcd0ff533ce40382e710c133a62928ce900c60c6c14c800911c233be16988de95db2bb44034ce999d21492676c4a709722b42674caa70531109e3f282dd0ee10f46031813107a21f7c6748427102133a61e882e715770b9417182d30f0a1f0c3fc8a55928223b2213ca55084d051655d814494ab1cf41788a550b6e1e140eb8c4c99c333842e985d510cd338643585db10f931ae0318525026207645c14b7989660e724fac1050739232e4608b4c8d9b1f843e4876d04ea1eac2ff85830af61b34568485387520dc2421c31b057520fe1fd82310731) (ReplayFast.packedGroup 6 0x220c1378bfa858b3434162857d102a202c40982f11026178c406871b0ffe200c06c82df13d220242658d39175e22d45788593091a122423f86db100e1abc22983011b3a20024f4c5e30e36200c06c80d1087a111c4038363091227a4578c8b509ea13cc590807b126915f6162857d1521286662a81f48067206c436883709960d5c5c08cd3143200cc2c9859505f6235419683bc90370cec19e881b0996107a2bec2c505ce34344958a670803067439242c59a1a036416288030e362054405880d08021dc42be8809099635dc403845310020d5c5c08cd9084a107c2ca85c907ee251409c86770d0203222bec771101610f4223880713722002200c2c5101620543c88d0d101a1c6c3ff880301b215f440484cb011e201c22980b5096e20041ab8b81084a286420f80330b2616542e48417128a0cfc09c8c0f06e1023e4058815099604343c883ef16e602fc047816f0f5e10043f289fd8bde0a742e744018f2206746bf82f503722bc20b7c80b08fa121c38d87ff100606cc5de85150d920d2c2008ae0811f274427a84f3174a023c03d867f0d1e05ba2becccb0f210db61b18434858b3434162857d13ae353c068857d017e27f41fd845306d927f625784cb16e626a22becd0d0afa0b8c3e389ff033a1bf22becd4f019a034405f85dd13fa1e746c984cb16e615f24fecd4f01d203340688021017e317c4fe8c8f0e5a1ca24fecd4f01a21774686826d13f9323e2ee8d0d01b2117c1b38c8f1b220bdc3f88a6f16e61fba647c0d912b225a450a847b094e12e464782f50a4a29846c18b7a991f14942658b73191d317e62f8d8505c635f43dd42c5858a0b4c6cf87f29b4301cc3454d9f9b3e0b8c3de4d9f833a1caa6cec1391895366e0d18d7e93fb177406c89fd096e2e0c49b49fd8bba117c17183671b220bdc4fe87f10e2e1fbc1ea8d829ac7132c6b1894519a6170c2f585ed078a361c12f81651b331e046cbc3570ee9365600c801d0849363e1e2833b07de132c4bd89450b8617ac2f685951b1e097a62fc5dd126e09b625b80b50bfe19342d2857f18be15dc13682f5059604141718d0484db358c6c484cb128a334c2e185eb0bda097c0a989f50251097e1e28331077a09b412f835702a1364e3c78ad90f3936466b18cc309962b644a285c30fea1fac38b87ef0b9217ac2f6858f0b2a2dcc1368d8f82b605b46c6cbf90cee2cf4340808e9b170c5c158824d059109b619883bd09ee09b43684d61803e35826c4c2e30f75361e1378b44991f216c471897b191e21726c2c2e30f71360e54e82fb099627445b984f5011e05b433f8adc9a9f0adc68682b504a6353a0d1c2bb03460b226c0c77b150a1dd26bfc2bb059209340f04d7d89962dca6bdc86d043221825eecbdd05d227f26bcc60f0b86178c265886c9aef122c5214d759012293626581d91aea172452682b695d72bac5b94d7583b226bc4a24cd982c633626b9c2d30fe60b943bf8d7185c61ef46b7c27f0e5534be27a83bd08fa1b6a1d8c2e50ef61e243b987770efa132c6b68b7306b61afc36186c10d0634bc27a83bd08fa1b6c2f588b307622eba6b6c4cb172935ae3f78d6799c21ee26b1c33b19a6206a396c019003a108c3964d5185c61eec3d887b509960fbc5b9841f1a970d6c35f86c30d821a0c697809389ea0ef423e86db0bd6251417d80930b9d34be1f7815b065a023c4a28afb167a17ac3644cf98efa2b643b74c898cba2b7412f8330970f128c644436d8bba0b94171877b0eea1da43b987070eee1dac21e877d06da0f5623d8b8286db132c66d84f309ea0f54197815b065a251466985c317f20db45c34bdd90da2b643fd4adf92560cb456f894f816a253c50a89690042008c3a0870117ba0aea670c27f0e112fbe692892a93fb1eec56c87ac8afb1e6c21e84b709ce17fc32685770afa2c3c08289fc970717fc2bf864c94e302d438448d191c61ee44688a14936328741698a850fd125261a28949136129660ad84f494a30b9c3924a2985ea2fa2125c52d0a0a092a4ebc2e50f1126a6172877a927b20b4425877492770b94171876a925f1e743cd884b0ed124463ce891115b214ba488cccd187e224e171878a900b0b4c29747b797de1f12292c27f0e010ebe56c87f883bb077c49e406383ba17741d78ce10ba61f6c031875f01a226a448881dd0ba60ebc2ee8ce100c61d7c3ed85250d9b03444808a568a4b07742e983af101a177467087db00c61d7c06889a90f42149443d86cd10b61edc058878105a60b8c3fa88d30f7e22a4421820b03c11b361d781dd0ba620344d4889303ba17741d78ce100c6174c3af843d129a1132292c3af03ba174c3d0826f0bba33843ed80630ebe03444d482e50f020b4c3fa831b10862a9c0e381ef03661efc0ce896900c207821d7c525100a0ebc0ec8b8312750ebe49783af0d9a201403187490f4e034417389110f2124be366880503ba17543ce81d9170607742ea89d7075f28a440283af0c461f2a1d7ca2903ba201453886cd0f1a018c3a683af0f9e0774031874d14e229443ea8345125d294621e894d11e90ebe223835f008614e41c28505070e0ebc56884df085528a640286231277294449d80d114522962676c6dd180d29664028ced06361b3452c4ced94a224ec06886cd145a304437c493b900a07742ea880912760c6c661c2d30fe1))) (q (q (ReplayFast.packedGroup 6 0xb94164877b10a2104a118c2310ef50866265851b05ea0c646b1894512f6334c2e18d610bd617b412f815301dd00ce28d80e91256148c0198a61021a0b9c6798399129d00ce17382f51af20f243a0873f043200ca291cd570862366c012821882df026428d88e1033a1ebc0d9816f13d9117e51185cb14bd103637c819d11250db651185cb18ea0ab210cc319062e01ac6b0887883c335b41e284cb16e6365420c881b07de363c17d82f91b060cac243847d140e31546c6852311a9070e17182d30f7607843f840eb898e2d4a074cd0d03860864440840d10de03a422e883906ae1154431889506d903a610c88151a1a070c206886f01d2117c440886308a620e41ab8745019a03ac29081c70dfa0b8c50187c688bf275c43187450b7227fa074c219102a070c20683fb05ca117c3c4893f01d20db2501c1c103f209ec144806a93d3221c5b387c6927f2054021893f019a1bf44cf8a0303a607044bc81f904f60c9249fc74501da27a449f89fe881b03441b6c9010df908661b6821903863434438840d0892219422e882f06ae115444a8858927b14f4611887284330db40e18d0d043203a44808a5708aa117449e894981321c243798c230e76274431884890e4924f62248700855f14f464784cb127a231c61187828433307405f836d08aa112468682af10b60864433493389961082157cc1d01d60334010836d08aa11740e182af129220ac611885d0a7a24ca4a4c4cb12910abe07580cd08ba11242ef8c9104930084157820104920a5c0358289189530760e18901183a2382647c82b1846217260ec1c306da240422a8449183a212e380870910961bfa60ec36d03863074297890108922b643804c5f98461cea625cd2310d130ce0eb81f8983b2fec49f82b5181f0c64666806a86db0db40e18b5d90162d745c0c2d30fe52d7640582e30f7a25e439549e997f62e0225ec5bb0d2a073a206c9010e550db6686840d097a130c265880901a2111c1b644bd881a343440684bd017e034440489e9100e114c625880093d320245b98810928f107c2e4861116ba148225ec40d13d10716021871d158225ec3f2880f127e14fc4a3829700d612f40e24b8182ea01aa4f4c1c313c3240447045b9816a2fec49f82b5063201aa291c593175d10362918d0d081a2e042dc80bf01a227845ff8a97084a0d5c4f44b8188a633ca2dcc40d0a46070c5c0845f0b7227862658a968b73299c54880b517f624fc15a82f5063201ac50b8740881b148c0e18d0d081a02fc01080d1019a03ac2dc845310ae216c26584210b922c0442e853f12670a5c49987088b73117c2dc889b099612ba44dc4af084a1a9e1728d988b7b278435785bd0c220bdc3f48c4b0fe116f62e485ef08421fc22dcc4b70bfe19342bf85bd0b720712206c52303863434206844708a6215c42d8ad90fde24fc4a388e30e12074c484889b05ea25ec42e440d8a46103435384cb18be12ba353c40d098634341b181c3086a117c35389e185a629ba206c52303863434206885b0d5e1134353c0b517f6303a206c5230386307462f845f07a21a9c2068b0b05ea242415886f30e02071c4f04b0b8b86163c17182e50bfe1e0c2bf876a92730b94585877c8d4f24e440d81e50c22170c2f585ed0792163c2ca8c3301da054c19884f7077a01f436782e30d4e09da619c93f003e00f4035831912121bcc619870098bf10f44d44c1d8a46070c5c0845f016a2fec60780b517f63074076817505a61ce43f487f105ea30ce1ab8cd2983b007c4814c0f896e24fc4a385ff0c9a01ac2de85b919392fee01e818101d92e0621e89010e112be617a89a695e30b9446dc2e70f0d20f60ba8c1c8a472bc45c080bf0a46086446d42d1808614fc14b82d08a47070c5788b81004203346868447017e0b146be8866858b1cb416284cb1986132c1e3836719ca01ac0368bfb10d2163c41e82f515ba0acc36081c706b2148a41ec58f09962be465a89790e010b1641e806b16e6339416287f0907b01b440d872d16e620f45fd88690b1e2c0459f85c30bd617b46194bfb808614fc14b89330e012e0666781c28e732a9c39c82b09617132c3b9877712f618442e18331077a0b8c2f585ed0b2a329413b4af183860fec22f8a0b81a2333a357c7f5058b17bc58541e1833a1c020e1cd0d058a070c408881510162034224845d08aa202440086af100d070e1628d0d038634cc43a84610bea21c422e882f089221941ab845510b20b94171877f0f7a250444a8ac283870b1468681c303c2282a561c2b715860ad20f0c1e11246115467941e19246078457749e985ce20da0f0c449152e2a444f4892a83870b1468681c31116112422e845510de20e4431846113ae280c126831711020d5c0ce81e1056e225605f842283870b1468681c30f4a112422e86311a35070e1628d0d03862254172878508aa1dea44ac2e50f0a1e04224845d0efa24f461183ce83870b140e1457d90d6115442b424d85920acc1268cfe8387343416982e30ff2356c0e184550f72067438441c385a61fe41718d0d03861efc0ce8cd0838734340e182d30ff20b8c6ad845d0afa22544f4c4cb033a25640f082b7129302fc30a48958f661abe1ab8d6c8afb333441687bb033a25644b481e1009a0adc0748a1508f6129c25c839d112a06a44a441c38892111c43e81c3106a) (ReplayFast.packedGroup 6 0x1efa00fc01f10160b943bf82d305c61fcc65b87bc803f007c07780bd023f192c581811f15dd076e2988946823f1c7454888a9001502f6077801f01d202f408f85e10a6a25343b881db0bfa317417687ae83b717fc2518854823f03bc00f81db101217d465581e1101902f600f80e90bc203bc3c88807017a1f942f7829d023e03a42fa8cab101a08644528808843327041aa8c2483bb0d8c69389c1101102f60778807003e03a42f08791017a047e29a87ec817b17d4655880d017a22fc40440ef803e03bc0ee864b0a76299c548892b05ce047c39241dd81de0774074894d1469077600f80ef01d2076c0ee8631129a0864118c2e50f050866074801f03b623246a082e5129a1c1c3bb87731186361a0f0c58f19c5077640281dd0c6235040f082e5049a1e043c182f512f5078666680b512ce28ac126831700d5077631885471191059617187b681df03bc48780e9003e178400f80ef141205920cec26f198105960778a6702ca218417487b919c226a20b2c2e701e72a1441b40ef803e03a42f080ef01e614d45d68911125d03ce31887a30f4203cc45f879c81e71e8431887a3017a2acc29740ef81d2007c686863101de03cc39a881f108a21ec43382d304de14bc12682f5168903ce40280f30c6212bc4d484cb118e22fc3c140f38c620b8c65b87bb117e1f02077c0bd100900ce3dd87b318461f0200fc033003e343443840c98946329a049c5ff14c225ac2598a74811f04e4210401f803e00cc6ac401f803e00cc149401f803e00cc2e3401f803e009653382e500472fbc46d401f804a008c00f803301b2023c05a82e519f1009600f8033004a02d422682e5016a2602012c023003e026401980d9004a26a404984ae804b067456485f5004a026406c809387de10140dc8a85174232c4684832b03e9009638089411b11008e00f803301d2034401180b508621b74283844c8047034400f8099006603a40118cef00fe304417a845e804700cc011844d05ca03ca011c0d10bea007c04c80e908621b744a081a305ea0db200fc01f121e007c011879d099603a401289290ed205945ce4025803e008c3ce8d9309961e4c3cb80330f4203a406c879b125e35b41f78615017e259c0ee80250f2a0d6c6b086bf0d8603bc3418153012500961a288af11dd008e00f82d30f1e03a40128a34803f007c1e88a67003e008c01980e901b22534047caed10360b4c3f58a6f0fe218546b683ef13620d9c6a54023803e299c074894d003e2bb400f80e901a200cc011407f85a61fd2011c2d30fea244c4d8401f85ca00cc07480d900fe007c5488781083203246c083670761007e03f8033003e023c5ff401f80660784019841904da06744b3881b099603a410d8959003e02fc5b988d0803f256410d896711a2132c61f801f004603bc15d815305ea0ef40758331146225142e185eb0ad9078620c826d01b2361420c8a851aa10676171816f8f7e050e0ce8a5680ff00cc074807f0f021df454880c901e731c46c040c987f61414118841280ff00cc074807e811f0b9c52e407f983200964b380d10a4610c40ee802500d60604077807f024e161421740338066202c5c0851b05ca367c3bf40338a3603640198791102203240ed880901e61f9416e8771016a023c40340f3899603a40798807016a1dc44708a9105da195c3d780bf145225aa079c16f1aee1dc2064c03310221ffc40180e901e61f944a788090192050c40340c9899617bc06c8b1716e62ebc05f8593054a03c406481531a5e19f2079c03310221e44074894f1012132c079851b127e184417a824c81e7253c4048b73017e1d12019c03314ce00cc07983fb01d20de2019c0f3006602d4548803301e6076c1fd883883b7034415b8ccd123500ce07981db121e2a44074894f152e132c1fd8033017e10842e48adf1289076e07480f303b624a451a41db81d2253c079826d07f6253c25784cb1b2a206c49d895903b602fc514825e83b7253c10c82b481e703cc0f087f903b62b6443541db81e6078406881db11d907860f08b5301b2288a0f0c0e901a210c406886dd03b7069415b40f381d203640f080f311122a4c39e851b01a210c415b82b515860d8c0ed831900d6358407a818105d61e120f0cd5b01e703cc0f0851b05ca16e43bd41e181d2146c05e851b03c2103449741e18a3603640f084af0e0206746c440bd81a210c46668ac3056e0ad41b181db063201ac6b080bc81e703a40798b0a96a7215c56c87ee961703644a78a93924633cc1738a9703c21e9a079c0f308c22bb407480d9129e288e6c981e1198503ce17285f501e61dec6c289410e1103ce07480f31ab5070e11487c281e7253c0e187690f3a259c2658d6d16e60d5c05f879501e6362c6b041c3929e146c06c81e1038612ba4a7c0d10e8b03cc07880831209195e3a2880905da1ebc106896b059e0bd418c865712f617fc2bf880e8287299c3f282db0f5e17bc28d80e9028620242658b01101e15fc45d8426927f1ffc40185cb0b9217ac2f6841f06ae06e45328515055a004c1d58a9291270eac63b414381a2050a1bccaed129a109a0a1c43106c610bc209841508e60de4272814301dd1d1621781a70e8921e603e84f69073146c2dc84af05ca132c49d86ff041a25ac16782f50632195c58547458b0a0b3a2dcc0b50e1206746c2425f85c6)) (q (ReplayFast.packedGroup 6 0x2c8c4258c550c0e173a435c0af055a06c4352816b16861c8c4fc89731096172464c8b22909701a401d86650b9e20e62f586da8cfb173414f82a100d2268c1a585bb0cca19f401d8053164e3152340c47b05c6007c5c1874a8cd3007c35381b705a620e43a787ef02d627e439180af013e2a944e884f9001e01dc20580cb06de1a04334803a9073007c353884b0e9a20e43ea484b836e0b8c4b3884b0f361ee44ac88e3051201345c184b9094e2dec458857b045d212e35382e3003e212c41c801f10ab17d4674484b8e9620e60b589f90e462a944aa800f100b06c459141b785c60b9400f87970eae06dc3a3877b0eee1dac0b589f9005e0f54402482d8c1e1534364480582d61a9c04f8aa51a1632220dbc709036d1fb62f684c70c211e5e19e83391032268c3a9424987520922384c47b16d506de169801f0e121a9c3a781b715d91d5e00c87290e461c0a384c01f05c61d5c35385f512821c1438481b7954a1c8c4aa81b703562c8a3abc74b0f722a940db81ab0e4625543538b228e8b1cf43e34395872a1f1a39ec96b0df91c6623685ce83ab07040ea81fc8cf3197c33c46c58fb61f743eb8c230f9d0e4e6ae8c2b17aa10c40a684e50726128c5df46af83821bfa2dccb03182a2a8a00fc5b9003e2f8a353c4cf14b109de19884f9047609da352c0b317a11a2e0518ba88d0729543c243c787920f1c2e14657867214522dec1c10e4116e600f85b90f561f2c2fa82e50eda0b4c3e489410e4116e600f82e30f950b3e2658c12828f0b240a382ce8b0b0ed42c343d993021e020a8ca450b2e054437d83d90cf50ece17583b30f0915c617489568adb1f1416c87ac86db0e941b6453d90260bc4162c2c50ee114ee6188bf90c1d14c60518a6a828f051c08445238f82146613f873a88bf14d4478441b8c621f0207fcc73183d01c624580b1064a1014343865d07e6058c07f84f900e2045a206c6c510190b161628a6684ef01f402e8c030d4a09da0e1c1c30ff10ece17487c305b21d5a1d8cb830f850ebe1718379964a1eaa1b6cb990ae9077616982e303ba1f221a9c4a316f10c9605889ed080a0fcc68542d18f1e0b1e633878a858b305458142af88360d6a141c2e31ace2bb2136c5e3168230c212fc349138609261d6851883ef01ec34541e180f221e20eecc730f5507165d0803881d30bdc3e4401f803e03a2077c665007103a640a80bd85c60b94019c7890f8e0b4c1ca87fc803f007c07480ef187600cc40681dd100e02f4013804306c620044e081c51011077661d88c9159614f40ee40bd91e630ec40381dd100228840d481bd017a1eba0e2c357058d00ce074801f01de30ec01981c511e620ba0e2cc3b1abe2194438893d0bc102f629e89188067007c07780e9017a010c01988c903ee0adc07383b2806703a4077801f017a010c1b189c1007a00cc66681c5019a212c035899f19ca0bd42978ac103c10716480884a817b00cc00f80ef199a02f44648acb038a14f412480cd04be11341188c23195a348c37981c71405097e4338c4b0e02074c501424992021c043798c5f14ad02f600f80ef01d2357c1b280bd0a820d4a05ec01f01de03a40198d5f0bc202f40f0c77d10ae26e441640bd89960abc42d88c70f0100ce00f80e9006600f402180bd008614aa05ec0e9003e02f40778ccd03c203340358ce50a5e092456c8867156621a2124cce50a5e075c318853d050607ec56c8857105a1c0443681c113de15c43dd41e19202078448280f083c31c044a48a56806703a400f80ef0066232429e894d0c9500ce074801f01de23cc074801f01de333405e8903019a097c035818101ee09240198a5703a6267c17381e1064a021443d40339292074c50181e105c600ca12fc1d719ca14bc0f08ad910ce312c501870083c314f40f04249819a219c38081d3133e280c124853d189508666a48420838b03444808cec81df007c5ae801f01d203bc13682c510262a4440685e30e3a007c07480bd1012132c0e281db019a200410c825e84db03bc00f80e904da02f45268a9684db03bc57880ef04da007c0748ccd05a20db405f80cd06f200f4021806b19ca16f21bcc36d019a02d407b818100d6075c6728bdd140633ba1b6c0b501e22fec48242d185a202fc1738d7a85a32404528426d803e03a405e40ef803e03a4077826d058b02f46ba426d803e203450588090996076c400871d13c202fc06684210432172412fcb01101d071626581db1002010c07a818102ea1ce417a81c481df3434077421980860b120f0c297040103be074801f043203bc12f8ccd089a010c0f284af05ca07841368783019a0b1629f829711ad09b607a8905056a054c03682f51271097e07780d101d20adc0e389c106aa148422640ef803e086466680e9017a2534077887d10d60ebc45f896705a2220a077c36501de132c56c825f0fde2dcc05f871884bf010c672896700d6060407a8353196e02fc29f8b7310ba2d9c3dc40ef8086219c42b8cc319ca259c035818101de03d210cc0e906c6270412f8219095d097e00f80e906c62704666894d04be330c2658ad90d5e1fa40edc35703b5097e672896700d600f40c080f5017e32dc005899f05ea097c2658be884bf20b442b87bb068a06f428a42198996226c05f82b505ea1a9c66940ef817e0b1205ec0d11382240436e40338066) (ReplayFast.packedGroup 6 0x6760ce82d30a5e0ca45b38a650f8a156c54889510e490a5e29f82970e66075c0fd47338a7e0a5c645806a8e4709a45f3433b8676147238ec1d91876110456a47098c020ca41fd80068d4f148c3c140ad815a1a9a376c27f0e091b5e17487648d0f15842fd467d8ade17ea2a8c2d90ff110a659d89f0881b052c14b81f8858f0b1c3b440cb813e032a0d5c21f0a21001e0d580070a790f960578afb013e284207ec67b15021b5c541400781fa001c0d581b90f221f2c17a811a810b02143c842478b062ba2102c23f0a3d03f600382f50356201c07e82470f22203c00f880b0ea202bc38e871b0ffe200c552848b090e11f43b882ad0b96173414e87cb13461f9439982c90596259c1028105052e0d2c1a2891d120e2004364853f0a96158c574855107ca16242e042478356007c40588070ea210341238770881b02bc148c48b13d9091e086801f0356202c4038751015e1c6c3ff8803154a121c23e82ad150e299414f85151742228439985630d9103f60d58807003e202c07e8aa109161dc43a880af048e1e443bb8722848f06ac4038007003e1d440578723003e1d444058bc706960bd4057871b0ffe200c33e40fd8356007c4038aa50ea1001e0d5880b100e007c376840d000e122c3a880af15f6203c0d4871b0ffe0a9c384879101fa1f942f782db162e18443d788eb09da15fc11680e5040a003c0d882a5048e0b0a07ec80b09161dc40d4871d037a1ebc2bf82910f95001e00f8751101602bc40781a90e361ffc202840b013e0a9c2e480150c22133c0dc879107c605843b880070fca0b6c3d788eb0afe08b410281b10586228434380fc87c7102c27c80e500ee2d241b783e3007619ac36b4007857a0054003440d954206ac40586ed100e06e43c8840d0fca17bc214440d9016103424587710eef17d4042440d803e1d44057840c800f17d438d87ff021a06c40de80068eaf1aa4179440d881610341a28800810b0214470442988521f2a399c29d0bea1c6c3ff82f30d5211161a58906885325143078a8b10121624214880c881b10144e885c910121844545844509861032376c1ab100e007c3a886ed10151c8e4b187e48407121c10146ed815e1c6c3ff8aa5055a172c2e6829f054225bc4a289a3099e13b44fc80df00221a4a340c907173d0a464b48291115906ae3408a9103562c0c1698d250a5d1a9e01680e48d03020c4d4808315da1a040418ce08d03020c6c240fd87e20fcc07e45298af6083c11640838356020c17187bd05ca0b4c29783cf9ade1dfa0f6c4a71a1d020e04182f503560b4c29782e505c607b41e7841b84ee106a0f6c08305c60b9417a81ab03da1dac169852f042f25ac37f41ed81060bd40d582d30a5e07b413b870e83db06ac0f682d30a5e020c17a801f0f2e085c1ef82770a5119f657d89ed055a11ec24385cb120e17fc16486c90ab608142c685508a531eac164852908f617fc2aa8983056514a60b584f8842f0b4c29782f505f20bec10b827798d609fc53082cb020a1bb210bc2d30a5e02bc2fa87b50f5619ec1648967040a09dc0dc878b010a339415a821701ae152c6158a9f06821eca13bcafb13da0ab423d8487153e172c2ff8c310ab61542041c1ab03da0b9404182768537071c53642778c621db43c1816b0cd202bc57d87830ee61ddc383816b14821da412a87810b1e2a2c2e185c90bd6133c59e8bfd11a9020e0d581ed05360b4c29782770c6202bc29481a91a7a020c3ee42038692102a041c631199a25a402682890466156c5a684a7020a27bc095883301061504101452993da0ab423d896f0bfe130c465429b83da05ac294829b0cd309cc198429b8e261f3414d4529835607b4169852f04ee007c3ab852900da34da294c0af16620a6a1eac48707ae13e214dc0af15f60f1c0b58529090e0a6c26783d48a53101420585c90c1e18442c8858d06922a0213bc2e308360b8c52082770f550a6e5fe853a84ef1e2c2d2870f0f620b4c29780af12ce3334672806b00da14a40d4829b0f7e1ed438787b102d609dc2438668853714dc0ec829a8cd32ff46004277880a27442e487bb1516183c13b87be8a5302bc57d82ad13da172c4b784870c1e133c61844d595f6227a13bc589085107b60d5801f05a614bc0dbc2e50e8e0b8c33441ab836e33cc0db801f0a520b9c43b816b015e039417388250e7e213c26a8afb137607b417d82f90356121c0dc884a8357003c0578955081613e4591836f00ee06ac44e41ed85ce02bc57d816b01ca213c39f882505c634c40f68723015e2bec0b589550d4e172413b44d5815e2bec0b580e513762a9415684870b9619f4532802f005a241c56e882c87ab05ac57f8330818300ec0608d2a80d3173414f82a100d216ec332803a84ef09dc30741b7836e216417187bd07aa007c3ae82d30fe602bc04f8aa512aa274420585c907e200543ec82e30f7a0b943bf87330e622074420801f0eba25a403681b111421ba456e861116521352334c8550e9506de00f87970eae0b940db86690e8e1dec0b580eb0d021c8e243884a8d031dec39180bf015e05ac4fc87770d4e2a944aa84f909ea2744205800f0b9201dc1b784c3095e1dd444e895f197a1132334c1b705c6007c3cb87570cd211ec3408b830f711a0623e84870d02212e0b58b43015e1c8c4fc867d0d4a0ab40d8886b05f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c319800682470bd406c8063033a106c41587cf05ca048c3ba441b81b2180403182e3065218cc003868d0dda106a346c2e5095e1a3426586311a8e1e0a376c1230fb21f5c13bc4cb1a8d048e13b81228d1b18cc3bf468385ca1dd2091c4b7059617fc1648c870aaa048a301c351082d0e9666683a48943018c003449f808e1f7222dc1c7192d110e17382d305ca1c743fc43d98f1630fc3b443c386a210421d2c9e500150de660d84e485f7119c1fa841e83ef118417d81f70bea0b8c17286830f850bee0fb8922835f06bc44f41f785ce33d417d832900c6180400f81f705ca18cc3c380b511990cee4cf873a85f733d4031819d0652180400f82e70c66218217cc7b919c21dea0fbc45b00c6007a0dbc6ed0e9d05c616c876e81d3007400d8520815b011c31b8882811b15bc287408390da03443b24047808e020c057808d05ca05c2046c1b708c1020e0db808d0bea011c30083fb06520bd417d82f905ee03a43f387170fd6018c057808305ca21ac274832b065a02fc4fc86cb06761fd40568a2d143902b60db82f705f60cb402380af0fd61c5c3f38b4f037202b45708c88836f011c17281b703ee02bc0b841f7836e1744023870905ca023406c83fb05ea0bec17c80af0f2e2b940fb82e306560cb406f89f9017e0de427485f5145a0e944b58b4b0d960cec52b43a58f6a1efc365833b8b1e2c042d98077167107de02380af15ca03641fd879703ee1f44399878c83ef0bd443c41b780c60b940ce80ef81de1e120b8c04715ca2cc402385d10cd20f1c38484e9011a17d43a041378ab2069c285412393060ac207fcc871822242c15d408d8b4a018c250404780c6011c046804705ca03fc3b640ef84522482046c2d30f91011e02381b701de0b942d284a10bea1c24274808d05a61c5c3f587f90fce048c1398263026e1fd40fb87f107b2134c268867316720aac58441378fce1fac2fa83c2824716940468331008e0b4c3fc87e70fd61c5c25087090652109c25881b701de0b9427481230fea07dc3f883d909a6134409b80550b2205c42d985b10c1e1a341d28838826f04dc19d43d983b22baa0fbc0d1120233ba09bc1370c0607dc2d9433b964207dc5a340478e1206742d284a1011a06dc17280ef08860ca417183c707b209cc131833b008e25e4668404784b61efc38787b103b20adc02380bf01a200f465a81f916e6134c0d484d118f90cee1e385f509d2163c19d83c287b31c242d284a1036e0b94077819d011a110c17183310bea13a41e3812307b232dc3df87b103b20adc02380bf01a201b43dd83ef16e6134c57b84d116b205c41558b090d19048e1e3858f151616cc2d8833b0b8617ac2f683a500f604dc09140ef893e0b942d2808d05a6287438b80ee893f169424f44298f7e141c47441b7836e0b4c3a741b78b4a06dc25043c38b1e2a2c61285c30bd617b421482ab0a2228842b383c28b8b0fbc2e2484b816634b21c2c539070903f654e80fc8b8b171467e453b878e14ea379c58d1a2501a600b8068864b23dc19246cb8bc6212a0a8c3c902a11036666840c8c7b2a9c36543c3803a2e8a0fbc3c303ed0db61e1836c872710ec1c94047999a011a0a0c1e50281181e2ec8d6c801300245014385888e0e121dbc32914cd0d461db8350893f0b94250808d0bea085424f80ef0ed2250437c40ef8372195c077449f811a0b9410a82e30f161ec4077c26f06620f1c38484e90372182c5038973093e0ab435280a30c7a2c842f6851516120d14077449f8b960a845908ba10c79110e2fa878514aa24821d7c03d03f104262b38442811b0bd417b808d075e1f22046c2e50942127c04682f70e9e1dbc384818509620cac17a89d3134e1fd43f8858f0b66181c61083d316021fa426184590a05023624f82e509420bd438484e906560b8c44d89a7154e274c08489670de6262c04646f385ea274c2fa88550f7e2bdc1f786071602173c1548b588213274c55389a70ed61e043be8c251b321164084408d830a25e44b4803d009a023438083e914ae308c37948a9896217fa44dca8f0e9512b6144899a893f0b9417b84a10e12127c3b784b105ee2dac3c7449f85ca0bd425082e311361c2417a82e316d612c4256849f0ed6298461e489b8f1625ac37c4215802e006c385826f03e5008601080d300d504260218959059622dc637810900d6262423b82148e83212c3088b290e8121e65b7886b815e0cb406f46078b1e0bd4303851f15c6086242ac74b134e1eea37bcb290dee1a7a334c1670cd1213e5538a32909717ac2f684288e83183c3088591167105960b287fa8c7b18f40b881c911421a3a214c5c908511cce5a7832d15ba02b45af471d82ca1e1a33ec7410fe918f600b8da0894318040ce83290c8d1006249867c833b1c24319863d0e660ca4533819d0e12212c06c82e7080221fc38e87e0880306743848b670f8a146c05785dd09d2115c41b89b30942178451284010f0d115e22b88f290970674384832905ce1d9422d8c3b16ce1f142008a90905b1a5c0e7419d8e1218cc0ce474182de1e020cec19d0c7b18f4384419d833a0b9c3d3888505c61f1413787410e120fec1948acd106e0b4c2978a91140e009c416884b0fc1055e0ab8b8e90970fa44b4482d9a8a0cfc5e345198a321e0a3bbc1430f010676487832917fe0674399c2e71109) (ReplayFast.packedGroup 6 0x1eba1c9c45308250b861c988130f5e0b843f243b786360c1444680ad10250cb60dc8ba115c109a60c7817b003d06ae09a85268183305c20b40bd8752143a033cc51098634745ea4029837e318a011c029004602f2014c26907a209a40d5802902d618845c0402984d206ac196862105a600a202ec4e118a500a649b87f300520cc413183d5015e27e433480df0fd61f9c38b8a310436008c03388910bfe156c4f7851100ba003c0d880c0865b0b4c0d582690c3e1fda033cb430a9615ec37b806684d306ac134832d0c422b4a196c26902d60eda134c269125a02fc554426991ea06ac134816b06590ede6b8862103550cb631087d880bb2bec5a886710ce601743318b091366003c01d426998e606ac2038029066209a43d5417185d605c20d5c3b705ce0ca45818ab5124d04b610e81aa810304b4040812886072d344bf85770f81068e18d876c8283233c28741399a3a10c203bc34b113d01a618d82b2805300a401182f505c60b4c3e3873d0ff900a619680af0052018c1f781390282008c03b83fb01b20cac16989f901be1e5c47780bf0022068c49687eb0c3e1fdc31080690fe5068e057806311de004406c83fb0f2e0b4c19583ef0272050401180770fa2187c3ee86210fb201a6181805504861aac03488cf0b6102261e3861b0c42138a014c32d00520b8c16984af0f7614943f84029804601dc05782f509b60cac17282e305a62d444fc80df15f602fc01482b50f9100a606f80bf005224b43b640298c3e022417a80df017e0b241658101005208d411f81a3041e24b43058ad10e2a1e342c1806b0b7a12b2014c2f51686032c4c38a7f0052148c22b889d07be126226ec5f10b9d136e03b86211ae5115e606803108ad01de03b82f506522aea24fc3df09f112662d9866109ed0c0e196898706060f7c4bb86b509f2157454f4461934217fa22bc6ef09ad1026635839c880f187c3ee42518aae09442d0420787e21012044c4df0111017602e869d0cee1bac32e866701ca2bec20384d7040e3034001803a880f19dc3758afb01ca2cc426b84f7181a227400884070b9210220b3cbcd0f89050620c872c827304f404740cb826a2d8203bc45700ee008c16c87fc80ef0b6424c84610bba115c2fa82f500460ca438b87eb01961fcc0b5848909f2311c261813d0c36193c2c485990fea174c28f81c7047e0aec4c380bf00ee038a065c4570272032c12182390c5631043fb413988c2115c17a8139027a2dcc3f884db0c56186c3fb858906563102065c4570fd61c5c24c82f500462a9c23080d9130e0c0c03681670d6219fc31587f704e6032c3f881411886186a0a0c3fb098613f427d84dd16e6050403580bf0f1e075c15d40cb8832136c30d85890b6616c403b85f90196038a24cc2d908ae1f22230c55108af0bd41e582f505920ba40d388e8888716243884217842e1daa1ecc71112ea23620d1c7ab034623a21e5c96b146e1c821e3c55713050ece03a89f887630f1c59885d10d962ce4308422984521454622850e81ff041407f43a5804e2f7a07fc12d02520134127402385ca02b42e88709008e03fc05685d10e1213a402383fb01b2008c2fa80af05c61e5c572863710921e0c3e086cb09620ec45a68105124a0e921d8c8a90f050e9623280d907f61e5c0578abd1346255459e834b093230d437140ff876e0b4c07f43938ae215b217bc27f0f550a0e0fb827785ca1dec194828284eb0eb4287422989062e5a0fbc02501de18dc023819d85a60b9417186a70fed057e3db878681ff18dc3fb40ef815a17443008329003e1c243ac402586520092056c0ff015a0fec2fa80ef0c020ca417283cb02be0b8c1d8415f81de0b943c2815f0f8608a4230415f81fe03bc31b8b671105048e05b8bf2815b03bc05640ff81de22241d980ef81de03fc5658457024503fe0ce80ff01de110c318845102be03bc0fb80d908c233ac13a84b706e617fc005855304fe161a13ac2750a16069c05b8bf3028d09d61cd8559028d03fe221819d01fe1e341fd85f503720b9413a8ab881ff03fc50e870d05c60b941ec40ff888618c424f80ff074a09dc341872681ff07dc13b80d905ea0bdc3fc80ff059509de3418443033a18c413b83930e1a1e8c5b3878b05ca1da461f8a1c87270e4c1d2849f85a60b8c3fc841b8f820b9428c43a5948207da1c9ca650ab60b9445d877e84ef07dc06c82f505ee1fe41658c871b3508c624f87d48247180419484a0815b018c22186010652217c056800681df118409182e501dd048e2218123033a08c43198601072508c6091844303ee1a0c318823104aa1f3c3ee8507074a09dc39543a584aa1f5a118c6c501b20e920cec41b0885048e221863109ce110c09186330c020ca4031800708760b942c287688247110c31881f709ce048c22186830c1210ec2c2819d04611826304804704de2b3c42c46838c66110a273c123088607dc2308631083618cc27387951066290441744e78c021a0c11882e30fba12dc4b387c10bfe139c46546838d061e7413b879e8d0709bc01a8a06833b09bc56983308247110c0fb82f70ff218040ce8123083618cc1c9419d82461a34031819d105610ec31885850d051a36091841b087618c42c2832b05ca1da445989c48b0b33ac25b8c0b001617fc2c2840e846318c411845858a12161220dc6010652)) (q (ReplayFast.packedGroup 6 0x130c4be87da835f02c42458063080a17344f8853102c22a940a0802915ee1634634860e817301dc178887f12c214442ff81bd0fa61efa05bcc17131d01fe1ed8c7b059e132c24784f719b2055461883a90b6501de03b888100fe1e04172880d0c4619f203fc077110206bc0a187f500fe0b7c406862310fd01de05b885b0132018c304887b15f606bc10d84e90c02001c302832d0996219c03b83d5017213e4245878104da06e43ed87a100c613a4384809915f6182443d8845103e1cd40a287f5053a2c44366875f01ca233c54a8075113109b6422881f0e6a2bf428a86c906962b8205cc0b700c613a43008007035e182443d885b0c0a161c19684cb10ce1c2404c8afb108a207c39a83df09d614c405c87f51622291432e819780522bf205cc21b057a1f6c6b4885b103e1cd43af80b9154a04341794077865a181403180b710b613a438482af10fa0264304887b15f606bc40f87370e6a054c277807702d2065c092826d17d9065e05b885b00c60cb42768077154a058429884e90e1206bc10d881f0e6a065c15e82f385e600a4354419780ee05a406c80b710b6018c304887b01320cb4276840b09de1814274870915f606bc10d8845103e1cd43fa8af51622226454a85b307561bca03bc0b710b6018c304887b01320cb4276840b0a6213bc30284e90e122bec0d78845103e1cd4303878102861fd452b8b11032e24d403c8a950b6615341d580768c0f02dc42d809900c60cb427684050b9a102c4f881530c0a13a4300800715f606bc0b18a5f00c613a4384821b0c1221ec422881f0e6a1e844ad82f50c1e1644618889907562a52196c605016e018c2748601000e216c04c860910f62bec0d78845103e1cd459f860702a613c402a83df03c22a542d9854d0d920cb43d0868302c61e02341c06302861fd42f7861105ea256a278cc310c1a0ea44f884f10b65181e304887b016e216c031860501322bec422881f0e6a13d427b848907be21fc4b086828c0b02dc031885b035e2c5c26787f504ba1dda1a0c0290d9109762458604835f02dc42d860910f602640318845103e1cd43df8afb0d4e1fd434e82ef10fe188c440896104ba06bc3af8341099e2cfc30386db0bd62c62303c6bf06b6181c34643418e6a207c422860910f606bc3af806315f60d0434184cb0d1b219c6b487da835f018c57d81af06821a0c355859118622a54243868c8d5716bc2d884eb0d1b08744f64683967e09aa1a0c0550d1909ae61883a90b6106be0318afb02b2133c5b183d501ca2e14308896f0bd60ab45e781ae84bb182443d83db15f6211440f87350b6a16bc12d825d04d60d042678c0d02a61a0c19b43418b1a0d042438c308d4f0b6c3df469d8d3a1efa346c26b15291a1e2238a3e855f0abc03184e9036a1662157c0b710b61d7c05c8023101a18d443f816f85be05bc3fa41b58c6a0aba05bc0b70fea06d443e82d305be1de20dac0b70fea06d43af80b50d1906d605b87f5053a02641568a570b42182414e82ad03520b6c3df82d3101a17743ed82870e6e074c4a981fb004e150c072804102a6292419b40b7816e1efc34380b70f7e0b8c40685ff14ae1f6c2ad86a7036a1e82353c305133d1a76171880c889b0c1416440b794ae050c05b87810c120bc443f896b0d061132304c609101a18e42cc468d85ba1e02343c2ef10fd1a0e18287da8d0326343ed416f85de05ba33ec2f110fd1986626821304160464117464f887a104a315c0630d011826274832900c62ffc17282e30f021efc2bf88bb10b61c2430445e78bce11fc2fd46098c3e2202302c15509e9179624589dc83ef008c0fb442d8ab610b22efc7f505a620321d7c1d3075e189a03fc14300fd17664ef806b009a2ecc5d54509873a142452b45a183721e822ccc87f0b0f0bbc17882df0cf915de109812a889b21ec40685ff0aee20c4229880d089a2fcc5f08ca0889b113440645778ab60f6c4cc87bf0b0615dc226c0b50899161631a8633055d15de1b38cdc884326d425642af8c3a007a110c421083e030c157421f843e08844e2457182d200bc27c807d03e915b638d88030ffe026457d88e1032e227a1a7c4b5069e32022abc0430a7207fa26ac4690b9d05060578aa5037e06c40a083490a6213522a9c4ad1021154623b89d88a4b018c4fe437986f218fc29245278b9e0d1c1fb452590ba149441483290fba32ac16f87f7049b0c1412645258c6a221422a852b0a4d0de6194852508aa18a46558ca916ee15446518c5118563474218842b019e0de22a8c3291a723252293c2f10f050fde1fb83f51776335404645258c7e2172291ca9b0d75110612387ae8433176410c424b89d21804257845108820d842ef8801095a2024611880d0b4a192c12585110ab62e1c2ff424b895a308c40686010b4a06a40dc87910f96076412581fa836706cc0f745198c66187425744418876110425742478af6091a27dc8930a29139e4fd877089b718142e744af89422052256c4ad101e32ac3188c93182a2a42256c80f0c622c0a22bc5e50d0d101e35e86d487a31d2c0dbc1b70e8d084e626820b04250ef664b8bb115150ea630685c304722fe213ac3a904e900260e9800886071ee425b810d02d617d42e887b50f620b4c3d685ff0606119408288c1098613d41de849b0dca196c2f589250c210f1e05687c30c6a) (ReplayFast.packedGroup 6 0x189a1a9c3a1069a101c1f0418d831a0ee2199c2f30bc10a6e09082ef0f79099e13e8533044604042ab4173819a309a090c1210f7a35cc43b880b16ce2cd206ac35f01a9048609088771ae6202c31c82670f3e21cc46e81730efe1f6416e87f3060a095e247845b056505ce2d08877024235cc405863904ae05cc1a982670f3e0a1c45d855b0a1e0cfc207872b0fb2097e0e981f903f60df448b4257824221dc6b9880b04ce095c3cf41739016099c3cf828704be15ec45d81730efd099e5b4826711761dfc16e87f3041e11343ec426786a617fa12fc52904af0704395417385ba1fca0a1c1d902860adc0138ad68243216443b8d731016237412b8173053a17bc16d87bd0fb206e41568099015e02c43ae877f12da02e417a83330a36285402685fd0242049a0f4c29d016602c4051820908de0b0a0b9c8771ae6095c4058b350fe605cc3ae87d9060a01243de8b05036505ce42c8d73101621dc3f988dd04ae2cd43ec880b060a02bc0318731103a097c0e382bb017e037c070802f03d200b455282ad120e044c2e5868f164205ca12fc0af04be06e403181ef055a01d40f882610b960a7c150802d132a032c09d861084bf06e405780e1005e037c031873110822a940f782ad022609842e58b21163d06ce13381b284af21dc6b9880b166a237442c879f04ae1f64405875d00c602bc1d880df01c2097c0398b210bca1fcc18282b30536123a2f2c0630e62210416e8b11163d0ec62d0887500c602bc39880bf11fe1e643f982dd16220b6c579877f0f7a14d4143833705ea146c03683b084bf207442085c916661b2a12bc7d91ae6202c43b88dd166a095c42c825f10ca0fbc5b385250f7a01243f9425f9ad21fcc57c8ab684af095c0ec87d884af018c40587d910b21cc440e83b904ae01b401e82b719ce07e405f80d10fe606a44328b1115fa097c53d86148a0f076428345df826e234a2ecc31b09e116862ee89cd015a289a09cc43b027231422ccc5990e75166e26184cb17aa21a22ccc2df0b321fda10ec1f1043a07ca1bcc7f706f2166a2cec20d04fe051a2cdc8850e76166617882ef0f0609fc3e043798fee203c31a855b0e7606840d281a706ca0b242888309066634f40fd81f90082065a0cfc88306f21d8207fc0ff033d02e607f80b8809303fc024458781fe19822bbc0ff0bb1155e07f857684d303fc134421381fe084a2a3c0ff1079151607f86b6852f03fc14b454381fe30fa14cc0ff0531095e07f825682f703fc0bd428181fe0a0229cc0ff11f114de07f8c4e873f03fc1cf453581fe31321dcc0ff077114ce07f89de84fb03fc13e452d81fe25c2092c0ff0249146e07f8a48864703fc191428581fe0a12127c0ff049d0c2607f830880d703fc03542f78f920bdc3b6450b80321a4a108c7cb04221db2284c4cf164213d222fc0a717b5002e07f800a849b146c12641378a3604da128c51b04a1001e22f80068a0f155c0034505945a001a0eac1d5000d0a6614c800689e3146c6cd425784ae001a247c9d3000d0e161c280068907354c00344338866001a140c281000d11d65be800684ab095400343b9930a001a1dac913000d077e0ef800686bf0d7c00343b38b3a001a1cdc59b000d0d96283800683b3076400343638a36151a196c537000d0c9629c800685e714d400341e38a36078a158c52d000d0abe28d850a84db141400341b58a360d920d7c51b0a89065e28d854282df146c1b141438a66001a0a0c3b50772103a08bc483040d01d60f7807503e1005628880150a1d04360558bd081ff333438a40078b32001c4388d010c76203205cc33704b6277c06680ed13ce0ac2024c97112b205ea003c59900921d7c0038d07017212e4259878110b60b743fa8d770d1902e668380490ebe001c23d87370172043417682dd0f7e1fd407f839d08ea128c4c6885b016227b40d485a1050e17f4116820b03c605ec0fc895b007a0c2207fc20f0736051a05cc0070f02129c2844049800e11ec304887b108a207c39a85990286216c55282a700921e0425384b9073a152c0a04049800e11ec07f85990286216c55280b9081600540d485fd0c1221ec39a82ed02c2179444787bf07be05bc07c81170092012c119866f050e0c943d0416f800e03fc16e86810fe9050e00380ff0b32188c44080b908f6182443d84b70f0205844e480df09ea22f441880bf0986219c084c439085d03fe40680ff17fd02e605380af017103fe01182e50173216c25b878080ef018c0da400781721e040b7887f000e216c03b80c101722fd43c040078c1221ec084860910f6055443f8143032e06bc0d881bf15f6211440f8735000e143c3458bc2800f02e43c0887f07f6018c2748601000e06a40de87bf03721e8414389d50c1201dc43d8845103e1cdc39a83450a1a20c42ff857b073a03fc3fa8525055e0fbc3af826d10cd0abe03185ef16222c5c1528163152a05a41d9426d8306010c22380f6835f182443d8afb0a2a0d2413641978c1221ec0aa887f05562ae20aac565141e05520a1c8810c46203417180b90f021efc0a185de82ab12244a540b985e221fc05c885b05ca20340aa86231101058e32e819711a90556058848b00c6182443d89b910622744433810915f627c4422881f0e6a06bc3af8447055e05540b184f1186213bc2d9860f0b5e08e452d42af89ea))) (q (q (ReplayFast.packedGroup 6 0x148617387ae86830d64044c51d0a4209040e7408181021ecc3c5837d083211443d78b031276259c1a088d3063601a4367808886831ebc49d8b0301b2094c2ee87c7050602d41a086b681031e2c1be84510f5e2c0c49d8081176e0d5c0e380690f8e3094230c01f0f81020606c81d919ca01a42a387c7050612dc05a826d01021182228c9370f5d0f1e2d282530bba12c20d2c2b3034a23a2075c4c70bda03ac45a82790a1219ea1afc35f076a0f1c215425384a61eaa199c45106650f1e0a684ae84a71f0c12987c1078e1f1458186290f8e2a341e38b030f8a0bc43b582df0ff205142fc88fa878f17d41e3442f8946103a1e3c7c30f8a0f1c65942538b6e1f0a0a7c0d1087a301c0b7842f134e26441348253029e35822dbc6250c7e1f1c05687ae82631e94678813085270b7c19b83050ff104c609882930b6e0acc444801f060a1fe444182f506222adc445453983b20c9424783e9861e146c29c8a1a870f14fc1c3418f80d635840c783e901ea0d5444a40c7899a031c5b946e594e21dea370c69b0c5d0e1e0218459070d0df6505837c8a6f30dc27a437d8e021b8401e880903a601a41be8a2f0fe10df6370837d029614da370c6e10efa21bc01e880901b20a0c05a82e305ce0b4c3dd886d1a7e1fc2370c03d05ca202236fc909001514de0048700834309ec619403d8016068401e42b9861e0ae201ec90d0a6e07e401e851b109d1b6e20385fe8dab1084368c45b178105f60c7817d00d511861ce84b908c11b3e18d88c48d9b008c1fd828288370b4c20d87f68d970b7c3b246558caa18ba364c7830f82099c3fb46c584f219ec27a44db89b60d6c5d786bf0bd618ca35ec295066d1aee22b8a7304f215942b780fc86f30de42ff427984f213d203fc4cb1b2a106440d807f0cf630320f0c4cb03c2286235bc04308a603da13cc07b09e508762c482b083e707cc10e827883c3132c0f041518bde17444a2877d0c22131c3078589162e1c1c3b98a8b03b22c442c6853b137a054423a8bf70ee901ce06f807301c11ace08f888c8d63076467346ab8bea0b7c1788b8912861ff2354c3490d1906ee0dd8a788d4f007c25846878a7e0f9c1c442698d0e034413489048a27144c1a985b483eb133c2638a810ace1932015c271005607d20edc18900d5064e26581da82ff05fc0c9806a8d47126c31d86de870f0f9c1c34173808207f2040c1050101017e02f81728d3f00fc28d89a68d3b11dc25743a7869a1af4303404b977200ea006c00d074e012a039c0730c950d0600f84b1030903be077834080f303bc03c424f81de093a03fc0ef00fd058e077816287ef03bc1fb469381de2c32293c0ef0a4d0ea607783a88d1f03bc368422981de08a2346c0ef113d1a0e07786ca87cb03bc1f2468181de2fe233ec0ef0d6519ee077893480e303bc03845c581de171233bc0ef119d19ce07788988ce303bc66a466f81de2a7a330c0ef1801197607788a28cb703bc455465381de2e2a326c0ef1529192e0778b1e8c9303bc46a464581de2c7224bc0ef092d190e0778b088c8303bc34f438f81de0e3a31dc0ef0ca518de077865a8c6703bc36d462f81de1b3a313c0ef0cf5188607786768c2b03bc339460981de19c2303c0ef0d911816077865c8bfb03bc44e45e59a52217a2dcc51b0569146631a85188b43011c57343e987d20e022c5c74b00461eba2abc0ef0dd21b9c3608cfb0db515162e8860c8a470d7c62d426b914e09aa0edc5d703b503fe19480fe8a070ca42a243d986360f6225ec01b097914062ed839089fb1294460426980c209a2274c2bd0a45007e31c801e89cb13a432544e389d2191226cc4e90c91118e2748462897713a425d44b189d219321f6c4e907d912be27484e4895713a427141218a0604820c7c18f0241064e0c9812082f305e4090417d82fa04820bfc17f024112a626c8120893b127409041918322048221bc437024112862808120887f10fc090445988b204821f4c3e902410f9e1f3812088df13f4090445b895604820c2c185024106260c48120889f12c4090444b8c860482210c44f0241101e2548120879318dc09043c58c420482125c6410241091e31781208317062c09041478c760482091c44b0241007e30f8637003d03be07783650dc1047e30e86350c66007a03bc63300ed03be03183c507921472042c8bb18d62f2200fc0ef003e02b444582e705c60b4c1728a691965007e00f80ef023e204200fc5f501de2044256801f05b60bb43fc87710842021200fc121102a03bc40884af003e12dc45d824b0ab6320a00fc7af095e03bc408881500c6007c0908427028e091c1258122828f12bc2ff84a3028d03be1e780ef102612bc20384b709461dc421382ed0f5e051e3978146880f03bc2ee83cf10262e0c2ff8a3b0f5d0f860658c9881df03bc4eb80ef0bba1284548893b05c60b942138b83094621440a340ef85c60f3c07782d306071edc3fd40ef81de008c2ee830310c612dc1718b830f8d0c0e25084b70bba0b8c5c1812101de008c2ee8aa1060503be1e78063003e17743b2876701de0b943a384b7170617fc51d874a879f0b9c14dc1570bea16e20abc5f5152101e603c86a302ae09e2090c29b02420b7c3f982f1079d0ec66288ad485130a2413d806a849f162c290851d0d92090441640818102093c094437d807a) (ReplayFast.packedGroup 6 0x6dc3a844018ba6294a16cc3491472100216bc2e30a261d940db80ad0bba0a0c3008329005e110c3a782d70e8e12dc16c4443805e144c3b281b7015a1774141860106521c142ce84a305b317fc2bf84b0836f148401784430eca0b6417581b68a431b5c221ca5305060fec1e487610b1e1c8c017851d0246110c61187548a3b101c36d8c090ab615ec1ce842f8a1e0cfc217451385d20b6417583d0847716d411d85ae8647174c28e42bb86460aea282c58f07b60f7c1eb84290a0a325c2e1860d039a17242f586810a3a18cc0478bd28a0b163c1ed83df0996133c32d426780ca12fc133855b0b0e049206ac43901a913fe2a1802e84ab1f8412a83290c52092c65588bf1119136e68e8c50811f1334047441f89962ebc21485c30b96172426d841e860318bc35a8300826b159c2ae85d107b600d41bb850d138a16a468a8271181a170c09a83a8899311fc59b85e6896712342b544ab886e13fa24fc8b504f2185223bc1cb14d90236244834517420234201428f851e00ba230cc1b095d035e06b82ba81fb09e445a80fc8677032c33e404180821e1416f86350f0d05461a283490b890106274876d05b600bc1438623028e1e240a8848f00820cea0a8c2f50a3601b40a8433b992e071c35781fa8083177431c819706ce0a740a3825f0bae17bc58d832903ca0b6c017846106760c3c28d804100121cea230c5d701d22c5c2f7858f162230942148baf01560d643608692881f0b74309425f803e188c1ba87fd04be0b743c4425f881e1064311888700c60dd43fe829d104e1d0c01e8767028e07944f4810d08ce0ab40d481b104be218c57d82d5040617142e786530be21a6c30389bf0111103e31184610f1200f43b3886f06ea1ff414e82db005e119c15681a900c6209c3a1810d0362097c43183ef0b9e194c160865f0186025a12fc623050e18d425b88bb0ab6143c19f840f04be1bf2233c0af0556283443144618c460dd416e87fc86eb113409b86b080f700c41ba807b01c511461fa85cf08da1402221c759086e1d6a1fbc3f709f110a62638bf087bb336c1ee83f788ce13da1f4c47d08050816121820483b708fc0e7417982f2076a1e3cc57006d0e462c785ef175d0dce31c885c86d30da401788070c722d9c42e436f82621f7a1b4c02f037a283216ac67713dd094e57d868c84532a2c14c41a5986209ac27585ae829311dc0a484aa831f05b424f414582921a7208ac1590991044e22b85fb0ade18ba07bc1150226037a017c02f0f5502361f9808d045102ae2d8836f0b5d01a62fc8aa5013e342a030c3ef08b2018401f818f05aa03da017c0ab005e069418883050f5a146c03682f500d218e466340698f8e17bc12985d100d200bc19487b10e1e1f04308860f16222c5c2638c310c420f543488a13040502ae01781a5060a1eb40a38cc680f304fc03540698f7201a403c80ab0f661f1c01783050f5a331c230802f05ea0c143d68cc70bde018c545814705ea00bc18287ad0bde183c2c686111622146c03687b10e1e251458b8a81153226f45fb40ab8f8e00bc18287ad0bde0a7417a80ab198e31d416e82ad0ed602645008147128a1eea055c7c7005e0c143d685ef05ea020454587c10c720da2040c1d9064a0fa203cc0810f8201e400f87c480f333140a280690f8e178c04087c1005e018c3dc87b10e1e1e2c63a856f0ac20bc416f876b0f5a245403c80ab0f66112c2fc835f0f762ebc0f089eb0a1203f21afc43906bd02ae3d685610ade178c017806306521ec438780ab0bf20dcc3dd85091ad21d2c01a89c50ae207c411b8a810cfa285a1b9c5e3175e34e40f089eb0a1219f2055c44b005d01e6031806901021f1c0a28c7505be1eb4387878b0ac2178c28a80ab0f6601e41a387bb176e072c29383f705420e442688670815700bc16f87ad0ac215bc3e080690f8e178c03187b10e1e0d9c2fc844b01561eec6b4874b0ae2142407e85950cb502ae2f18baf099614242ca86ba80f300bc3d8870f1ad21d2c01a89c503e2071c0e581cd057602fc4cb80e3015602744508078828b17d466387ad05e21dac0178511028a31d2040c0690f8e00bc03180810f8a159416f87ad06e61ac447d43738bc600bc194870f1976163c580813d0d8e16c42d7823906df01f433943538bc6018c16f86c681031ee403487c704ae31d4506876b05ba1eb455c82c90966128c2ac8d0480d3020401786230f8a01a41a987c086d30b7c3e2435398ea326a040c02f06223312034c62d005f02043d7835316da182c0e382d30f5a24ac503802f0e9624ec1b4828300d21f1a1b4c8bb096e156c63085b5067e0dbc64087b2805f00bc1a9c7c1003e2c0a017c7af00461ee404082d30f5a06e45b689c71256281c3058b8d05ca00bc0e3876b00d222ec1e3855b0a2502060408b028657071c28f81d8810302043a587af06561ecc2c587b908a224ec45d855b003e1f041a987c70852163c612850f06d216ba1a9c3c502d630341ed84c3088616ba195c0810b161ee422887af0a421f1449d88bb12ce0cac3e3831b0d9e234c2aa8d0513060dcc06b8842865714843e280810b161ee422887af0e96094c49d801f0f821e2c45d83670ab60cac33485dd0c0212c4214858f0a1e00541a985ae8657156c4b382f5065623142aa82c90b6234144c1837301ae1414421858f0f8d)) (q (ReplayFast.packedGroup 6 0x1e1a0bdc77105c61dc4173878702f6085c1e28212842f1db43c382990c5e109c2ef86a684271e0c023877b0c5e0a643c484b1005e309421b812304b907ae17d84970746214a0d1c5ff085a105a0bdc01f152105c62e88b10801f003c0a981248277064429640ff84262a42034c5f30d521452023c29900d2109c034877101fe1e1c00f8783008e1e240d180690ee20b8c10b406180c201aa07fc0690ee20ba40b883fb03ee1e243b6831b079501a60f5878705de01a40f2862f0f0a07ac3c385d30456054c07f87470276178c0bd817f0912003c27a89c9097e0f54602855f17b105ee0f587870c7e1dbc1838470827701a4317878503d61e1c11580ff0e8e02bc0a980df03ca18fc3b78773027605fc2a1876c827702bc08b85d30912003c4f984f513920f542ab813a81ff18fc3b781eb032205ec0fc80ff15121e2207fc7870c5e180410984e280d318fc3b781eb0f0e0f643b680690e8e35a429681910efa054c24488bc80d307ac3c383d90bc61da419487730e0e02bc08b80ff0f06163c1a9855f168201a430340ff815e18bc3c2876d03d61e1c31f876f0c7a03fc0a980df017e13c21ecc63f0ede1e243b6844d131a0f6431682508c7f07ac16f87868c7b0c143b641eb83d618e43c144778aea0e3c37a41eb8c5e1e142e987730e0e188c0a387890b1e10a40f5876f008217bc3b482a50a0a11dc5d088a10d2625920f5c62f0f0a051c31187890ee61c1c0f589b503561db4024874683d707ac3b446318ede07ae1ba876c8357174c2c78c970a0a10a40e685b312ca09c40f5855d0ace19840d586488c5f17c43c385dd0c6a18743c480ad0ee11896136883e8b0f32fc3be44a380c6142425187ed098e10a412182790cf9128e303890700c61424319849f01de2a9445c447185de0f2c54d421385e20ca42d28a9b05de084c296821084272a6c177817b060e0f2a0e1c2ef051e0b7c0e180ff0306161c3a784a308e227d410941c3895a070a2c3c1830b0e1d3a0c6c18d0a5917c62fa86ff0eda0bbc16f876f15220c142bc44d78fda131c45a867c852b0a540a1413b8276135a04dc0c30136037a2f3c6ab003e22322dec2f10fc112b62d285bd0c7e12b22e1c1330c9516f617386250bba02b4318888c8b6f1c0c389871b007a1c2a28ec6ab11190fce0ca87a281430fcc050840482a30d2c0a84369841a002a017c51d005d099e133802e8437086c1b441a1834200ba2cec21b198d16462ce802e810b02140174289851200ba0eac1d5005d0126024802e8b0f161c01740ff81fe00ba05cc0b9005d0026004802e8427084c01742e184360b82204c409005d162e67b802e8b0716f4017458198d600ba294c529005d15fe10d8b028af734ec017427f84fe00ba2bcc96b005d15de31e802e8ad7256c01745338a6600ba2b4c979005d09f613e802e87770eec017452d8a5a00ba092c125005d156650f802e8aab29840174547942a00ba2a1c959005d14d64a9802e8a4334dc017404d809a00ba113c227005d088e111802e84f709ec017420f841e00ba289c57b005d0836106802e850f0a1c017422f845e00ba027c04f005d140e2c1802e845b08b40174233846600ba251c579005d11c62c0802e851b15fc01741c1838200ba145c28b005d0896146802e832b06540ce8225101d10061a5868c832b06543fb430d804e27e20cac19505ba1e0a0cac20b032a1fdc112c3750fb906563ee829d08021d841128885061a0ab404c80af032a2172186c32908021d8416d88eb005e0af40d482ab08e20cdc28d830f061a01345c9857688e3054c4fb8534844b0bbc238400f815e089424489f9001e0f8a238c4ff1559110e4628b7488030674407803d0fb908ae281802e8417067440741fb8b3232aa0fcc20b005d065e0fc81fb0086065a087c22b005d03ee1be879d1ad21e3a048c7cb06fa1e42009c3f1098e17b42e8860d0b2211c4284849f15f60fa413c84f50c0a1a14009810f0122228415180fa85f317ac5c842d785de0be212ecd970ef907d633d83d4812701543b1861d0c6a1d9c038c2d70ea101560db87030ea61004251875101261d640fa876100aa0dd43a7807104ba110c3b38b11162e123c17a851b0fda01b432186148887128c311875084bb128c3a8805504be07d43b084a30ea201541ba84430e9d01c6251875100aa0dd43a781f50ec2024c3ac807104ba110e66b8ab684bb1d6412f8071836e07640d481bd005e0a1c0fd81f9064a009c562875480ab2afc25187510a4207d43b087490886144c251809303ea1d843ac8749174206dc3a487530e062a1410d8751131a03e42388643057a2bf42fa825d0a4e015403680711a6e1d1a293c6650072355430a425d899e2cfc12e86548a271d3c049875903ea1d8420081b715fa128c3a88703053a0b7415686a501460ffc4ae84030692144c290c6230ecd144e20185ef01d619120fac4a30c721d42049c093005e07d43a484a30ea218e44da87608127128c3a885130ab614843a783050125148616e88bb0e8d144e0fa8abf0a21095e2b489e283eb07d400f876083eb128c3a883750e9e188c3b385ef036e079420087030ea62c5c58882db04ae0bd428d86110c1e01b42c6867303e9128e169874f09461d845b3802f05ae32e43b344a385ae187c3b343cb879600ba221c9b5005d06de1e281470ece) (ReplayFast.packedGroup 6 0x16c428f855b07360a8c44885fe854709dc13e86cf081100de2d28277004609f40ee80930986133409e837d146200dc3ce8a1d01a2111c2ec843284ff018c0b1838d04fd0906031818f05ca010414984c309f2056c19785b30b6a16242a685670e22090432483f115f611b415485ce848309043058a1d0297052c46f427f8c920fc438c427384ee0b94020806304fa008c0498293098611f424384ed09d609fc16b878f06fa0fbc26682a304c609cc26281630aba0a842a785ae85470a8c19842d784de28c4151c2f5093109fe2d288d304fe0c6c388849904a209bc24786f885272cc447b87e7013211ec2bd427d8d9a00ca0eec2e503ba0102134c42306f9070601981f90639052e0e081d3075e052c1444267878a00ca12fcd6b0081097603185e9053a2c6a12bc017003607c210dc3290bc60bc410d401388fa004a10dc2670081070e210821a825f04bc02040ff81b217d40e180fe84ab010427f87f8849b0bc416f86c88463129c020421d894a010210dc49d0825077e0fb89ef100101e615982b503be01e2109c34906961912032c19d110a019442e40378f261c2c1f98795006e1e6a0fdc2310f95078e056881083ab1e940c6c4ad07e504e610686f881e30e143eb405f8066017c2ee80ad095a07ea02fc05f07f600cc2ee80ad0a32017c01980f1176a04e20c2c1d5001504e65b380330bba02b440980f100be04e4531858f030a17842a0883707b60d142d7855b031a009c1bb418d850e00f439281c10a6a078c116418588ba112405d4139827223c402f80f30f4d04e601985dd015a204c09c87f9031a17740568813049a1f8209cc03300be1e9c2ee80ad1026018c25685ef053a04e41b187e1114a21b434f826882730bcc07940f1849600cc2ee80ad0a79033e0c28040817720dc611886c80bf04e405d805f06ce1154295405f80ee177402f84e90ff1017e05d80cf00661774056805f00ee204c12584ad110a03c44368c23042606360c687e084270f6c12b40f180be01dc01985dd015a204c6b487e0817704e402f8033017617740568333104502ee02f80330bba02b465580330bba02b402f80630176161440940bb819e079409c805f0bba18d43f089b5049a1fe407880ba8273017c01985dd015a327a067c05f006617740568c9f00be00cc2ee80ad019e01dc40940cf8c6a017c3d3845500be092c12a886d185604e410b80cf08c1055e4368c2b106d017e01985dd095a017c22e8455089220ac42e857d028b308c14c405f80661774056805f028a201c3688156841f081409e80aa833f299c27f8a90828b092c02fc05f0bba0b7c3fc82f105ad017e2fa84ad09ca177406c8213033e0bd402f883b095a0bbc107814505e2162c020834f0885017e256805f0fb9083e25682ef05e201040c18bc109fa12d419b8b75041e09f202fc4ad0bea139410d821d0bba00cc464836309060d842cd84f502a6017c14982ef0a65084e1098032843b11ec2488bc10081086e25680330426065210bc4db17a9084e2b2850f0aca178c19f85fb08f6124420881ed816a01020d9cc570bf906260b48c5713f105ee0b48c5701c90216171808482db09fc0204037868a28844e5868b036200a42dd8665006e05b41ee869312ed02ee16e8040810b0bb410d8040806714742fa80330fc602143598130810b2f142ee80850d4e00cc3d4825f0fc5021601987a90fc602143b3803d102a27fc0bd80ba80c311640218c6f00c105ee01987a90fc60b6c3fe837505c62052042c0330bce0fcc28e87e3028e2054169802305ca2d9c3fe8863008214840428189009a07b209ac45b008102ee01987a90fc615a437e4033817605ec09a803283171b5402040bb82f601043f188150d56223400f88870316084c16d81b301761ff2109c81503060e543fe829d03720ab404c80b90a360c3c0268b5a83171f8c0bd80410d5622340c588630ece084c09ac6ab026a2232109c39515b61ff20c5c81507f612dc10d818b0ece0e543fe829d0372119c15641a38aee33220c5c183016a151c28d80b881e3060c05a845501e203342998b5b0b7e013428d417b8fc60b9416e82ed102a1ff41828744829f02c457d4135803e26d4443407f83160102023c4ff0083084c3c18b6702f617c43c380470c4601043c44047828e05ea020c60100fe1d1c023877b008222cc3b4862f0f0a084c3c187730e0e06ac0a7877d03461dd42a48b5513260f6c09a81c706aa08742d741a38872148c1af847318f1053e38387730c5e1e14020876904261e0c03f8747035622cc03181e1029e17242f685111266159c09a80c51862107a0a7c2130f0601043b488b303c2132c03f874702f617c43c380470ef62bf403183290ee61c1c4a288b505ea053c3b7833b0aaa026441f81a2829f018c26588b5150e0a7458b810d0c0a22845b282a30ace0fd4324407f82f617c43c380470ef61db403182130f060124311876f0f12051c2f7807f029e161a03fc041116605ec2f887870eda01243b7829d055a0264109878300c6188c3c48b11028e2c5c03f8041156101fe023877b00fe11ec20a80d902f60ca4023877b0e0e10f436284cb0ef901fe06c82130f0605ec19480470ef6193c20883b90efa114c036807f0ee90106109878302f601043184213842e11c41094217842e1dbc31e817a842f0b7c109c17b0c72)))) (q (q (q (ReplayFast.packedGroup 6 0x26cc059802880d31a3403482ab040500a61a28a210d16012c4e581b1005219443498663078d032617380c10192045c59740c98016032412380c1033a0a44207845f017e0acc3e5429185a22daa0cec24701921c6c3ff802f024f06e455280af15fa121c0634117832a0672064c00b0182049c08b80c1048e06e40be802f0f9629942ad85ff0192042c207417d81620a4208bc0c1022e049e4da8b2c822f03043a88117005e0b440f685ff0ab611044c7833f18c1045e3e58a650ab62e8438d81b900c61ffc2ff8b2d08f6049c2ae89ed0a62042c1ff87e5053a173c03482bf0336072c13640b78922058427c84570152273c0be80b7022e0574347426783da114c1a88d650381091e123826686c31544174417d892a0d82030c17d00c20df21b4c00911c1090e0eb824286c709bc2ea809086c302a44a5435f80c60a9c2fb85ce86b7070c2bc42e780161e420dbc1b70ec9099e1e7800b04ce204a137c2e7102107060e0826f00d50946067825082ff0c142b58ce502fd0d460c0817506a1042e0e18554808304bc020821d02150d4e0c3817706a30704035434f809a04bc020810509760da41dd433b83060cec19b42238202088a128c135084207b4128433b863a14ca198c36908990cbe0a9818702ee037c05f873881030bd455b808083eb0ca417a851b00da07d429d42d78a060b5a113c10505d204ac184822705990c8615d804f025d01ce0398b2101bd038e52580e2863f061c03542b383860ad2121c243056509be137831d82020b2a18dc09b0d1902f626984d114f6189c2b780bd022503f628480fc862b002c4044313806a272a188c03d0eca0b7422f87990ff50c2e026830902cd0c1e0de828703521774149830702ee0cdc18787e0860f20dc14b87e084d304d421b807f078604ba128c26904a1050621b8140851b0b442ff828d05450c0e2c7829885f7105c134c351025d098e134826300d50ade082898c81cf23840e980e7019a0ada0ffc80f0792204a073c8e103a619640738801008607fc29f8b67101d039e173836711c2074c32c890101ce103448b81fe819b0334073800885e7111c0da42e9809a04aa164c04d025d088e0958223059909460f68135082100ce0e1803304a20b22173c11f018105260a482ca8067070c01942a98bfe156c055414182822efa13ec2d112c10536218814d04f9049e154812685cb02bc1f289ec85b304142c888e085af013c119412784622ba2020c127008104ae0958040825304a402042d3889e01020bac175008105de0bb8040809b01340204187830e01020c0c1810081060e0c1804085a312dc020404f809e010215dc4b500810aa625c8040820b0414020411d823a0102081c1030081040608080408233046402042a38c0212c2149c60109c50a0e30084d884ff1804323427d8c0212ba13bc6010b4500ce30d8032848f091c019427389c200ca137c31f006509a618a803284c70c4c0194243864200ca120c4df006508861d9803284170c2c01941f7862200ca0eec6190065071630b803283870c6c01941a78c5a00ca0cac61f0065063e311803282f3142424f416b9b2a0882039cae500e50596074865a82b7175c282414b8bb61142060c57f033d02de24982d8816b176c4ed406f8ba6147a02fc339074d012e1f883e880230044025405d8bc6183a022c03d00890036037800c80b7065469e405384ee327a01cc1f704ed00de314805e805f09dc403402582f20102011c3030081002e17182e5008213fc1718037006602b401280390bba008c00f841b06520b4c353800b005e10dc09187f10fd2308c1b24037804a0b8c17280410072014c2898503073a129c30e80230ab603041728041004a0b8c01c82d300a6144c281839d094e0f141e884ff02d601742ad809901be2994288800b017e28740d482890f92074c15d804d034e043a011c277004606dc01b876280a722ec13b8023036e00dc30e87628073036401282e500820b4c171832900721fe4297805300b600cc14180b50d4e070c45d85031a05016e01282d305ca010401c82e30ff2014c1e28037016a22ec2c0855b016e340a029c513117609dc01b83c90b42099a01cc2e500820b8c27f403783ba009401b805b04ee0b94020806305c609f4011809305a60a4c02983290c3e082c59f818f15fa288401c82d106fa2dcc05f892d0fd2010c063809912ba14da063cafb055a1454222860680732bf4011826f03de281c62a8ba10072149c331866b0c8618243378afb0392212a02dc02505ca010401b82e300b60b4c0b2405b85c609dc011809306fa2dcc05f82d304ee09f40118093125a052a029c2e304ee008c13e809300c60b94020832900ae016c0ad84f70c3e082c606805305a60a4c0b281b1037206fc1be83ef172a031c04785bb097a0cc435f85ab0a3e0d6a0b2c1b905a1014e0ad827700c60ca4171827d05ca010427a861f0416303423e80530046024c16986570c8619940b2837d05a209bc0e28a0682cb056c27b83ef011e0cc42d68510806f0b9402082e705a605941948037042b007c105403784ee008c0ee809300c6063c1718036831f006400e8269042900de16981dd04e609dc01b85cd0552101201bc27705a609f40ee802301260b94020827304820f5c27780630a62063c14984c30d4a00dc13f826306620bd4121823f0c36) (ReplayFast.packedGroup 6 0x63e0198765015e0084412873f0b1e09bc0c9836707b616bc05d85670aba1f840ca818f0ff20edc672856b030e0e7a0c7c06300422c5c588818e832b00c453e419380661f840c987f9076e04fe67289310ad604fc18f4193906e00842c780210bde2ebc615886c824f008401c8126831f10a43244175830e0cd403581f9059901de01080770bc605d40c0c1d5174e1e6a0bac07706de0634010803904de00cc14385f502aa0bc40c18d1f0ad60c24026834f0ab21b920b9c68b004217bc01981e9040614540df868c80a7014c42f4077804200e4137807702d7247c3d24077804200e4137803d06de01dc3f04167904620d209bc7cb129e2022078c0f10f1904b601080ad024f18d41374119828e2222019cb670065040e35f86c30c66189c2f584cf1601039e005844b03fd01a605488e5069601a206ec5250041022e04a80de80d3058424580a907c500ce17682ef001601a406e803303fe02162258147110900ce14c80210ba22ef40de8a650a2a03a42b983390066039c04581030ec20464042408b837a008428a85d114ca049c31c8765043e2a1c532857301d206f409681ef171a072c63b4033837a008428a833f05b6079400585dd01ce060c1088137035e1fdc6b48305089a263443483370202064c122806b106635840458032826f060c31c87fb060a0cdc12d828503de043e0e382b881cf002c06b880e81bb0a641f9800b01ba0f24225881281bb01a407383f30042002c2e880dd0422049c04287a70b3a1fec1828ce5021e1af2093c1bd07f614442b9856301d21e5c31c8765023302bc06340e787e6002c06e8211007a18e43d340dd8016035e00f881280d30bbc0348021015a32aa034c021015a154c08b86391105008e31086748043008c17880690046039c010811903720b7c64d81a70fee035c06e4119834e03641f9811903ee049c4c681c1030e068a093c2df0f1e15ac64d815302ee061c0d4806b0e720e940d0411994ee0374143878c81b7046416640d7844a0a3c0e087f680d3008c073802100d20bc416f80d70e9e036c06e40d783720b7c64d81a70fee082c19d406980460bc401180e70042091c06b81a700d21d241438aab01bb082c1a9833680d30fcc2b282df03060fcc06e80690f1e082c13383370f2a096c26040dd8f361fbc105856a81b708940e04069850e060c0f68069066e0c841f68263009a28f206bc0230042091c0d3815507e5008e073802101ae008c207820b02cd02e61928c8c8047049c06b80e70042091c05c8765026e06e43f081f700460ab404c816b034e221406d8313067e09b441f841681b706e40318afd055a04343f08a87104a1cfc1fd80db189205cc0f781f101ba06040ba8b650a2a16b41fb805e83030f5c12484f882eb06e457e8c770d1a31842d683f682e720dc412873f07f605d40e488a104da05ca0bacafd112e2d9428a856700be0d3435c8609022a11ac26a40db8372036a0b9c83f104a09844f585b30b620f4c2ad869308ca205c5bf804f077d036e05f80db11f905ae3b280630046043454381b9104a1cfc1fd85110a2a0eac0d3888515fa05ac63b85bb0d1a2d544e283db039a09c41fb81590c2905ae0e5851f0b5207ba011c29d004504de06b80e700421e9c3f081f70ad605dc0c3824300d502e60738021024e035c0c181ed026e1e9c3f081f70171049e123812701ae21840a5824700421e9c18887e0829706e40be4149950e299415680a517d60a7c27d412781ce008412380d70e7e209443081a7110a05243b280af024e1e9c3f081f7065e15aa0a4c2470042039c06b8861034e2214412873f030604dc3d381b915fa05240fb80b90a22145404c83ab018d052606b87e0826f00f43f0411d8696046e14e89070ead045e44484ad1109043e0bb831e82171e6c01e87d4820726d444240e78042035c5b380e681db122c05480a104a5039e17781a71109035e0c78020819318d43ef406983da1ada019c38905e60e0a010c021019207940198b6707e500ce0ca802105c6032401082e10f96070c08d401182f6004428740218016067c5968d5900421f2c207835b02160aba010c0331ab203640cf8021005e032416885ff0ab61104288850f03520cfc4c788e10f96074c09b806908f20774139824101ad01a6081811d0512043a019c021005e169406482470ea201a420c82990f96039c01987e5053a03b44008453008631b41b440ed83ca0d8c3ff814b072e0d5c1a18b57049d00ce0e18149006501a63a880c903ca0242010c24701920084034409f868a0f6c02589cb06e200c41ae89bd0d821a4c11d40218ffe02bc0108097891635dc22f88e5154a027c5d2834b0362142a010c1e50e361ffc057820315f6018c01080cd008e1f9414e83c105aa06c42e2895509ba173c33786330d1a0b0434d86bf012e0224061835880431c6c3ff87cb015e080c57d8063008e1f9414e83c1021a19dc16a81a903620624400802110120fbc4e8816b09ba13ac266823b0c81008619281d908ea162411085b104b605cc0e28021056901a612387ff0e3603240f287510f9602441f78d770052200402184e700d21f92066c34b160d01a603488e1019a2402034c29d0d4a07941b185cf09ba1ffc38d82c101da2d5c03440ed8146025c15680bf035203b40d0818102ea01aa034c5f300d102ce47385068053)) (q (ReplayFast.packedGroup 6 0x10c0c88033081e02e629680e680fb051c3d34061850e02e2021c07d004200ac01c802f017e02c417881ff004200ac01c87910ffe00bc2e880330f9602444d988ef10020d2c021806104f6075c0d0820103520c941568127192d02fe03e8021005600e438d87ff005e02c417881b9144207fc40084590f960ab414f82a117421444450865f0d261b0c2428a4310120d640688c25076901f6010802b00721c6c3ff802f0ba200cc03880a905e207fc2d282dd0fca032c3c8813303be144428781bf03620d243e5854300fa0764061848507fa02fc1538b33087e173c40485eb0635030e38d87ff0a622744103868d1012152c13b8474817f00840158039005e1ffc38d807105e207fc0998511037e06c403e81df0a1e0d242e8848507fa0a9c07b85cf017e17ac34683b50186202203ec02b005e008401c87ff0e3601c417881ff026614440df81b10a1e077c2c78c97019a05442d785b1087e255403e82371012197407b41338ace157433b85cd053e0a844aa89a3090a1002066c0210196163c64b8c25019a0d5409383c10cee06c428785af02a20cfc1e98b33061a0e02093c5cb053e0a84545823f0979032e5d08a6503722a1c2b3855d0cee2a9414f84850d1901760658b8505f21a32015c00b00560a6c02e4119802e006c6a6405d8056002c409840703fe017447085ff06ca156c090402b8232062c015411985e200cc0a3802b081e04ec3f0402b8056046416f87f9024e011e0198046824f0bc408cc02b04960462090c0210b1e079c288402b8056048422585988247013428d4121985a0172015c085036e01740dc80330242048c0158147026a05343fd829d04c900ae1b3805d00422a1c0dc85d106520fec05382dd028e0ab439f85cb053e144428a856718ee00ac5c682610b52183c306813d0cf9048602e81b90cae06dc194803301ce048409a807f024e04cc04c812f025209a40a0804d190e20dc28d8a0516a904ce0198ae5055a046c14e83470fd1049e03f81350652051c41b873f024e271401a809904c209c407285c301c1048602e81b90cae2a1c05382ad02ba0a7c0908147106d04860dc89c5132e26ac1a382610cba04cc28540ad837200cc04c82ad0e420a7417b405d80ba02b417340c5860602aa056c05d028e1e9c17882df0f1e00cc16340878ad2238202ec021010e017403dc0ad04dd0176043805d00f6177401085a50bea09fa03dc08700f6048c019800b1026101c2ff855b085e1102043c0330496021c05ec11905e2011c41d4087818a048405e805d0aca0ca403d81230066008416f8a7305e21c5c23d80b5010d0486019817f017b01740628329017901ee005807b018a04844094141880e0bea090c4071002008402e85ff0282051440440c5824203120a6c14702bd049e185812e824300cc0bf80e6818b017420780c481cf051c3f040c580fe008401981470ad61fec17a85ef045101ee03d826f00660bc416f87f904960dea03dc05d00f61c6c05a8d5880f70174019807b02fe02f63898299016b00842e885650bc600cc2c78cbb041e2c0203dc05d05be1fa403d8298810f01fc2b581d90a360d8409080870a6a237a03dc0210bc617d461184ab1a41017602e80e7023e34d202ec3f3031a00cc010828b023e078c2e8805d084201ec29f8043070e1a1c1aa833f030a14540d4899d03f901ee02e80e700f60bac128407b823e0fcc1e4853c80bb047c05a800b07e6039c08f818d0042078c03d80bd0a7e048c1f3803305161ffc4048d59004217442f181b506fe0cfc28a850f0ab615842b785c10b12017428f860d0332134437081da817b002c29f812307ce00cc14582f1026a0b7c3f280c505ea155405e816d0db9031601085d10bc600cc02e86110b12130c090802503ae053205ec12318b60dfc254881680f7047c03d80b580161f2a03dc021023e06340f180e700f6002c6ac407b804201c42e885e307f603a40938c93057a0c5400587ff10020bc405a834706ae16542c981eb14e615bc06284d1017a181c03d8907064d03161ab85d1142e140421283f5018a0c02093c12700421744038816f0bc600cc21b8431085602fc26184a9142e22d417a8c9300160bc4039855501320c841ce412780421744074816f0bc61284237842b1926049c17a8319062e0c5402e861100d600942ca859300da0bac3ff80bc829b0c5c0fc8258824f32bc36f411f88960fca073c0e707e5003e0938069023e008401c814d07e600cc147800f02ab008401982df04361d3a0a6c12700d203fc1f9412780d2047c2ee80210bea0a0a034c3f300d2007c43040ef949e05342154069804200e403487a70f22035e31c83f280d3047c1f980210bba00e401988eb00d20d9c1a289b900961a2c06b84630f2e084400f873f0eca02bc47781431442080c0b5886d02de03bc2c9842b0986151206bc9b907e6035c01e821080d300cc0108039023e0fcc0aa8157024e02bc0348ae50f2e033400f811b060e0ab20b5c033004217ac2f7865482af035c1f9415581ae00f46884127803e1d9208fc02100ee178c0c08077004200e4137836f031a05543ea811f024e1ac441d41278aca30bc010411f82aa20ac29c8155105600842f1858f18562ebc42b4077804200e4137816b06de01dc08f8a6280ef0dbc010818d007201dc09388610eca063c6bb89b702ad) (ReplayFast.packedGroup 6 0x1cb46be8c250502027c38f40558052008400385d1004a0fec01c801300aa122c0b080a9158e239435689f1111e17341a5850900b230c4307867d047e08e411e8af70b6203b4286819a80b3008400385d1004a2c5c5888013002e0fec01c80330ce62bdc324405580aa009400380210026012c00b80290ba2003c1fd8039006602bc03e8203031214440d481b1037e016402e8c3100c22c44055405d8042001c2e880250406004c014815900b901860128033000e00842e8801713de1fa43c7801300960fec01c826b1862132c05585b10fe231941404059860a0dd42aa831d056e14cc16b8b0e80ab169400385dd004a0a4c010404b804216941fd81fb0f9a1c4c0148025015e025c019801700520094003878d050e00842e880af0406012c009800f07f600e403e81890a2206a402887c90bde2c4458b82a502c5014616b852915a208c408285ff044e05dc0ba4017807a005a014c021000e1744012802909161ab447b80a107f600e40a780b11aee080c4f88509007a01442db8c3102c6183c58882050c260154048807080ab03ec358874880a3001c014803d004a00842e8848b016227c4284840b067e080c6bb89b9029e1ab447b80a10e2630c40b1860f040a1d3407887ce807b052c012402980a2008401283fb007200cc00b85b7007a1ffc3c88071012200a440080870fca0e44059403d80a2001c007803d00aa1d9201ec03300a200841fd8039002e16dc00385d1004a060c01e852d0f261e3c0098b11162e07d419b82250a660ae40e38c970771005e0dc865704ae01cc00b4051804216941fd81fb0042001c2e8802500a21c4c01980590bde2c4458b87cd002601dc0d481b10e9a1e340c1856b05ea2adc17c861100c2350c0b940778e2601643e6807392c600940038021002617bc2e880a305562bf41ff82130a29016602880330096016403981a90f921e34143852905ae2b4411881050e9a060c2b582e9061101ce012802115f6080c598800f07f600e40198afd0ca9016638982ab002d014601080070ba200940dc8ba10e26195c57e8013007e145400b83490bde031c58a868c807f0a8405182ac802f009400380210cae004c57e800f07f600e4019851506921952003c00f00420fec01c8017195600941fd800f00ee06e40be8025000e0fec0078077002e2f1c1a58349015e008401c826f0c6a209439f81b9007e2bf45708606807f009400380af15f5001e003802107f600e4007802500ee06e401f8a2102cd00fe01083fb007209bc00b80510c6a003c3b2818308ba016407a803f0b7101660078025004222fc041400780420fec01c826f002e18d40078765004a01dc0038a8502cd014600b802107f600e413786350097003c3f04017804a005c02583fb001e01dc054848b155d012e00b802507f6003c03b803301b217940dc837b12c61fe2015c06d0a75006e019825b0a66043c3054017804a0fec00780770ec6008401c826f0fbe00cc02487f9053a17bc03181b900e5003e00784ad004a12240328598801f003c2fa802107f600e4012802b002e0b143ff80b700e1005e01586d3004a1224010800f11ee29cc2b785610bc62e9c1fd803900fe020400b801b00a201640f881f30a1a1a8402586328103003c0128489004223dc539856f0ac20b9203fc155004900ae0078025091200842f185f507f600e401582c50ffe1c6c13785d1174e29cc2b0856f1742023407e80a11002132c2b68809088e04da007c0210bc60fec0128ba7001d01d601c82108057009401085f501fe0a4a012c021005600e4012826f049600940198021005600e405e826e80cb2a340104043844614ca012c04300560094019825f0056009403282df10c101960158025028e00ba012c025004217d4015803900ca14f2012c04300fe033c0328025004200ac01c81ff10260b4c01984e70fca0a740dc80210e361ffc0b8896116ca048457e82ad0132028c09480f9053a06e401085ef00662e8445085bb04121a5416181d105fe01d4302407f808600cc03f802100ca00ac01c84e680ff0194010802b00722a8c0328021005600e4012804310260b4c57a4065808601fc010802b007200cc04085f5010a112c032824d024902160408c2d00490206021807f004a00840158039006606e432b804f036e02e40a38021004a06e42e887fb0bde0a74039cb130559013e0dc8033174202bc1e08ae502350096010802b0072013c14d80330086013c010802b00721e443e58025036e0df427383ef0a4a1f92012c04f004200ac01c87cb0066010c40982d303fe009403987e50a860b641748c0f059501f601986770b9a04744d14073804200ac01c804f015e010c3ff86830ba20a745888b2b0d4a0f0403981b11646173a012c021005600e402780af0f9607fc01980430e361ffc2e88153004a27e411a85430fca0a7459586a50cee0b540d9404f823e0204010807d008601fc019802b00721594539847b010a049416f82250a661e3c28d8101020e1554095804f161d021603e804300fe00cc115408180fa010c03f803304561e3203ec11f00fa0084021807f0066039c01e81470ad605fc0db873f104a1fec040829d05aa20da021c02b00860214178814710c102161788043010a02fc0db80a9019a2cc457280ca819b033402180330f4e103c0bf87e0819b051c02140bf85e2))) (q (q (ReplayFast.packedGroup 6 0x24297829d004e10ec423884d01dd009e0128021059e21b2011cd1509e500661db80190aaa20fa00ec021004a001c4308acb003a20dc05d83db19be085a00ac01b0006003c4448117002a008c53287a680130edc004402380c600840038861008e2b2c29785ef003a163c05d80670c19007656584ad0051005623d80330036000c003800f1112004c0108025022e03642ad83ad0aba1a8c2f684c7002a1e9c00c852f16020a740dc80630042009439f800710c20ccc41b8035108e21b45b889c504e216a41d44019876e006200ac021000e2184580832d03b20ec2007c003001d002619b818700f1000e0098329004a00cc01085d100061cfc00a81b9001215c400e81ab14ca14541d58023071a17b426385750db205e2011ca65150e0094019802102d6142423b85930a3e2ebc0e681cb02ca18141a388a0803b009400a8013000600840dc80090ae21cfc2e88023003a0e342f684c70852045445a84f30c4e1bec2cb85a70a21008e0038861004a00841e684f317ca130c4368523106e00d41a18376803b009400a8013000600cc0038021037200242b88a870e7e1744194816b0a1200742a583990a22156c2a6860f175e0bd400c87fb0a4a0bf4011401d8c66009401085710e7e001c43085d10a1205e432484c3099627ac436860f0a4608e44e288368013000c00a80130e7e0074010802503720924543800709361a8c37185eb0cfe14442a68545175e133c27680090c5500760108025000600cc00a847b0ba21fb423482f501ba1fec5b48019861600640218725041a08ba00ac0210026000c019801b0ba21e9c01b87fb0bde009c00a85930c1e0cac4d740158036000c3d380250bba00840198293006e1fec2f7800710c20a1c00a8c3910da174401c85a5003a00b4288850f03520e841a184f3106e130c08480d3052d00b60198287004a156c1b683ab09f214540a981a90ad6048c1194027800e2184312803c803b00cc00d80210ba2009400980030f4e001c00a8039006e1fec14e85dd052616942f782870e7e18ec1c786330de21a640bc85751172001404e8143055a0c1c292850f011202541b540158026000c019801b000e008401287a7006e1fec14e810d0bde1cfc2e8847b007a1494234827509361a8c37185930d2e147c3078baf03b6001431540038026009401085d10652001c2f180030e52009c3cd81b9150e005416f801c804f001c001801b006600dc68b40038042178c00980250ba20ca400181b9150e0b7c12b8015003b17ec22b85090ae200742b784d70c922e3411b81ba802b06e42fc8510801300040168b9a800700842f18013004a174400d8329007e03a416f80150a12002400184c704f2135a001c021004a004c2e880e905be1e3c2f18329002a17ec2b7855b08ae00cc05a83f3051e044c30386330d361b040bc84cb00060074483809d055a06a402640098042009400985e3065200542fd856f08ae00cc2e880e9016a0fcc14782df006e00e461c81130c0e18cc3f8869b0d8205e42618003003a241c002809d0b9e022404a835501c210d401380d30012237a001c003068e0d0200ac021004a174407482df0bc611fc24685f90a22005450781b106be0f840208545142e22d42c98300807f006c019803f0e1600dc16f8716807f008400985e30ba2006c019832905be011403285fb08ae0fcc2ad856f051e012c3c7803f068e007404e804d05422692026c139045900fe0128021007e03f2025c033006e00f413682bb043a340a022c013003611ec01e85c6808300940108007099613b40458678807f1e5401280210986132c291879c807b008401285dd00660a4c24782950a360cd404c82c8807300940198021098e1fb427a82f502a615aa01bc305027d006e00d87e10042178c00980250ba20ca438982110aca019426484b319360aac1f0817b03490076010802505be178c53984570ade128a00dc00f0fc100660bb81870a660c2403581f901b608ba009c2990026007404980210066001c0c180490c72006442e810b0fde17bc54582f500360cda00ec039002600cc0128021030614b401e803703da007201ec0330026060c29680071a3d004e3a68013000e00643ea40138e9a00dc19480250026008201cc0330d960f42014c1d9065a01142cf82b104da09da00ec293051e0cdc28d830f009a010200cc2d1030607b4097860303da0b441c940178bea001c029401384221694149400f85be00cc12a4007801e00841fd8039000e204c0098214800f003c0098007104a18e44104007804a0fec007801300d200f401080070ba2005c0748298802f005c010802507f6003c009806900720064027801d0c7200842f780070ba200941fd80130072016c14e803f055a25741ff80eb08061374109401d8066004c31c876100921fda00cc021004a0fec007801300d200e400c804f0ec900660198013001e22141478017004a0fec0348183066e146c02683eb01e5005e01283fb001e004c034803d00420fec03a8013804a00a4057801309162b1c472845f154a0d2c5d288048027008400385d1004a00a401983fb001e036400b804b0f2e006401c8791015e080c38d80130b4a01f40c4851103be01640d881bf0fca01742a18c3104d616bc055832b0b6213ac63280c28033012c00b80290042001c2e8802500aa006400e80570e16) (ReplayFast.packedGroup 5 0x302002c0050002000c01980098092103a002c5dd000a0024409800f804a0044010400985e2000a002c001004a0084001800903721c4c17887e1003e1f7457e800f0fae10f40028c790b1e14440ad847b0b66159c011400f804217440128003081e0af40dc84cb03c2044415685cb0b9a25bc45a808f0cf900160dc843d000a31e2004c0010042177401980090f1a0a1c31c83f30532325c0e38583032d00161368d188003000c0038025000200bc3948759148e058416e87ef0faa0dd4002879a800317740018025004200040078bcb0023007c151400f806600360018331081d00160dc814880031d340048003004a00840538713003e00044d687dd03560012000c003004a007c0b080a701ca037c16e8713000e0fcc447800d00020042006c02500060584010888f09020f6c60689c90062133c23d8c3117ae17fa000c0250042000c44784810066156c2ae86930bfe18dc31d866708f61a2433686ad09f22e9401d800d00023162004c5bd0005001601280210ba2000c0b0848116a2029400387dd0f9e223c06a87d70996107c04d84f70b1a1a342d3805f035a145a001c021000601ec0038003005e009401980210bba0a340128021000617741414003800e000c40c8339000a0b44642400580060ce44128009000600cc002803704ba1f9a004cbc70f2500163e6800380060024002801705a218d45b58130800b000c0098007004a00840078729000a0a640d58372800b001c0078729004a00842e8800900060ca401980d70f360dd43f78b1702e2005464b858f0722149421480ab0d261a5c1fc8005039d005600180d70042001c00780090f360dd43f785d1004a05c458b87290036002400780070f36076400180d700420dd43f785d1002600940b88b1700661ca419480190ce619341c580148037159c00ac015091d003e00980250042000c19482d10c72003c08c829903560de402d829d0a2a31fc156401980da05a462b851b01c5005601280210ba20bd428d87ed0055003e0108033004a000c06b85d105a20ca414c858f064603a400784cb12f6086420e808f040a0aa2007c0210ba200942c7842901d201bc19185ff0ab630bc4b285b106b20f5c1ef82370205002600180c9000e1f54007800305a200240568c2918c1003e00387d500421744012800301ae0ca401980090e26003c0b88b170189003e00180330a2206a43c6828700a21f22004c27d0007006c001800f1112045c00a801d0f4e06e428880090066006c0018007001e218444481170042156c00c852f0bde0ef2004c01b0006001c00788611112004c08b8015003a1e9c0dc8021004a0ccc41b89c504b6)) (q (ReplayFast.packedGroup 1 0x409687de8003002c00087ff000a0cf401085250fce0dd43c981b90cad001600587cd0003000c00380330002001401780090fa900162ee8005001e) (ReplayFast.packedGroup 0 0x600cc0108001001a01ea001c0030b7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1021 u92 92),Z2135,Z3211⟩,⟨⟨(R u71 Z362 71),Z4161,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1213,Z2333,Z3427⟩,⟨Z628,(R Z1574 u27 27),(R u128 Z2480 128),Z3868⟩,⟨Z795,Z1866,Z2795,Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1094 30),(R (R Z2193 u44 44) u171 171),(R u128 Z3293 128)⟩,⟨Z447,(R u57 (R u26 Z1245 26) 57),Z2359,Z3546⟩,⟨Z687,Z1597,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3916⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1906 37),Z2855,Z3994⟩⟩,⟨⟨⟨Z186,Z4118,Z186,Z186⟩,(R u7 Z1148 7),Z2255,(R u128 Z3309 128)⟩,⟨Z494,(R u30 Z1457 30),Z2381,Z3645⟩,⟨(R u71 Z739 71),Z1723,Z2693,Z3936⟩,⟨Z891,Z1958,Z2908,Z4013⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,Z2271,Z3328⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1509 30),Z2424,Z3743⟩,⟨Z771,(R Z1813 u97 97),(R u50 Z2758 50),Z3956⟩,⟨Z966,Z2033,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),(R (R Z2142 u58 58) u170 170),Z3230⟩,⟨⟨(R u71 Z368 71),Z4165,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2341,Z3446⟩,⟨(R (R Z647 u69 69) u73 73),Z1582,(R u121 (R u113 Z2532 113) 121),Z3898⟩,⟨Z799,Z1870,Z2806,Z3979⟩⟩,⟨⟨⟨Z152,Z4104,Z152,Z152⟩,Z1118,Z2205,(R u128 Z3297 128)⟩,⟨Z453,(R u30 (R u26 Z1294 26) 30),Z2367,Z3601⟩,⟨(R Z701 u94 94),Z1606,Z2630,Z3921⟩,⟨Z864,(R u37 Z1910 37),Z2863,Z3998⟩⟩,⟨⟨⟨Z247,Z4124,Z247,Z247⟩,(R u71 Z1163 71),Z2259,(R u128 Z3313 128)⟩,⟨(R Z514 u27 27),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2386,Z3665⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R Z2699 u114 114),Z3940⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4143,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,(R u37 Z2281 37),Z3355⟩,⟨Z576,(R u30 Z1515 30),Z2435,Z3753⟩,⟨Z776,Z1819,(R u50 Z2766 50),Z3960⟩,⟨Z973,Z2055,(R u57 Z3112 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4076,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R Z2165 u105 105),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1224,Z2345,Z3472⟩,⟨(R u30 Z664 30),Z1586,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3902⟩,⟨Z803,(R u101 Z1889 101),Z2815,Z3984⟩⟩,⟨⟨⟨Z159,Z4109,Z159,Z159⟩,(R Z1127 u94 94),(R (R Z2220 u105 105) u123 123),(R u128 Z3301 128)⟩,⟨(R u26 Z459 26),(R (R Z1388 u89 89) u92 92),Z2371,Z3609⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2679,Z3925⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4003⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4129,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),Z2263,Z3317⟩,⟨Z529,(R (R Z1499 u89 89) u125 125),Z2394,Z3689⟩,⟨Z754,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2722 u49 49) u181 181),Z3945⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z2000 71) 101),(R u57 Z3000 57),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4148,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1201,(R Z2299 u173 173),Z3382⟩,⟨(R Z595 u92 92),(R u30 (R u26 Z1519 26) 30),Z2450,Z3810⟩,⟨Z780,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u50 Z2771 50),Z3965⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2070 57),(R u57 Z3123 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2170,(R u128 Z3247 128)⟩,⟨Z440,Z1228,Z2353,Z3505⟩,⟨Z680,Z1591,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3908⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z2837,Z3989⟩⟩,⟨⟨⟨Z163,Z4113,Z163,Z163⟩,(R u7 Z1137 7),Z2251,(R u128 Z3305 128)⟩,⟨(R (R Z489 u73 73) u90 90),(R (R Z1392 u92 92) u123 123),Z2375,Z3632⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),Z2683,Z3931⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1939 101),(R u128 Z2896 128),Z4008⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4133,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1177,Z2267,Z3322⟩,⟨Z546,(R u30 Z1504 30),Z2409,Z3701⟩,⟨Z765,Z1787,(R u113 (R u101 Z2745 101) 113),Z3951⟩,⟨Z952,Z2026,(R u57 Z3011 57),(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z599,Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z788,Z1848,Z2783,Z3970⟩,⟨(R Z1017 u92 92),Z2086,(R u30 Z3178 30),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1022 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨⟨(R u71 Z365 71),Z4162,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1215,Z2335,Z3430⟩,⟨Z629,(R Z1579 u27 27),Z2483,Z3895⟩,⟨Z796,Z1867,Z2799,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R (R Z2194 u44 44) u171 171),(R u128 Z3294 128)⟩,⟨(R u26 Z450 26),(R u57 Z1253 57),Z2361,Z3547⟩,⟨Z691,Z1598,(R (R Z2619 u52 52) u179 179),Z3918⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2856,Z3995⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R u7 Z1149 7),Z2256,(R u128 Z3310 128)⟩,⟨Z497,(R Z1473 u157 157),Z2382,Z3651⟩,⟨(R u71 Z740 71),(R u50 Z1724 50),(R Z2694 u114 114),Z3937⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),Z4014⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4139,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,Z2275,Z3351⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 (R u26 Z1511 26) 30),Z2430,Z3745⟩,⟨Z773,(R Z1814 u97 97),(R u50 Z2760 50),Z3957⟩,⟨Z969,Z2034,(R u57 Z3106 57),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4072,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1051,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231⟩,⟨⟨(R u71 Z370 71),Z4166,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1221,Z2342,Z3469⟩,⟨(R (R Z651 u69 69) u73 73),Z1583,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3899⟩,⟨Z800,(R u37 Z1875 37),Z2807,Z3980⟩⟩,⟨⟨⟨Z153,Z4105,Z153,Z153⟩,(R Z1123 u94 94),(R (R Z2217 u105 105) u123 123),(R u128 Z3298 128)⟩,⟨(R u26 Z454 26),(R u30 (R u26 Z1305 26) 30),Z2368,Z3603⟩,⟨(R Z702 u94 94),(R u30 Z1608 30),(R u113 Z2633 113),Z3922⟩,⟨(R u26 Z866 26),(R u37 Z1911 37),Z2869,(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1165 71),Z2260,(R u128 Z3314 128)⟩,⟨(R Z519 u27 27),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2388,Z3666⟩,⟨(R u71 Z748 71),(R u50 Z1732 50),Z2700,Z3941⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4144,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,(R u37 Z2284 37),Z3359⟩,⟨Z581,(R u30 Z1516 30),Z2437,Z3754⟩,⟨Z777,Z1822,Z2767,Z3961⟩,⟨Z976,Z2056,(R u57 Z3116 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4077,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1064,(R (R Z2166 u105 105) u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z401 1),Z1225,Z2346,Z3475⟩,⟨(R u30 Z668 30),Z1588,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),(R Z3905 u27 27)⟩,⟨Z804,(R u101 Z1891 101),Z2817,Z3985⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,(R Z1128 u94 94),(R Z2221 u123 123),(R u128 Z3302 128)⟩,⟨(R u26 Z460 26),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2372,Z3610⟩,⟨(R u7 Z710 7),(R u128 Z1641 128),Z2680,Z3926⟩,⟨(R u26 Z875 26),(R u101 Z1936 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4005⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),Z2264,Z3318⟩,⟨Z538,(R u30 (R u26 Z1501 26) 30),Z2401,Z3690⟩,⟨Z758,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 (R u101 Z2732 101) 113),Z3946⟩,⟨Z945,Z2011,(R u57 Z3001 57),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4149,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,(R u101 Z2304 101),Z3384⟩,⟨(R Z596 u92 92),(R u30 Z1524 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨Z782,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u50 Z2772 50),Z3966⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 Z2074 57),(R u57 Z3124 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2183,(R (R Z3263 u123 123) u125 125)⟩,⟨Z441,Z1232,Z2354,Z3506⟩,⟨Z682,Z1592,Z2594,Z3909⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1901 101),Z2843,Z3990⟩⟩,⟨⟨⟨Z164,Z4115,Z164,Z164⟩,(R u7 Z1139 7),Z2252,(R u128 Z3306 128)⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R Z1393 u89 89) u123 123),Z2376,Z3633⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2690,Z3932⟩,⟨(R u50 Z880 50),(R u101 Z1940 101),(R u128 Z2899 128),Z4009⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4135,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,Z2268,Z3324⟩,⟨Z548,(R u30 (R u26 Z1505 26) 30),Z2414,Z3703⟩,⟨Z768,Z1788,Z2753,Z3952⟩,⟨Z954,Z2028,(R u57 Z3013 57),(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4158,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,Z2329,Z3390⟩,⟨(R Z620 u5 5),Z1563,(R u128 Z2464 128),Z3825⟩,⟨Z790,Z1854,Z2788,Z3971⟩,⟨(R Z1018 u92 92),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1023,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨⟨(R u71 Z366 71),Z4163,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,Z2336,Z3443⟩,⟨Z635,Z1580,(R u121 (R u113 Z2525 113) 121),Z3896⟩,⟨Z797,Z1868,(R Z2800 u114 114),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1108,(R (R Z2195 u44 44) u171 171),(R u128 Z3295 128)⟩,⟨Z451,(R u57 Z1254 57),Z2362,Z3550⟩,⟨Z696,Z1603,(R u113 Z2623 113),Z3919⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1908 37),Z2859,Z3996⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4122,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1158 71),Z2257,(R u128 Z3311 128)⟩,⟨Z500,Z1487,Z2383,Z3661⟩,⟨(R u71 Z742 71),(R u50 Z1726 50),(R Z2695 u114 114),Z3938⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),Z4015⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,Z2276,Z3352⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 (R u26 Z1512 26) 30),Z2432,Z3746⟩,⟨Z774,(R Z1817 u97 97),(R u50 Z2764 50),Z3958⟩,⟨Z970,Z2049,(R u57 Z3110 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1054,Z2156,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z386,Z4167,Z386,Z386⟩,Z1222,Z2343,Z3470⟩,⟨Z652,Z1584,(R u50 Z2560 50),Z3900⟩,⟨Z801,(R u37 Z1885 37),Z2808,(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,(R Z1124 u94 94),(R Z2218 u105 105),(R u128 Z3299 128)⟩,⟨Z455,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2369,Z3604⟩,⟨(R Z703 u94 94),(R u30 Z1609 30),(R Z2645 u123 123),Z3923⟩,⟨(R u50 Z868 50),(R u37 Z1913 37),Z2875,Z4001⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R u71 Z1167 71),Z2261,(R u128 Z3315 128)⟩,⟨Z525,(R (R Z1497 u94 94) u125 125),Z2389,Z3668⟩,⟨(R u71 Z749 71),Z1734,(R u37 Z2703 37),(R Z3943 u27 27)⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,Z1199,(R u37 Z2290 37),Z3372⟩,⟨(R Z593 u92 92),(R u30 (R u26 Z1517 26) 30),Z2439,Z3756⟩,⟨Z778,Z1825,Z2768,(R Z3963 u27 27)⟩,⟨Z982,Z2058,(R u57 Z3117 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1067,(R (R Z2167 u105 105) u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z402 1),Z1226,Z2348,Z3500⟩,⟨(R u30 Z671 30),Z1589,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R Z3906 u27 27)⟩,⟨Z809,(R u101 Z1892 101),Z2824,Z3987⟩⟩,⟨⟨⟨Z161,Z4111,Z161,Z161⟩,Z1129,(R (R Z2222 u105 105) u123 123),(R u128 Z3303 128)⟩,⟨Z479,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2373,Z3612⟩,⟨(R u7 Z713 7),(R u128 Z1642 128),Z2681,Z3929⟩,⟨(R u50 Z877 50),(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4006⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),Z2265,Z3319⟩,⟨(R Z540 u73 73),(R u30 Z1502 30),Z2404,Z3691⟩,⟨Z762,Z1765,(R u101 Z2736 101),Z3948⟩,⟨Z947,Z2022,(R u57 Z3002 57),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4150,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1203,(R u101 Z2311 101),Z3385⟩,⟨(R Z597 u92 92),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩,⟨Z785,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2777,Z3968⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3158,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1087 30),Z2185,(R u128 Z3291 128)⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1242 26) 57),Z2356,Z3524⟩,⟨Z683,Z1594,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3910⟩,⟨(R u65 Z840 65),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,Z3991⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R u7 Z1143 7),Z2253,(R u128 Z3307 128)⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1447,Z2378,Z3635⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),Z2691,Z3934⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1941 101),(R u128 Z2900 128),Z4010⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4136,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1186,Z2269,Z3325⟩,⟨Z557,(R u30 (R u26 Z1506 26) 30),Z2418,Z3706⟩,⟨Z769,Z1791,(R u50 Z2754 50),Z3953⟩,⟨Z958,Z2029,Z3052,(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4159,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2330,Z3424⟩,⟨(R Z621 u5 5),Z1568,(R u128 Z2471 128),Z3854⟩,⟨Z791,Z1864,Z2793,Z3972⟩,⟨Z1019,Z2122,(R u128 Z3198 128),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4070,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1044 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227⟩,⟨⟨(R u71 Z367 71),Z4164,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1219,Z2340,Z3445⟩,⟨Z641,Z1581,(R u121 (R u113 Z2529 113) 121),Z3897⟩,⟨Z798,Z1869,(R Z2802 u114 114),Z3978⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,Z1112,Z2203,(R u128 Z3296 128)⟩,⟨(R u26 Z452 26),(R u30 (R u26 Z1293 26) 30),Z2365,Z3551⟩,⟨(R Z699 u94 94),Z1604,(R u113 Z2624 113),Z3920⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1909 37),Z2862,Z3997⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4123,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1161 71),Z2258,(R u128 Z3312 128)⟩,⟨Z506,(R (R Z1494 u89 89) u94 94),Z2385,Z3663⟩,⟨(R u71 Z745 71),(R u50 Z1728 50),(R Z2696 u114 114),Z3939⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),Z4016⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4142,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,(R u37 Z2278 37),Z3353⟩,⟨Z574,(R u30 (R u26 Z1513 26) 30),Z2433,Z3752⟩,⟨Z775,Z1818,(R u50 Z2765 50),Z3959⟩,⟨Z971,Z2054,(R u57 Z3111 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4075,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,(R (R Z2164 u105 105) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1223,Z2344,Z3471⟩,⟨Z653,Z1585,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3901⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),Z2811,Z3983⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),(R u128 Z3300 128)⟩,⟨(R u26 Z456 26),Z1384,Z2370,Z3608⟩,⟨(R Z704 u94 94),(R u30 Z1620 30),Z2678,Z3924⟩,⟨(R u26 Z869 26),(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4002⟩⟩,⟨⟨⟨Z293,Z4128,Z293,Z293⟩,(R u71 Z1169 71),Z2262,(R u128 Z3316 128)⟩,⟨Z526,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2392,Z3670⟩,⟨(R u71 Z751 71),Z1749,(R u37 Z2714 37),Z3944⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1999 71) 101),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4146,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1200,(R u37 Z2291 37),Z3375⟩,⟨Z594,(R u30 (R u26 Z1518 26) 30),Z2444,Z3757⟩,⟨Z779,Z1831,(R u50 Z2770 50),Z3964⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2067 57),(R u57 Z3118 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R (R Z2168 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨(R Z410 u137 137),Z1227,Z2351,Z3501⟩,⟨(R Z674 u142 142),Z1590,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3907⟩,⟨Z811,(R u101 Z1895 101),Z2829,Z3988⟩⟩,⟨⟨⟨Z162,Z4112,Z162,Z162⟩,(R u7 Z1135 7),Z2250,(R u128 Z3304 128)⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2374,Z3613⟩,⟨(R u7 Z714 7),(R (R Z1653 u92 92) u94 94),Z2682,Z3930⟩,⟨(R u26 Z878 26),(R u101 Z1938 101),(R u128 Z2894 128),Z4007⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4132,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1175 71),Z2266,Z3321⟩,⟨(R Z541 u73 73),(R u30 Z1503 30),Z2408,Z3696⟩,⟨Z764,Z1773,(R u101 Z2742 101),Z3950⟩,⟨Z948,Z2025,(R u57 Z3010 57),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1205,(R u101 Z2317 101),Z3386⟩,⟨(R Z598 u92 92),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩,⟨Z787,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2781,Z3969⟩,⟨Z1006,(R u57 Z2080 57),(R u30 Z3168 30),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1091 30),(R (R Z2191 u44 44) u171 171),(R u128 Z3292 128)⟩,⟨Z444,(R u57 (R u26 Z1244 26) 57),Z2358,Z3545⟩,⟨Z685,Z1595,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3915⟩,⟨(R u65 Z843 65),Z1905,Z2853,Z3992⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,(R u7 Z1146 7),Z2254,(R u128 Z3308 128)⟩,⟨Z493,(R u30 Z1456 30),Z2380,Z3644⟩,⟨(R u71 Z736 71),Z1712,Z2692,Z3935⟩,⟨(R u50 (R u26 Z884 26) 50),Z1957,(R u128 Z2903 128),Z4012⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4137,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,Z2270,Z3327⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 (R u26 Z1507 26) 30),Z2420,Z3742⟩,⟨Z770,Z1799,Z2755,Z3955⟩,⟨Z961,Z2031,(R u128 Z3095 128),(R Z4047 u27 27)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4160,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1212,Z2332,Z3425⟩,⟨(R Z625 u5 5),Z1569,(R u128 Z2473 128),Z3866⟩,⟨Z794,Z1865,Z2794,Z3973⟩,⟨(R Z1020 u92 92),Z2126,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
