import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 647235) (lf 286725) (lf 286725)) (lf 97318121824393) (lf 53332555767885) (lf 3375413)) (node (lf 2214731785) (lf 12282388627) (lf 1603336999258325028) (lf 3457383)) (node (lf 84626873552489231146975240) (lf 69823216672815) (lf 132507192107217) (lf 15435874311)) (node (lf 123708011454609) (lf 13758931085) (lf 140203773386943) (lf 12886310956))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 11068532859376786292772) (lf 139103053717709) (lf 3522875)) (node (lf 12013707411) (lf 93696104730989123407855654) (lf 1876137) (lf 3539315)) (node (lf 10404369013426501148690) (lf 12953575585) (lf 13651140118577370775602) (lf 13087473688)) (node (lf 55528357404707) (lf 132505178579089) (lf 3457285) (lf 13087703092))) (node (node (node (lf 1677795333) (lf 14227783764) (lf 1677795333) (lf 1677795333)) (lf 16040452267) (lf 140202699612319) (lf 3178833)) (node (lf 29139004465157) (lf 11585104751532957909034) (lf 68726792429645) (lf 3473791)) (node (lf 2214846487) (lf 125908377247941) (lf 8389615723) (lf 12886179868)) (node (lf 8412526040113757855906) (lf 51132995510293) (lf 3211543) (lf 12214517814))) (node (node (node (lf 139271) (lf 138553498501216) (lf 139271) (lf 139271)) (lf 106114751733905) (lf 15101321437) (lf 3277151)) (node (lf 1237015) (lf 16980123829) (lf 139104127393965) (lf 12483354682)) (node (lf 53328528793629) (lf 1695949) (lf 1711436586065690716) (lf 12886278184)) (node (lf 100617059377319) (lf 1794139) (lf 3277089) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 1597526) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 53332555702301) (lf 3506485)) (node (lf 9731940489) (lf 1387139475112869924) (lf 1062975421309026468) (lf 3309933)) (node (lf 10330428900450345598984) (lf 140200686117051) (lf 16175177905) (lf 16912449543)) (node (lf 1335331) (lf 663631) (lf 140203706269886) (lf 116559775957036))) (node (node (node (lf 7231862348606289805445) (lf 1695830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218155) (lf 9298167940976408625308) (lf 3227973)) (node (lf 1220629) (lf 105015642841255) (lf 7315742763) (lf 3219847)) (node (lf 18143888236557) (lf 811075) (lf 1859795) (lf 10201251864)) (node (lf 29139809902597) (lf 5839167571) (lf 3547567) (lf 123157382692916))) (node (node (node (lf 2751602697) (lf 16107864148) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 70925010329693) (lf 3473749)) (node (lf 117108525670547) (lf 16845889723) (lf 13429720636300764741676) (lf 10201653272)) (node (lf 6375596055) (lf 1026937276495052932) (lf 8255135803) (lf 116558702215196)) (node (lf 1368103) (lf 1531274456545656852) (lf 3473689) (lf 16107618358))) (node (node (node (lf 647215) (lf 138553766936676) (lf 647215) (lf 647215)) (lf 1466419) (lf 1013431976714698912) (lf 3473761)) (node (lf 30238650343447) (lf 12148121757) (lf 69826438324327) (lf 1597575)) (node (lf 53328528744465) (lf 1925327) (lf 16980484317) (lf 13892911144)) (node (lf 8486322024707362447494) (lf 14967087323) (lf 3522851) (lf 1572931)))) (node (node (node (node (lf 1335443) (lf 15302418532) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 68725718556701) (lf 3424567)) (node (lf 14027202705) (lf 1387139475112755220) (lf 13208400238163494748198) (lf 3309935)) (node (lf 10805780631) (lf 140200686117039) (lf 974931) (lf 85772107743256)) (node (lf 12013838499) (lf 1712335) (lf 3227907) (lf 126455380754476))) (node (node (node (lf 319495) (lf 15302516836) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 53332690034719) (lf 3457353)) (node (lf 29139004465171) (lf 104465887019158) (lf 109412288176133265261609002) (lf 3441021)) (node (lf 10478164982626875818004) (lf 1613893) (lf 8523800679) (lf 16107372568)) (node (lf 55528357404677) (lf 5839151123) (lf 3162383) (lf 138550545711156))) (node (node (node (lf 92919001391241) (lf 15301640278) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 70925010329633) (lf 3408215)) (node (lf 117108525703317) (lf 12953542813) (lf 139104127639725) (lf 11275395112)) (node (lf 14966595743) (lf 180325276237892) (lf 16980598971) (lf 126454307012636)) (node (lf 56628003282983) (lf 12618104422856248672326) (lf 3277083) (lf 12482797626))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 7181492323) (lf 3391845)) (node (lf 47832446984211) (lf 1135012671697354908) (lf 13503584176538449985582) (lf 14227767303)) (node (lf 106113677910169) (lf 1679437) (lf 70927023726655) (lf 125355600674856)) (node (lf 26940786663433) (lf 9224371956933029675162) (lf 3375401) (lf 14228652116)))) (node (node (node (node (lf 1089541) (lf 1966275) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 139103053766869) (lf 3359035)) (node (lf 1812127763) (lf 1499191) (lf 1892581) (lf 3391859)) (node (lf 32437539397651) (lf 140200551833775) (lf 1007667) (lf 100065759117336)) (node (lf 1351717) (lf 6510223437) (lf 3326211) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 1966287) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 52232909938719) (lf 3244363)) (node (lf 29139004497941) (lf 31339772813353) (lf 1941613) (lf 3359103)) (node (lf 10537312397) (lf 5704818693) (lf 7986798647) (lf 94568469331996)) (node (lf 95119098552453) (lf 981901281160872082) (lf 3293455) (lf 12214362166))) (node (node (node (lf 42334217805837) (lf 17046683734) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833321) (lf 12986944728738600452128) (lf 3539287)) (node (lf 117110136283269) (lf 12550774941) (lf 139104396091565) (lf 12080701492)) (node (lf 14966579351) (lf 647245) (lf 2072701) (lf 94569274638376)) (node (lf 88858040197222780681601030) (lf 1843413) (lf 3522845) (lf 116560715481146))) (node (node (lf 1695903) (lf 12148170915) (lf 59930162520101) (lf 3539301)) (node (lf 100615985504407) (lf 34638576148511) (lf 140203773485287) (lf 15033171975)) (node (lf 123708011454621) (lf 7315497029) (lf 115457101795695841518534718) (lf 139649252048936)) (node (lf 10920724719606218145800) (lf 53332555816989) (lf 3457325) (lf 15436611686))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 68725987057749) (lf 3391797)) (node (lf 5435957257) (lf 6863008549520194945170) (lf 13134568224772871192612) (lf 3506535)) (node (lf 10330320810210796666888) (lf 69823216672799) (lf 16175194321) (lf 15436144742)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 140204511707358) (lf 11543273516))) (node (node (node (lf 13221601413) (lf 14227767375) (lf 13221601413) (lf 13221601413)) (lf 11068532857727317475340) (lf 139103053717661) (lf 3277119)) (node (lf 10403111059) (lf 93696104730989123407855638) (lf 1974441) (lf 3252619)) (node (lf 837756402579759250) (lf 106115624206496) (lf 2056419) (lf 10201194520)) (node (lf 55528894275619) (lf 132506252353681) (lf 3482023) (lf 13893009460))) (node (node (node (lf 2751537157) (lf 123159530176596) (lf 2751537157) (lf 2751537157)) (lf 12819226791) (lf 1008928926708908190) (lf 3375445)) (node (lf 46732801187861) (lf 11585104751532957909018) (lf 68726792429613) (lf 3506559)) (node (lf 4228128799) (lf 125908377182341) (lf 8389615707) (lf 10469531676)) (node (lf 8412490009117514285188) (lf 1531274456545771588) (lf 3227927) (lf 123157516910646))) (node (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 123710025212113) (lf 3318163)) (node (lf 17044108140563) (lf 12953428125) (lf 8855504637150434525356) (lf 1572871)) (node (lf 53328528793625) (lf 1794253) (lf 1711438235534458972) (lf 11274838056)) (node (lf 127005875314855) (lf 6241869851) (lf 3359011) (lf 16107651130)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 68725987057693) (lf 3522869)) (node (lf 11879456909) (lf 1387139475112869908) (lf 1892455) (lf 3211631)) (node (lf 10330428900450345582600) (lf 106115691372719) (lf 1085498367919390896) (lf 16912539772)) (node (lf 2617548835) (lf 647239) (lf 1148555359906676926) (lf 11543429164))) (node (node (node (lf 1105927) (lf 15033172047) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 1826911) (lf 3375433)) (node (lf 15944596496403) (lf 105015642841239) (lf 8255299691) (lf 3375485)) (node (lf 51129505521691) (lf 1614019) (lf 1859763) (lf 123155503644696)) (node (lf 55528894308389) (lf 6107603027) (lf 3383707) (lf 125356405981236))) (node (node (node (lf 2751668233) (lf 138552693194836) (lf 2751668233) (lf 2751668233)) (lf 26941189365801) (lf 53332690051105) (lf 3490133)) (node (lf 117110136283283) (lf 9224227823600260169882) (lf 139104396091627) (lf 10469212167)) (node (lf 6375858207) (lf 6912925767) (lf 17114833147) (lf 10469687324)) (node (lf 30239321546787) (lf 14295916693) (lf 3490073) (lf 138550679928886))) (node (node (node (lf 9961593105864873607174) (lf 139653278580836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 6913040483) (lf 3490145)) (node (lf 47830836387863) (lf 16980025517) (lf 61030076833839) (lf 647175)) (node (lf 10625473221738958618640) (lf 1794243) (lf 139105000063196) (lf 116559507521576)) (node (lf 1384489) (lf 14967070931) (lf 3211559) (lf 1597632)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 68725718491165) (lf 3473719)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 13208400242012120989734) (lf 3342703)) (node (lf 10268893321) (lf 140200686117023) (lf 974899) (lf 92369177608216)) (node (lf 15235063971) (lf 1827023) (lf 3252619) (lf 16107536428))) (node (node (node (lf 581639) (lf 15435874383) (lf 581639) (lf 581639)) (lf 3288719399) (lf 69825498701911) (lf 3490121)) (node (lf 46731190509587) (lf 100617260679318) (lf 16040960235) (lf 3473789)) (node (lf 10478164982626875817996) (lf 5704884293) (lf 8523800663) (lf 138548666662936)) (node (lf 55528894275589) (lf 14698586323) (lf 3211535) (lf 139650057355316))) (node (node (node (lf 756688309476966532) (lf 15435874390) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751783081) (lf 70925010313249) (lf 3424599)) (node (lf 117108257235077) (lf 16980123835) (lf 139104396091621) (lf 11543085063)) (node (lf 10671579287) (lf 180324605132808) (lf 17114816747) (lf 16107405340)) (node (lf 56628540153895) (lf 12618104422856248672278) (lf 3326235) (lf 13087752250))) (node (node (node (lf 1302663) (lf 16913399932) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 6913024035) (lf 3424613)) (node (lf 84022336846697872777953286) (lf 1135009372759752860) (lf 140203907735787) (lf 14228185172)) (node (lf 123708011454623) (lf 5436448837) (lf 115457138711704186634747998) (lf 126455112319016)) (node (lf 31338833174537) (lf 1810525) (lf 3408169) (lf 1572950)))) (node (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 139103053766813) (lf 3391803)) (node (lf 82814444134824463330082835) (lf 34638441930791) (lf 1974503) (lf 3424627)) (node (lf 50031738724379) (lf 140200551833759) (lf 811091) (lf 102264782405656)) (node (lf 24741763391523) (lf 6510223377) (lf 3350935) (lf 102266661453876))) (node (node (node (lf 1630343) (lf 16912449615) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 46731190542357) (lf 31339772813337) (lf 68726792478821) (lf 3383707)) (node (lf 14832345237) (lf 6778560517) (lf 7986667575) (lf 98966515908636)) (node (lf 99517145063557) (lf 1744981) (lf 3326223) (lf 13087719478))) (node (node (node (lf 9887797121270329483268) (lf 125359358771296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766673) (lf 12987084341976450695200) (lf 3359067)) (node (lf 6641530511650192507012) (lf 16980074653) (lf 132507057627309) (lf 12214255623)) (node (lf 14966841503) (lf 745551) (lf 14020102025499227553884) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 1745049) (lf 3440927) (lf 12482953274))) (node (node (lf 1695919) (lf 12148170899) (lf 59930162274341) (lf 3359079)) (node (lf 711652314142883974) (lf 69823216705591) (lf 140203773452463) (lf 15033491552)) (node (lf 106113677861009) (lf 7315628109) (lf 140204578824415) (lf 98967589650476)) (node (lf 10920724719606218129416) (lf 68725718605909) (lf 3522861) (lf 1966272))))) (node (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 53332555767837) (lf 3424565)) (node (lf 3288604689) (lf 1482805) (lf 1603340847750348836) (lf 3539303)) (node (lf 10330428900450345598996) (lf 11732412989545260630046) (lf 16175194289) (lf 1966087)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 140204511707326) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 14228774996) (lf 11074183301) (lf 11074183301)) (lf 11068532859376786243596) (lf 8265136760400524181660) (lf 3350935)) (node (lf 12013723795) (lf 93696104703966975552176150) (lf 131956832239784) (lf 3449251)) (node (lf 981871590655615122) (lf 565315) (lf 2056403) (lf 13892780056)) (node (lf 29140078370853) (lf 1008921229322190992) (lf 3514795) (lf 116560312827956))) (node (node (node (lf 22541666230281) (lf 125358553464916) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 1843297) (lf 3391829)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 59930162339885) (lf 3539327)) (node (lf 2080595991) (lf 1026937276964839618) (lf 8389615675) (lf 13087506460)) (node (lf 8412526037914533249156) (lf 1531274456545771540) (lf 3375385) (lf 125356540198966))) (node (node (node (lf 385031) (lf 126459138850916) (lf 385031) (lf 385031)) (lf 132504104607889) (lf 15101321377) (lf 3375457)) (node (lf 30238247673875) (lf 16980123821) (lf 9298226494919463764140) (lf 1572999)) (node (lf 18143888220177) (lf 1925325) (lf 16980599021) (lf 13087604776)) (node (lf 127005875364007) (lf 6376087579) (lf 3391779) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 68725718556749) (lf 3359031)) (node (lf 14026940557) (lf 11363446580124630417428) (lf 13208400242012121219142) (lf 3260783)) (node (lf 10268893333) (lf 106115691372703) (lf 1007735) (lf 17046683655)) (node (lf 87650737709102135901454371) (lf 778319) (lf 70927023841377) (lf 123156845821996))) (node (node (node (lf 73735) (lf 15034081376) (lf 73735) (lf 73735)) (lf 11611185293) (lf 53332690034775) (lf 3408201)) (node (lf 29138736029715) (lf 105015642742935) (lf 7449960491) (lf 3391869)) (node (lf 15944730714125) (lf 1728707) (lf 1728691) (lf 125354526933016)) (node (lf 55528088969221) (lf 5704933395) (lf 3293449) (lf 126455917625396))) (node (node (node (lf 79790579942186610048679940) (lf 139652204838996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055115281) (lf 70925010329681) (lf 3539285)) (node (lf 86321931657349) (lf 12953542837) (lf 132507057873069) (lf 10470088732)) (node (lf 86441664369572614550798358) (lf 5436399685) (lf 16980599019) (lf 123155772080156)) (node (lf 56627600613411) (lf 121510330785941) (lf 3522841) (lf 139650191573046))) (node (node (node (lf 1187975) (lf 16108011622) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 7181475939) (lf 3514795)) (node (lf 47832447000599) (lf 16980025501) (lf 69826438291503) (lf 1105999)) (node (lf 10625756950164884652048) (lf 1925339) (lf 2089087) (lf 11274993704)) (node (lf 31338833174565) (lf 16846151899) (lf 3227943) (lf 1572943)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 139103322218715) (lf 3506487)) (node (lf 1543675923) (lf 12148056213) (lf 16040911015) (lf 3482023)) (node (lf 720660063086346376) (lf 105015911309487) (lf 1007715) (lf 94568200896536)) (node (lf 15235080355) (lf 1958095) (lf 3260675) (lf 138550008840236))) (node (node (node (lf 1122439) (lf 15436734566) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 53332690001951) (lf 3539273)) (node (lf 46732801122323) (lf 104465886920854) (lf 16846282987) (lf 3506557)) (node (lf 10478164982626875768844) (lf 6778626117) (lf 8523800631) (lf 139648178307096)) (node (lf 99517145063587) (lf 14295916691) (lf 3244303) (lf 102266795671606))) (node (node (node (lf 24740957921293) (lf 1966166) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 70925010214945) (lf 3473751)) (node (lf 117108525670533) (lf 12550840493) (lf 132507057823917) (lf 11543830572)) (node (lf 12819095707) (lf 180325276237832) (lf 17114816731) (lf 138548935098396)) (node (lf 56628540137507) (lf 12618104419007622332438) (lf 3391773) (lf 12482895930))) (node (node (node (lf 1433735) (lf 17047617662) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 8634112179769926238370) (lf 3457381)) (node (lf 84023517546408279781031942) (lf 1564735) (lf 140203907735783) (lf 704519)) (node (lf 106113677893785) (lf 7315529805) (lf 115457138711704186634747966) (lf 16107503656)) (node (lf 10920724719606218145828) (lf 53332555817045) (lf 3457321) (lf 15033958496)))) (node (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 26941055131661) (lf 139103322218709) (lf 3440955)) (node (lf 10134659219) (lf 31339772698647) (lf 1892521) (lf 3473779)) (node (lf 50031738707987) (lf 9371810785588751483038) (lf 811059) (lf 12886147096)) (node (lf 29139809902627) (lf 12396644407632502292496) (lf 3416479) (lf 12886376500))) (node (node (node (lf 1122313) (lf 16913129596) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 140202833862875) (lf 3293515)) (node (lf 29138736029701) (lf 31339772715033) (lf 59930565189677) (lf 3408255)) (node (lf 8117288054694580748428) (lf 55531042021381) (lf 2056315) (lf 100066027552796)) (node (lf 125905424130181) (lf 51132995624981) (lf 3490067) (lf 13893025846))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607917) (lf 12987084341976450596896) (lf 3391835)) (node (lf 7822230218758660702340) (lf 12953493677) (lf 139104127590605) (lf 12214919222)) (node (lf 1318945) (lf 876623) (lf 1711438235534573676) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 1843353) (lf 3473695) (lf 123157785346106))) (node (node (lf 927837191354318982) (lf 12550856883) (lf 1603340847750594628) (lf 3408231)) (node (lf 819742003734659206) (lf 69823216705583) (lf 8855513644349823500462) (lf 15301640199)) (node (lf 123705863905425) (lf 14832771277) (lf 140204578824383) (lf 100067101294636)) (node (lf 92919941079177) (lf 51133398294557) (lf 3309873) (lf 16913006716))))) (node (node (node (node (node (lf 1204357) (lf 704579) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 68725987057741) (lf 3473717)) (node (lf 5436088337) (lf 11363446580124630417428) (lf 15369789637) (lf 3391851)) (node (lf 10330428896601853558792) (lf 106115691405495) (lf 16175177937) (lf 1966215)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 140204511576254) (lf 13892943916))) (node (node (node (lf 13221798021) (lf 704591) (lf 13221798021) (lf 13221798021)) (lf 11611234469) (lf 9298167940976811344028) (lf 3547567)) (node (lf 14161207443) (lf 93696104730988573316399126) (lf 7449976939) (lf 3187075)) (node (lf 1286173) (lf 680003) (lf 2056371) (lf 116558433779736)) (node (lf 55528357437477) (lf 1728595) (lf 3522821) (lf 12080300084))) (node (node (node (lf 1677860873) (lf 126458065109076) (lf 1677860873) (lf 1677860873)) (lf 16040583343) (lf 53332690051153) (lf 3424597)) (node (lf 86321931657363) (lf 94905178124557991190806554) (lf 68726792233005) (lf 10200743943)) (node (lf 4228112407) (lf 1026932878448541828) (lf 8523833403) (lf 13892812828)) (node (lf 8412526040113757855876) (lf 1531270608053633044) (lf 3408153) (lf 126456051843126))) (node (node (node (lf 647199) (lf 16107995236) (lf 647199) (lf 647199)) (lf 8855234388183685070992) (lf 123710025113761) (lf 3408225)) (node (lf 47830433718291) (lf 16980123805) (lf 1957999) (lf 1105987)) (node (lf 53328528777241) (lf 1794255) (lf 16980599005) (lf 11274936360)) (node (lf 8486285992611741450374) (lf 104576584825608357357961242) (lf 3457315) (lf 139650460008506)))) (node (node (node (node (lf 1335431) (lf 15301640259) (lf 1335431) (lf 1335431)) (lf 32438747488291) (lf 51132995575837) (lf 3408183)) (node (lf 14026940553) (lf 1387137825643986964) (lf 13208400242012121219110) (lf 3285391)) (node (lf 88520954929289) (lf 140200686117047) (lf 974947) (lf 17046757502)) (node (lf 11208532131) (lf 909391) (lf 3195139) (lf 125355869110316))) (node (node (node (lf 188423) (lf 15301640271) (lf 188423) (lf 188423)) (lf 15906218149) (lf 69825498701915) (lf 3424585)) (node (lf 46730922074131) (lf 104465887019174) (lf 7181459499) (lf 3416479)) (node (lf 51129505521677) (lf 1859779) (lf 137454121795762) (lf 126454038577176)) (node (lf 55528894341157) (lf 6107619411) (lf 3244301) (lf 16107601972))) (node (node (node (lf 84122371432581) (lf 15033172054) (lf 84122371432581) (lf 84122371432581)) (lf 1369121227842879504) (lf 53332689952801) (lf 3359063)) (node (lf 99516339658901) (lf 12953542829) (lf 139104127639781) (lf 11274616839)) (node (lf 10805829783) (lf 4765294601) (lf 16980599003) (lf 125354795368476)) (node (lf 30239724216359) (lf 990909030104334484) (lf 3195163) (lf 12886425658))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 6778806307) (lf 3375461)) (node (lf 47830836371475) (lf 16979959965) (lf 13503516619794991923246) (lf 1695879)) (node (lf 106113677910173) (lf 1053962173398220994) (lf 70927023726687) (lf 123156577386536)) (node (lf 22542605918217) (lf 14967070875) (lf 3309863) (lf 1695936)))) (node (node (node (node (lf 873787397950718084) (lf 1966147) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430763) (lf 123709890977949) (lf 3522871)) (node (lf 1812111379) (lf 99517749035156) (lf 1071983720075411622) (lf 3359091)) (node (lf 32437673631771) (lf 140200551866551) (lf 1007699) (lf 98966247473176)) (node (lf 8338730055520019054755) (lf 1712209) (lf 3285391) (lf 139649520484396))) (node (node (node (lf 1237127) (lf 1966159) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 69825498701855) (lf 3195211)) (node (lf 15944596496389) (lf 855784546461073558) (lf 16040943787) (lf 3539325)) (node (lf 14832378013) (lf 6778691653) (lf 7986798679) (lf 92369446043676)) (node (lf 125905424130211) (lf 14698569875) (lf 3260687) (lf 12886392886))) (node (node (node (lf 24740957888517) (lf 16912449622) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766697) (lf 12987084341976450695248) (lf 3490135)) (node (lf 117110136348821) (lf 16980074677) (lf 139104396091597) (lf 12080021511)) (node (lf 12819095703) (lf 180325276221448) (lf 17114816699) (lf 139648446742556)) (node (lf 56628540203047) (lf 12618104422856248573974) (lf 3490077) (lf 13893058618))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 1876069) (lf 3506533)) (node (lf 100615582834835) (lf 34638576148527) (lf 140203907735727) (lf 1106006)) (node (lf 106113677893777) (lf 6241755205) (lf 115457138711704186634616894) (lf 138549740404776)) (node (lf 10920724715757726105608) (lf 68725987057755) (lf 3309867) (lf 15302393956)))) (node (node (node (node (lf 78582687194285503361908741) (lf 17046683715) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416811) (lf 139103322218701) (lf 3473723)) (node (lf 10403094675) (lf 30239992635415) (lf 1974501) (lf 3506547)) (node (lf 10404368998033204142098) (lf 12953575601) (lf 679987) (lf 10201096216)) (node (lf 55528088969251) (lf 132506252353741) (lf 3449251) (lf 12080144436))) (node (node (node (lf 22541666164741) (lf 17047347326) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 140202833862815) (lf 3342667)) (node (lf 46732801155093) (lf 31339638497305) (lf 68726792478765) (lf 3441023)) (node (lf 1302559) (lf 97926681115943859833552900) (lf 8523849851) (lf 102265050841116)) (node (lf 6641602578041397330052) (lf 46734814781461) (lf 3522835) (lf 116560447045686))) (node (node (node (lf 112711552868493) (lf 16107962464) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 12987084341976316379168) (lf 3440987)) (node (lf 7822230220957683957892) (lf 12953493661) (lf 139104127590573) (lf 12482723847)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 1711438235534573660) (lf 102265856147496)) (node (lf 100616656707747) (lf 15034122392) (lf 3178785) (lf 125356808634426))) (node (node (lf 1187857) (lf 12282388643) (lf 1603340847750594596) (lf 3424615)) (node (lf 1253401) (lf 69823216705567) (lf 16175194349) (lf 15301927012)) (node (lf 123708011454617) (lf 15906480325) (lf 140204578693311) (lf 102266124582956)) (node (lf 11342766245) (lf 68725718605853) (lf 3326257) (lf 17047224446))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcdc1a946218c4e188230cc6bb0c31268628e828c8b771aec2dd499f8a4e161a468c8d1051526760068037000a00d406f8114933722242af46058fae18124ccc71303561cb24cbc37d0706142a4cac1ab10cd264e1df83c28bbf177c035499188ae0d341e845df8b621a9c2ef498f8a7e157a489c91300d516de34785b6931b06ac3c7498b84d6247a4c4c7dd0fce10cc3ed498789b6142a4c2c53f0aed260e27984cd0a1526062fa81f4877f146c1df848092ff0ea41e241558a7e05524bec02501bd25ee186830b00f925e60d781a50ee125de13588a8919f098446744b58b12161c1ca8527096a0abc0f184fc92eb0c6418d807c92e70ea43f949718a220f124b7c26100f925b61d483d48853130c433442788520d8c21346058dc201f20aac60502aa157a4b5c26d051d25a61d7842d07a1259e29f858d0aed18a6351862892cb03b4083496381c20f524b0c35107a2257e0e3862a92bb135c2b5495b90e214e43e645f18cf617c24acc28b12af22bc1e249558a8a254e205855e92a302e44a6463f8c7e0d7a080c28b0c0604024a7c0bf129b042c301828a92970e6c1aa49498a3214742b089478b9a11fa4a2c3a9066e0f1c46b847c928711c423988849283100c1e249398a2e0f12498c0e901ca164a495c1ab04d60a3247fc1c9056518ee19b863a91e70a34468c51f078917d646885f491bb1584444c8ff07891a5e339847c8ceb03b429d82a284b70d2c248425184b6094403e45cd91ba19d22d4c5a90b9916ae2a585ab0ef2128c43a45b38b6601aa2d5c54b12721cd4495859d109a208441f88f30aa21f9c2d5834110d6250434b854b12721cd405c89308b57152c410883f0b3a213449c87351256153444485510fce14941e780a90b56250602589410d2f1a5c3d9494184da06ac15f8287127f180c08549398a9616741ed884c925b0bd4191492b8a961674426892b07b61cd2495c54b0b3a213449583d910c524ae0b389308b47168c2fa48c783c60aba459c0bb12511a5e17087fe8c7318e41af459d8a9616743ff464591661912325c6710be518ee235847c8b3b0b842a585510fce1ecc136892d0b3a1cd415f80bf0ef21ffc250886b066e192c33a85a30c0e0a3c0d7863a8c97128443582e51271169623583a90a6e0f1c463893f0c8516762a587b30aa21f9c1368859075216744388499093a21ac3bc833703561ffc495864b0b4a182434b828e92570f1c34bc0c305ce1d5a2cec54b0f6621641ee88630aa21f9c136853d0b3a16ae495886a8b3b14dc1a583a9066e11ac46386970d3216ac2ce862b0c8619441a883c3088e0f4249fc6bb0d2d24b62a5892d0ffd24f6061893b880a24ca49cc797035e12042358875093621c249bc4810a360f1a496c54b0aa21f9c3d9892d10d60b9c3ab80c304da0a2c304866d0c96216449ac337119924ce19b83c892631d5c497c2e70ffd24b62a5892b893e21d2494c167124f012c0854925817e0f1a31dc2e50f2d043e08782048b2f0d7c2cb863a8b9719b42e5459f8c0a181c2cf85a30d6219d4491c5610a2a11fa490c26d1151247e29c81d30541247601780310549246e23f85150ab9054e29782cb0766054c092491983a607da48bc323087e243a327c0bf0521071e35d864e8383070400481c6922b05ec1308322922716dc34786229223152c472490f84ca095403e490d8d52163a485c53f0ab9061e136828f113e15720aac6a50d61048e0aa8122830b0614037818692130ea41e9408386a6020c1a849078a8e0b02482c5130a3215da481c5150a321204480c88f051123fe35886478d4a191a47ec53505f60a8a47dc5190abd18de31b835e8baf16942eb48f9886615da47bc317056123d60ba811491e715342a7836e91e30c44189807c91df0c1c15848ed88d62362475c8af051d175635785d491d30c6c15848e78a9615aa472c4f50b09238e29f84c30ab9238644a849091bf15142af48dd8d2a1aca0efc1df04fe0aca46dc30f0b092366447848091af19d434a864891ab0784469c30b056923462d186068bb316a42ec45f98d2a17e2467c25300f919c63578670919b0ea41e348cb882215822e7c5c104b31aa42e742579196095c12c87fa91971e04131879291930b743b04805900a005a463c3a90a412316379882500f919ce35286728fa71f4c370801691871ae4332460d8c1a1aec2e248c180d60d7c2d986a90c6d22fe15782b302ae03ea335c66d0cd522f622d86ad8d5a1abc333467f8d4a19fa30bc5a90c2d1ae635d86b8917709dc15848b98866116a308c6a50c2122de35f86538d4a194a45ac3b30a5d182e2d4860a8c07180c459c6af0b8d22c61878586915f227430448ad8822157a2ddc6970a41166e035859b0b7522ae205845a9153069414448a7835e0a22452c173030201f2451c1ab0511228613685610516227e44186b0913b1694325489b84da0a2a44cc6af0d59225e29c846b034e074c23f848f112b19bc33dc6bb0cf5224e35d860c8387001c00881c28b5f04d409880570232045c2c9c00300d6163c35485b280b704d4098805b023216bc2c8c0030b261642448c47f111f181c446c6950ce9222e135828a91131064210836e910f1abc322488580060d7c2c886a30c71220e2cf860491031abc301487f8fbe1f6443ec337078521ee29d80ed07a921e61fc842d08b5) (ReplayFast.packedGroup 6 0xb9c39f80e50fba1f8c090856b0a9a153c0f8839f08d20f9621587a083e3002c3904121897207c43ed40e5857a04a40b384050b6e041422d81310ba203942178120850f0b943bf81a504d60af405f828d0c02224c33a87da843b10bc21b88c0825301140b4810a807f2014406803f05ea0bec2d5856b097204a43f8884d05ca1e242c284e71092134c27a8845112e211a094c2fb0b5615ac25c82f705ea0af413880bf0f0a180430486071126071c2e5889d0bf204a41728287034a10ec0f885ab0ad6087421d41f1857a14ec07683e5054a041c0f88224843b16ac2b584b90bf2015444982bd04e213bc29c81d3054a0874286c20b08e616fa10ec807043913be2d5885910aa2394429443b85ce12e42d587530eae134c2c2874f0876139c44b43e5875203b41e2812f02090a1e3cb858708561a7c3c541298ffe161c215869f0fe500fe15e827112e200fc17282870b5615ac25c82e705ca0af413880bf0f0a18043048607112618642e5889d0bf219d448f83e5034a1aec21d81290a1a145c35286a3078e072c192821d00ab093402a8224843b03a407284ef00ae209c49841298bf20b0c16081170232082c094824d043a13be40388270dea1684025859106721652094c4b90252089221dc75309361d42094c129124d0f9615e86750f1500fe15e8271007e0b94143c789034a0a1c307867510810a1e440828705ce02e43a4403f8a8e14d415e827105ca1e1430086091126186435c85cb113a19ac33a85770aea1e2c15e85350d46073c47e80e901ca09c448f86750a8e15b448382c3041a13bc31b83e50cc2174421d811f088a0af40b3803e92e30af413887f10f0a1804449891f121b1fe441dc49b0ff520661d683c4901b203440c82e10ef61e94173809090430b9c39d481d802a004c0058686903320343ce87810fe20bb4048481585da1d02408c0150026002c346480d85d62026172879c900b1c74170871705720b9438a8727100a0bd417d87350b3a15ac2c2873109ce12e427a84d30e5e225c39648058e2e0b9438a827111521804449891f0fd71cbc3e9c49b0e611e8634f87da8f0b02fc14547458c621722390c01500261f4a379c0150026198a01fc0bb0216041401f80450de6101422f83c907120c942ea897105411bce405882b10c6175436446a1802a1a822eac1cf0e4102462ea813501221d522eac13501221cec1708740826b1f3c3f282e10f35024613880bb057a1d14384881b10761ff4025813510c2215c29d80ed0de6041c43b85c51126071c33a82a50d3e0bd40e9842b0b120c8c43784690a0613ec0488266826b012c05d82bd080a059c49485c50b8e172444986190baa168c09a86e900aa1e123a2c0bb0e8a1fac15e804b01da09c437981070b3a171444981c705c219d434f87a10f651fae0768271057a012c37981070b3a1ffc2e28893038e1eee33a869f0f430bd421585868f0b16bc17b86ba8ecb0b843d447458fe60b843d34721839624c2379c1070c1a23f2377c04b020d1ba60e5819b03ed1b3603782668d9314d415046bb84e2073c10482a10a1a0b02357c7670ec6164a352c26b0d4a0a2c354c8810c1d1a9e39b81ab0e9d1a9613582a28d4709ac15046a180261a720c3c545030d1a7e29d890c802f1c1c00b469b8df61a6a34cc70b0d311a5636486948d1f1b74347468d8dca1a32343c6d90d0d1a7637988048d031bdc340466d8e0619b2331c6cd0cc5197e37f865e8cbb1c3c32e465b8da2196a312c6d50c490dbe37786e906dd005600a836e8017002c1b7401380260dba00bc819002d1a6e40680168d33207400b46958e42005a347c7bb002d1a363f580168d0f1e8400b46819012005a336c815002d198e3a280168cbf204400b465d9042005a32dc765002d18963c2801686d70dac00b432d865a005a195c32b002d0cbe19780168b3318942cc45ff8c4a17fa2e9c6250ba50d7e331835e80d7198c03545ad8cc616b2001c68f000518de347868c8bdb1a8c2f645c38d46170a313c6a90c6d163e354858e8b4f1a9c2d3418d8c4e063204dc6270135007e313801e8bf7189c2fd45e58d4a1792317c6a50c5d178e35785e289631abc25845db8d5e176a2dcc6af0b71186e357861a8b6319b42d846578cda195a319c66d0c6516f634a85bc8b2b1a542ca463d8d2a1a02318c6950c61177635d85dc8b7f1aec2df45218d3a14822f4c69f0a41179e35085208bcb1a6c29045e38d321482258c68709610f9e32f83e68bbb196c1f345db8cba0f9a1afc63d06bd06362f4818c8b7f178c0c645bd8bce06322dcc5e5031905362ed814c8b6b17740a6409b8b7e026a2d8c5bd013501ae2dc806a8b4f16c403545a18b6a01aa00fc5a7003d16562d0801e8007165400145998b32000a498c02f1261250e194894291fb09c447e41dd806207720ecc03103b103ce01780f283b700c40ed44f1871e13c2277c38f09dd10ee1c6843a867f0c9419f404d805a01321cec389073903d601780f48b170c5c2c543a587220e9207dc03701f503f601b80fc83d300e40f441e78072079a27ec39509f90ee619683b8868b0cac1a2434786560d1a1a4c32b069111d6197847488870e4c2214053806a014a4d3c9390abd26961878322921b0ea407683d28b6f16dc03545c1800624342e0458b8aae162a489c9130609163e2c780029347)) (q (ReplayFast.packedGroup 6 0x26b61ec87d90f9e0b84173879b0e7e030c3ed83dd0e3628143af82bf136e26b4304815d0b96249a502c4a30fc526b61ec87d90f9e0b843cd82e70e7e030c172804b136e18242e5810701da26b2501c0bf0d49280646b83c293ff0ea41dd887e93fb152c29749fb82ce04124fcc6570d0519a63188668938f271c2c149f78fba262422d488984d602fc15d8941115e0a2a2ffc0bb082222242ff49f58e820ba43c049f3848609142c24925924a21ca4d5c277055d23be13e88ee924b126c251849f10de1ddc434846b066e02ec4f989ab035624924f9c2bf13571ec43fe89ab10ae27c624088d7119918de31b88ba861709dc4eb88bb0566063c18581e693df074c48f849313db18f430940a5814a03f2344c4bd0d1127ae13b82b2930f0ebc1d88884858f082c163443987aa0f5c1d885910c7210e42d0490981d6039c2c940ef918218e421a859101de242212fc25f0742261a4f4c0bf01761e6c16f873e93cf1934305878493cb11141ef49e188fe278c0d5877f05ba1e6a4e3c4e70919202645481a50c0e168c48c46b393c6130c44686b30ab915ce29984330ae50efe201855f0d6219cc32386ab066e24cc4f089c70786130425d851f0a220eb41df863f101206b42cc49e389861e82322c3c70c8a041a4f0c33713bf11f428d83c293bb0b0c04c82c1058612a408f85d30c7d271e1d583fb138e157a4edc78d05c61d324ecc73b05c61dea4ebc277052d2756318864893a70af43db42f785f20bdc2d049c78d62191c1e148ad875a0f1a344c46d0f4107d611d823503e917fe2a288ac81d309c407489c68bfb146c24844c989e6154c2c1424f8c7211bc2c8406580d617f4127406189920d7c344402d8c7e17fc2cc802d00620184032824f03f127461d583c2939f1c1440b88c0939b0c3c15849cb85be0b7439c468f828a0b0a13dc27b0d1d2726193832507850b1e0a38145058d247648e86da8bbf11bc2ef45d5905e203c37e88c085470a842ea82a2938f0be415149c584ee0c3c15749c3907a005400580130d3116c641285b0938315342a78810937f09340fd49bd9022135c3fd44e181c223fa26cc4d909c220e400a800b0026005a197c4d9065d134e3c984d30f1d26ee136878493730bd42c249b785ca193c0d2877e8bbf067c23f44df85c22052197c4df10cd0cb6196832f0a5d0dde1e28377078d05b62ef816c936b0c9c19485ba826b151c21b81349013067c23783bf0b7500fe01f88090eed23b63b488ec8d831b0431e848c93670ea43b648098ebe20243ad82e10ec120263b5871310121d82476c00b002a004c32d480984da02fc17287590eea127c24d877112f21dcc19b88ed051d00fe01f884b0e661f9443988090f621ff424f849b10d221bc4d58337009611ac24086770c660d4c1a588569013202443949b1817e26c2404c0bf1012127c304860710d2227444689b1835603924d5c1a705ba1e52404c26d057e1e12350c0e10565087e1d583f5078904d617f8576807f00fc3ec8727026a1e9415f826d0fe20b943c481a51092127c24d8845108e0a24025846b0c02181c30c85a3111a07ec23f82490972087c191856b05ea14f416045b180161a8209ac2e10fe100fe01f8135101216c44d589ad935a06944c689af893e1e4a4d6c0bf057e26b43f1849f09361f7c3f0833708d6249624086790cee182c44e828d0a3e24924d6c2bf04da1e1430086190c12172c30385a3135e223444e80bf13620924025892701ca07dc08380850f8a1bf44178867101e072411980e10282126c15982b50b662694432828104fe0bd4173886b039a197c4d6874e93630afc13687850c0e168c02581fa935f09b405f82bf093e12643e48817106e1c143c9886d0096249c0fd81f7020e0214124824b03920734070814106460acc2d982e705ea0c3c140827f0ea621d400b89ad8a8e006416181190b1d26ae05f82bf0f9e1e043fd8921034a127c304860713561fda112c1a5057e193c30385f90c120154112822100b2015c07145b1817e0afc4d6849f05ca1fea071c0bf04da082c104820d0c7218fc2c8859b075a046407185b090231fbc40849ad85ca1f3c3fb826d03561e1430486071357227444680e49353193c30189268de7002c379498d834a26324b8c5f503f523e631e8606901304d447c87af1012127c3bd87ab034e126c3d6804b066e24de23584810cee18cc1a9834b0f4d240e235847e91f304d417582e10ff61e0424f849b0fee1fe423581a70fe60d2c02588e5866e225e1a98481103b19c4316480d8cf21202402c7a310391e860d3847e8e4312cc27e46bb855e0acc0ab86a3813a03ea34fc3d30cc3071c2e246378566090c0c781e68b2b10141e441358e3604d413687290752165439689990e62126c397834b066e14dc23584810cde19dc33d85bb0c66124448181f306a5175e05a80c51109165624f873089df15cc21dc8b707a110be11f84fc87cb0cdc240428787ea100431f41358e2e0b8438e40918a6623e201fc03f10961ccc3f282bd04e2024405f88570f0a03b415e86090b961bba090c46b0921039619b893681231ff43d882dd05be02443ca403f807e1f3c3ec871b057a0b9409a877f04d602fc0d2828d0c0218243038893038e172c2eb889d0cd617e414382f501ca1f9c2ce83e50b0d0396172877f0faa1b7c3eb83030602) (ReplayFast.packedGroup 6 0x22d632b8676854f14e445a82a6941b14e41a580ed14461232130c30f04c21f5601b8039056909861878a0d096a0e4c13087d5141b01dc46a8a0d12df0a0407d47d5861e12d41c98465087e25bc4d242618faa0984101807d02b20ad23eac30f06461b7c3ea830f06461b7c25a849d11b613f41b6844293bf158435886470ce6277a516c73d05c61df2515c1af051d28a63a582e30f15289e168802c944b0b9438a4a2189461cc250ac00d000a003c3464a13806e00e415946ad82ce102c22f86ad0ac528360f08319055d28162fe83d4933702ec208899a93ff102c388499f933e0a3a4fbc31109ee16124f6c3950726160a4f4c07d11e20c8c0a8858693c31f2415d87ae93ab226447149c7887a15542c349b18ec2269e15f871c93431d8415c87b6933f1824441889d0d62269a4c4c41112fd261600380110389254e06180b90e4d1d1e20586928de714fc4a945738e8e1bca277c34b0a6610cc2b985150a3613ba1dbc0151309027e1db809f07e12616009800b06de0a0c196426f835609bc056828c92cf150425d855c849f11b4127425384c2094c4bd807d126303e415a4917928e238a474c9a109011f6e27d83110b09123e0ac8442846b08d4119848e8dc3068c2c84177835612120b7c17702de01f234fc5fd07a100b601686e0860b058c21a869f0211073e1a583d68397073c0e58592805b284c01687b5060a0af40e987db118714e4076834b10fe0f5428f851b054a22d64f6849090ff14e432c86550c2e18f4152851d0921207628f83d488b715dc461845a8fbf12ec0cf88848ebf14e4076834b12d91cfe338847c860b0c14370ca050ebd1a8623e881d06a119fe33e8887078518d629c81d312320d3c24843058e361f6c1828a12890f0cdc4b0430587ba1f741ed87d90cfe1f9401687b50a76074c1a58403060a2852228c435085a2302182c47708d627fc248809d8c7a1922016c09d0f361f8c251849f09361d7c3ef87e10f9e00b438d83db07ba0c143ec87db07520d2c29b89ad12da0f440708989061e22ea016c7cf0fc6126c3f0849f0fbe128c3af804b005a1f741ec87db0fb20d2c19b89e906a62754498402d8f9e02743cd87e3093e1f7c24d87e109461d7c33f87e50fb611ac13b834b0a6e00b4248867d0ce2278c228402d83921a8401640ef8856271a04ec7cf01de1f6433f87e507b60f6438d87dd013a121c3bf82e30e7e102c0b38635061e0c8c12e87e2890f02743eb86e1090e1f9c18783230fc61f46187890f0a0a060e46d85890a4e0564474409d83061dfc24387e7061e0272243c0ef0fb20f643ee867f0fca14fc2c687e30946127c24d875f0fbe1f841d9c46b0d6504de2c485550885027636f818301de1f641ec82850cfe1f5c37082f302ee04dc03e809d0a4e15541578443048a162204ec3d907b6236c2c389f30886027415a418382ba03bc3ec83d90fba0f6c33f87e506420b8c39f840b0c6a1b7c0c180710faa236c2c3844306da0fa404e82b1056a09fc3e8409d87660db407d80110502027415788b5079e125424384748fab149c2a9855505620abc22180fb0b1200443e8c49503ce128c27e46df829e05444cf463587b21f7433f87e50fce163431a40ef8fc60eec33f87e50dbe1f443ea89170e360f743ed87dd0752100c24f87df10fe190c32481c70cf618c444680ef09361f82077c33708d614dc1a5863b090225a4041848d0922130425d81b3034608ec0774957817e255c35b86b10c16191c4684957817e23ec2af87850a2e255a498c8cd0fb5245e251849f0ebe1f7c45bc2bf116d22f6187858708ca245a45bc1ab0c9e1824303889d111a26c2455c3a9017e2502349c8bd0abd18d633f87e50fce14fc4fb86238d5a157a2dbc1671155114616e877e81e70254079444f8ab61ab422b444b809609ac29c81d3123228340d4819d12610c1624f87df07b62882016c1d30f6a07241a58537088a1f3c01682bf0f3609dc33f82af0fca0bd418787e71312163445b8984805b012c1a585370cfe1f9401683550c5618d431681c70b5222641ea83d70212145c228844b0abd00b633f87e503a607443e7804b069614dc36f87d507361f8c24f87df08d600b40848163089e166c2db83d70d26188c32886550ca60c14338863d0d7e27842468967094e13c2016c7cf0fc6127c3ef846b073219fc3f2804b039a0d2c29b87d10faa17142e385c9038e19ec33885a30c6225a41ea848d13c627841a983b1094e0cec01648b7916e0f5a4f0c67f13c21f924cfc99f0561288e4fc83d68cff19fc3e748ff84d223fa510c3370fb1287e1d483d0943b0d44246867b0c55286e1e88a198a36123250bc51b090526a605f89a8942302e449445d78356240a1fac3f50802175a4d6c46b1421228e13588a28cff19fc38d89ad0fba0b8417382e50f361cfc3bf80b90fc6128c24f875f12f20afc1488603125119fe33f8a158fbe127c3f1467f8cfe284e3f0849b0fc519fe1ed87d9066e11dc502875f0fb60ea429b834b08d619fc1e88a118ca2195433886310c7a12041a981ef092119fe502848b094a1f6c1a5853707b61f641d489ad085626242a5858309ce13fc246856b0cfa0fcc443887e8ae71234341867f0cae1afc1e885170ae5283e0d58480941b0a94306810694171014504c3a9078a26dc1e84a0786960f424dbc8870ca1))) (q (q (ReplayFast.packedGroup 6 0x214a032c1070216050404280648ae714cc298857310a505560aa82888c97172c49446038b96041a2fac2e710dd173e42088b710a1162e24f88b710c90e561ca88668ae7126c42a44d58132047c2e780f489a3192c2404395916e21221c8c5130bea07ea197c32f0f2a1354439436988ea14ba1b3c0ad017a16621b0c40312ad08a607689d88397072c1524217859a00b20f8c1070c06143203dc2d3005901e603d882d00f20f74392407990720e541c880790fde126c41a807b105a20a41a584a30ed2085c418850b04ba1e1c0d3846b00960f64472882480f720a4114872510721fbc1c88079072a142c12e8787093620d42518769042e20c452687bd00f620fc0f88361107907c652687bd08d607c42c686b286c308a441c87ef09461da4392804b05a61f5c1b3836906c20b8417387a30ae60afc13683b982ce2542114c839093620d4268883d045220fc29884a30ed2085c41883db07722092165c3a90595134641c8395072201e43f784a30ed2085c418850b04ba1e1c24d883508d6278c337867b09a21ef429c8a6889a3085c4188839072a0e4403c87ef093620d4235850b04ba1e1c251876900f607c4359858d107d0ee64148393866e0ea4219834b059726b41e84217893e20e2092c1a50521028e13886c880f70e4c1ca8a6c80f320e403c849f106101e653381eb042e12e441c836700f601e41b4836108ee13443c384e5093608a441f858b014609dc16b82e10aca0c7415781e7002206540c7852f052e0f2c1dc40a3906a14c423581eb0f46175c33786790c16262c01680a3060e1fba051c27d0aa20d9c03d807905960b6c09280a30022079c15b498b8a8e248413685bb057e1c941ed8825075220a22c5c49b106a1ef42c587d704e2262c3d182b91201162e0f5849b00f607a43de88350b16262e17087ee8b1714e43d18a6b0bad1346533883906ce13442c548e188d60d2c470863a92170ae44c5458b86ce270c25c839306c20e54485883f0b1227b44e7849b106a162c136890105721fbc18787bc9217242c416849b106a162c29f83910726175c0d586730d6215841f987ef08d20f640ae8a65104a24ac392490b8b1a242c3588673093620d42eb858b8f460b743f741f186ce0da41c98361072a151429f81f10b1620fa536c30f0b11299e3b484a3107108a62a589ec842f0d9c03d836904521344533821694d711ac337867b0fde291c3de8a6983a612441a5882894cf0b4c3f7422990720da41b08229093e13924bbc2b912ed29961b3836906c205fc0ba882d081615ca480c1ab1202175a531c1470209298642280bf0e59297e3038883111a1ac448d48fb91f621d252ec6030209170629987a68543147428782a081e7031405a85c101e526563ba89950f5d296e29f809094b309ac33a4a57949a1f2247dc58d10bd0126024894a8d930bec36448199102226447d828a815f02bc40c427b84da28aa13cc27904f529560b4804502111a460358690946b130c51a48f3910e23ca528c4c3035e15144b5889f0ac106a61a28028833b06a40ce8590945f24943aa4635857206ac235826b0a72074c152860f0c2619c42d1863d0c6a120247cc46b0a72074c28688f90921270e26d84cd1385286620280c307522562501c5ab083215aa4f7c0510229202615c880893d3011c52849d98576280a451c2b91145273e2ab85530aaa07c24c8c4030b1a14fc2af86ab038e0ea429984330d62191c1e186b50cd62642225c2bd08950a8e15e82a28bfb14ec2fe49cb93da27a226fc4df145d202613588088e7f0c9439f4451871a11420e5c031039524260178908935314e44f7421d871a08724c3c537143124ae15f89a8864f0c9c4c346df906e273a357c1eb007d185e36786ae84df0afc137431b86361b7a163c273058d143615c892a89b309cc28644d393962762268c4d109b10cbe19784d283e31f5c0f845e78cea185c2f345f58bea0a2204ec46b07520d2c19b8491013a0f1a529c5bb0cdd29461cd816906aa1d163a28108949f19ec090487f81da27ea2fec2a510fe184c1ea863d0bf917362e68560949b0af40e988c28b270124021859294970cec0d98480803b012c4938109003a02542cc4a19838e19ec50c83d4949302fc19b83c6948f0c1c13e82ae948b122c2524a4390d22906173874e917f284c45f431584fa078418a82ae947f08c41678218947b28ec3cc82bd0eb528ee15d82bf0eb928e63b887ab05721f1251bc3d90fe128ce05d893a93ab275435e49e1838e0f4212dc46b04b51cfe19a833b11090a6e1598157055d0986251829b144221cc3fd826105c2278214dca3109460a6c5198a2085371cfc51084a304c2217c14d8854946b0cdc4ef429b89460b3401682dd0f26128443384c30f9209c42a2849d10da14e423588370e0a205c1a580ed0bd2068451a847d066a0cec4c3820d05be1d4c20585610d56186433d82c10536124251ac66f0ce6071c35883d70ac211242ae473f944212845188a3509461274130886707b221b442a87c905ba2124235875f0f260cdc32884c30e7d28d65188a21094628ce13089e09463128c3fd45b9912a12320d0c27108d614e40ea820b034212442dc867c8bd30f54259c6570bd10d961d4841101762372123c54b0b0e160c12384fd06ca0db425982ed084a15aa517c79d0e820a3c0d782ef0f01) (ReplayFast.packedGroup 6 0x114c2028449020a1d0416d87cf0a8e09b448382c30af212b40a28099050d0a8e452871d0ff61fd412c864f0c12227405f83c912fe0ce41e285170a3e087c2e586010c32224c3f487ed025222cc495804b0e82058c08382a305b6135416187ce815f229438e87f50fe2193c30086090c321ae43fd80af04b3128c3b040af8b9602fc37187e9025202bc20284010e820b6c3e7854704da241c2bb8575046e2772057c0bf0b9604a444e821f0dc61fb41e280af0a3e145c2bb8575086e192c3a082db0f9e0b0c483811f046e09642d94a6d8c7a1722479c88111e5148623585208ba7229c44f88e2850f047c2e98286942f1ac43398647142e0f0a534c49d0ff1076e0c581da944702d451148ad816a22b234fc34b0d3d299632183c294470eb44ac433d83a6028a0d6c1ad0679283e0e9825a868f030c445402380460d1a505c19909010cf619e848093bb12b410e49c3866e1e3a4bdc44706a11c9628c85150e49251e13b88bb055e03840e4890f84b60d2c5114419883225ea40cc40b103123c623589e288b710cc22d48d791361f3a468c3b1012a0f52467c4a310bd148631e8520914b28c445245eb8186282a0ddc58f0bd607620dac1b503761a02452c7ff10761d843fa87f907b61fcc3f884330ff60ea41a583d10fb621f624f87f6907311ac19b8a01090120a624f885e8fb70cdc4d647d39102221c468474787b62102347c43507ad1706017803307ad144620280c312fd0fd60668686877310cc50f4391866e19c444381ab09020e44072846d08de0fd21c8c3370ce2221c4c9893286d71db44c8876a84cf14fc3a342518d1e277211fc08b0b821eca026c353010601320f2c00b002a29c20d4c28f0c12227449e4113928e1572085c17b02e201f2045c95b02160f744ad810b01160f6c28788a51386044c4148403035220f419b887d11e21924251888d141e233a0d4c08b093e23c2089c08b0216229404283db138620e4287854b022609fc0d481e5107a0cdc43e8649111a12040d782e510610796187854b0b0e29ac24f84a103ca044451d82b483cb0c3c19182e5047e13f4133836d00de110a0d4c40511ad044e1878a130562236c157858701f20914221807d06da05ec27e810d8fa20c8a085c3910f7a022e53287d3050a042c24d883507ba0c3c08987db11b6161c24a8a47056a00dc086811101f20c8c03e844304a2022c1f483ef027a0bca089c5270aaa0794157806f092a110c2c4410b8fa629941ed8499050a14442ac849d07ba044c4878a6d07720cdc0d58a690cee22741e380c30215044e2a587db061e236c2c38495056a0abc01b80f7021a044c08880f904fe0b94191807d08860704045836303520daa3e9c3910fa529c6009869494df002c00980150cbd29b63ae853b0ed929ae2a5858492b720ec4ba47bd8e5214dc39741e594261ef415782b103ca03e403e487d8a2221f229ac95b0a6214d43e34a698a1e0f92533c7350a661ca2364c7f30a661ffa042c6c90a62021252fc7350a621cba4ecc2af056a149c14080fb02b2161a447c88f090526f618b827d056d23de12282ae8687107c47b434188222562195c34306820dbc0098015065519b60098015001619b247bc4dd11cd15ce13e88f68a27297c144448f8ff6132c4de43b9908214ec3df4391877215cc07f848f0ae60e441dc86c912ea20e44ec89c3017e0c3c28885130f0a18242e5889d149220f425088cf0096041c07082b1056a149c53343b9893a126424d83b9072a1dd24abc869116e212a1dcc39109360f6442f43918ae603fc1c883b9091f0afc3648261119d0ee61c883b914d2233a1dcc391091e20a44ba850f0a26012c1dc895705c620c44548607111a278c478849f1079123e1c8848f14d3128c478448f8722123c15f88ce94cf09fc51dc9f303cd123e2478391119e012c46b83b98a260ee246bc2e712ad123e1c8897488ff18ec46b8a48884713fc46d43918722111407f83de8723126c24e8391057e1dd21c8c49d09361264211844501fe299423f87750a1e144c02581ab05120e4430486070b96168c44681f7006208cc43989e30ff620dc3c9806501720b8c3a9447f8fee243c534830f0a4e155415882af092a123c2c444238ae603fc2d58423057e28ec4d88a670ef1108e2b985ab01fe27b453484230eda1d8429d8a670eb9108e287851303560a2430486070b96223423f84b911ce108c508875294d31fdc4878a67861e236c2c38495056a0abc0ac896e94cb126c4f6c57310e927661ec88a4828f051c08446c98d9221c24e7c0e103920bd415a46c98a6e2162085c10b05ce1b224e1c8470a6e21024c6c5390f91262e29c87c492f710844084839905a20e24bac7f30a6e1fe24abc74b0a6e1d424a8c55511d9243e3e2853b10a123c643688e58a6e2152467c773117b14dc3b648a590ba20fe29b884e907b214429b8864905b14e441648398f8e14ec42948358f9214ec42a48299052215a418c78b0a6e1e42416c5370f8120a629b886e904b25e44c6875880f301e4467425380f2094a1dbc079076d1fbe03c88bc8fa301e43e8416f80f205ba005c0790015004e03c801284a301e4128401580f200523ebc07912f51ef603c89748f4701e4478478780f2243a3b4c079114901f603c807c8e4b224414446c98e7a14ec3a5410b8f9614ec42b40858a66)) (q (ReplayFast.packedGroup 6 0x33e21980990e3a09dc35586b10d6a071c35c86730cd61abc2db82f50e820ac44a382e901c21fe43c083d3118e146c4f187608133071406887f7019e0f743fa80990ffa24343f98403066e1b8c3f687e907520d2c1e188390c8619243238199038e19ec31886b113ae0d8412d835101061edc21a81d7089a0a8a04cc1930fea0cdc16b87cf0fe60ea44ad82150f6e09c411383c3107602643214227880a205204cc67b038e0eec3fc80990696096c14e896c842b1fcc1d487f505da275c3a08199080a20e448641938d922292067c7f70152033c3a083dd0fea24ec32186490cf618c444681930ffa0bac3c083370dc61fa43f9883b0ff225d4235809d0c760d2c4fc84bd098a1234041823b08a1064e0c984c30ff61e0425182d51192126c3e787f912ea1fcc2a2864b0dde1eda0c9c3dd032507161ed87f083271fd41ed87fb0fe2127c24d87f308061fdc3fc863b066e0ea450041918a8212ec2ad418f949a21020c3c43307ad054e0d2826b0572074c4c08288828b130c0a2413584da229a08fc7cf0ff21fdc3ce826d09be181c44687fb11ce12e42eb82588203128c4d840af811616ac2a580ae80cb148c292854d1382106426e83cf00ca122206dc27704861aea068c49f0ff502660e388930a961fc43fc83610856161c12382f50946247c3b040658ff621f4518829508ee07044c2879d0ec202644d8806481330a545188477038208bc01281c5032606440cc898501321ffc08080d101b504062d589fd079a15aa06dc7ff14620a540128477038a06440c9818f0382089c4c287610f3a0bc42ab81011342019204cc79d011615b404c83dd114902663ce89b101b60bbc04c4101937a0c5c0a940998ffa062410d876101521b8c3f687e9024e034416c871d0f9e25ac30088830c321ae435881010b1a263c4b3818706f60262080c3d90fe90266045853f04da138c09a83f70b2e0d7c31f85d10bee08542cd82c5008a05a408f80990201138e17e82c1046e15d2032c2950f3a00940cc84e301520a4430385a30c12172c10d86e30fda034438e804b028e07dc119806489c70f6c06d436386c60db42714a7982ce102c2d7c4c30a8a158435b85d90bf601542d782218412092c110491b86c60db427243f18986246a0a7c14f01f50fb62aa83f086d3110c1f6836d06d107ee0c78191055d05f60be810b1149051e0d581fa8287050c0a34691871e1a442784a1b8cb21a1450d4a4f949e18aa0dcc545005901760dc805c94ef11ac5064745867601043a24a0d8b0a28342c34a75898629ce0d78902941b10ac2738a0c93bb277444546e183661b82538c5c7021116fe0e685be931302ec4c447b584d609b43da46698a7619a2220c4410b0d298e33c84848487090c0f347458e8a0d4a52ec317055d1eee1368958896f06bc0d2885b09421dba1b7c5770c02071c449826b0f75090625b824109f9002e1b7800a94b713fc2b544d987560f12005c0130015066e0cd81cd09b1017602e82309447152c2ab87e4941f072404e4a0b8286298a4fcc935136e0d824f7c2b504fe079a403c827100d27760768a5c8b9f173c3b649d18716287c4134807900e1bd4460490589461d8a2a1c4a30ed90a8e15189671182103426085628547150c15147df84e6082c483447d920a093c24087df08f924161fd89d08d470034002869489071474241424384ee1aec03b82430d4622ea256c6f3017212b221bc547022e10dc48282c28873242421c473d8e961cf45268750927f02e4493492b89462122493c93f052123ce1fb8641898e12fc31f45a7835e23ca1cec5a70c820e7248bc84f0f86293442e466981da224c0e38668921f022c057481d83922032334c81d0ce9117622e866906a923fe07383d491e7130c48b48e184da00b2459c8a30d531aa4485423f87ba08fc4524033806600c4248489f898211f2005c00b002a0cb2224c0b70891099e2c682668bd7022c2f5469f8a6e238200ec3250039179e29d85e688930cec22443298a6e1a7a182c0eb0609087e29b821e849f0ca4127480d8a6e243a352c08b0d491bce2c686f2877314cc1dc46ef8a76283a114c53b0451027629b809c86c314dc1b0425b8a6e096a357c58d14b50fd60bd89ee8703033c1fa432f88ee0cba011c381004509e613b82788cc3222c45789348c970ea419b846b0b861004054866f1416275a2e1c3a9126a190c200c34b038e258c200457784d61e120eec46b03b9135652687a683f3012c0fc44ad913e0a42224c0570362010400f880c880319ec235812111fe16ea1fac0c707e90d861d48a0685470fec2af42878fb625b210fc34b12da27e42494145866e285c2ad412992da198408340f586520c94241880e815f229438e87f50fe2051405787fd0b1a0d82057c8a50fea05143f8871d017e087c3fd8259015e156445287f5028a1fc438e80bf0dc61fb4143874105b61f3c13682fb05fa0bfc14686090b96227409485a10b8603d41f982a308a6249a151c71d0d5e057449340f5817e288c07a4287817e101447985c7125103d64bf80f50ddd02be45287f5028a1c743f880bf015e087e3fd8287080a1d0416d87cf137618242e5821e850f1fec05f87d30b8e087e12c81a50f020bbc4948740828b28c44d840af8fe2229438e87f5017e1fa43f680af0c9e180430486190d72172c44e821f0546) (q (ReplayFast.packedGroup 6 0x2c63df849b1166211a014c8410456126c1ee884710860d2c21981c105ca211c2748843086611ac3b581ab01161bc440188230f1200a416982e70fb21d242a3826d0466030405881f30ad6153c2a685b106e208b43ef820b039a16f430f422d910a0c9c1fc811b0bca0f9a0f9c34b08d606ac37888230972132c26b81cb120216c40e681f307c21cfc44b41c188d6022c0ca854705a61f62014c477050a07043c488430866211c1a5808b0ed61bc441184e709d208b4036817b04ca0c8c4cb82d30ad20b9c2b383450fb2142c3a48425011e02341f08233015202c408a802901c20aac07b832d030e062439f89ac846709b41a5846b0356022c14781850c02082c2df422d845a08cc12a85690a1508ce46280f9061a27bc158422d86fa0e92115c841109608b43c4822b045f16344ea86ae845b212c17188410e9207ec115c3dd1085089e4f1821589861732066c2b9019908461ed884883f71abc35e88990de507d621981dd8c26185431e86570651076e1d883af064e1cfc44f41cb84b6225448141c587b624aa0cac6c10af106160d7811f051e0cd419d8601064e27820abc7b5051105360f781da8227144c392851d0225051e29683a712c60aca09dc34b0bf9049e4d388d6820311ac19b84d1123103a62a285ba81ab0d2c44b40cf8b1a174a04cc0b910fd016e3fd84a301aa026438e87fb093e1fdc41d87f90ec2016c3f98975069629343db89d701d2038406783d9050e1fc2067c83b01aa1d843fc80990e3a1fcc52687b700b6275c074827712ea1fec24f87f70fea0f7c06781fb128e0abc0f3842b086609142c487fe819f1fd43b087f901321c743f98a4d0f6e09dc4ba849f0fee055c07d80070022070c1da805305d20bac115822d05aa0da40c287fd02020c643ff858d019d0406372807d063a024c1d084c90a0620442aa858281d309dc31b40dd886a045c1eb8653029903563fd849f0fee20ec3fc87610dc61fb43f4879d03561fcc06a871d020222dc52687f10f6e0f643fa80c901ba147c14440dd8356012c06b81cd03a20324137834b011611ac18280dd091a03a43378677038e1004319896909561cfc1a940e9869606ac045846b0bae292c24084a70b221cfc2d0896912be012206ec08b0cfa1a0c33886330cae292c024890907a9035e12d85f103ed03561a581ab01161b8c3f687e907b60f743f887f507520cdc3ed839110720f44316897a81a309c407481ca819722642b085e3098e250a064c46b00960d2c04586010c12181c0e3867b0c662234090848d00920d544818a4b039a07442538399087102be1a581d304d6022c14486010c0e224c33d85a3123e0a94248891906060c0407884730b250286045846b0b72175a02dc0a90ff6028424f87f700b61fc4251849b0ec21fe423583df066e02643ce87f3035627c202dc7fb0192127c3fb80a10fea1fcc05780a90dc61fb43f483cb07b61c7408084a3038a1e743b0827701ae032c025849b0d761d0434687f912ea07240ca8167031211ac1a5825b0a5e1a1433e86830a7a16a431085d90c66195c081835300920d544b480e101ce0cec19a873f0562242427582f505921f3c10882c10962147c25e83d1088e016a064c7fb10fa028405480c90fe20cdc3f989350c9a1924305888d042a1e745188761035623a2064c0d107b61c743fd84a30ec2012c05087f5053202bc05486e30fda1fa43f980d50f3a06ac121829102c6059c0b486090c0e1d042e585a3111a0324083814703ee1a3411981890b4224242f681dd149503563f980d10ff6128c3b083db0e3a02843fa80a904ee035c24d86bb0e821fe40e4892914da096a068c7fb01aa1e743f9825901321c743db87fb149a034206ac0a914621edc3fd8761019a034624d87f881430f7405040cd8a1a181c44685a3035611ac47c8919069e1202050c0d10fee02a43fd871d07b21fc40508101038a1e7424d82770ff21fcc50786ba81430f643f880d10fee02a43fd80a105261fcc066849b01a902861ec87f10e3a03443fb879d116e1d8405780dd014202a43f986610f6e127406ac6bb141e1fe2069c34b009606ac045846b124e0a4430086090c0e19ec2e586330b461234083835306aa03ac19a808703ea0e72057c0af0fea091c06980d50f39047e46c828e81ab1fec1ee84a30e3a1d8445b8a3681a7091c00487fb013203643f880d30946126c06d40d381521fcc066c0990e3a07143db8337075203b449a86450c86012c0e387610ebe29a2057c445015e036410a40af848e1fec3ce80af01a603343f887410946126c20287610ff206ac4b98838815f089c3fe879d048e11dc22280a90ff604ec09380d5015e08bc247841b05b6126c08f413b8e821e7405487fb0e3a04040b38242815f0354057813b0ad5091e43e87fa844f02a43fd82270fe2036406a80d30f3a1d0438e810102ce03443fb82438ff6128c3b081ab0096249a113c0a90ff6089c3ce849f04861edc12387fb02021c743fb840312661edc326860b0aed091e3fd849f0fee03343a0893d0c9a182c451825884871fec24f87f7044e1e740458445001202a4251876103561fcc1d489410c9a182c4b587cf04fa090c452855714ba126c51d42438f3a02a40808290845f243c3ff42278776111410ac09907bd071651889d30ec1064e0b38266819f033c37988e313e9) (ReplayFast.packedGroup 6 0x8b434d803502ea198c202803b0d0e2864340403b801e001400682cd05c20b7401686990c4a151451a8279002d00d60078005001a08b434d806d00ea01cc4628035006f1a1c01d82cd05c20b74331802d0d3218942028545146a197c24f8016806b01b403a8073118a003c0068005006a00dc34083a9022a02a4116869b050a25644ce840305ce1a6218ac0ff07be08b6015807500e601b40078005001a0f641ee8681118a1a5407683a90d1a0c2c116865a8617128c3834305891610ba120c48b0481036e24580da8607122c39043018916245a178c48b0e790bbe245883c85db122c3de42eb891620c2174c48b0a690216245808485b7122c52f401d9222007216bc48b06150b5624a801c859313ec00e42b789f200720f1c1e300390aae24e801c83d3122c0f441e78916079a152c48b09f90a8e27a801c84af122c23a425189360072123c499003908b615e804b048e1bfc19b88b70459091e0158a4d09321c0a116c645045a1b62119c3090aae161a071c30901c507c615e81f0845b02ec16f866283f70fec26c40c989ce162201dc175006a003c01b8381022900e602589188057003c002800d0d1a003c002800d0dba00ac32e830f0fa900ae007800d000a00ac34e82330db200e4116870709460b9424f849b0dfe209400e846b066e1204337817107521bda015c02b07b21bea015c00f000a0034346800f07b61a8c01c822d0dce1bb401582330db209b437b870709360b94251849f003a1b5436886ff104a0afc06488a680731b7403a807300da1c2c37282330db200ec12381fb118a00e40078005006e00341ec82b50d360c3c2c6870e848f00e401b82b5061e1c3c2c6825683f7003c35187070946127c36888b70dfd00ee116870b0dca08cc36c808b0dee151436e803b0072003c0028037001a091c29582b505ea0c3c38781fb0d3a0ea44c886fb07ba1a8c05f82510aea139c24b801d0b861c1c13cc49f0dfd094636286bd0c16221c4dd8a49057e1bfc25086d083f71b9436e803700720ad4187870f05ea08b4136808b0a8a1b9c376800f000a00341ec869b03f6024421986c50d7a1b0c31088990cae0b0c2ae855f07c60dec12883d706961c0c24d870684af0f7437d424794261b72119c6dd000a09e4509422d8dba01d4039806d0072003c0028037001a181413e82b7060e1a320f9c7310eea295c42a40e38aae161200ec0e3003a0f7442e40e3845a1cbc00e885d03e61eb438180e310de0a8c3b987f904661d441238847055610443f082a50c9a182c2bb864f0f8e0c1c250831510ca1da40d78257064508ce3fc801d10ba0b443f0823305570a8c3b9872f045a07cc3d680bf1376182444e84a110ca24d442942a583e61eb405f897f10a50a8e00e885d04661cbc43681f30b161eb2123c01d07b22172071c7f9003a217411981f30f5a08b439780e310e2167412387c706de214a123c0e30b3a21c400e885d0e060a8c187829d0fde12944e384610686091c47340e38e5e07cc3d680bf045a20cc409870105461dcc02582d310a61f841d4826d0a8e1eec4dd894d0c0218241738619113a0b943a888cd06ee1e441fe816502560ce4071826e8547214c39781f30f5a02fc11684a105a621943f0893504da279a116c72f03e61eb415f822d0ee50a762a588b0810302041aa42958806237a149c10b02222352143c1a511d5007600e886c847309b4144401d83e61eb411c84a30ee606ac14987e104da00743a882950512182444e85cb142224f4143429585261f840f987ad003a1d44136823909461dcc0d582bf0e5e0f6c42381a9818606a210ac8af12d500763fc85f5003a211c20182930fc2151411c87f9146a0a5200ec4a30ee61fe40f987ad05ce21bc00e82bf042900760f987ad0472128c3b981ab05261f84136828911061ac4303888d0c12172c2a287f9003a0a561718790803b08e4251877303e61eb40d5883310261c04261868907e205dc2ef856108a60cd41fb863f07b6007439742938ff20b443fc875105a60b3c43787910472130c20581f30f5a128c3b981ab1292167c454828f057e030c143c72f07b6211a137c26d05890966025893e848f133c3364239893e2192115c1a714f107ce0f9885d045608ce1ec8846845708cc115875084671fe416682e105ba1f8443787910a8a104411941f383e6211c3fc82cd05be0b8416e87e10ea221bc3c885450471090e17f843684731014119c86d093e28d443241f383e60b843fc41f383e608b6251886c84570b7c3fc41f390de1dcc3fc82cd05be0b743f087510f2207cc10ac3db0e5d07ce0b3840b0a8a20cc409870110da127c43288530986069c11385610a3611bc23686ab0d6216bc33980ab090a1cfc216811b0bb907162af88f30ab9070624a84a4832b059c49f414d8ce22264491406b81da02fc135808b0c86193444981c70c1616a452c82a512da0a340838105141608e4040806b069617bc0a64171811609b42a385ba821b085447840b1832a15e428d843a8053071410883db0052127c42240298ed600a43d280b1109a126c42383dd10862104170884b0d5e043435e40b18936210442380b10f7e1bbc33e810d8ce20b74170878911e2212a058c30f11761f54088810c805300a442680b1026f0c3c3ea83dd0fa226940b8810b13ee13dc09b40b181621daa014c76b0052))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1a1836e830b0d741ad835900d2019c031836f0a6e201a0b5c38d07160e240b5400380060612057c2b9015d034615e80d0880314dc20041618a6e170a035c2bb00d503760b080dc85fb14dc17e4259857e09620ddc2bb13b900c601881ba882b14dc50d44098a6e281a1fcc2bf1421026615d8098830f14cc0c343f1857629620bec2bb0aed01c6038817c874b11141d243e7888a110a1f1c445084d034e23480d283030604069417382e6034a1efc41701a50f7620a80d282ff05fc06943d988ca034a1d1c3a301a50f3623380d28797118c06943c1887e034a1dac43d01a50e7e1cf80d28743107c069438f883a034a0bcc17901a5000e001836f84a220da0b5c3a9090d000e0b5800286070f74069400380061c8c15f836e82d7022c1ed882302d620bc16cc49f106d000e181882300061d9c045816b094220ba0b5c38f07160e2423583371439000e400806700c61bac1c6838f07160e24045882713a20ea432c8655038e182c318863d0cca0d0c4b0835509260b643918339039a07bc28e828d018602d41e083dd0006034c2f0816b08b10c0e1b7882701160d0c181436f8ece0d7e251883686870e341c5838900960d5431581c70cf60f4428d82d886570f64069430387b61c8a16cc38b071e12320a3c399080e117a032c54f0a9a0cac03240d386be217c24f81470f520dbc42d83cb119e1dbc41586f907b61cac02583030fba0b643a680b901a50c0e467876f028e1ea40d5808b08d60d0c1e5882b0df2151413682391202180430384c1097616ec2d1888d03ee292c0e68327109d0b6616c830286df0dbc1d087dc86df0d0c0a387a910860f2c1da841101860dbc44d43cb919e1dbc181821b028e1ea415f872b0fea217c24f885b07b606ac42189db059e213c06187dd042b085449a434592920d121dac3030436276c3fa410f8216078408788d486ef15541bb43a18fea0b3c181c303028e1ea218ec1e7055d0c0e1e583b50f860d0c045878d10be127c1ed84b710b6210c42784c307520c74431825112060c0c33780e1080215cc1d0431d896e0f6c4218343093e216c261884f001e1d341d48337011620ac37c856d0a7e229416887dd04da0f34155876f02ee28d433786790cee0fec20681710c16227418e827a879b11ac529890287971e341da885f0f861cac25b83430116127c251825110b61dbc47884c3057e19bc42787251202147c20043b58f1a217c1a184a30ede25dc303888d093e0944478885a8683030c1a043a18a8a1f721c8c3370b490dbe304889d06dd0d162cf828e828f0d7c0a3834486df25fc4274147828e1cac1a1885f109e20fc1a583db10860dbc3e1849f10b61f6c325896d0a7e151407088630ae600b21b7c83f109e217c1a186f9101620ac1b781d3069611ac37787db0d3e027419b867d098223444438671035a11f21c0c3a90a421bba1b7c49f10b5051e0a3836e86fb151410b41478fea0b743c6814710861fd41a182cd05be00b43a685450603104451a4147868a213c1af882910b603fc180804b0fea09dc1a5883f08d60d0c16682dd005a1e342a284c3034e23c408681cb112e19bc1f981c90662071c0a386bb079d0d0e3fa886106861d921bdc2a30b050dde03e844100e50da6116832286870d0c1b4886086df20a442d43698fea210c414885b109e0b4c016826d05ca0b9c3c6874d035e030c4758934868721843fa835f05ce1d341ed83430e550d7e128885e868702e4414885b06860afc1a2c8cf0edd0d0e42f834309461dba1a1c6f91056034e069884e863b22b4062824e86070d2c29b896d116a18ea134c2e30f25039e21480b185c221ca02ec0e107b60f6442a873110be03ac07680e70f92128415588ef11aa219c472834b063a1f8c3a9816700ba21cc0588875061e12d41308a6b11760b9421584e70f5e1e4c50d860b026902c623588ef0fc60d2c41b8705102e08d417e80b1038e19ec4b48a070922123428f81c909d20ad4159822d04ee01fc3d785a10dbe02e43708335023d02c61a582fd0a8e059c41b8705102e180431586650482168418184e901620bd415888bb04d21ebc05c86e1051d0bf62a382fd09da02c2181c30308b20e6436f83af12d2046c196c5db0ca10c0e1fc84090dbd0906023894a80bb1d4c47787e310be15642a2840b00ba21d447d82350d25017615588d503be23bc18782b111760ad429382810406236c00b831505e60904181805c863b219c42a82e705be21cc17187af0f2610a40d781cb1206072433782b50d720bd418786af10e90c660e3867b140908d6219885483f3074c025826b057e022c01b894d0c02181c0b4867b0b46112c11a81f8832710cc0c9429380521cc2002c005052505f6002817c821700140854079800a01e2129c00504a50c5600289ca861700143e8416f800a05ba13cc005065908b600287d680fb00143d14075800a1e1a039c00500f901b62508774806f0ae44454035817227ea015c4f706221622007c4110186003414786091106227435889390ac1003628c851f11b90016185800f001a001401a8037001e003400280170d02196c015803b949a094201bc3db0d2900d650a803b001e003400283150d2a01b403a8073118a196c116869b005600d415c8036807700ac0078005001a09ac13882170d0d00d6036807500e623140078005001a) (ReplayFast.packedGroup 6 0x43c2518005037a06dc00b4005804a03e400284a3055601e44d2808507b60384087819900a2219c424834b12da22d40dac46b07c90146002802501f201e44d2830301ee043c0cc82ab0e8e216442881b5066e11ac3d384810cee19cc44e86b1127a1d2c16882e7005a215c2c68294804b01441ed802480a3043c0fe8051045a0ad2012c8d5021604542518024818f26444344025821e00940ef80c7040a07241014205856627ac14080de84070aac054885509420782063c0c7002d043e08784a310a907861018848821f078410281c90556128408782f5045a0fd405484a30052080e04e8866821f078408782b083c308140f08202840b094c1bd420381f20ab448a807284030fa41f3410f8402080c102810f05520c8a1b4c93d0ea9080e101825284030da4100825286f708141b4c10f00a20da20e7c1cf10a90cf61d880f107a505fe0bf83228227130c08941e383c6291a089c1af022509560d581a704aa1eca145c3a91071095616e8796848b052411d839c82e705cc424418f831e212211ec30f047a09144d283d90b11063e3f88285031d06fe23581db08a2102208dc119023610620b9c05f0fe101c60b9818100e5017e128818f00be2134145802905ea128c3b580710f7e09ac17d82b90fb20b4416787490f12069412a832305a605fc425858d037d0956145802900be213403887bf05f61f64167878909461dac0c7824902a501c614584a300520bd4038807504aa03e415881cb856a09fc0f34071831e0a2c251876b093e21140d5884100520bd4045805f109a0c8c0ae817f00e2042c0ba84330e92099c425811105620ad429381c9048a072c25c850b0ad6265c1d2431f82ce0962145c28b09461daa145c727031e0afc145874905a20b9c17187d910961e244908607093e223453a884485171c9c0c789531082012c0c782bf10060d2c24f8845035611ac44b829101ae249c19d860903a207340b283bf0c05063e02f884d0de2200c3d282510a62128c24f876b108a11ac0c787d90a8e0b7417082df0f12212c3a481a70d66278c26182270cde19e444683ff082619ec2fd884100aa0d2c12d848d03a215c4274856f00520e2c393811701d6057c2da418f859a1e9202fc49f108a128c3b5805f0f12069c128828b031e042c01482f5064614141858a6b0f7e210442581d30986072a0c7c9e5031d0a3618589a485170a2c0c7405f893e2114251876b04a2063c12e805f051701dc01589f703f315541f3405f85c61d2416e87a50356017c0ae810b04b21c9a02fc9a506461efc17a88b2804f017c1c38349004e002451f418f831e15542a985b1073e0a2c1e5878904ba07e428581810afa0c8a145c18f0aaa0a2a0c7c9f7031e0a341da828b85160f7a146c9f7031e161c2c1838300fa140418f8181051a0cf43a4418f883e161c1bd82f5061e00a43df87270946063c3b5441f878201d403981810746142c2c083228707161c264858300fa16c428081810706034a18fc31f093e246a1efc78907970f2c425831f8a960c7c27f84d70996160c1da85b08797127c42284a30ed6094447884c30cde0f7c33d87a51082096c37781c9138a1efa18fc54b11ce0e841ee85b109e613242c283cb063e142a1efc1a7120619e430583df0fb224844bb82bf0f7e1c9c185817f13490f7e2ab83090b0a139c420834b01410cf606983dd10960fcc25c833d06060b7439387a501720d0c16787d886871514450433d84ba0c8c16e82f50f4a00a439384a3057e1daa146c17907be034a0fcc07d04ba07e4191428b89b613342d841f984ba05cc03984f700560ed41e689830a16136c2d841bf881605520a8c119026302ac09841278c520a2a003c4a100b60b84003406582a20c8a003c0650686016c172835d024e001c02d8247093e16ac2a8802d024e066429382e7037e0cf2057c6c70e3e1c640578728837f09b40fc875301860a3c30081c70e620c0c0df885483f302fc13682bf051a181c2d186090b961804449804b03ee072420f81f8867b127c3ba41f98e72030c0fc87150096041c07082b30efa0cf412341f984da127c0fc441f924209b43008893093e0cf40fc88bf0f9107e6181875314322152031c06303f1071603181c4815f018c05741db80c6076a035c06300d5032e03180ca81a3018c068422b80c608aa20ec06308f9106e03186408833018c442439d80c60e72127c063049d105e0318912878f018c39f432780c60c9a1dfc06312110e3603183be85ef018c17b416d80c605b2112c06304490e2e03188c080c3018c030438980c6189a1b7c0630c7d0d6e031859a8663018c2d9428b80c618e2143c0630b4108fe0318942837f0d2c1dc4007800e00440df412780ca0d0c24f84a10eea0dbc2918565093e12242a8802d0a96049c1ad87fa824f0cc413680c3047e0a1c326860b05160a3c09382bf034a2892143c0c3078e0ea442a423f84da030c142823f07120b94143879287131654181436f86ba0d7e170805a86bb127c3d742d980ee1b32032c49f00ca0b641acc2e10f5d0b6624f84a105b21dd419582e506b20d6e173875286b3012c15f8195034a1e4a1a1c49f10910b6624f818587b61cc20b5c51d053e1242034c2df0ea5019e0b9807280c70d741ad835900d2019c03182d9105e201c0c2882302d614dc1b7418587b61c8c413818506be)) (q (ReplayFast.packedGroup 6 0xb3c3d3879b149a151c0b087988263134c3ce401980321e9a08eca4f1345006610787170f5e128c3ad804b06ba1eac23581210f6614c43ce879f0dae10cc526834b0f3204742048969030e147c1d880e101d60064477825b0f361a1434182fd0c6609041a9835b06620cec19a836f0b1e084c0cf818c823b083c3d781210f661e7438b84a30eb629343cc834b00960d743d5846b0a621e7c36b86590ca219542ec86710c6218f4120835304b6123419d83350392073411d84e9148e1e6c0f6825d00ea14240ef813f053623c4198838b0a4e1ec4154858f0ad61cec08e83f302ce04c20f6c1210f661e7410787170f5e128c3ad8a4d0f320d743d586550c7a096c0e48a470f36151c298834b08d612342738019009618c41aa83970ca61afc32886710cb216a428584b9045a04240f68902845b057422a832305ea0242107c7af09461d6c09087b30a620d743d5830307b61e9c1c987a483f30cac3d2401981c21e7c0e481cd03a20acc15a828104fe08b4343807f00320efa0f7c62308ad05be29c88930cf6124c24884e713720a82077c5370696071c33d80ef06c1048609087ae827b05bc09e4181861e087c2bd815907ce0db415289f30302234a0acc30f00ee05640e5c1cb1399076e2c481f90b09019618980650b11048624f87ab0f3a04843d8839d0a96128c38b89f70eb60e2403883a5051a1e62090c79d04a2127c3d5846b0f3e1b5c1c081210e2e07bc3d284a306561d6c3d38a4d009614dc1a5879906160c8c18d810f09ce13dc246816f00e61a1433e86830e7601fc33888990c66195c20588f106a60d540ef833b066a0b3c3cd854512aa158422684bb08f61024186851f03b60744107818c83df1e9c1cf83bb024227943ce8251069614dc24f87ab066e1c5c52689ad0f320d84146842b005601c2090c49f04a21eac1ed83030f4a1e9c2018337075214dc1a588390786128c32186490eb619ec31881ef02410e0624f879d04a21eac17a830f06121e643cd854504e20fa438b80290f4e0e041cf43e98f3a0c3c3cc8251094613543ad43e586760efa1efc25d03bd0f2e0258100874b00ec3d3439d873a0e7e251875a873b0e743ce42ad87520cdc235834b0a6e0ab21cec7b107b60b943d281df0f4e127c12883a90f560c0c17381a70e76101441c43898f62128c3ad83890f4a1e7417281df034e09440da8677113a28cc41043898f62152c3ce839d071210844ae439d84a2152c2b68a030f4e293421187988713056c4024383859e077a1c0c539070105162c6853f0806069c0a2435785c6077a19fc2e503bd0cbe16782e50fc90c9652187f6824f0c94093833e809b18c431e804c861b0d2c20483d7075e03ac1c5421d897a13141c441d9875a0eac20c404d83b201342d685ee806711ac0198121091a08ec10e84f10d221a2c218838882b713cc0ad84c885d70c0c39342a985ce016a105c5830b0a0c4c1f3415b8b0a056c1f3417b82f60994049420386f20dd41ab40d3805601c406941fd8af60f0403a850a83b31234248823b03b1077e3c982a90f021e4c0fe877b04a20bac10581df0f16080c3ca804b069629343be82cd09a6127c3bf840b02ce1e3c2a2830d117626ac07081c9101a0c6431586ab06aa11342af430d8416080c3ca82f5061e1e5c2c6845a83fb077c3c587930f0607f43ac82bf00960c3407080ed0efa1e0424f82510f1e20941a580d708d6225c0e481cd03a20cec15a83bf00fe08b2186c1fd0eb20c344d7878e861b1e2c3c982510356077c15f804b04061e5404586d3069611ac52680d7112e1df40e481cd06760cd43c08a470efe151413689010bd212ec193406b80d622aa101c78104060b9c0ef81fd0eb226bc412820b063e1ce2105c30d048e0cac3c4820b0f2a1e0418682ab0eb2077c3c788b704050c3610587950f02077c195878b0f120ea418682d30efe0cbc2b582e107e61dec05f826d12b20afc0fe8758865f082c3ca878105a61dfc195878903be001c3c789c308d60b9c17087390ef602e40fe882504da047a186c4b90f160cac3c483a90f02077c197878f08d60c344a2432f84160cba1bdc06b14910c3623f80bb09a5082e3c5879304160aa6251875884171e4c105849f0f1d094e526824684171e4c3c081df04161dec12882530efa0b7c166832b0e721dfc3c4854501760582129c03b03bd082e0ef88b706561e22101c2e10ef5077e129820b04061e240fe875903be1e2c1d482eb06960aa43cb859d0f26127c3c789c308d60ab63ed83610856160c2738a1d091a111c33f42a98f160d2c17587930772127c3ed878e84a70c0c38a421f861e161c2c485270aa623dc152420b84061e243ca871503fa1d643c9830308061e2c1d4849f0f1e270c1e186430c9219ec31882510696096c41c81ef83de268a078c53b038e19ec18c8969092203c411f42058696074c29d83a90786190c32481c70cf60c643188969092203c41a8835308e611c41cc80430831080e1ed871483fb128c3c941df84a21e4a087c30f11b607e42c44067821e019c19141bd835e047a0dbc2b5030325bc157410f83020c8a07bc511018623aa042c25b0d06195c33e86710d0a182c1a5846b035e09b45398a4b051e131425e88d106de1664105818c80f3139c10f4051861a24c2012c335098a1a8200bc549075e17a2002c02501ee) (q (ReplayFast.packedGroup 6 0x26242ff83650c8610a40e382470696011427083d480bb016c42483030e62085c0038775057a2154076887511fa183c443898900d101161a581c70cf60d842b78492806b01144df4007800e1fea019c34b0752100c19b83c30c86192432381c70cf618c444686b106c2020c1a8863b03220dd40194007806a001c398816f0ea604fc3d780b1006a001c0b7875308221cc409f87af000a1f24155898d0942215443383a9069611ac19b83c30c860b340e3867b005a0f540b580e8800f017400387af006a0b7c3a982ab01760eec382847708d602ac4398411020a215447283a912fe07844fc834b066e190c3248945038e19ec31884c107aa1234041824506a10416055887308ee001c3d7803505be1d4c1558a330c92223431d842903f902ae1ac80078942219c003802d006a02ac05f833705a621cc20883c90c9a1924305888d02fa0b3c3e481df14ea078a003c035015602fc40b8705000e077c2508867066e0394172887281cb151420883c90c9a191c30586b1025e25aa003c0ab006a02fc00388730822294402ec4a110cd001e01a80ab017e001c155805d10cd02ae01a80bf0ea60b44016803509420aac171886703be01762358337037900d60fc8185055600d43e4805d005a2154055887509420c242ab8a7710cd02ae02e802d05a21d4c0fc885505a6092c439403580ba00b40fc8855000a0b4c168873110e61d4c01a8261049621d202ec1f903b21f24002810504c227b443a873110aa01740f582ab09420cac1a58867015608d4235880d05fa194432a8653039219c4318863d0d7e090424684e901ca1ebc170811910e50396235834b0a8e205c382826d149617a400b83b10062062c481848101ca0de40ef838b05c60bfc06e8752820b00d40d98752806b2154155834b11ca0014398805d0656059c05586590ca616a435f8035020a1ebc05482e113ae21cc0ff8119938a26ac43a82f50d5d02ae1eb81870856073a04dc275023202ac1d8809b0cb20f520ecc1f910aa017440b8705053209c40ec88350ea6083443a84a106560f6c155826110ce1cc41a588c302ce27a40eb81d50e8a09342c8811901560ec404d865910f5093617b80dd050d08360ec875303f2215417d8293041a092e0c9832a844b02e415d86a4841b215443982e10f5e0fc430680990655076616f816f0f5e0aec0d9c2df0f5e128415582e704d2219c2358873035e130c448813482df1cc40b783db03f105be168802d05ce21cc2a282df0f5e0b8c0ef87310606100c2508867085206bc19b8a170ac104fe3fd81b30f920c0c09f816f034624f4433416f84d6190c3268647038e182c35886f310e62154219816f0eea0ae4060416f90aa0d84155413f827e191c358816e827f04fc433893d060505be09f886704d6030c40b87050c9a182c14781af03be0b941678873005a1514097c12f08f2232a09fc87504d60c0c0d182470942190c3ba88550572074c1d4834b068204fc511816e83671fec18181b310ce068c32181c7048e21541b0842b0866073e10f887483671fec0028775035611dc18180c3127a1934305896b005a0b3c0ef82d310e610a400741a38ff6068c43980070e622154288830283471044061815f92fe2152097c6470d62190c0d181b30116151413688cb0b7612ec26081d880db1fec00388670c9a182c05c82d3005a25ac0d7833e800f02e417281df000e193430584a10eea0afc092400785ca077c00380b910aa23344bf833307e615ac25c807b00da09b41fe80b9102e1c1415f804b034a22a4112894d0c0e092c126815f025e17e436f820d0445039602d81af098621cc169802d05ce1d4c072860b12d6030c05c818503f1039602d81af0116073c3ba80e503f20f6c195831f0e61039633c864d018603920e7c6790cb20aac0da81f9065608d402e81ce852f01dc18982d900cd07f616e81de81830b9445481de80e3042c191402580e227dc01583cd03f900063f5871d0e620b940ef81e5144208ec16d8735093e1cb423587130d8e1c7c39482d3069610cc173871b0e220b842a3871704da097c1d78085039a000c00084bd09d20282000c001064d000e1cc802480030004060800284bf12cc1e8425d875e0c9c0e680848477152c14e88db02b2080452d41e58e62079439a871d05c21c5c169871b04da151c173871104a20cac394872712a6127c1c8872c842703bc33741e58426152c47384d7099613fc0f283b50b05084e1c782130e4e1ca424f84a304a21324396871305da0d2c21583370595084e1ee8212837b09b40de421387420792107c25f03bd07e602f884883db100c0aa419f83da1ddc3e5819f10ad07b610d80ff0eee1ff41958857009607e443481ed034e1d54439816704a2035c0e48259003209dc45f86bb03860a5a0fcc49f10e507b60ef83db0e66012c3848869034e067c3e582df00320afc439825105a20d2c23580d7005a225c0e68547026a09b419d83350c02240420084bd064d067e526825110e506362518872827f09b450c408780961d72040c087010100663d7801904a104c60d385c50b8e17240e386710b460cf41e986e90a360ebc34483c70901006600c81f90f5e128c3ad835d0f5604fc0d38130827f0d743d58337041e1c5c3d784a30eb6012c49b41318f5e04843d9879d03be083c38b84a30eb60d743d581310176) (ReplayFast.packedGroup 6 0x17c1a383570d4d004e396803b10a100262b6806b04d60a6417a830900fa00b403f82510a8a002415c88b31216074c30788810c3600dc0ab82c10586025c24f8851101e1bf40ee819d069610d44d48237050d0026004800b893e1dc2004c7630eda0c24016854500fa094403f831105ea15b4035847708d60044389800b005212e42618009006500461a5826b0532022c1428a3d01da0fc42f388c30d4a18541d881d503ae02f432b868f0c2d002e1ed82510216017c191840305ea0c2401685450ac21aac3588893014a242c4d9400980b6008c1ef858d00d60024008810b064601f4046800a8023016c011858d00d60d5c135801100261cb438989990572009c14440138b1a008c009806a802321443b687290532094406680b906ae06ca004c38300120042009c2990042059c00a825080230d5c008815d002601a4394876d145206ac12c406980421c4c027c8a3004f180433d86ef04a1008614c81bb04a202e400ac1b30e6d004e428874f0e5a02e40dd401187be0d5c14c832305ea0944008890b116606cc30a88510e5a172c04c40118e261cdc3b680ed0449002600883df06ae0a6414283db02160c8c189807d0012023c005c00b0a1500461b680688013004407e811501be25f4004809e80170f6c02f840304a20a64142855909e613dc28284ff0a06042c1918309062601f42c0857d005a1514050801302f6002c01e804f0a5a01e41a4835700220f8c0918283070e0fb400a40138216022408a813900420f8c07480270025002e12883db00be100c0858323061201f42a282f5053207a413582850ab205ec01e804f069201e41ab83e3070e002c008812304f20fb429483a7014a18741608207032e066441c885101ee1d3a052c26b011618442f2890b08d61dc2008c011130a027e10c80fa8027037c04f801281430a6405280fd0022029c12b852e80f3202451a877080d7016c24f806b094601e4087808709ee042c1464087861e043c12884f7010e02840a7828c81430c3c0e5408780220a0418e40798ef221ac12881ab00f21cd41ed805f10b2100c145407983560afc02581950eae0d5c16884c30fce09b4480406b8946127c3e287cd00b601e40fc806b0f8101e63ae81ab080609440da88390cee145c44e8a35127a28b2037c8b70eb901ae3ae81ab0db61ee402d83db04a21c64043846b057e0d2c06b8897039a074419a833b00d6139c07187b5120206542618a2c80d70d2c235808b091a028433e8683097619c43198657009206fa034c55302b5008e2c6805b0ab221d4011807903f21ebc03487c900d6091c10f818100b6091c0038159027e1d4c08783e702ea0db418289a480d7156403c805b0f5e07e40f0806f10ce016c20187af027e1d4c1ab82d1037228d2034c5590b1a21d401180790f5e016c0fc800703c201a4433899500d6228a056c1e100df0e54398406b8806219c303888d0c1222744998337132501a602d802303f2100c2ac858d10ea01e43d78705102e07840348731027e091c3a9885503a60d2c1028333067203c4300897706ad018e444851b00c501a62ac858d10ea008c03c87af0e0a016c0fc806b10a9008e2c6805b03c20f6c39888750302060c3e482bd10aa03b441a804b102e091c433802301c600b40378069024101be15e81ab00dd008e43a83db0302091c43381e10e62060c3e482bd10aa03b441a804b102e001c0118233005a01a43d7899500df07c411c80bd015a180430488930b962954068406990ce0f6c39881e10316039c0d382df0ea6102c0b3814d14e1008e43a83db03020b24123886703c21cc40c187c9057a2154076883500961c14215857b00de0f9c10083eb07de008c090818b026204240b380688047219c0f0804b03e202a405c83cf0ea6008c09e406f800e01bc18a812f03160d5c3d78995032a1d4a0c1c30f021e0b544ec410f861e060c0874181800e07cc10f818102b2043a0f1c26d011618642dd84af04dd0786003877483bf0eb405983c483b326d432189c8839f168c01c40338a6e00ca0e1c9ff0e6503263e580c90e6506ce1788710823b0d2c1d4833708d60f0c32181c70cf610042dd896d04b60a7c38c40ef875211ac19b80ef14c903265268856813b14dc2f1825f0cfa10ac064848c80870cdc0e986ef06961a7c04e867d023a1f6c26088d1110e19c4021841c83230af41e5418b83fa016a0c2c33713e105f617087fa82df086c1b1416b865e077a013c02703bd04be10d82d88233086c0e141058436139207dc23103bd03a610d82f281972124439805d00f221d4055c99110a901e6424887300ba100c3fd837d00f2219c16e8a3503bd01e6424805d00f21f24123837d05be0b3416e8753005a077c13880070eea074c29c88490806205c382885507520d2c1028339066603c432186ab02be15840598083897e020c2488473047e046c216832d12d1020e33e86830196195c4b4407986fa100c0038277138a27340e480e105ba077c51a8867048e087c0ac885500f2043a02ec84900ba1fec3e480070eea0c0c42a8731075203b415e804b04a6219c19b8645017601a202ec05d1092001c18182770e6221543fd837d138a273416f82dd047a1d4c0ef829706ca03ec214801103ce091a02ec84910ea016c29f885513da0ea402e87c904ee0c0c39882cd005a0b7c16e875303be)))) (q (q (ReplayFast.packedGroup 6 0x94407f8009003a007c016805b004e1f3417487c50a8e11ac1ed81f90f820cdc1d48433069601c41b089f904be006c32a82730099009e004800507b600943bc87710eda0dac3bb807105c20cfc4bc8018803f016c0048383059a0b4c00c80390f9a1f143e5846b004d007600e802d00b60b4c00f805b004a00740168383005600e61838038805700ac3e2403991de03e403a8111064500ae0a287ca804f16342d3401f804e007c00c4027801200ac0138038803b007c00c801d0073016c012c3db00bd007600e802510ae016c19f885108d60cdc0de82e701861d2a015c00910b10096136808b080615140ec80250b1a01aa012c8510dea0e3200ec08b00120d2c01383b9004a1f6c00e4027802221aa012c34b011610cc1dc805b0bd61f6c520401f87b6063c004805b0316007c42c8851028a0b8442b401f8012016c0c5808105c20076063886a8013002402d4017838e0c3200ac0b91031004e24f803a802306ac03840098012048400a855513ee0ddc13280130b060ed400882e10071004e00a8555004d004600b8009024200542aa89f706ee099416f849f00260944251808705c2004200bc0090242094424f80150aaa27dc1bb8265002611ac16f807f07c2062c166802d094624142a186cf0e261cdc45e834b002e021c3ae81a104e203b4506809b05ea037415381d70c2e0cc405b833b0362010402b821d003e298a00bc009024200542aa89f706ee099416f849f0026128c195801d00bd0056004812104a2127c0c584a3002a14f42a58053002e0c0c195802500be0a3416f802b003a1dc2015c03303660c04064401780560024090818b059a00b400a854b00ca154c29e8251093e128c043882d05be019c3b889050a861b3c3ae871311da1cdc23584c300f20d2c0d0827101da0dc420584490ac2005c04d86b10832164431784eb04820932033c011006500ae00a854b00ca154c29e800902420b340168251093e128c1ed82df00be00ac201880f0dfa004c3b88a6f10a20bbc3a78265061614141b8834b075201f43e2858904e20814215809d0672282450f847308e202cc32884190236176a032c0090242094424f818b094621a43bb81a700ca0f6c02f807110ad0196251877704a2021c06440538012048400a85090a0e13fc0c5849f0a96154c082899700ce01940ed83210012048427f850900ca141c0c5849f0a96154c082899700ce076c03e82f506fe0e1416f80130a4a0944251809300a60eec015801d13ca215c040c1a700e1014e0fc8029079e0364029406781a615fc1ec8322802b0024090818b04a2127c251806709fe142446d801305be082c181832b00be0b8400a4067804e1614189807d00ea142c10583a2804f002409082e113ee139c28280390012048416f849f00260b840c58251094601e4195806700be0c3c00ac027003a28bc00a82f080f30024090818b04a2128c04380110a861d7438987770e6e0d2c076837d0986102c4c386ab0ac100e6004812105be127c009825109460f6c181805f0056007415688568023062c06481b306fa102c08640098012127c00982630ee20f7c12482510616054c3e24009801206ac128803900220f6c02f8071026e1f02038c1b50cee18cc33781c7066e0d2c1d4836106060d4422388388023004401c800903d6094423581ab0e521c64043828d065605e402f871101860612008c039001207ac128856d01fe22dc15f81f90656021c03587c10192004415480b9036500e6004825103560ae403c80810e5201c401c40818012094403c80cd015218d407082b903560f6c02f8101007b030c01e88f50e9501e637786850c16228a038c5f300c722044514011869606ac235804b112e0cec06b81d1039a1ee414889270c12172c319810701020efa004c4a30eda0944008875d00121c4c043832b051a017c01283a9097211fa004c0110eba0c2c004401184a211ac3b6834b04d6004438983db0012017c13283df075201f40d7809d036a14f41094011853211ac1a5808b050a28f4076801105ea0c2403e83f10cd200b430986150c0218f432b8135091a0f5c273842b041e13244a8858280231b3c01081f904d611ac1a58a0d0a7a155c04e802d07620cac13580ed050a0a6451e813b03ae0754235834b0ec61b3c4f4801105f20bdc30b86e1017a0cec08f402187520dea004c76d04a20f6c010805f060600243bb854b05ce03bc2028736806f030c072402b83160df42018a34804f062c38882e1002a1cca00ec2e103161ddc39b801586fa0c02009c0150e5a00dc251877100260484128801d004e1f1200ec9c5010e08f4033401389461dc401b8015005621a4009854b13ee007411d80668057128c3b880150e5a15b4015832b04a22144526806a805701c42b6806b0f8a0a3403183d9005501c600a805f09461dc439682bf006e09ac191804b02ba253a034c1cf0c0d018e00a8a6100be128c3b880370e5a203c2b6825100ce018c0354037806e00ee2518770806f0054187801380261f12019c7c50e5a009e5268850802b1bf440783db04a2017c01082f5061200b4251830f0ee21f140e9801504e2262c09082e103160c0c16f88690e9e100c2a28851040a0d2c1d48333067203c432186ab03be020c2b040158d520052010c07102fe01dc27b81da802b0ae40f5826b12ee228c144801307b6) (ReplayFast.packedGroup 6 0x4e24f872c80170074001805b00161634009825108d6005c00c85a700420e0c01680250052064c2a1402980060074005801304a2016c00b8019004211ac2c685a7070600b4014802584da14c415f81ab120212b411c84bb09821d2c36587430c021824219834b038e18cc17e80248043016c1288003003a004c235800b0b1a005c00c85a706ad005e02d82df0006002c00b840b0026094400e858d0a7e0084014c4a30e6d00861d9818a802f000c009818b0986016c128801d0016163429f855b0d621ad4339866b11e2005c0ae81670052098c010402986460b7c17a822f0e95005e00e80030016163445c85428027094424f88510026012c02d849f101e1bf400e85310006002c2c6843309de13b427480170e9e0b441ab802d05be163427784e909da0d2c21985310032069413682bf115205543008609080e071c3198024802f0d2c0b385b7002e1172012c0490619005e1cc839b002e1992005c05b00160cac02f401f89860cdc05f81af003e292428f851b111e28aa00fc1af09861934324860b111a120c515400b8006007429f805b0022127c25182510a62007c3b886fd101e012c0058025003200cc42882df04ee0ea41a5874f1336104405d89891412190c2b7804509c2261a012c0bf057e25e4007c9270c9e182430385cb113a168c08381fb03ee00d40a081d106b605b420d800e8017128c24f801f0ee2012c4078003003a016c0c583df001600a400c83830e9e02fc15f802d08220d043e98785129a0d0c1d5862d0c02057410180610c320c8c25482f5120d007e12884a30006016c19b801f116e02fc3b186cf004a00a41c1873701ca00b2012c0bf08d60cdc0d784c3023e147c23f401f866e09442518003003a14fc02d80190316130c31d86770c660c0400f802185be1cda00fc04b06a60d2c16f874a803b016c00880090e6a127c435801d065607e419b84a304a21de4235804b116e00640c581a701aa216200ec00900b6127c43580110e6a000c42c8251094611ac3bc8a4d00d600640c582df059a1d5c016840b0a8a089a005c05b03160e0c47080188007002c001805b00220cac0fc801d003e008401281e504a202ec251876d0eba24d44db875e804b1ccc42b87770f9602ec49a8643038e1d7c1554021803e00ac00f801d00b6000c19581f90016004400481e504a2128c16980bb0ef21db4016854702c1007e00e805b00060cac0fc800b0022007c01080010e65008645b80250031007e005801d00b6000c19581f90022007c0f28251116e02ec23580190316069c0c881850f81007e008801e803b016c001832b03f20074010401f8192094200ec05b0006002c008801d03ca22dc00f401d80221ccc3aa88b7003900861288021005706343bb40218042016c001832b03f2002c008800903ca128c16987790eda1cdc01682df0a8e006405f81608043016c001832b03f2002c008802b03ca128c367876d0eba008400f402b865607e400887330e121f2c42b87550042007616f80188017127c001805b04a221a4173874f00760044396804b03d600244358531065607e442880bb07520d2c01282d3003200b415f826d0a8e04a43dd89bb129a03ac1f9840f07fa04ac300815d02ca078c01f85d503a20112001c0030016127c434400b8006128c005805b0022127c3968325067e0b8400c801b834a0c7a001c01b003a00ac01b805b09461db4128834b00720b4c154802d0e6e0d2c21982fd0a8e1b3c3b1853108d60cfc1708019017206bc136800304be11244b583b1075e1804304860b010a18640e38633082a00c40c3824109d20b1c1c5403981da061c32c85a905ce1cdc04c801e806f007425187768057007400884a30e25007600d805b002200743998251067e069c1708019000202ba012c2e11249007602d801d04a200640c581eb08ee006c00882cd005a009417082771036215c219834b05fa00ac4eb82d70232038440e88be80570d2c13b804b03d6036c35d81890392096c40686830c660d4c02483e4804b016c00e82510032004417080c8803b006c02d81ab116e017c128801d00520c7c012402986ae016a012c05b067e1d5200ec46b057e06ac02581eb033e0aa418f86cb0e861d2c219834b0006225c19d807b069611ac045826d0a8e240412f84bd04b9006e02d801100121cd443b849f094624bc4358779067e1d5c02581a705c2006415f81948023127c251801d005a004402d830300360024012886b10d20bec014899110a1009600e802d0022016c181801b0012009400c818b04a200ac42b877710ee020417d8028804b0074016801100b60c0c00d8009007200ac1ab803d0e1a207c3ab8025066e00da01ec2fb0b1a00a414a86b70d62182c32388a3127a1cda01cc857009e1dda015c4c30a8a009419b840313bd0076008805b0606006c00482d107060f6c0fc82cd003a0064435877910ee09540138756803b0a64166801904d625e400e8869147216340f6401d803a1ddc39b80278986003a00ec26b0572228c304889d019e0da2008c3db0036016c1288303001207e4008886b0ee221440e9834b03ea007400fc2e100310076004886b08660ae42f580a3144e1d3a008c05b03f20944181801b00120b8400c801d03560ae40088635019a040407080a9007900763b6877908660d2c03885eb12f20d5c39b401b8606)) (q (ReplayFast.packedGroup 6 0x64001873110aa00741a58433004a012c15f8003102e1c1414c808b0056018c277853f09da13a401f85c50c561aac0248089008a019c32986bf0122050c20b86df07ee237a01fc01d069610cc0e3867b0d720ca41eb89cf012100f600e800300c900be00e834b0116071c0cd896d005e0d82009c03d06ce0712002c01d00f60014009403d803a069414889270c0e220c0b481630b461ac40fb81c503a20d6a01dc1e107f21cc2019c7c912ee0782015c02300c5007e0f0801b0f5d001e0218006801b0034093401d848e001a006c477000f00ac0b9805b001a0cfc1ed804f013a0034003805b03fa006401281ab003e007415f84ad00c500ae006809d004a062c00c88b7001a062c00c80030142007a00ec01d06060274012802b011e0062015c05b001a07f200fc09f001b000c006802b003e009e195805c803f003402d804d00ae009c027800303c2007c0158217013a001c2c688e30d6e17ec26181a700aa1ac433985d90d561ae430c840b02ce177c1218151045602dc2c78221066100ae02d806b0019009e00680030065007e02f800c803b0cac0b9400d801a006400e802502e60f6c01d832a803b003400c83bb0006014c056400d80320094006801d02e60cac1ed809d0ab2010200ec019001a001c29f809d0986009402b805b005200b419b81770cde19e4339860b0d6209ec01f8561016a03141de83fb049e05c2006c05b001300d403140078012062c00c801d001a001c04e802503560c7a00ec04f003201440064013803a007c03b8099004e020a006c05b0062002604e8025034e003402d800700ae011c027806d0986004c01188550022102c0b380090d5a158c328866707321ac443c8673090a1a242ef87a106760f1c1a683270a1e23fa009c09d00da130c023804f00ae013401281a7007a016c0038075005600b42a280610816059c2b089490d561adc35886190bb217ec339815100aa177c3d0822b0a3602dc009859104120a1c08b82c30266052c02c85dd049d01b6006805b00d70b840314047801a011c001806987b6032a031c00310e50186006805f8022016a023c35f001900ae034807c801b001c00c8025001a00ac023805187b6014a015c02b0032003401280070077006c027402b8b56016c001800d004a006401e8007013a0f6c169802d04da00ac15c808d0f7e01ec04c809305aa014415783e7040205bc01d4053800604fc0b9402b84da0304304889d127a2122006c00700320094015800d008f010404e400d8056027400680068083000c3988873057e008c089400d80060f6c0b9887308060cdc2618023001900f601281eb010d009e03683e6803f01e400ec07b0216025c00f80728027088c09682c4801b158c4ef86b10a2a1a5a003c003000e016c00685ab0026024c0408099007a0c0c0db80030381004e195805b001a0b8418181e5147a027400c85ab007a0cfc009801d004d00f602d800d05c2006402d807b05ea003404e832b060607942e78063004f01bc3df401d80b60034170801901160b4c3da809d006a00b409a860111262474303888d0c12172c0e381af017216ac029842b000600f400e83b7074215ac19584b90b9e03d40138674807b01040f040278a7603b44b2806107a60f5c023834f0a360bdc3708480801b017c006401f81f201440f3827f05610076035807f0109003619580030196006400687770606255c04d400d807a006400f809d003a0034013876a801b130c00182bf109210440068854803b007c00c803d013a130c0d7801d05d500f600c801f00b6027401e8777109606ac0618857042a05aa01ec09d004a006400181ab01460afc01e82910c122274424841102bd028e00182eb014304fc027401f8656016c0088019013e027405080a30eee007c3b540a382e6006405088b701390286181804e813f00c402d406387e208a430780630ed5026e0f28732805f0524017407184fa01c404d82af01c2072401c407d80fa021204ec00310cd026e03882b0813301ec042409784ca0c8a04ac07b0645024e03d8012811f22dc027408d835e06a2044c34b06a5021e0018a44801705d400540138b0e004a042c5850025020e2c4801281030f04009407f856e004a03ec309002501ee187801280f313dc00940758546004a038c317002501b62aa801280d7154c00940698aae004a033c5c1061901162038044805f00bc07940398a6e00e2032c00703e5018629d833c8047000c011405f8006001a02bc0030e09014e1da8012809f000c398404d8006205a022c37906e6113a021c00305ce002c03681a2808302e40d28069024900fe20684c10ac100f605d80b90f4900ee293856a801b02fc1d4800d12b100e61a58318804f06bc013403380660eec0be80ca806f0b84065403585ce002a019c003042100c61ab800a80570aa4005402985a2002a012c00303c100861d487ba803b10440618344802f05e40054013800621d2008c2df0017000c3a94009834e130c0a640038022002c3948009003a10cc001858d09461c4c29f855900b6094424f872d08d6004c1ef83570e22070c37982670d5607bc35c822c802714fc359400980160044004832b0e4d0026005801109461c4c0048a670e52000c00e853f04a2004c1a583a90e3e1b1c19b846b00861f6c38c896d02c2100408e80950c8619bc20681ad0839) (q (ReplayFast.packedGroup 4 0xeec42a80390b8a18ac33286ab020602240a388790ac602dc25f800c80130004004800100d60074000800b0006004420580230a7e14c4027885502ce22e401f86648017000401e800980060f6c01b40078022000600083030656001c0008303009e002c00c8009004a003c009800106060cac4a982bf02e600741d4841113121eec32180710059002e0018854800300640048051004a004c00580090032018c19f801b0001001e00c80030e6205cc00380628017002400c80510032002c004401380120064028803c8017008c001802500761cc42e382bf002900260078019000600940048017006206940058303065600a404a873102e6092415f804b12e200aa004c003004a002440b87050032008c01881a500160a64014802d04da004c02783db02e62154201899f052a00bc3554013803a15140d282bf009608e4300888303361ac4009400b803a006400180250f9200cc0a988090c0209240258893009e242c005892c801f00640078051001e0c0c1ed800302e602ac004400f803a007c00c8003004a1cc43828817057e012c01081a5065605cc05f8007001e018a010c01900061cc401282bf067e018c01a8173017e00c4208838310aa00840164035803e0caa015c019137600b200fc04100061cc4015801f0069010619f802b807a) (ReplayFast.packedGroup 2 0x2d8001000a0c0a000c003000a026c0008009031e0b840018925000d0026002832a800700140008003004d0016000800b0012003400280b10012002c000800d000a1564034400d8002000c1708873003a000400580090022102c011802505c2000c13b807b056203844d581c903fa1cc406581670096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h56 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4081,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1002,Z2340,Z3563⟩,⟨(R u7 Z339 7),(R u121 Z1277 121),(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z567,Z1571,Z2888,Z3929⟩,⟨Z804,(R u101 Z1938 101),Z3257,(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1098 u30 30),Z2372,Z3596⟩,⟨(R u65 Z421 65),Z1363,(R u124 (R u116 Z2688 116) 124),Z3841⟩,⟨(R Z625 u5 5),(R u94 Z1635 94),(R (R u57 Z2929 57) u58 58),Z3947⟩,⟨Z871,Z2053,Z3334,Z4021⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4132 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u71 Z1171 71),Z2424,Z3689⟩,⟨Z457,(R Z1469 u30 30),Z2770,Z3884⟩,⟨(R u7 Z710 7),Z1755,(R u57 Z3110 57),(R Z3965 u32 32)⟩,⟨Z912,Z2135,Z3424,(R Z4042 u107 107)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4151,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1225,(R u108 Z2462 108),Z3754⟩,⟨Z493,(R u94 Z1539 94),Z2799,Z3908⟩,⟨Z762,(R u101 Z1889 101),(R (R Z3183 u30 30) u58 58),(R Z3984 u32 32)⟩,⟨Z948,Z2276,Z3472,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,Z2344,Z3569⟩,⟨(R u71 Z361 71),(R (R Z1310 u30 30) u58 58),(R Z2592 u122 122),Z3816⟩,⟨(R Z571 u44 44),Z1583,(R u116 Z2898 116),Z3935⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨Z87,(R Z4117 u107 107),Z87,Z87⟩,(R u94 Z1111 94),Z2381,Z3635⟩,⟨Z440,Z1378,(R u37 Z2710 37),Z3868⟩,⟨Z654,(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),(R Z3952 u107 107)⟩,⟨Z878,(R u57 Z2067 57),Z3339,Z4027⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4136 u56 56),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1182,Z2438,Z3712⟩,⟨Z473,(R u94 Z1477 94),(R Z2776 u56 56),Z3896⟩,⟨(R u7 Z723 7),(R Z1762 u100 100),(R u57 Z3124 57),Z3971⟩,⟨Z917,(R (R Z2143 u44 44) u58 58),Z3436,(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4156,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R Z2485 u128 128),Z3761⟩,⟨Z499,(R u94 Z1543 94),Z2817,Z3914⟩,⟨Z776,(R u101 Z1896 101),(R u94 Z3204 94),Z3989⟩,⟨Z968,(R u101 Z2304 101),Z3486,(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2348,Z3575⟩,⟨(R u71 Z370 71),(R (R Z1314 u30 30) u58 58),(R Z2618 u52 52),Z3824⟩,⟨(R u108 Z579 108),Z1588,(R u57 Z2921 57),Z3939⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1988 71) 101),Z3321,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,Z2386,Z3656⟩,⟨Z446,(R (R Z1390 u92 92) u123 123),Z2722,Z3876⟩,⟨(R Z675 u30 30),Z1712,(R u57 Z3010 57),(R Z3956 u56 56)⟩,⟨Z883,(R u57 Z2080 57),Z3382,Z4032⟩⟩,⟨⟨⟨Z184,(R Z4141 u107 107),Z184,Z184⟩,Z1210,Z2445,Z3718⟩,⟨Z479,(R u94 Z1529 94),Z2788,Z3900⟩,⟨(R u71 Z740 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3138 121),Z3975⟩,⟨Z924,(R Z2191 u44 44),Z3446,Z4051⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),(R u57 Z2499 57),Z3776⟩,⟨Z509,(R u94 Z1549 94),(R Z2830 u56 56),Z3921⟩,⟨Z790,Z1905,Z3220,Z3993⟩,⟨Z976,Z2325,Z3508,(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4096 u56 56),Z35,Z35⟩,(R Z1075 u69 69),Z2361,Z3589⟩,⟨(R u1 Z398 1),Z1341,(R u124 (R u116 Z2675 116) 124),Z3835⟩,⟨Z605,Z1597,(R u57 Z2925 57),Z3943⟩,⟨Z864,(R u36 Z2022 36),Z3327,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4125 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1146 7),Z2395,Z3665⟩,⟨Z452,Z1396,Z2753,Z3880⟩,⟨(R u94 Z695 94),(R u36 Z1727 36),(R u57 Z3014 57),Z3961⟩,⟨Z902,(R Z2112 u107 107),Z3388,Z4036⟩⟩,⟨⟨⟨Z267,(R Z4146 u107 107),Z267,Z267⟩,Z1221,(R Z2457 u44 44),Z3724⟩,⟨Z486,(R u94 Z1534 94),Z2794,Z3904⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),Z3158,Z3980⟩,⟨Z938,(R u124 (R u108 Z2261 108) 124),Z3458,Z4056⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1270 121),Z2548,Z3783⟩,⟨Z525,Z1565,Z2843,Z3925⟩,⟨Z800,(R u37 Z1911 37),Z3237,Z3998⟩,⟨(R Z995 u52 52),Z2333,Z3531,(R Z4074 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u116 Z1003 116),Z2341,Z3564⟩,⟨(R u7 Z341 7),Z1282,(R Z2566 u58 58),Z3791⟩,⟨(R Z568 u44 44),Z1572,(R u116 Z2891 116),Z3930⟩,⟨Z806,(R u101 Z1939 101),(R (R Z3258 u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1101 u30 30),Z2374,Z3610⟩,⟨(R u65 Z424 65),Z1364,(R u124 (R u116 Z2691 116) 124),Z3854⟩,⟨(R Z646 u69 69),(R (R Z1657 u92 92) u128 128),(R u121 Z2939 121),Z3949⟩,⟨Z873,Z2057,Z3335,Z4024⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4133,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u71 Z1172 71),(R Z2430 u107 107),Z3707⟩,⟨Z459,(R Z1470 u30 30),Z2771,Z3885⟩,⟨(R u7 Z713 7),Z1758,(R u57 Z3111 57),Z3966⟩,⟨Z913,(R (R Z2138 u44 44) u58 58),Z3425,Z4043⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1226,Z2463,Z3756⟩,⟨Z494,(R u94 Z1540 94),Z2802,(R Z3909 u32 32)⟩,⟨Z765,(R u101 Z1891 101),(R (R Z3184 u30 30) u58 58),Z3985⟩,⟨Z952,(R u37 Z2285 37),Z3477,(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,Z2345,Z3570⟩,⟨(R u71 Z363 71),(R (R Z1311 u30 30) u58 58),Z2594,Z3820⟩,⟨(R Z572 u44 44),Z1584,(R Z2909 u128 128),Z3936⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),(R Z3263 u123 123),(R Z4009 u107 107)⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u94 Z1113 94),Z2382,Z3652⟩,⟨Z441,Z1379,(R u37 Z2714 37),Z3873⟩,⟨Z656,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z3953⟩,⟨Z879,(R u57 Z2070 57),Z3341,Z4028⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4138,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1183,Z2439,Z3713⟩,⟨Z476,Z1499,Z2781,Z3897⟩,⟨(R u7 Z725 7),(R u36 Z1773 36),(R u121 Z3132 121),(R Z3972 u107 107)⟩,⟨Z919,(R u108 Z2147 108),Z3437,Z4048⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4157,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),(R u57 Z2490 57),Z3762⟩,⟨Z500,(R u94 Z1544 94),Z2819,Z3917⟩,⟨(R Z779 u32 32),(R u101 Z1898 101),(R (R Z3205 u122 122) u128 128),Z3990⟩,⟨Z970,(R u101 Z2313 101),Z3500,(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z2349,Z3577⟩,⟨Z386,(R u94 Z1320 94),(R Z2619 u52 52),Z3825⟩,⟨(R u108 Z581 108),Z1589,(R u57 Z2922 57),Z3940⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1999 71) 101),Z3322,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4122,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2388,Z3658⟩,⟨Z447,(R (R Z1391 u92 92) u123 123),(R u101 Z2729 101),Z3877⟩,⟨(R Z676 u30 30),(R u36 Z1723 36),(R u57 Z3011 57),Z3958⟩,⟨Z884,(R u121 Z2096 121),Z3384,Z4033⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4142 u107 107),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1213,Z2451,Z3719⟩,⟨Z481,(R u94 Z1530 94),Z2790,Z3901⟩,⟨(R u71 Z742 71),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3142 121),(R Z3976 u56 56)⟩,⟨Z926,(R Z2193 u44 44),Z3449,Z4052⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4163 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),(R u57 Z2503 57),Z3778⟩,⟨Z514,(R u94 Z1551 94),Z2834,Z3922⟩,⟨Z794,(R u37 Z1906 37),Z3232,Z3994⟩,⟨Z978,Z2329,Z3509,(R (R Z4071 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2365,Z3591⟩,⟨Z410,Z1346,(R u124 (R u116 Z2678 116) 124),Z3837⟩,⟨Z609,Z1598,(R u57 Z2926 57),Z3944⟩,⟨Z865,(R u36 Z2029 36),Z3328,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4128,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),Z2404,Z3666⟩,⟨Z453,Z1397,Z2758,Z3881⟩,⟨(R u94 Z697 94),(R u36 Z1728 36),(R u57 Z3015 57),Z3962⟩,⟨Z904,Z2117,Z3390,Z4037⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4147,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1222,(R Z2458 u44 44),Z3733⟩,⟨Z487,(R u94 Z1536 94),Z2795,Z3905⟩,⟨(R u71 Z751 71),(R u37 Z1879 37),(R Z3179 u58 58),Z3981⟩,⟨Z940,(R u124 (R u108 Z2265 108) 124),Z3463,(R Z4057 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1271 121),Z2560,Z3784⟩,⟨(R Z541 u107 107),Z1566,Z2850,Z3926⟩,⟨Z801,(R u37 Z1913 37),Z3251,Z3999⟩,⟨(R Z996 u52 52),Z2335,Z3534,(R (R Z4075 u32 32) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1017 u92 92),Z2342,Z3566⟩,⟨(R u7 Z342 7),Z1288,(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨(R Z569 u44 44),(R Z1574 u32 32),(R u116 Z2892 116),(R Z3931 u56 56)⟩,⟨Z807,(R u101 Z1941 101),(R (R Z3259 u123 123) u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1102 u30 30),Z2377,Z3613⟩,⟨(R u65 Z427 65),Z1365,(R u116 (R Z2696 u100 100) 116),Z3861⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),Z3950⟩,⟨Z875,(R Z2059 u100 100),Z3337,Z4025⟩⟩,⟨⟨⟨Z158,Z4134,Z158,Z158⟩,(R u71 Z1174 71),Z2435,Z3708⟩,⟨Z460,(R Z1472 u30 30),Z2772,Z3886⟩,⟨(R u7 Z716 7),(R Z1759 u100 100),(R u57 Z3112 57),Z3967⟩,⟨Z914,(R (R Z2140 u44 44) u58 58),Z3432,Z4044⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4153,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1228,(R u108 Z2468 108),Z3758⟩,⟨Z496,(R u94 Z1541 94),Z2804,(R Z3910 u32 32)⟩,⟨Z769,(R u101 Z1892 101),(R u94 Z3193 94),Z3986⟩,⟨Z961,(R u37 Z2291 37),Z3479,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2346,Z3572⟩,⟨(R u71 Z364 71),(R Z1312 u58 58),(R Z2615 u52 52),Z3822⟩,⟨(R u108 Z576 108),Z1585,(R u57 Z2919 57),Z3937⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),Z3267,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1119 94),Z2383,Z3653⟩,⟨Z443,Z1384,(R u37 Z2716 37),Z3874⟩,⟨Z657,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z3954⟩,⟨Z880,(R u57 Z2074 57),Z3357,Z4029⟩⟩,⟨⟨⟨Z162,Z4139,Z162,Z162⟩,Z1194,Z2443,Z3715⟩,⟨Z477,(R u94 Z1527 94),Z2783,Z3898⟩,⟨Z728,(R u36 Z1819 36),(R u121 Z3136 121),Z3973⟩,⟨Z921,Z2150,Z3439,Z4049⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4158 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1242 57),(R u57 Z2493 57),Z3763⟩,⟨Z503,(R u94 Z1545 94),Z2824,Z3919⟩,⟨(R Z782 u32 32),(R u101 Z1901 101),Z3211,(R Z3991 u107 107)⟩,⟨Z972,(R u101 Z2316 101),Z3501,(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),Z2358,Z3578⟩,⟨(R u1 Z389 1),(R u94 Z1331 94),(R u116 Z2627 116),Z3830⟩,⟨(R Z593 u92 92),Z1590,(R u57 Z2923 57),Z3941⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z2000 71) 101),Z3323,Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),Z2389,Z3660⟩,⟨Z450,(R (R Z1392 u92 92) u123 123),(R u101 Z2740 101),Z3878⟩,⟨(R Z678 u30 30),(R u36 Z1724 36),(R u57 Z3012 57),Z3959⟩,⟨Z892,(R u121 Z2100 121),Z3385,Z4034⟩⟩,⟨⟨⟨Z261,(R (R Z4143 u56 56) u107 107),Z261,Z261⟩,Z1217,Z2455,Z3721⟩,⟨Z484,(R u94 Z1531 94),Z2792,Z3902⟩,⟨(R u71 Z745 71),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3143 121),Z3978⟩,⟨Z932,(R Z2194 u44 44),Z3452,Z4054⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4164 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1254 57),Z2537,Z3780⟩,⟨Z519,Z1553,Z2837,(R Z3923 u107 107)⟩,⟨Z796,(R u37 Z1908 37),Z3233,(R Z3995 u56 56)⟩,⟨(R Z992 u52 52),Z2330,Z3512,(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1079,Z2367,Z3593⟩,⟨(R u65 Z415 65),Z1349,(R u124 (R u116 Z2682 116) 124),Z3839⟩,⟨Z618,Z1603,(R u57 Z2927 57),(R Z3945 u32 32)⟩,⟨Z866,(R Z2035 u56 56),Z3331,(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R u71 Z1161 71),Z2411,Z3668⟩,⟨Z454,Z1402,Z2760,Z3882⟩,⟨Z700,Z1732,Z3105,Z3963⟩,⟨Z906,Z2124,Z3408,Z4040⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,Z1223,(R Z2460 u44 44),Z3735⟩,⟨Z490,(R u94 Z1537 94),Z2796,Z3906⟩,⟨Z758,(R u37 Z1880 37),(R (R Z3180 u30 30) u58 58),Z3982⟩,⟨Z943,(R u124 (R u108 Z2268 108) 124),Z3464,Z4058⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1274 121),(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨(R Z545 u107 107),Z1568,Z2855,Z3927⟩,⟨Z802,(R u101 Z1933 101),Z3252,Z4000⟩,⟨Z999,Z2336,Z3550,(R Z4077 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4087 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2343,Z3568⟩,⟨(R u7 Z343 7),(R Z1309 u30 30),(R u116 Z2570 116),Z3803⟩,⟨(R Z570 u44 44),Z1580,(R u116 Z2897 116),(R Z3932 u56 56)⟩,⟨Z810,Z1957,(R (R Z3260 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 Z1107 94),Z2378,Z3620⟩,⟨(R u65 Z428 65),Z1367,(R u37 Z2703 37),Z3866⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),Z3951⟩,⟨Z877,Z2064,Z3338,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4135,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u71 Z1175 71),Z2437,Z3710⟩,⟨Z467,Z1473,Z2773,Z3895⟩,⟨(R u7 Z722 7),(R Z1761 u100 100),(R u57 Z3118 57),Z3970⟩,⟨Z916,(R (R Z2141 u44 44) u58 58),Z3433,Z4045⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4154 u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1231,Z2470,Z3759⟩,⟨Z497,(R u94 Z1542 94),Z2806,Z3913⟩,⟨Z771,(R u101 Z1895 101),(R u94 Z3194 94),Z3988⟩,⟨Z966,Z2299,Z3483,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,Z2347,Z3574⟩,⟨(R u71 Z367 71),(R (R Z1313 u30 30) u58 58),(R Z2616 u52 52),Z3823⟩,⟨Z577,Z1586,(R u57 Z2920 57),Z3938⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),Z3319,Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1120 94),Z2385,Z3654⟩,⟨Z444,(R (R Z1389 u92 92) u123 123),(R u37 Z2719 37),Z3875⟩,⟨Z667,(R u101 (R u65 Z1704 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3955⟩,⟨Z882,(R u57 Z2076 57),Z3375,(R Z4030 u56 56)⟩⟩,⟨⟨⟨Z178,(R Z4140 u107 107),Z178,Z178⟩,(R (R Z1206 u32 32) u56 56),Z2444,Z3716⟩,⟨Z478,(R u94 Z1528 94),Z2784,Z3899⟩,⟨(R u71 Z736 71),(R u36 Z1822 36),(R u121 Z3137 121),Z3974⟩,⟨Z922,(R Z2168 u122 122),Z3443,(R Z4050 u32 32)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4160,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),(R u57 Z2497 57),Z3775⟩,⟨Z506,(R u94 Z1546 94),(R Z2829 u56 56),Z3920⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z3219,Z3992⟩,⟨Z973,(R u101 Z2317 101),Z3505,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4095 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1073 u69 69),Z2359,Z3579⟩,⟨(R u1 Z392 1),(R (R Z1338 u92 92) u122 122),(R Z2646 u123 123),Z3833⟩,⟨Z602,Z1592,(R u57 Z2924 57),Z3942⟩,⟨Z859,Z2011,Z3324,Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),Z2392,Z3663⟩,⟨Z451,(R Z1393 u123 123),(R u101 Z2742 101),Z3879⟩,⟨(R u94 Z694 94),(R u36 Z1726 36),(R u57 Z3013 57),Z3960⟩,⟨Z894,(R u121 Z2109 121),Z3386,(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z264,(R Z4145 u107 107),Z264,Z264⟩,Z1219,(R Z2456 u44 44),Z3722⟩,⟨Z485,(R u94 Z1533 94),Z2793,Z3903⟩,⟨(R u71 Z748 71),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3144 121),Z3979⟩,⟨Z935,(R Z2195 u44 44),Z3456,Z4055⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4167,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1265 121),Z2541,Z3782⟩,⟨Z522,Z1564,Z2841,(R Z3924 u107 107)⟩,⟨Z798,(R u37 Z1910 37),Z3234,Z3997⟩,⟨(R Z994 u52 52),Z2332,Z3524,(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4101,Z61,Z61⟩,Z1080,Z2369,Z3594⟩,⟨(R u65 Z418 65),Z1355,(R u124 (R u116 Z2684 116) 124),Z3840⟩,⟨(R Z621 u5 5),(R u94 Z1634 94),(R u57 Z2928 57),Z3946⟩,⟨Z868,Z2051,Z3333,Z4020⟩⟩,⟨⟨⟨Z155,Z4131,Z155,Z155⟩,(R u71 Z1165 71),Z2418,Z3670⟩,⟨Z456,Z1408,Z2762,Z3883⟩,⟨Z705,Z1737,(R u57 Z3106 57),Z3964⟩,⟨Z911,Z2126,Z3410,Z4041⟩⟩,⟨⟨⟨Z289,(R Z4149 u56 56),Z289,Z289⟩,Z1224,(R Z2461 u44 44),Z3737⟩,⟨Z491,(R u94 Z1538 94),Z2797,Z3907⟩,⟨Z759,(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u30 30) u58 58),Z3983⟩,⟨Z945,(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3469,Z4059⟩⟩,⟨⟨Z334,(R u121 Z1276 121),(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨Z546,Z1569,(R u116 Z2886 116),Z3928⟩,⟨Z803,(R u101 Z1937 101),Z3253,Z4001⟩,⟨(R u116 Z1000 116),Z2339,Z3551,(R Z4078 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
