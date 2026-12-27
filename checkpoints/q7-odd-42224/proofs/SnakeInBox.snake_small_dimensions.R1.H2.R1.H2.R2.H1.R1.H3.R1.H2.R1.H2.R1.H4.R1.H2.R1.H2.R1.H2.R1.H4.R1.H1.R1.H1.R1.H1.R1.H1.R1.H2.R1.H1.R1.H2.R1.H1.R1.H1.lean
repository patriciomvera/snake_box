import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 15637815461) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 5436088337) (lf 17046683715) (lf 5436088337) (lf 5436088337)) (lf 1369121227842879504) (lf 52232641372183) (lf 17114783975)) (node (lf 119307817394327) (lf 1126004373065261210) (lf 1135030266232520860) (lf 3260675)) (node (lf 14966579355) (lf 869299194305118384) (lf 59930430971941) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 126455380754476) (lf 40133852209157) (lf 40133852209157)) (lf 12550774955) (lf 15906611405) (lf 1957999)) (node (node (lf 5570207763) (lf 15301640271) (lf 5570207763) (lf 5570207763)) (lf 1581233) (lf 123159866687688) (lf 17114833147)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 123710025195679) (lf 3326223)) (node (lf 35736342700049) (lf 55531042021381) (lf 495453140528414790) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (lf 103915460059277) (lf 12396576851988690042896) (lf 16040960209)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163456660) (lf 16846151899) (lf 139105067180221)) (node (lf 414348759850450956) (lf 69823216705583) (lf 53332622934048) (lf 3277089)) (node (lf 123708011454621) (lf 126458200178887) (lf 7047258185) (lf 14362001415))) (node (node (node (lf 1302673) (lf 12885590080) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 6107619411) (lf 679987)) (node (lf 10256777031044682629126) (lf 12953526425) (lf 68725718556749) (lf 69827176546366)) (node (lf 2214846491) (lf 140200551866543) (lf 1013431976446263456) (lf 3211583)) (node (lf 55528357404677) (lf 8560262142083443769480) (lf 8255299691) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 127555698294948) (lf 5436448781) (lf 139104127639781)) (node (node (lf 10805715085) (lf 117661166649416) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 51682885550102) (lf 2023655)) (node (lf 101715094446217) (lf 106115557187757) (lf 53332690034775) (lf 3350935)) (node (lf 1318945) (lf 869298094524989600) (lf 486445941139456036) (lf 3195229))) (node (node (node (lf 10268844169) (lf 105565196386356) (lf 10268844169) (lf 10268844169)) (lf 15772115115) (lf 1695823) (lf 13503584176538449985582)) (node (node (lf 3025491222364862709779) (lf 16912449615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 6376104027) (lf 17114816747)) (node (lf 120409073885339) (lf 139100905971885) (lf 140202699612375) (lf 3277077)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 495452590436827174) (lf 3219847))) (node (node (node (lf 112160656195725) (lf 13893058618) (lf 112160656195725) (lf 112160656195725)) (lf 103915460010125) (lf 15101206733) (lf 15906513073)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319459988) (lf 53332555817045) (lf 139104664395965)) (node (lf 86322065875085) (lf 12953575611) (lf 123710025212121) (lf 3227943)) (node (lf 123708011454609) (lf 57729259986953) (lf 15638257865) (lf 16912449543))) (node (node (node (lf 1695903) (lf 126456722931776) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 14698602707) (lf 2007267)) (node (lf 117658348617879) (lf 12416622745) (lf 105180088500219139439820828) (lf 140203773386943)) (node (lf 2080595991) (lf 9371810785588751483038) (lf 7181475939) (lf 3178821)) (node (lf 1417381) (lf 745551) (lf 16846266603) (lf 138548666662936)))) (node (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (lf 1044936280432214152) (lf 3984911095072614285324) (lf 15906676909)) (node (node (lf 14026940553) (lf 138551887888456) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 9076798002144061571222) (lf 8389615723)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 69825498701855) (lf 3326217)) (node (lf 35736342749209) (lf 811075) (lf 130307497435301) (lf 3244383))) (node (node (node (lf 109961364504713) (lf 13893009460) (lf 109961364504713) (lf 109961364504713)) (lf 26941055082509) (lf 909391) (lf 17114718439)) (node (node (lf 46730922074131) (lf 14362001492) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 6376087635) (lf 16846119099)) (node (lf 1286173) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3326231)) (node (lf 106113677910169) (lf 1630279) (lf 1071984270166999238) (lf 12080021511))) (node (node (node (lf 253969) (lf 125356808634426) (lf 253969) (lf 253969)) (lf 8707655931444491223180) (lf 123709085524113) (lf 130857723101360)) (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (lf 135252682408086) (lf 51133398294557) (lf 1139548161054572732)) (node (lf 121506572181645) (lf 12953575599) (lf 123710025179297) (lf 3309867)) (node (lf 8265006124671490523280) (lf 468418346611163144) (lf 1908965) (lf 98966247473176))) (node (node (node (lf 1140957193) (lf 647235) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 46734814781461) (lf 2023635)) (node (lf 144128933447761928) (lf 549473243359494186) (lf 123709890977949) (lf 1148555359906676926)) (node (lf 6375596055) (lf 4362584112) (lf 1876195) (lf 3227975)) (node (lf 15369347237) (lf 12175328519692063703106) (lf 1941613) (lf 102265050841116)))) (node (node (node (node (lf 188423) (lf 11543412780) (lf 188423) (lf 188423)) (lf 1342130966160048171) (lf 14027432077) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 123709622509769) (lf 8523833435)) (node (lf 1269787) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 53328528777241) (lf 55531042054213) (lf 9003056068993060733092) (lf 3178861))) (node (node (node (lf 42334217805837) (lf 125356405981236) (lf 42334217805837) (lf 42334217805837)) (lf 486415151055323172) (lf 1958095) (lf 140203773485231)) (node (node (lf 15944596496389) (lf 16912449620) (lf 15944596496389) (lf 15944596496389)) (lf 29140413874196) (lf 14832853203) (lf 8389607532)) (node (lf 144131132739452940) (lf 35738356244511) (lf 53332690051153) (lf 3326235)) (node (lf 106113677893785) (lf 98531217821735768159698950) (lf 1908841) (lf 13422362631))) (node (node (node (lf 385055) (lf 12885450816) (lf 385055) (lf 385055)) (lf 1433647) (lf 1728595) (lf 1007699)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 12953526453) (lf 53332555767837) (lf 2089087)) (node (lf 8117414157133615939724) (lf 140200686117023) (lf 1013431976714764496) (lf 3260721)) (node (lf 15167996068) (lf 8560262142083443769540) (lf 7449976939) (lf 109961363914776))) (node (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 1071961176731410602) (lf 46734747664404) (lf 16980549861)) (node (lf 17593863929864) (lf 105016045559979) (lf 139103322218653) (lf 3187075)) (node (lf 12819112095) (lf 106115691421873) (lf 59930430972003) (lf 3244363)) (node (lf 15369412773) (lf 1794255) (lf 68726792429645) (lf 10469629980))))) (node (node (node (node (node (lf 1161964988953313284) (lf 125354795368476) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 15637880997) (lf 5436448837) (lf 15906726117)) (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 51682885648454) (lf 17114783959)) (node (lf 119307280507017) (lf 1126003273486385306) (lf 1135028616763637916) (lf 3285391)) (node (lf 12819095703) (lf 869299194305118368) (lf 57731139018789) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 138550008840236) (lf 40133852274697) (lf 40133852274697)) (lf 15772000427) (lf 14832738445) (lf 69826438324327)) (node (node (lf 1812127763) (lf 15302516836) (lf 1812127763) (lf 1812127763)) (lf 1450129) (lf 119311374549144) (lf 16980599019)) (node (lf 10404369013426501148690) (lf 139101174472877) (lf 140202833862871) (lf 3178773)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 495453140528414758) (lf 3342703))) (node (node (node (lf 112711552868493) (lf 12482797626) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884139) (lf 12396644407632502292496) (lf 16040960177)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 1098981675520925860) (lf 14967070875) (lf 139105067049149)) (node (lf 88521223397517) (lf 69823216705567) (lf 436900847076114464) (lf 3178789)) (node (lf 106113677861009) (lf 1646665) (lf 15638257893) (lf 15033171975))) (node (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 5839151123) (lf 67076786634802)) (node (lf 10671562903) (lf 1515673) (lf 51132995575837) (lf 69827176415294)) (node (lf 2214846487) (lf 140200551866527) (lf 1013430876934635680) (lf 3244351)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 7449960491) (lf 123155503644696)))) (node (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (lf 127555161325704) (lf 6241755205) (lf 139104127639725)) (node (node (lf 14026940557) (lf 123158724870216) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 122610110881943) (lf 2023639)) (node (lf 101715631349897) (lf 106115557187741) (lf 69825498701915) (lf 3178761)) (node (lf 18144022470681) (lf 565315) (lf 468429893160960036) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 12080144436) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 663631) (lf 16040943847)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 6241869907) (lf 17114816731)) (node (lf 102265185861787) (lf 139100905971869) (lf 122610245099679) (lf 3211543)) (node (lf 88521357631641) (lf 13691846853) (lf 131407143526599) (lf 10200743943))) (node (node (node (lf 112161729937549) (lf 12482936890) (lf 112161729937549) (lf 112161729937549)) (lf 130304812884109) (lf 123709085556881) (lf 130857723298000)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 16577454231) (lf 68725987057755) (lf 139104127525053)) (node (lf 103914654638229) (lf 106115691405487) (lf 123710025212113) (lf 3260711)) (node (lf 7084274890716363292816) (lf 44535120437257) (lf 1908967) (lf 17046683655))) (node (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 14631485651) (lf 2007251)) (node (lf 1253401) (lf 12953526425) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (lf 4228112411) (lf 1581121) (lf 7181492323) (lf 3227973)) (node (lf 1482917) (lf 876623) (lf 15906726059) (lf 139648178307096)))) (node (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 14027432133) (lf 16980484301)) (node (node (lf 11879587985) (lf 139651399532616) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 69825364451415) (lf 3178765)) (node (lf 53330676293663) (lf 1613893) (lf 9003074085041039229124) (lf 3277151))) (node (node (node (lf 1155085) (lf 12080283700) (lf 1155085) (lf 1155085)) (lf 59926672416805) (lf 1712335) (lf 16040911023)) (node (node (lf 29139004465171) (lf 15033172052) (lf 29139004465171) (lf 29139004465171)) (lf 3557179428) (lf 8255168603) (lf 2072701)) (node (lf 18143888236565) (lf 9298010295745849426076) (lf 9371954918371161129118) (lf 3195163)) (node (lf 123705863954585) (lf 56630687899719) (lf 1108013067185963206) (lf 12482723847))) (node (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 14027399313) (lf 130857454665904)) (node (node (lf 10470228117) (lf 139653278580836) (lf 10470228117) (lf 10470228117)) (lf 16510288022) (lf 68725718605853) (lf 1139548160517701820)) (node (lf 121508719730829) (lf 12953575583) (lf 123709890961617) (lf 3326251)) (node (lf 1400997) (lf 468418346611146760) (lf 15638241481) (lf 102264782405656))) (node (node (node (lf 2214731789) (lf 1695811) (lf 2214731789) (lf 2214731789)) (lf 12819226795) (lf 51132995510293) (lf 2056419)) (node (lf 17593863946260) (lf 549473243359494170) (lf 139103053766813) (lf 1148553160883421374)) (node (lf 6375858207) (lf 4362584096) (lf 15772475619) (lf 3342663)) (node (lf 15369412773) (lf 1695949) (lf 68726792478821) (lf 105563585773596)))) (node (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 1342130966965370923) (lf 14832738501) (lf 139104127590573)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 123709622509721) (lf 8523833403)) (node (lf 32437673631771) (lf 106115557138605) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 35736342732817) (lf 46734143692805) (lf 9003074083391570215076) (lf 3211631))) (node (node (node (lf 9887797112474236461060) (lf 126455917625396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055323148) (lf 1712209) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 17046683732) (lf 29139004497941) (lf 29139004497941)) (lf 3557064724) (lf 16846135515) (lf 8389607516)) (node (lf 3394345040695296950284) (lf 69823350956091) (lf 53332690051105) (lf 3178785)) (node (lf 123705863938201) (lf 127008023060679) (lf 7047274597) (lf 647175))) (node (node (node (lf 647199) (lf 109964048269376) (lf 647199) (lf 647199)) (lf 3288719403) (lf 5839167571) (lf 1007667)) (node (lf 47830433718291) (lf 1515701) (lf 68725987057741) (lf 69827243663455)) (node (lf 8117414155484147122316) (lf 12819325103) (lf 8302034753247350751392) (lf 3309873)) (node (lf 1351717) (lf 7969930299079227113608) (lf 7315742819) (lf 10201194520))) (node (node (node (lf 3288473609) (lf 15301640259) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 50583239688212) (lf 16980549813)) (node (lf 84122774184073) (lf 105015911211163) (lf 139103053652125) (lf 3195139)) (node (lf 14966595743) (lf 106115691421857) (lf 59930162520133) (lf 3260747)) (node (lf 125906229502117) (lf 1925327) (lf 68726792429613) (lf 13892812828))))) (node (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 15637880969) (lf 6241787981) (lf 16980484331)) (node (node (lf 2951695242168969035784) (lf 13893173320) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1369129474381430800) (lf 51682885648406) (lf 2089207)) (node (lf 88520954912905) (lf 1126004372998013082) (lf 1135030266232406172) (lf 3293443)) (node (lf 14966579351) (lf 869299194305052832) (lf 59930162274341) (lf 3293523))) (node (node (node (lf 9739988966106397196292) (lf 139649520484396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 15906480269) (lf 69826438291503)) (node (node (lf 3422740499) (lf 15435874383) (lf 3422740499) (lf 3422740499)) (lf 12953460881) (lf 123159866572952) (lf 16980599003)) (node (lf 102815008792731) (lf 139101174472861) (lf 123710025162911) (lf 3195157)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 468430992672604198) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 123709085556937) (lf 16040927409)) (node (node (lf 29139004465157) (lf 139652339056726) (lf 29139004465157) (lf 29139004465157)) (lf 1098981675520925844) (lf 9224371956933029675162) (lf 139104664527069)) (node (lf 103914654638235) (lf 11732417495893935505438) (lf 53332622835744) (lf 3309861)) (node (lf 123705863905425) (lf 44535120453701) (lf 128108608659657) (lf 15301640199))) (node (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 6107586579) (lf 2023669)) (node (lf 14429659287) (lf 12953526453) (lf 68725718556701) (lf 69826371108926)) (node (lf 4228128799) (lf 17114325167) (lf 1859683) (lf 3277119)) (node (lf 1315079681447600132) (lf 647245) (lf 4501501009324950700074) (lf 125354526933016)))) (node (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (lf 127555698196616) (lf 7315497029) (lf 16980484325)) (node (node (lf 10805715081) (lf 125357748158536) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 9076798002144061571270) (lf 2056315)) (node (lf 119309428072601) (lf 139101174472891) (lf 69825498701911) (lf 3211529)) (node (lf 35736342749213) (lf 581699) (lf 486445941139210276) (lf 3277149))) (node (node (node (lf 13490069641) (lf 109963242962996) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 647239) (lf 17114718443)) (node (node (lf 15944596496403) (lf 17046683727) (lf 15944596496403) (lf 15944596496403)) (lf 1378133375302656018) (lf 8255152219) (lf 17114816699)) (node (lf 119857371906203) (lf 139100905906333) (lf 140202699612319) (lf 3227927)) (node (lf 106113677910173) (lf 15302459589) (lf 9076870068535266394310) (lf 10469212167))) (node (node (node (lf 112161730035853) (lf 117660227125306) (lf 112161730035853) (lf 112161730035853)) (lf 6936768500368374268044) (lf 14027432081) (lf 130857723297968)) (node (node (lf 83417800140907063963435012) (lf 139653010145376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12752191638) (lf 53332555816989) (lf 1139548161054703836)) (node (lf 121506840682645) (lf 106115691405471) (lf 123710025212065) (lf 3309863)) (node (lf 8265006124671624773784) (lf 468418346611163204) (lf 15638257865) (lf 85772107743256))) (node (node (node (lf 113261375897744) (lf 139650862661696) (lf 113261375897744) (lf 113261375897744)) (lf 11879702699) (lf 51132995625029) (lf 2056439)) (node (lf 18143619768341) (lf 1531963) (lf 105181121517887267174711324) (lf 1148555360443678910)) (node (lf 6375596059) (lf 35738356162593) (lf 15504023779) (lf 3342661)) (node (lf 1876133) (lf 745539) (lf 16040943787) (lf 94568469331996)))) (node (node (node (node (lf 2508919334607006007301) (lf 11543371820) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 32438747504683) (lf 14832771277) (lf 16980484269)) (node (node (lf 14027071633) (lf 688207) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 69825364418591) (lf 3326221)) (node (lf 18143888220177) (lf 46734412161093) (lf 9003074085041039229092) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416781) (lf 1695943) (lf 17114718383)) (node (node (lf 46731190509587) (lf 15301640276) (lf 46731190509587) (lf 46731190509587)) (lf 3557179412) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 51129237069845) (lf 1564735) (lf 9371950412022486253726) (lf 3244315)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 1108016365787996358) (lf 12885426183))) (node (node (node (lf 253959) (lf 138550948364346) (lf 253959) (lf 253959)) (lf 8707709974640019669132) (lf 15101206673) (lf 129757943038128)) (node (node (lf 12080840853) (lf 138553901154406) (lf 12080840853) (lf 12080840853)) (lf 135252682408086) (lf 53332555767885) (lf 9335178535360133824700)) (node (lf 6936696433977169445004) (lf 17114341567) (lf 123709890896033) (lf 3178801)) (node (lf 1859749) (lf 114912455614661) (lf 1908937) (lf 105563317338136))) (node (node (node (lf 3288473613) (lf 688195) (lf 3288473613) (lf 3288473613)) (lf 16040452267) (lf 50583239802948) (lf 2056403)) (node (lf 13745371906056) (lf 549473243359428634) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 10805829787) (lf 35738289045536) (lf 1892579) (lf 3162443)) (node (lf 12148121765) (lf 1794253) (lf 59930565189677) (lf 10469531676)))) (node (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 11745468587) (lf 15906480325) (lf 139104127393965)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 119311441666201) (lf 8255266875)) (node (lf 32437539397651) (lf 106115557138589) (lf 123710025195735) (lf 3260687)) (node (lf 53328528777233) (lf 55530236715013) (lf 9003074085041038983332) (lf 3244399))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 486415151055273996) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 14832853147) (lf 68727664902236)) (node (lf 414348759850500116) (lf 69823350956079) (lf 53332555735073) (lf 3211553)) (node (lf 106113677893777) (lf 117661570236615) (lf 57731273498697) (lf 1695751))) (node (node (node (lf 647215) (lf 12885549120) (lf 647215) (lf 647215)) (lf 3288719399) (lf 6107603027) (lf 811091)) (node (lf 47830836387863) (lf 12416622745) (lf 53332555702301) (lf 69826438225983)) (node (lf 8117414157133615890572) (lf 12819325087) (lf 1013431976714764448) (lf 3326257)) (node (lf 29140078338053) (lf 8560226109437932765320) (lf 7315742763) (lf 13892780056))) (node (node (node (lf 5435957257) (lf 15435874371) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 1761367) (lf 16443547829)) (node (lf 119307280507029) (lf 855787295844155546) (lf 1135030266232520908) (lf 3227907)) (node (lf 10671579287) (lf 106115557105825) (lf 59930162520101) (lf 3342667)) (node (lf 161631296610310) (lf 1925339) (lf 59930162339885) (lf 10469670940))))) (node (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 101166882259080) (lf 7315529805) (lf 15906726061)) (node (node (lf 9731940489) (lf 13422461000) (lf 9731940489) (lf 9731940489)) (lf 11879702701) (lf 47834259308566) (lf 16577781975)) (node (lf 119307817394325) (lf 106115557187765) (lf 1826911) (lf 3326211)) (node (lf 14966841503) (lf 869299194036617376) (lf 486445941139456068) (lf 3178845))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550791339) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 5570224147) (lf 15436734566) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 1794139) (lf 16980598971)) (node (lf 120407194837147) (lf 103915996946589) (lf 140202833862815) (lf 3227925)) (node (lf 53330676293649) (lf 97926681115943859833552900) (lf 495453140528185382) (lf 3187075))) (node (node (node (lf 94568470151309) (lf 12482895930) (lf 94568470151309) (lf 94568470151309)) (lf 130304007577741) (lf 14027432137) (lf 15906709713)) (node (node (lf 46731190509573) (lf 125359358771296) (lf 46731190509573) (lf 46731190509573)) (lf 1098979476296204436) (lf 1810525) (lf 139104664527037)) (node (lf 121506840682651) (lf 11732696719070832476190) (lf 53332488618016) (lf 3211559)) (node (lf 123708011454617) (lf 40136939708425) (lf 15638257893) (lf 15435874311))) (node (node (node (lf 1433759) (lf 125357211287616) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 102157552558725185994768402) (lf 2056437)) (node (lf 14429708439) (lf 106115288703129) (lf 68725718491165) (lf 140204578824415)) (node (lf 6375612447) (lf 17114325151) (lf 6913040483) (lf 3350935)) (node (lf 1315106069726666756) (lf 630851) (lf 16040960235) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (lf 127555698294920) (lf 7315628109) (lf 15906676941)) (node (node (lf 11879456905) (lf 126457259802696) (lf 11879456905) (lf 11879456905)) (lf 1450159) (lf 8191327264458147414166) (lf 8523849851)) (node (lf 6789122479188201341064) (lf 103916399665325) (lf 53332690001951) (lf 3227913)) (node (lf 53328528793629) (lf 680003) (lf 134705812644005) (lf 3211615))) (node (node (node (lf 13490135177) (lf 12080242740) (lf 13490135177) (lf 13490135177)) (lf 59926403964965) (lf 778319) (lf 16040943791)) (node (node (lf 29138736029715) (lf 17047347326) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 6241869851) (lf 16846250171)) (node (lf 119859250970779) (lf 7084401006900703232156) (lf 140202699579551) (lf 3277079)) (node (lf 123705863954589) (lf 15302492357) (lf 1108016365787996386) (lf 11543085063))) (node (node (node (lf 139271) (lf 123157785346106) (lf 139271) (lf 139271)) (lf 8707709976289488486564) (lf 15101206729) (lf 1071986469257216176)) (node (node (lf 83418980732527781374738436) (lf 126459138850916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16510337208) (lf 68725718605909) (lf 1139548161054703804)) (node (lf 103914386137229) (lf 140200686117051) (lf 123710025179345) (lf 3326247)) (node (lf 8265006124671624773776) (lf 468414498119122952) (lf 15638241481) (lf 94568200896536))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 51132995624981) (lf 2023651)) (node (lf 18143619751945) (lf 279255615845777434) (lf 139103322218715) (lf 1148555360443547838)) (node (lf 4228112407) (lf 35738289045536) (lf 15772459235) (lf 3211591)) (node (lf 12148121765) (lf 876635) (lf 9224444023324234498218) (lf 98966515908636)))) (node (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 15906513101) (lf 15906480301)) (node (node (lf 14027202705) (lf 1695828) (lf 14027202705) (lf 14027202705)) (lf 1450157) (lf 9076798001593970114710) (lf 8523833451)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 35736342732825) (lf 55530505183301) (lf 8707908163813707907236) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 123157382692916) (lf 24740957888517) (lf 24740957888517)) (lf 216197523944275980) (lf 1827023) (lf 140203773485287)) (node (node (lf 46732801122323) (lf 15435874388) (lf 46732801122323) (lf 46732801122323)) (lf 29140413874196) (lf 14967087323) (lf 68727664902236)) (node (lf 51129505521685) (lf 35738356244527) (lf 1843297) (lf 3277083)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 1108016365720846534) (lf 548871))) (node (node (node (lf 385031) (lf 139650460008506) (lf 385031) (lf 385031)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 12080873621) (lf 139653412798566) (lf 12080873621) (lf 12080873621)) (lf 16510337174) (lf 68725987057749) (lf 1139544861982818492)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 123709622460577) (lf 3244337)) (node (lf 1859755) (lf 128107668906183) (lf 1925227) (lf 10201096216))) (node (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 50583239802900) (lf 1126035163149254866)) (node (lf 17593863946248) (lf 549471593488007194) (lf 123709890863261) (lf 3162371)) (node (lf 10805829783) (lf 4362469408) (lf 1876069) (lf 3195211)) (node (lf 15369347237) (lf 1925325) (lf 68726792478765) (lf 109961632350236)))) (node (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 15034081376) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 123709622395033) (lf 8255135803)) (node (lf 50031738724379) (lf 139101174472885) (lf 140202833862875) (lf 3293455)) (node (lf 53330676293661) (lf 55531042086981) (lf 1892455) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 53331750363153) (lf 16040960233)) (node (node (lf 29138736029701) (lf 125358687682646) (lf 29138736029701) (lf 29138736029701)) (lf 134702859460757) (lf 14967070931) (lf 8389492828)) (node (lf 414348759850500108) (lf 69823350956063) (lf 53332622934096) (lf 3244321)) (node (lf 123705863938193) (lf 126457663258823) (lf 7047274569) (lf 688135))) (node (node (node (lf 9961593105864873607174) (lf 13893107776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 5704933395) (lf 811059)) (node (lf 10256524826167014998022) (lf 1581241) (lf 68725987057693) (lf 69827176546398)) (node (lf 1302559) (lf 17114325179) (lf 1013431976714698912) (lf 3309875)) (node (lf 55528894341157) (lf 8560262138234951729288) (lf 7449960547) (lf 10201235480))) (node (node (node (lf 3288604689) (lf 16912449603) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 52232641470487) (lf 138554908639412)) (node (lf 88520954929289) (lf 1126004373065261226) (lf 1008927827197264028) (lf 3252619)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 55531981545509) (lf 3178833)) (node (lf 11879620745) (lf 128657491869900) (lf 68726792233005) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8445789db0c2607443508a9d107e1a9c35088570d4622bc46f82a713b623dc15a81db01562a5c412832d008a095c0ae8a9584f62a5254bc1db0ce6199c0ef88d31283174c2ca41d18d421a8c4578a9d11be20fc3538857054e276c346889303a2235c2df8aa111ee0ad40ed80ab152e2502550c6a1115e276c30c8aa10ace234a0e8c6a1153a20fc35386a110ae1a8c45788df054e276c34686730cce23dc15a81db0156074454b882503be234c552c5c70b292a5e1968a969547030c23c4aa18d4222bc4ed85f10c32234c1cc8586953b1a8441f8a9d10112a7e2ea83e2953b1a9c3508857153703244894a9981860ada54bc04502b6095408c821305ed250641286730cce0acc0ed81df1282234a0e8c6a1115e074254ac18906ed109619281b90da610940ae4a9385421952548c0ff040d2a3e4898856888b127c222477b8f1a1c0e1f887030ef52a36022825691e719e4339856f11e61b32545c1eb041a0824137808f00d92a261518a8783da0822497c1b3125d2a1607282d28daf1b5c36786a311e517162b68687077617142d94a838b12195c35c4a8193b21b3c20d89da94ff030c15d4a7d86920c0253dc1c3053e0bac1c34a79860e0b0a53bc05f068e29d638e879f0ec929ce0bd8a71812601b2391c003019e1bdc3d3872294df15c42cd4a6d863e252a535c31f0da129a634286ee94cf19e430686cc94cb18b4531c6050c9529860c4837294bf076c1594a5d8aea16ca52dc3bb0b69296631885ae94af0a841758a55805e083a4d9c6a11365294e2ea8654930f0a944c34a5188a601b2527c61307fd2936049827100d91be637c877507e111b6331846d0b0d292e2b3858894931ea437d4a47878217341de4a458d1e1ae2521c2a7057129060bf812a93b31b4c36881d18c0a184c4ec41cd839a01840e84a3f8bb2177c2c34a3d8302130c2994a3b88b6121251cc3cf00fa0f3251bc0c3146b0ad433084789467082410582e3010e00c2518c69b05e128be32d86e2945b199c01f8a20945718d41478652945306e40dd8864944f071c1c446d38da6199c36b4a258c461b7a511c65b0d752886502806d143f04941ae830093e3087c4f84a1d85be25624aec2e50cf6257250dc22105fd286634582d0942f0bf40d6821f00d928560f582c8942719ec508c2db11b5283e2b88594941b1ddc1f84a0b83f20b22504c32b0cf6236a503c30f0601281610f835b05fd280e122815894030d7403649ff8cf627f6195897a93f71a14168499f83d6267a4fcc9a700d927de150838893eb0d841b1806c93e7148c34186ee93e3049403649ef84420c0a4f6c12907fd268635386ad11b11c26092835d13410d3639883f10e121df21a5c34b069927ae11382fe93d3143437149cd86020c0c0bc89cc93cf0a1c03649e586321b424f1c68506be0b4211ec35b059908de19a82cc843708dc11e85dd0435278619a837493bf26f41d749dd83d60b02222c4450ac5276e35189d98d4a0ffa4ebc4f903762756227849f0ac50d661ab835900d9274e1a482d093a3088412749cf852e07dc10849cd84e601b24e5c56d0b25272630d8594937319ec0f789b8938f18342ca49c58be2270e26386cc93830a5c30a8654937f1a141b382d0937b107420d86cc937719ec4dcc329058526de35086cc936b0c5c42749b38c621bb24d8c49f093a22cc4ba88bc935f175441649ad8cf60ca44bd49ab8d1e26a62fd86b8934f05e416649a58d2a1aea4d1c4d902812686168866d0601267e2ea820c933b07d4106499b8ace16ec2c5499986aa265e34286ec932b07a4103434d869a01b24c9c35305992646137817900d9263e147806c931b0d44166498b8cf6262618f897a930f0a3403649858cf625ea4c1c5d5041d26062e9897f83da08324bec28d041d25ee17488da92f31854367497787c20f7c20983ae92eb116c23c4973889e19524b8c1eb101525be26c847a92db1cac399c7a90e6525ae14981f505ca081a4b4c2970542203a4b3c6790c361b3a4b2c2e905d620a24b1c67d0585258622783e092bf225c036495d863e236a4adc2eb12b30a8410749578cf622e24aac5d305d207e410649538542194a3a5c79f0e9525460c0812c929f017c1f887190f521dda4a6c2cf05a6060c074494b8d421b3a4a4c1f30585251e26c8945833e15024a1c1f9128317442ca493f8ada171c2d7493d8a1a150249dc19706ed24e60bf84c4926f13dc27883fe926b17c435c49318b3224c42ca493389ca1aea498c41d075524be0e2806c925b0a840d883869257017c01387170f4e1c2a494c1250601249e048820a924b00fc12b49238ee61c8602f87090e41248626f8540923f077c159491d836a0724036491b872611e248cc61103f6165248bc2a3122b00a41074913854e0ad2488c25703a6094a487c1a506e524360fc82c6921711542af490983d6081a483c2e5070124160fc85d105460844048865492070b74480c1eb058d23fe001805f0df61ea438c48fd854e0d7c42248fb800623e637f86fc91ef0a9c15948f58756164a479c4ef09ea0ffa478c00307e21bf43d2877891df0c7c36748ed8d2a1ae2475c4550546194a474c6850dd50bee18a82fb04a5239e35486ab07fd23960df81af00d9238e2e5820e91c32114428884b073211d246fc4f309f60ffa46ec4cd0a12150246dc1eb0585) (ReplayFast.packedGroup 6 0x29d45c74b95882a10843284b9381862c9a5c7c321098e1acc16f837f03122d340de81ad00da263406c89a50fa6030c0794a758d662dbc53a8b149713030c56a414785361acc1908349028e2e0616f837e89fb131c27e8b9296f31a241674a01859e0d6c50044fd971e21b43478553098e1adc2f88b8910b625a418a868f0d662dbc5bc8b8116e213f41fb841508462d3c32882530b9209d431e4b898aa625a42638b8f10da1a3c35b85f1062a1acc5b78b7917022dc427e8b8915192e0618a833506b60d74370806d0c4200fc328809517012e3e2638b8f172726944204b918c2216725c7c315171b1ab41af8a1a96cf1abc2f582fe92530c2c4948b6696bf11545af4b8b8a2a144c4a74b8983b62b540f888670b820e64238c47108e924a6356834f061624a44c34147837a05340a34b85970a017a5c3c53f078a120a5c2c7170f4e1cea5c1c61103ee16725c0c2fb02a92dd65ba825296ff030c3f54b7d8c6e1bb224ac0c90569123e247867109292dee26389a5165e215a281c3f307f2140a5b9c0d9022129d63598501064206f414c803f16f2055425e84fd0842244250bca7500bd1c763cf871c890312042d241478a020c845b78b73028e285a5bcc4c70156054456a847703b619645bbc25716eb17c435b4b7396e22dcc21084fc96e72dbc2808b7109fa108c0aa89f193e2094a5b8c4bb097a0c025b7c3f307f213f25b6c84f10ae14344264b6b8c2e19425b4c0c30f992d9e1a7838496cb24dc3f84b638b9218c43294b618262140a5afc62d0c0e19422a6c54d039224741ac86350de12d76175838896a70eec2464b2b8d5e0ffa238c65d08e2162a2cbc1f70ada165a2a9cb2b0aa62d4c2638b5b965e21b25a9cb5316b3131c5974b538fd60b843598b4d098e0a8435d89a50cb2215c23b834901922d4c1bf4b57934a215a5aac5d10b392d4e185880896a30394088495985d617540178958969f194c32a84210bce0ffa5a6c1b9038e14025a3c687150912e625c84b709192d0e06c8484962b0d4c1a8806c8aa72c5459586850aa61f541aa88e785be0b3a2a9c2e30aa6071c5a3455390be0b8c11685530a9a07145a7455390be2d341718685098e2d0c2a98549169e0a8c379842311ce1bac31683ff09e201325a7c68516961bc431a82d585aa01b25a6c2e30d0a00a41678b4b86ca0d9c0364b43822e045405580e51572218a59dc52700d91bce01480988de31bcc33686f0966f19943754b1596562cec59b87d50d0a0b8c2e8885f162a2b0a16ac0e305a92cde3598b3716852d2621c84330ca52d0e150835505be0e1a59bc501037a06b40dc87dd054201b459b83570c6a183c27e88e7096e1bc259dc4c716562d0c59a87e503be2cea5a3c2a1168b0d541c34b4390ce17ec35f4b418d762cfe32c84748b3b16743348596967b116c2434b3b94460aca59ccb350fc52cde03686350c9a19442e7841508ad14162e785928a0314141fa8500966b0bac599c3550d0a0b3a598c4150ca92cbe34786ba965b15b45844b2b898e2ca60618ad2964f288c15a4b25908221b43568b238d0a2c861af86ee963f07a458ec22104992c6e33286690c6616ba58cc2a3162f00b41074b1586ce0d9448b806c9627199433485b28a131184284848296231a3c3714b0f8f4e1bdc001476b8f4a1daa586c0d9090d1c3e3d2870e96170d9c3764b098d0218c42d64b078cda199430986cc931b0b7c4c64b0589261254234853296070a4c1c04105811a04140184b0183d62bf257fc67105ad2bf633d82c695f70324569cad305692be62f6865095ef1a5457ac4df0d752bc617282c08efb1df41f849f98cca24024d3c30f0591042e4fc810b134d27e63f58189003e27e407c883f018622ea4d3c177134d2a2e2f6864e93f32bc40c4801f0fd603dc16d80d9115e02344fc806715160b32578c5d515e12bce19a82d695e302340184aef858e2bb633282ce95d702ec07c4ae9863a0b02573c0c301f12b9606c80f295c719b41674ae1873211e256fc66515bb0c441614adb805e0f7a56cc56b11e12b5e32c8476941319f45044ab387322aca56ac2b715a7198423b4ad187661692144c299051201b2567c1990a8d2b3611581d88e331c6402f4acb8d42074445d4ac98ace1682563c373066a2b0e17182ce957f03f416946d783be23da361c0bb122511b6136822a83a31a8455f886d03a222bc4ed866d0cce184c236897b0dae1fac46681a5158e0dca236c6a108da224c2ea8abf10da22bc4ed84470c260744336832b0d86202432a827b15822334561836f158f0cd4562c2db059d2b0e0c48197088a1faa560c19f06ed2afe0e8831f0cce2af617288da9573116c23b4a0983f2250e17282c28dfb07ec164446d8d4222bc4ed846d11a618640e886730cce250a236c5c103a207ac0e882db0732074435088af13b6100444087cb115a1a343338a09058e26ec40480ab104a1bf423c847b03c21974330845d08be2ae423646ff85b60b1a37ecaab0b16031c05a865d0ad2000c23a86fd09a21bfc3bcc77907e12aee0cb8372957317d44784ab785b60b0a55ac45b08e92ace2b38586956306940794aaf81922ab626c8aa69557162c32e847895530e644ba4aa7873211ea550c0e505a12a7619a82ce952f0e4c23d41d18d4222bc3518a9d11be074443683250d42199c45789d883a3)) (q (ReplayFast.packedGroup 6 0xcf419f8704979f110437c877e979b1a6c19d89e8979720c41ff4bc981b203d25e3c1a5032e20025e2c0bd1787136423b4bc18d3627a25dfc707177b132426a877c976710fc21e8bb297771dc41db4bb98ace16925a7c323169d2ede1918bb58c2a1b4a5d9c50b0a22253a5d8c817149d2ebe22f847693b320c44ec4bad90be0ffa5a7c849169d2d9606182b48ea3178c02f87a10c4d0866001875104312d3e36886d30d461a9430e83fe9693141c3774215842a23fa491c42d12460ee2084c20b02120822523c879113a1f0c47f4a2188aa158a506c4550ca9249618a89248f531a3c588837306e21aec0b384a90a2e01fc39087968f4f08840f481d90cde0b4c16780e306b601b40148295040d1e9635884c48f3f0aa447d4205840a0b3a3cac12506ba0bf23c4c6ad05fd16d635f86b909a6139c34887788b6316c433785b48f0b2c3c47d87430ef217e40f34783862a28823b3c435148d0f0621a83c0877b10d41de43bf886a0efa1dcc42d07710ede21683b6876b10b41da43b9871a0ee21dbc38d076d0ed61c683b48e0f1d9c383475d8ece1d723a9c7670ea51d3e3b3874e8e731d9c39c47318ece1cc238ac7670e291c463b3871088cf1e54233405f8f2a017a001c79500051c063cf87008e931e943a4472d8f4a1cb2393c7a50e4d1dc63d287708ebf1ea450646fb8f521bea392c7a90f111c7e3d487248e2f1e9c38b44678f0a119a38dc78308cd0ab63af82ac80bf1c7c02f47178e2e017a382c71b00bd000e38280028e031c0400147078e0e000a58dcb49169d154e218855295b30e4456c4a2d862a28b2495c0171255109627d8424925b0bac4964b198baa2c622cbc5c70b2d29ce4248b64949b16ec52549cf8ba2273a4bec2df12f92556017895483fb006c0fe40df8032037a233c38f08cd18a62188628888310ac22043a587160e92313c4310c4d146e217851a8a2f10bc28b4519885e14621d3c38b074d0e8e1c583a2804f005c0134025802e00921dcc01d07710ede00e83b6876b00741da44438856110a070c01901c1246633e8918947b172c58d46f586be1bd24f8c4391499279e21b8a7288af10cc22b4533886e14ca29ac4370a6914c621b85308c7b10e431e4601886e28f20a1c14313ce27c43004ba990a616fc4224b8f95ae1aea550c68b154118064f687ad0fea1fe43f8860110120d54489838701860b843e649f182860c244f84b818d0e0eec2d64adb87762b6a38ec71d00bd29260018a490e55279e5d489e70fba030c5c0891310912e060a1832113e30d245c046f58d0a1ab437a49e78286051c4f38b8f13e1285e50b8344971f0c841c28353162a00fc4858159098604ba4f8c9e71752050c0a3832105be0dfc1aa8b15007e2e3c0ac811913e1279e5d48143028e0abc1a489e68df71bec0014b8f8fa6213c06184d7171e28a423d85f103b60e4c2c28b5510a12eae26b89a49753050c1908b5c974f088c1274b8f89ae26945bb885694eb135c35b4a2989ae2b524c8c0931321050e0a1822d12d11e662b881d88c0328a459741438c021f54061814316e9091633985ae828729d430087d5171e1fcc3cc885f062a2dbc12284d710ca06fc4728a21043e1ac417e83ff0286185c1294b1d8cbe1622122c6010faa2e3c3f98a75062a217c5c481db0eb2091458e4b778d1e1ada53ac6010faa030c5ba879902f218043ea8b8f0fe6217c1af835b062a21b403688e50d1e022443284d71712076c5bb47998c021f54061885f028e0abc5c787f30f322dd44f3c31516de29d44f38045047e0ffc09482fc94eb1d641228a74971f030c2728b268f3318043ea80c310be051c157879916eb244c420479986b60d7418a806d007e279a3bbc4e513491dd601482068def000c0f386f70f4e1d0a300c7771082269442e88590f6a28a21f8c3f10eea1e9c3cc86009453138426782a7056a032c05b846f0d2a0a9c33186b90bb623c24f8c695054e27c2501c35b059d1dde3bb8a0310be0c5451481b70356135c510806d0d1a1ac4357821f07fe01145ba477790be051c3bb8a038fe627b62728b8e8eef0c543bb835b06ba01b401f8a0302b2185c30389ec974b148c595c44f09321562122c315008a091253ac31513cf03540ae48f9853a279a3bbc77711f127c617b86b90566084c2f88a7491f30c543ac8a0313e2011411f88f893e30c544f8815894070c5401f822104a5091612288f985fa0bfc0948b2a8eef0c5430b860707fe04a450182fc8eb30c544e847418242000c47c87348aa70fc431387770f521e6a280c7590f3e1d020a3c553028e14044074ba3853e2c525d0c6f3084601325cfc29f051a0e0c5a6c1ad00d9140628087cf0186131c5934501898e14043598b4d05c20e1c40b82e1053e0a340368b9981c60b32280c349134a20320a3c14717320a6c2804b9d8d16039c1684b7b897612dc37745038d160b3a280cb5905be2dec35985030a02131c1c08387061215345ab4b7b86920d545bd4b9b8c6a19425ccc147098e1fcc5c7c0c9164d13f62638afa828f051c27e829b171d2e5e072848e971f070419082df071113f627e855312d124de017811689fb051c42f893709fa2dbc42084c713492dbe18a8b5f8d5e089417f4b5b8c5a1bb227ec85f126e131c27e8b5a94eb076c12844fd96be2d2a0a3c4fd053613f40a386b316de) (ReplayFast.packedGroup 6 0x1c346ac87d3032e03e41bb807b004d356619a87b3108e00bc1718d5917a2215c6b1c6851585351e42580c91a8e1f4c0cb8373066a1a246b0cae505ad351e6a0802f0b9a212c09882af1abe213c24f80d71a8d357e26c8afa9abb00bc6adc2e3041903c606c801f01e134f669e83709ab3066c1bb827b0baa08426abc84d1aab0b8c5504d538baa082a6a8c07b14ed353e17180e30229353617188e29a97045c0bb81129a930b8c1078117022605dc4c74d47909215fc171820f1322045a6a2c25f0a8e150404181730e09350e15d80c910953506422884b019234fe1cc8a349a7b0dcc0c6819b1a761c1447d879f1a6d34ee130825d0b452bce06c8af28aff1a2456145798f66210c32f8d3b0af221142e082b5056602cc05d80c50afe1bec38683d3004a066c03d83768af3159c42985cd0cbe15e4427819f06ee0ad4159827b0176076c3e9802f05c608422bdc681136515e6227857910aa197c4e0891f101915e632b86b90af215ec69e4d3b887634ea69ec65f056615f46884d3b8ace214c32b865f0566077c2be880d0b96270435c88549a73078c3cf86fb1a6f02cc15a4d35818a23ea699c2b30cbe162a698c1df050134b62e18d2c9a5f03245544d2d8ada34ae33c85929a5313ec30986d4969b06f45a64b818c5615cc5c04d2785420b941044d258c5615cc2d74d23876232ea690c84911bd347e14b8a8c956f07d455b4d1d8cf62af268dc44f0ca5346620f83aa993f19e464f4a5196c62c2c5284d178cf21b4268ac1b916b9344e1aa868507060e0466989f0965b170c5964d1199ba1ae2687c5230dd52c2e3188681161501e603e80790a89049e09384c49677194437884551675343637d8d0b8e8e07f2684c5d50ca5341e2ea8b1a9a0b00b41ee4d0388ea196435e4d01852e193267fc6910bee1ae267ec1a506ed33ee40685fb10a133e61d9848899ef1e3c28c4cf588260eaa679c4d70a8133c61d98b3c99df02ac07c4ced8162030437d4ceb83b60822674c4cb19cf1a4c35d4ce58d761ae42078ce389961de2670c1a706ed337e1cc83cc9907141c6414cdd8cae161a66dc3b3090d336615d82b3017e1e7a66bc7190e0a1bec3cf80af0569335658e82b299a705dc1684cbf837a06b458a8cbe99a317cc3bc4ccf8f3e198a666c33d067e253a665c5d711e124860cc89209993026c06f4cc78cae1ada662c0d9031204524f0c18913c1330e34482d6998319ec55b4cbf85120e0265ec41b075d2c162478b05030e2e7265cc697197132ee22d848299731a644a74cb78cba168265ac56710a109c632a864b04e218f2659c4850cb227a24dec9bd0755150e0cf854299630ecc2d0476d874a1c1c3b64caf8a1a14fa656c6750d9d32ae0de829f071132a630986d2994f182c1ff48e188b62382652c31f1411328e16d894c994306640794c9f8c1a1b3c54086730b25320e64186ea993b15b42d94c9b83f21bfa64cc2e9058d325e5658a66992b17444e34c9383260dca648c0ab0312045a647c1e3056d263e151898e991b07d418782c299170ed43b887789913113c1f14c8785ba0b4a06ec0dd01b623fa5b5c29d089a2daa642c6af06be1a145ad46398c721bb2641c6210b41320628686de8b5b120c2d686de98ff0a6c18d838898fb07ec5c84c7b8b0e197423a4c798ae2246239cc2f105e6177409087390ef931de26786ba98d30c6c6344c758fde0c8440545df8bbe198a25ac11f096931ce2728b2e87ab0f543254c71866a1bc2637c4d70d75314644e8c5098db222c1dd88bc98d7117c23c4c6987060e2414c835882c30ce40b0837298cf137c3fe4c658556117c331416182c20bca631c2610aa531862b4858698bf19742d24c5d8c5a1aa43754c5b8f5a1fd44a74c598536050a62bc5c90d1231562ba85ae98a7117423a4c518f8621e44a74c4f83420dda3bdc801064e2072274c77b09d127ee1aa89fa989b0c7418d87ec989710ac217853e98930e3c1c58474988f2f545ff894e988b20543d78811129d246e055891a9887228443d87c5129d3106234867694d719ec5354c3f804603e25d1c2d907122e8c1c14c3d83421c1261dc67d11a130e60228426986f02c44784c3591560ffa619c5070dc530c644b83fe8b370e4c2cd4a4f8c1a293a617c613175930b6224855e949f228c5274c2b8c1a20e2614c44f0abd309e3068802984b03641684c23901618743058bca98431e7c3bc4c1f82de03ca4edc7dd13b530760cf8372983707bc54683fe98332fdc23b8c05980e301260bc2610dc1305626485409827006400b80f698230c7c19587f2981f0b641624c0d880a100c23d4c0b86520cac3f64c09885610bc2a24c0788ee102c23c4c058e061e34275478797ee1c5c38e87870f26145c22d897508ee102c2754c0380261bec3a34c0197ee145a5ffc38f071611e25fec19106720dca5fdc78f0a2d2fe60c8817101e52fde22e84a908ed2fd6061891297e7143407044b588ba132428584b497e3116c22f8bef949203825f6c16502ce1b8a5f5c431085e1b7a5f4c38f0722198a5f1c69b0a222f8a5f3c33b0dc52f6e1918bda97c32f842204be588ba132423b4be386861b8a282c3a90a092f86398878097bf0cec55d4bdd86561b425edc38907060d4c1444bd981b20b5a5ebc4490ca92f5600c801701e916b61d886210b592f4e28880e097a3))) (q (q (ReplayFast.packedGroup 6 0x1a3c70386f5115d34760ed8a4c99830b6c6464b9f84fe253a034c81700d22e7a655c5f107f20fec21b83f30872291435c88af0d2a1bd470348498ba207e469340699956229c1fc83fb149e392403446c187322212034c06910921b0450988f71061292e3508d908d83076c0ef8cc1106101a668e8cab114e17c403580690d82391c41885bb05b6393c45783691c9a0b3c16688850d16175472881db14953946106802f01d1393e3428d909c9b16ec2b387bd085201ac03486d906d20b3c166868b01b2226c1d98cb7090e188c2c3846108c6371268eccab114e159c2f884330872254c2dc8d1d063e39344184d1d9c9e34744184e4f8ace39360ef85889c9317c47248e47142620c2725c34905fd39262f883131062391e0ef8a4c9c1719ec6e94b9f8be210dc21c88ab173e1bd452288ae973f2e7c4554cab8b96382a5cfc849163f1a5449a4795861632ac1a58b9e808b0c5411080450f2a2c7a722c8b501861f9239fc73f0351390e0a388609c83312405b86fa8e172c3c38549ef93de39046538e129c830c54110804503d20952524c0cb016e29246644b1f91f22c7a022c9ef008a00fc1ff86af0f05329e30e8ca69c7f1b3c21086d08097055c0ad8089009538f6062879e93df0c5409486b113dd38ee06184768f1302c45d7434f869e1e2271cc4f903a21b4271bc45908ed38d615382f7056608bc35c4e3383ba1e7a718c5c11c5f0e646b44e2d8c0a1b4a715c6e304d61b7a3d0c05f0f4138a61c48383054a0d62713c5fb0d792d6e3548b5a9c4b180c2ca424d843e0932711c6b11c4304a41804e1f8c0a1b3a70ec71d0e5e038270dcdbf059e07641398368858b03441624e198c1e180c61a4b85970a06a270bc3150601385631a864c9c27185c3038c349c230894303862b0bdd1e9609487a49c1f17c430a858903be209260ccbff18312cce16f8b329bff02f46ff4c8b871a322a5f8c38f17e1334e3428cd29c1b1ab435486ab1c0d382e21a84390b61382626b8b2e8f0f10bc3c34c19885e30626a2cc091a8935262e58d489b8b0e2c6e24bb3885e2eca65fc321197d037600c80dc971710bc5c54c1b864e306a645c42f1915377e16f8dde9a7b0e2c69e4bf180322fc262dc7f918b51e9e17187a6821702340854cd386ce334a68fc6171a3d36d63498c76896b1a7c25a4ab38b7a2aca696c6851b69343e3418d0e954b15b45524c958cf23252282c60f0a09248e00e8922976318545d84b818b922e0263ac60d1a5931366268c749c0f21241ff4d798d5e35e2702c66d03a60bfa701c37106ee0cdc0d387049c03127c6444dff89ca11da6fec4b70a6937ee2b385bd0732162a6fcc0ab022537de332866f126137d621d85468217042c0e74df3852e193a6f8c3130da137be1ce81e30b1537b645783fe819f003c0674deb89ae2e4a6f4c32d0c161b4a65bccb7090d379e33786650b2937963448c9c9bc71a2c1694de18d16361a1ebc49707ae1242645c50d0a16322a6efcb9f19562c5264ec5c71939182630486ce9bbb131c5534ddb80c600c44be4dd9962a2e740364dd7864a13ec3694b0386462c0a5cfcb9f0701375605e8aac9ba70c4c46d4bb98b7a2ee22f2c2170bc937060478dc09ba307ac1044dcf887e069c2a34dcd887e15126e5c29704112b462de856715a137266b78ce49b8f26ac3f44dc5872e0e744784dc38a1a27a432c84829b8300c41064dbf85a6060c1674dbd8d1e1b7a6ddc48b05a536e6356835f0dd936de27286bc9b6b0d941674c5f98be121a6d9c567129e1c14311874903fa16a26d8c33d0c4a1b826d7c41d0ca936b626c85409b57067c3e642c586220b124e3c1f9138d36a61ee8da7883a0eba6d2c31d181d368e1858b4d06fd1d763ae877c9b430e844954d9f86be0b3a6cec349059d366e1a483809b330d5c6cbc6350dd9365628886e29b270c9c1604d91887210dc3754d8f8bce18f26c6c02f0421362e01682109b13069c1b682f104b623fa6c3c17d01d1361605f802101f1360e28f86ab0ddd089e11381d8811f0824047820c9b03032405d87de9aff1a3c57a47fb8ff60ffa6bec3b30a1a168432b86de97bb19ec5ee4a7182ea29c252dc6870b9a296a6bdc4590cb230cc2624d798d4e1ac461a4c418d561a0c6204d778cfa25226bac0c915712e9e3038ba69ae72b5c35b4d7186aa0e026b7c6910be61ae26b6c5fb1ad7077c66a4d6988f219742c34d67899a142c2a04d6583b6081a6acc68905a515e62b488f085ab15e44278d5909b2212a146c2eb053e0a3458a82d49ab32bec4254cd189be02ec5934983805e260a31dc39909ca2d022dac6810c7515e63d98843108e15e442a8d4303c6334415a80b311f616d42fc85f30ef2339e2698ce699a3196c511879f19a1350e15d82b30166031432d8a2311f6334635c84d309ce3342665c1df0bf62d3e159891d8cb61ae22bcc579123a1f4a2bcc5791082289c40681df1a85289e17583230526289a48ec5791082212405d82bb03be078c406884b19962d3c33282df059e2f6c1a8891c999721243d98843108e131c27a84ef08ee11ec1ff845f08ba0e7c6654d47898e1b4a6a0c62d133126ce3508b0b0d0226cc4c3835714a134f65878769074518ee31d83570dd915e64258d4710a616ec0648d41078615e43d98843108e0aec15a81db03c60aa43cf8d3d0df6) (ReplayFast.packedGroup 6 0xa36146820e9d3300a44974e97838606c40364e9581ca274a680c5cb1a013a4e35585290dd5272633c81f713913a46014806c91ff1ee4437888311fd3a3e0db806c9d1b0c5c3674e8b89e230d2744c0291d093a1e0818e85931e238a4cac2e305a50a5614a8994812f192c04b864c9d0701b447c8b9c9d0323e45614e7f80c6073a73ec5070de139ee47c82ce9cf300ac0364e7789e637b273acb1900d9318e2ec8c629ce701143e94e718a3a37b268dc5d51a3539be35086ea848b18c42e582448ecf18c42dbc5b70ece16ba122c2451a1d2f6e2e58bda9cdb325c4694e6b86be27ca734c6a11a2504860b481209ccb0c945824e6386be0b5a72bce571cc30c641804e598602395e6c382d69cab07b464a4e5189321582727c67909ea18644db4e3d8c62343a714c44f1c212d4e24c8b529c2318c42e4864a961317245844c2f8c0a30ba297c8f90dde1bb42978de18c6a01b26efc2a1070137660aa855c9a27344c4cc4dc98d5a0d2a6e0c8c7156623226d1c8b309f21ff26c8c8cd09f220226c4c4f3186135264488979102533860b780f6997f17c44924ca784be335a64fc8b910321ff43508c69865a259a60dc6a918692f860d280f697b718c42d84ba38f2e146a46fc1dd19ad019603288de8f2b01943ca4a0180ca2802022c06500892d360328ca69697019471449ef80ca27ba59dc0651b4529c60328a70851b01941464b1580ca3762582c0651bbd2b560328cbe94a301945284acd80ca2c12540c0651a9128b60328b3a93eb01945a649b380ca26ca4e8c06518d127360328c9e931f01944c7499180ca306a4c3c065174525b60328bda8513019414447a780ca1e9a1ffc06507fd24be0328b14925301944c848f980ca2d2a479c06513e90d6603283588a9b01942a648e580ca24a2457c06511f122ae032898691470194540489f80ca28b244dc06511e5225e032892e8f0701944e6434b80ca1e0a0aec065069501b6032806c82ab0194472412f82aa057425e812e910b17341dd8b1290e7171c0f68dc08123024404b820e8d5f15cc3578e1090bf11a43d24121814604844b680e0880b150420285449063185436a481786760dca3eec39915451bf61c983dc8d830364166458f80061d140f2451781f6081a247c3b3090510e633e86fc88670b3c6f082cc88530b840dc837e87f7143451d43f99c7a0aea1f9c0d115d107c606c848880d333b438c406580ca01a421984390c95019642f8065115607c421980690872194413d83f907f60fcc44288af0852381c3538897086e1fec24784c70b1e1b3c33d85168b1f0c4c28bcafb1061123e21980690872398c328443789f210d618c86d288530cec1b841f180ca217c28b88ab113e01a421a83f907f610dc1f98885115e205c41884291c0e1a9c18b887303b6163c34581f11146226c36a84c713a21f740728897092e123c22c849d0d8211d24e8c4c71712225a44dc89f1ca2036407288970fba1ef60618ab08b1f21cc1fd83f907e6227c44288af0852381c44d850d0b1e15040d289d08b1f221445781db062e1a9c2dc8069098e1b542c788a3112e1ef428689e9145e195c15b84730b15274644f889b0a1a076c2a081a703262744525c6610565274629f81db090a225c56a8ab51992100c5c38be090e70fec1fc83f3113e2214457842910e6381a4ddc083129d21ce18b8069052e27423dec335143510a643987bd0852229e1538be311ee244c19d869b05e6003c1b88373013a3622442c6851495205e45586f583de0b6c4dd455b83de274228bc89f10be205c28b88310dea06942ad87dc8deb01a421984390dea0dda3c8c3131421156e42f8065115601a421984390ab61bd613d86508ab719ec1fc83fb07e62b044fe87fa8a2f227c2dc88730f7a10a41fc83fb086e0fcc21c85d11146077c15982bb11ee196c32f8b1d1c0e162c2fe85f50dea0044457879f0ef2142c371806b97a209fc670406580ca20c4035881719963962035c85f00ca20c403588850a2e156c15d80cb112d156e0f18e588a2f39844578a45081e131c731853700d221cc3de83f907f60fcc2ad8913056a0aec703879f03b6145c67387590ff5145e3c8868f10e610a428b455b9cc222bc522840f098e21cc3de842907f20fec219843707e6225c06480b70186133c3fd87dd0376156c24d889b1cca23c228bc7790bb2399437086df067e145a442cd910b720194418889f00d617442e585d51146229c44285671bde39546e4406b9b221aea032c3f907f60fcc2e885d505b6228c442806b115e395c4d5881703ea393c56681f500ca0344733c031040d393e1fc83fb07e60b041938acd8ff618ec44b406b80d201ac1fd8433086e10e437a86511c9e080414b8673159939962dc85db0bb217cc45185cf0b86221465888a69cc710cc21b827b06ee06242af4e6180d210cc21b84390ca21bc413d833506e1397e0d38720847f08fc0aa4e5d89ae396e1cc8b409cb317444514e578ba20a5c72b88a290bf01a4219843910be0a843284dc990e61ef42148dc90f3e0ad272bc9ab102d3956265856710e61ef42148d6d1bde37246b786b90f3e0acc33180a10f09394e0fa8af09ca310d421b86650cd6125a726c67b063e034c6074e498cca1b3a723c349070532ae1cc858c80d301a41fc86151956384a6c8c3f907f610dc1f984390d2a)) (q (ReplayFast.packedGroup 6 0x305207ec2e312fd01d603a8efd118a233407e883f1176116c4cf80ab01a22f0c404499f80ea03f441f82e31dfa128401789f901c607ac4cf49f980ea03f441f82e313f226526e6c79b0c5103f603a8efd05c612846e680ab01fa244c73a88569b9b00bc43682e3021a36b60718f12948f07a4457820693630b8c0f487a7040e0a1c1b4410d85c636b2081c1791cfe0da203ac2e300ea043407280e3020607ac250899f8baa263c108410d80ea0b8c792802f133d01d608688650f8621e444e8e8711920b8c41b8dcd01b203940718103117a3ae44598a3b0a2614547658801019234dc48982b5057626c432d80131b6223ec52387351d9a048c1bb807502713b2e43287c3113a03ac0988f31109e1a6c19d88171b623b2a798c2e31e5216e42dd897f118d3ca609888650f86227417180eb0f4e207477d8335059e19b47948f2b931e081a794c1ed03a6231c17f8d6d0632232a77dc37306e201fc13e8b849d7322f441b888b0766121c330898f14be081a6e6cefb1b9a02ac489884f1e1e12826e6c2e3094200bc6d6c10f03123caa393cf230e4d2db669b82bb0566031432d865f1b6234342d2410d96da043406c80e510c61434794410d96da3a1c4348dcd1dfa218c2868f3110c2116c08680ab01a22f0c3f9410d90c200bc28682e3021e06240868dad0fe50436171802f021a175475c4f3190c60b8c7984f3583f219f41634b6d9b9a2db406c80e501fa0b8c7998f0707f607ac3fe82c71afe255a783c8b103d61ffc16384d90cf63c1a799c2e31d6b27fc0f582c7058219f418883271d692db66e68b6d1e493ade4c088b496db00bc7438efb07820b8c75b850d11623ccc5b685d51d721ffc0cf84d906761a6c37083750a8e188413d843b0422193c1ee81f91b4d3cce458802f05c604343ff84d91c163c1e59788c29d6f00bc75b4eb985c6034408781ab1e0e0b3275bcf351d6e3ccc75c8bcd128e212a75bc2e313fe3adc11b8b109e6b0b8c0868e0b1d563bd2705c2e31c153cce45889470ffd043606882c5021e19940864e9d918220844678bcd1356214c18988d49b9b0b8c74e8dcd0a1a378c4314dcd9d3a373406c80e51e53218451d88629b9b3a744148dcd0fe63bec79488609e63216c1d98f2d8906196411b86e29e533b4c4314dcd9d3a0b8c77d8863094233e611b802f05c62f04588884110d60c642ea87091e211c9e0d5806c8aa7077447d40cf937604c4067883b105a33e441a40cf9de6033c46a868f165e36f45228e2b0aa5033e7798dcd090a1224330865908c610b41d986df1122188c67282b3056a1c9c0674dcd9132230c3e088890d1e2cbc6de8db11d92136c2658623129e069c6e6434d9e5a3bfc7858ef31d6e3b245228b2f0d1e36f4763840f09962fac311834c9a6b17444bf49bb937620ec3e3887d114a223c4608805033e34dc2428373033a19845e88d35056926ee7798f291dd21214244865908c210b477686e30dbe36c40cf833f0c460ddc2a2840513753ca644487ff033e06747648373067a3ca2797cf2d16da10bc28688350f8221dc4534f2d9dfe3cb4371833b108a33e44264f2d8cb21a6c242884c944b0cf40418cb9144a253a795c23706e53ca62028c090f821ffc65c87211ace1b7c311877c9e4f01b41ae82cc9e4b3bec2504f23805206dc0874f219c12230a78fcebb1abe3c76704883c9e3706ac7474f0181c63c5274ecf011d3a038c78b49eb863227aa78cc3fb11813c5e1718f15805e3c4e2ea8f11931e083a787c2e31ceb0b3411e835d1ce93b9e772850d1e1e357c7738eb89e1f36b43f74ee788b614346af87ad0ff212142a08ee7098e0c5c4184e9d9e1e0cd474e4f0f9e0200bc17185d5041e3c3613d83709e17209c5e688349e1308f40364f0786d209bc1074de381ca378a782c6570db6168a781c83b1abe2012780cefd09413bfe4298be78d362f9a77ec0e51df71a2c4ca4ef987663b1277bce3f0c0a13cc1ff4e8d8d4e3a3277ac7fd1afe22e2779c38d071e21dc28684829de31d7c3958ec69ddf13ec6f64eed900a3bae1d987f69dd3006400e84889dcf357c4028edd0fd93b9641a87ff1abe22c2418c6650cda20c2771cedd14753b8618c86a71cc20b5c17f81290cca08a469483fe9dbb3b24763872f0e5a01ac76e4edf84fe0dda76ecec90dca0dcc31281a70e393b6e3098bca928318344a04ed989e6055a580c2dd16013b5e13b85b69dab230c1fd88b89d6b3adc75a89ab117e2f344284ed389b235d25a1c8630a1a1a245a14ed185aa21425a1ca9d0cb22d0c1694a9d8d122a744f44ecf85c61a2401785cd041e09ec54e8370968f0b8c5a3419d833a3732766c18d03361c1269bc2a91a6d3b2e1b8807f1709154e26584db0bb2154a764c33f19253b1e66480df014a0ad2762c50d19753b0e00c801d167a1f02760c2a901bd3afe34b87789d7b357c75dce09100d0fe61fc82b29d731ffc5e687f09d630cec60e441b88363ac275bc8c3179a215275ac81b179a2032238c39908e22a9a759c1930a813ac61d58c749d5f1a9c3674ead8a1a3aae7048947100d3a1e171868905a636fc7434ea99c56154c36f410d821a0b4a753c2db0aea07ac70d4ea5879e28e40124ea383be2072750c8230642201a74fc6a90d560ffa74ec2e305993a6e2298b62937f038c4df412f807e04ba5bec6a916f9) (q (ReplayFast.packedGroup 6 0xb1c16180d1100231cc24388cb01b20c4c0818114846f03444a387f6829b199433782e3029a14344d88981119e22dc11b888e93030b8c162c9bb0a1a221c5e68947108a0b144c049bb8a1a0b8c7a149b183f21744498414d8d1607ac0a688bf0ba237da0d5c1ab019d053646085bb0ace053217cc2cf0ae2386c17c81d888070b8c4c7834d81c60b4a11bc399147625d406c8df883570b8c64380e3035506de1718d4b0357263c484414d85c622c444483990b16076c0a687ff155a3b2c0558afc829b0b8c0688eb4819f0b8c0678689168e26ea067c0cf106e06ac40088c910ca1f0c43c889d05c601d477e88bd036e222c780802f05c605320dbcd370b7e0ecc7a18b6d0a2606dc00f83cf07a2100c0098ad90b42188c47841b79e860ecc2df81b701b2121c65b86610dba0ad46488372836f08dc5308114835701d477e80cf117a232441b88b3069a14540db81ab0e7f3d2c46341ab805e06ac07182e30b761cfc05582bb148e3a8a39fc865005e06ac07182e3022e3ca40c48817109d06de03a80cf10ca20dc459834d0a2a116c09882e301d6222c2df83b3090e036411b81ab003e0f441b98ec701021cb439f41ab85c6044c08a80ab036e06ac48982cd00da0d6c427434d85c63d0c51d888b01b200bc0a6c1130156244c787884e819f0b8c0a680cf168621ac1a68d7f0fe50d3643482e31dfa218c28689eb1e86038c78a885a819f05340678b4705c633140a580d91449052e1718d58819f05340678f1f170e20ca067c14d1dfa0b8c0758cc50a1a052c014802f069a033c06c8995847a3c9a0a5c14d1dfa33140a580d90a1a3ce47798a3b1daa3ba444a8bc2819f331428680cf1e323d0c67c414b9dfa2654171807501d6044c08a82cd0356052c49489b11afa083c2ea8ba8932b053477e8cc50a1a3ce47798ee9132a036476a8489085a2f0a67cc8911c12221a662cf2111612e1e75e8ef4829b0b8c0a68ac7958e2d0e5a38b42958f0b8c03a88691dfa218c2868f4310b63c0401782e3022a0b340bc8f14953b3c044ca49eb85c614347a18cf910b505364f5814c944b14342428659153903f62e380fc93d72d1c34482e3137736fc16789bb005201b42ba8ed693770b8c418c6891b7e3a121efc2e30d122d1c33485b71b7e0b3c13b8e8900d905360a68ac70d160b8c7728f030a1a3cb47798ee9085a20c4563868b029a0b8c1ef802f1dca143403a80eb1dce331451d49819dda3cb2113c0e300da07b41134831944a1ff21efcee50a1a3c0c4dd80191e823bcc0cf8c0914490536563814d13021a2c1ef89eb1e150f7e3458981005e0b8c03a8ef307be1f1c45288b7114e3c6442980d91e110f7e4c0802f05c601d407583df0a1a2f344f5884b1dc628ec196883101b2131c08980ab157127ae017866d05c60c6450f8f1287bf1a2c4c0802f078201d47a280451e2e0e4c2ea83de93031a2c1718eff00ea3bcc4c087c7114a22dc460888f114e0e6478c885312ea036418c8709015639fa4c0c2e3130214347478bcd1e5a03641d9884513d63cfa4c0c68b05c63bfc4448f4511620e640228f16829b2b1c171814d005e3adc5c3898110712e1e171802f0d162e1c69a4eb79302233a5c3cbcd0a1a3ba433780eb170e212c42888471476174c76e89c910192e1e28682e3005e3cfc06c8a3b1d6d0536563868b05c63bfc563868b1de619b40a687c7114a22dc46788c1111e229c2868b8710a6131c18c8d16829b1a2c0a689eb1e8a2f344258ef9108927ae014866d0632287c036835b13d50536345866d05c601d469a850d179a3a3c06c8113022a053479f814b1a2e214279fc2e300ea3c2608a81b70cda0c6450f8f089d1f28ec24483b3110d35f63368a1f022a08f47474d359a6a22fa563cd7d158d36b62ea8f3e9afb00bc1718dad05a5040e08182cc996717544bb4ac785c601d41df8acd158e0b8c6be8075077e2b346594f179182206c0ef899a99670b8c6598eff907620b47a3883499670b8c6598f450a1a2f3477f8f43108932ce1718a030d4e0c6450f806d005206dc08b81150156036402282cf066a3c5c2868cb29e2f222446088b1103616fc6e1c39903be2aaa6becd7d1b863bf47a588cf11421f1443d8803144a22fa6e1c2e300ea0efc5668ac7958e0b8c28689bb01b20b4419a8dc3183a3bb2563c7ff033e2b1a6becd7d1e9620e445087c510f6229c42886a70632287c78b4f4b85c600bc4c04ee38a1a2f3442387b3101a3b8c4254d7d85c601d41df8acd1afa3d2645f88cf111a3d1e2868f4387663cb26becd7d065a3cbe0fb85d11a3e0eac5c84d7d80ea0b8c1df8acd01d63d0c5d4cf0b1e8a143477f8f451afa2f345d44d7d9e8a35f45e688449afb3d142868d7d08622f343d9880d1dba3cba7a2c8990f8221dc453884c9e870c642e882e314061a9c50f891580da263c48a4f418ffa3bb47624f2d83e23cb279fc45307c12b360728acc9e7b05bc2424f3b85ba378a79cc8b71c122352781cf03116d3cde23c84770732131c68b8838970f116c5c38ab49e630c3c4114ecb82623b2a792c06f06953b2e4618d7f0ffd3ae633d8313058539fe0898111047a02340364e758a1a121260ac40d1a7928960cf850d06ee3b241b98545080a23745124bc38d1e143459784db099636c46de8ec90c46253c0d3837713f3020c2a2499f8a16) (ReplayFast.packedGroup 6 0x19468b4bb5921e20da5bac839073217042c58aab0ad203040588bbe96e70cac46d4b298656034a3c8c4fb195106de03a803d0fa219ec3f1807d06761e443e9407d8cf628441958dab06e500f601e886100fa01d443287d51bd621aa03ec075007a21843ea80c316ea00f4432886100ea2dcc03e83350faa1a9c59484d90fe60c640db886703be286c4074baf84ce168a5b9c03d10c201d453f87d48797186436a407d807a01d443288610faa030c3da885900fa13643f982b517ea28bc420853b036e2dca03ec07516521f52013c47b0a8e03e403e8c0d0796110401387110f012e7e27d84f317592dce07980f916e6219a4f2c6a713c92e1e1d0879e96db33fc5cf48df99fe237a5b4ce2307fd2bf6639880093df0d2c14e892491bf2c9c15a84cf18411c7e35383190e3d106e533841b18e920c633b84c71c6d182e5b28e3314fd08963058225049d1ef61cf847a8eb318141ff403d80ea00f43de87df11661efc43a8895117206941bb8ef5114e09ec4258ec9121e291441885f10466076c3ac88188f7b00f403a87bd0fc6227443c87c31196030c15a8b930cc20aa426784e105762a8c52280130b0a1e7c58787790e8633fc0f347bd8fba37ac061887f0f921ef426a8ad28fbb38243f4406b8cc20aa43ee86fb0e1a009a01ec075007a1f8c44e88790f8622cc0618bf5109e0ad415d8ad30cc2301c55180130f3e01ac5e3837306ee03e403d8bd080d71e2c26386a70f8622743598131063213ac68b84a9118e28bc0ef8bd11e4a207201ec07515fa2d0c764803d098e01ac3ef8895034a243c4538377067a212c41888df0ffa02ec4ddc0f900f6001c66b48df8d4e0c6468b88b503be2db2418c1a505660aec66c82a9017e2f4437d807b02061cac5f980f680d701d46af84d50f7a01ac3e647bd834a2b9c5b287bd16e62e1a035c4c700ea1f6c45387d30d4e0c6468b87e500d6077c4dd406b80ea1f6c45387d305660aec15480cb00d500f603a8ec916862bf462588a71062237c3ef87fd034a243c69b83771ace0cf401e48df9abe2da4569483180ea2d0c57e8c4b114e3b2441887df1096069448783770a8e0cf46a2808313de206446f8cd8906301d45a18afd1896229c56988310186032c3e9806b80d626ee4f787ce80d723ec03589ba97531e7c1594b878cc20aa455180090df62c3c3958769074a0f2c1e385451d8a2f4a5b9c66105521f7455183a10df61c34395802700a22fcc03c4b6d903227be35989ee968f15bc0ed8c9496870e3c1c5887515461f5a57ec0190f7e1ef43d54acd81a2364a4e3c6051bd91cde1b9807f04c22fb45c2471394ce183427d88f4821b04345e544098b96271a09fc7190e0a34e41fc403d8a8e351404183f90e3a1c5c39b8713024604f409f80c5081208c401e49c78ada271a564c5bb15912b1e2e08470944b144475949f98196323a4a4c2e9129127ae05b8c6a850f10c421786e4821b0c64086424d850e09324ddcec906e20dcc13e827f0e3226ec26a853b19721b8a4ddcad3019639024c0c99b10d104b617f812d060520c605b8bae8e4f0cb45da412d82fe04b238fc6d11c7e1b3c27985398c0a30c21efc605176106de26384d7036d0b1602f875b050108de0c98e5e836f21ac18c86a71a2d04360948ed88217076c2c5410380fe27e2067c1df1a6501d60678075117503f66fd88d280eb033c466807505c603f441f8103101213640868029005e042c44981b71bc6231422d83b308ee2cf40558b72821b033c07e8075119a040c40484d91dfa231422d810d015611da086c0cf01fa20fc03a82e303d623340818809022e352c16381cf0cf619f404988d911a6084431d85d51125040e41f82e301d604c44ff8de311b2231426b8103005200bc449810d036f08dc46b410d88b60ecc243848308ee11d40b8809b00223324066871f0e55040e06881b681fb033c46688ad11021f2c0818689168e231407e802f11260ef464e88d30b820e645548ab5016e032c26384d509ae13242bc88d91c1e07441ef86cc81fb033c0818b47118a21b407e88d3021a02ac5548ecf1125043603a8a808207033c4668d5f10120b8c45687cb00ea03ac46b8efd118a116c081801f005e224c2df83b309062cf41e8850f01b214e421f847701563324088872f0e4e096438e4103819e01d443688cd1abe202477e88c508b6235c1718103098e135c46c81d1021a02ac48988570f4e0c644128d1711a606ae0ef82ba821b0b8c086811701b2062424383b311261754107827b06ed040e22d8ab508ee02ac1c98113022e03640c484870a8e0ec41e2843b07b6224a067c0cf10ca0b8c56340cf819e0b8c0818029035608de3448a011d4d06ae08180cf03561a2c332802f003e08dc41882e31e92260416288b703d6236c1638e9d01a226e47564981916222240f582c70156034455687fe846f1994337802f136106ae03a82e3020600bc1df8acd003e033c0d5823710632324459888b117a231c2dd83b307320f3a11bc02f005220c428682e3046e22dc7a18886846f2b0c19a82e3046e28045e08852846f14341718f43128e08dc79987f690630b8c16980fb1e663c1a0d5c2e303f219f417c82c282070b8c4188102829b25544bb4103820601d477e83c11e9632ca081c07505c6033c0d586650d16053446488b3111622f40f5845b0766))))) (q (q (q (ReplayFast.packedGroup 6 0x3640728cf11185008632986550c0a18f200ac03703c2008400a4eab8baa3aaa6c5c5d5131e362c0364ead87820f72755c98f04113a760fc8b549d1313d43664e7f8d120b4c6df80fb1d09397e24f802f12c2044c07283c09c8306ec06881169c0300bc2ea844f1c02369c1d783f704e138de2ea802f041926f64de85928e97159c1d98e37177236c4397874b03f91b6e32b86db1e59164e33c85d10c1a226c2c94e3788b63cb43318b3d0a2a3b026fbc00d1bc6223c1e08df69c3b127c44b8111022e038c73c4e1b8d1e233c4998805135633e44104e0f88b625d423a80ab018e02d427184d1058e15e40854e05893e00bc2e9814c9bf317c45264dd38cf6374c42249b98b3e00341e08df913fe26e46fb886f0f72223444487f71026116c3708db10dc6188c6c98b8b09c60e7c23a4d938336364a6fcc59f078222446fbc49f005e25826f9c66f0bdd36ce041807b07a136ae2b88c949afb16fc6be845b1e860ecc24380d91b6636ac32b86db8db616826d5c5150a26003429b86e11b62188c6d54db38cca321a6d5c45b03d60b1c0558c1908b602ac5548c0711a2310c4dc819b103e364e13f83749afb3b0c14388c31c1622fc43b89ff137221342b3839913362acc3ff881b0d3631940f082331b6223ec76683749ac322343fb89ab19f2204a6a9c3c112c317544b049b18ae226c2566c8bf0732266c4d581db159a206a69cc8030fea1ffc1cc8ab30766144c28a85f9147236ca69ac803103e33e60fa8acc97e30e341c885a09787116c2474adf8d1236fc16985cb15be03a25aac60d113632525a6c66519450be61b582f916992b7e3458dbf131e374217cc68b0d1e1b6435d84e50f9a07ac16183270f9e0be456f4b4d8d1e00345a687d90baa113c5aa87e503f20b0c35d84e50f9a0c44193857100fa08240ec860308d92d5634786e10d7226ac31085f11be61f3a5a6c7e10d1e1f5c3d58f430b7e0ecc3708db10d761ae431184e10be22e2c51c839307321f940f58b5495fb3d0c2df83b30dba32da2d3cf430b7e0ecc36e85a695df2bbc16680e301f63caa56fc9ab0fc9283e1898f3093471a3c187831112661fb2156c7d3061e1f3a0dbc1eb02772bb4161400d801a06dc36c836b007a20dc15688cb00ea1f8c195813b0c9d0ab6006836b0db201d43f1803d106e06dc09d82ad103a21e43e1889d15fa0c444278b2f09c2133c1b88bfd133f09f45b6413b8676213c1898311027506de00686d906d600f441b81b71426232a327cbc706e506de0db864f001a1b641b580750fc621e43e1889d165e1384267892b86e20dcc13e819116d906de327800d0db20dac01e88370676213c16d892b119606dc0ed8eb8925726ac50887dd8cfa231a327c00d0db20dac01e8837103a193c37a88ca8c9f003436c836b007a20dc40e80750fc6193c3e1889d0d1e1b843ee884f17fa0dc41b9807f17691f76006881d008a2bf2327c33506763084427460183421c62156c329064e04ee57e88ca80fb07cc507400d8db20dac01e80750fba382403e883d0fa20694487833b001a209c18b831906ee202c3f78231017a268a006c07d0db20dac01e80750fa206944178e09107a1f740ed833506760cf419f88270d4e0c0408c800d0fde287c09d80f301f2007c0038bf11e6e20b4495806f00da0a3c6a9413b80fa1b641b5803d1c1220f419a833b104e01d43e887b1105e1a9c1808119001a1fbc30081a5133e20ac05880c10276131c26a846f1a2e20e42bc88fb00060ab475f86628277030405883350676209c353830102520bfc0d2882f10561ec436c864f105a373c47d8bd0801b069405e84d9027625bc0068bc280fb2b7c487836b0db201d456f8e0900fa1fa212ac15109e601945a6822304a92b7e1b586d900ea1f7470482db15bd2f0e0d2802695bf0cec19a81db15be1f4c42a81a50cf61bd416382c3101a02ac1958377178608c44d14adf9d722b7a662c0450fdd1f7636c836b0fb932e618781fb0585327600c8e1c992301143e74c758c2219523eec075007a06dc78e87dd066a0cec7048adf90aa0b6c28188c31daa143406c8eab05a20c447028ade8a070b6c2814c6b86220b02610c2db15da323260bc045100d2dd63f48b750f9d1f7648787dc941719f45054c0585b60b025bacc730fa6217e02287cc8e5b108c48843cb89f60f2a0dbc72d10be06dc5ba832b062620045ef884e97e7196423c4ad7980a2b5a396c85f16ea1cb40db4bd39b7e3caa396c32b06262f0c26c81a518261cb41b94bc3834a205c3f84bbf8262034a396c1a50a8e1cb404183768e5b06942a0850d18121e24624833d067e2f4438c872d01c233b45584bb584c20b125baca1310bd2a2e60b82c490bf06dc01e8837034a217c1b9833b104e0c64545485f807a20dc0db81a510be2a2e3f780bd110b13644b780f90012009a42fc03d106e06dc0d2807516ea20b41b983350676209c35382ff1cc21804094864f098e345c41c885f1b0e3b8242fc4c7105a1a2c42f88851076266c2398d6090bf1a9c42f86050da9193e3538a1f131e17542a085470a1a10ec41a8a8b10be2f2c44286130c9e2ece13a863c95171814545485f8d4e217c6948bca90bf13cc42f4b75906e0694417882b0f622ed419d833d104e1a9c5d984c71a2e2dd25d9c6a710561ec441b85410a8e2b1c5d988390bae) (ReplayFast.packedGroup 6 0x283c3b788470f66211442a88270b820e643478b2f13d636d42708c031aad1dbe19a82f90ede224441e82e31aaa2de446186db8db623523b7c33505f20cf419f868f1ade2914597893317d63b9c2678b751e1e2fec23e845b1d862db4601886f0ebe1dbc39583b701be121a601c45b07322aa406585790cc60ac42c54b6d88fa3b0c7878beb0ace3bcc437877d16da1c1c0658c0297f71a3c5f58537198a3c045f5875f17f63aa2662c2f90ace32446628d55111133162b38dfb1bde1e146aa887696eb33144054a0f836e15fc19d83350fa61fa43e78c730f9a268e70283ad187115fe19a8f6d1b8e0be4067c9ab112220f41cc80ce85f316ec2e0857f111d06de7b4833b066a06dc3ef884b10320c3c17c41b7855e0cec19a8b7505ba0ab40db8f2b10a506de16e8a0f134606da5bac33b16e93da67b683351ed226ac79588d49edf1f4c550884c9edb26ac45c4f6b909a0c443ff4aa185ba2a827b4c2af055a0b746e34ec187663b047a146d58d4e0c4c36a4f678baa0f727b2c5cf00f93d8e16d81f50baa372a7b0c4e107e131de63b8b9309c224aa281c3350a053cc616d8f309ebf01144104f5d9eb61fbc18a880a9eb70c4418787ec9eb30cfc19e82c49eaf15bc72a49bd8cf226f26d5c1f91b552bae5e38aeb10013d563098c309ea7183c2ce4c63948a2cbc20784a918c52b7633e81f905b62b727a8c0d914313d3e0618a370736237a7a6c5ff0bee1df238bc7170efe110a7a4c5d90ad616826bcce231af2384c5464f4183c6077c7a04f458c2e19527a0c2b5148a35bc67382a90f0911862548461090530e62248617187138962b78e2492c300bc4b04e7f8366353a4b0c9611bc60f0473f8a809e2b0b8c1ae8f14922b0b8c1ae835b122938de1718e369e7f0cd46a94f3585c63cce017897e9aa7127c171802f1aaa2de46a946c1866a0ecc3608b3c9de70ecc5e18ec18dba16823a5c6151d811c2e38580248db70ecc36d874a9c372b446d881fc9c0b0c545b78b689ac3184c4ed4d3986d61b640474cf18d123a1c5408aef80522802047c6890b963a9c0f5808f14012b360f58eaa936320140688f351c350f3e79d87c0855b00341568e0515de26c44038f3b01a206ec77988c311220ecc2df8cf1021e007c1e783991e6a23424d8c2ad001a167c79989b1001a3814577859f1e760f040a68acd196b16fc2dd888c959b003429b8beb1b6235847618d39159a2f0c1d980b90dba0cec65a85a09e670ab40068e0515de3ccc5228f398be23cde2e8807c9e6700342cf8db117d63cec1e08ec3029a35842df8d3901a23cc618889dc9a731ffc69c8bc29c0b167c3478f3b0782230c0a688910b7e0ecc36d414d893e17540a64aef8b3e003457789b18cfa3cec1e08e0513612bbe63989b9066a2bba4dccf3b1afa26e2577c1eb15dd324600e801b0b490be60f7813a855b1fa417c82ad0fc90be633e81f905f20b0c19d87d3062231cc3e642ad8d1e1f5c3ed87ab0d721ea42fd833506760ab44998c910fa52b5e1888ad6993b07ac09d416982d2028c64e47358cb62faa305c33f1e1e02f40cb860b0e6a2f4401a81390282048e26881229e5b19ec19d87f116e70b6c5b94f2b85b62de2794c2db1ab1286616d8a189e4f0b6c1664f2589320efa4e4c6790cf620e22e3c5c713912d46055849b16a13b5614387ad1daa1fc2542c68905c619cc54285b69dab1a6c05c86e29d6f0c6418b87ec81730dcc1b8807f1d6d005605c8014829b00bc0a6428d8d120a32655c5c1195538d634a8e349d8f19ec76a4e958cf63b1a740c6851d012b6e2e68ada882f1a2c74a406b882a105c3694017802e01aa34cc68f0d313c1e1c58f06802b0e7400a428d85be0a32507c2dd141d39fe1718e7e9e430c4c5094579872215e2753c6891d4d14be342852e84ab0cb412a413b85ba04ea69ac2e91a693c7e3448e7a848b1a0c1224adb893a2b6a65cc67d1971089618b8224929319f44a444098cf210226d6c02d1b59250633c89409e3b0c3c2ad4f198d421b42730c6a71cc13a561708e9480fb19f403e4e938d063a4a731c6851cc52df63408b7c94bb1a2452e4e538636394a1f9c2e707e5384e30a8e129c33183470c49c98ada272278bc6f50fa12d7e27c84f509de1fb45af87fa879719e41e54f0f816e3c2e15482b49e13039c0364f0787f23ad415a4f03832e02f40794ef3893e3bca507ca0f036d3bc63608afc96db1b742ec8ef114751ea634786e1001a14dc5b6837104c21ea25b6cb2f099e13843478b110dc20dc41b9851504c22db403f82c49e031f5c2bf887c9dff1f3c6aa881a9807116c15a82bb0cbe0aa42d181fd180611e277cc0d916793bd61bb81a119993bce0178e409d673acc42842ad855a1f4267cc2db19f1324664882e3036e1e9c4054c9199221f32759c2db1d652b5e16d81b68d331a5c34c865915ad3b9e27085f90d6d186e30d889b13913b9627887a49d1b1854746460183221802771c61307fd35263598d4910261a8c3528ed907fd3b8676c8edd8d461a943fd4ed989ea18743694ed78652204a76ac6a706261b3c3688e3f1d97181427783fe9d8f0ca430a89790da613d44ed4ec189f20cb43694ebf89de1fea75ec4f913c93ae628a87049d6f059c5c24c3d832230f2710c38b0722161a6bccd791c4230d275ac0130f3d3ace1938d7699e3)) (q (ReplayFast.packedGroup 6 0x1dbc09b88b5029a20644d6819b0b7217044e0844f110d066e17188950f7e20cc1b8837303360634162825d04c21b84372865b0d363c1415a82d5116e02ac678414d916a21d43df8895029a20cc0ef837106e60fe413e8ecc829b22d409b867b12f60c4c425869b05d21efc44a86d906d63cec4588ea7116e0f040a688871c363d0c6d88d930e923ae209bc8b510ea1efc44a88b90e761d5441983731a862cbc09b8f408eab206442f8f3b0ea9217e17485d510bd1d563478875112a1ae459785f10bf217cc269877d0e9e1b8431088b1110e340470d88b68e7722e439bc9ab11691c3e44381eb1c6d0f7e35183fe879f1fbc3a5880a836f13bc58d415f8b0e103c23a40fb899e314a067cd610da5023e085876f0a6e033c0db808f0f8a21ec45082e301f6200c0dd84f90e4e207c77d837302ce058c5f68a3b0d322d4445f40fb811e042c450887b0f8a03ec41c80c902220ad41b883730cb6066c0c686e104c23b3471982c481f71b643b780cf036e023c08582e30d663cec1b8827b01f6233c7008d7d111903ee1718b011e5203ec471408f836e033c085876f011e0f3c387873707be057a39bc371050e14dc0ef827d05760acc0558a2f01721ee41718ecf1cbd1c3e2e0839913d614dc387874b0fea1eb439b42259d6e3b6411286d3086e3afa387cd3303be1ebc4088736879f032408882b506e20dcc7878d3f03c6077c32d819b031a0f7c370826111fd057e3fb874b1025044606482ba811f14dc088808f0fde13e44eb8727105a202c17187b1050e0dc41b98efb0db6057c5f6883b0d361a247428aef104d023e35986d906d60b744ff8f3b011e20141e08d7d029a1fda047c2dd011d04461e782e3022220b424f896082230dc41b9839905c61ec414385370312066c0c6899d106a1c3c24d80e5058a044413080ab17e61b821e7c28706e20dcc13d8189079e1cec4ea844f09de341a39dc2dd0d661ee439d8f3b04fa22246e98ecd0d361dc44dc83b71bee2cf438bc0d91e510f3e2e082dd0cf60a1c29b899d079e1c3c4d68f3b0ea91c3e0c6819b0732170436d827d1d9a248c38783cd1d4a1c5c0638c0c9363181475f499d87322aa409b8ab48eab0e6414388111c1e206a1efc44f093e0dc41b9827b031227542b084ef0a0e1b9431083df0ca11cee33d8ed71a911cde1b883731a6601fc0f181df161e1cec3aa81a900b20a020dbc0cf02161dbc29b87ab0fb61f940db87d10e6e1f3427c87270f9e23860ef8efb06e60acc32d8bec8e6f26c43b741b79d8e3a543e987cf0d361b841b8862104f606dc3f386db1a361f6236dcab3046637ea0dbc2db15bd033e06788d1114221ec3e281b6819f2674085876f0a6e033c143837116b21f2442a869b0e6e1b82067c99d11c2042c3b7853715fa2d64403837104f6033c2dd85c111aa3b3c44840cf85c606ec15786db06b60d74036845500521bcc01f8823041e175406746db85c635546a98b7911861b6c4484b598d1e26ac280c6e106e20dcc130807f17da0a0428081a895fb042c57e883d105e1ec441587a895fb267447082dd055a0b744d1880711aa034467849a385ba268a4cec8e10ede267463988d0933b2bf44ce8a9b05a926764ce86d906d60b741568c731d4e235257ecafd019234fc63988911e2a354a57ec915133b31cc41e491585ba0ab463988d50b96245479548e18fd21f6c3eb87ab036f1ea4085c76f0a6e0cd419d81b70216212c4708da30ffa0c647118e2d1eaa10da470c10b066a06dc3ef833b1096382c41988b5067a0cfc3b78d5310ea1efc44a87df05f2221c1718d55027e2de4458819b116e0ddc1d98db2821706dc19d83350ede267408588e110a2209c16a87f109f21c9c4eb880d108a077c2e083991a6523863b78335133a238457e8d5311192c7627c83191c4610dc7168a4e95fb0cd41718d5516f222fc36088ce91c31dbc19a833b036e26740858d53066a1dbc4708a9505f21dbc57e81df1d6e2d7c5ac4afd856634cc57e8b1c96b33adc71686d30c2a2ec471187ec95fb0e642f884370fed2a563f784f9063210dc7118e2d1db5238619a86a711c2032469f82bb03be204c18b8ac3141f19944bc48e1866a0be4416833505c635545bc88351076159c779410b8cf627fc7058f6f0fe22384085885091c3382c16e8aa10db2113c24f88e1098e13d42778ab91c0e02ac3028e1d00ce18bc29a8651152a1582470c49f089e15642838cbb07620532085c7b3108e0b7417c884511c20e6455484e309a202ac05a80c70af2042c163499d836e0cec19a876f0fca1f4c76387d1133a1f344d8cd811a7e1f6422782bb03be17544e087ce933b0c6421b8e230c260ffc27c8e2c836f267445c876f16b206da4cec76f036e131c4ce8b2f11a126764ce876f066a354c4ce876f036e131c19a8b2f11220e6455a8d551185268e69c89b0933b1dbc0db8b590fd11dbe36c836b00ea00343ef41b7866a06dc3b78d530fc91dbe0db8f3f0edd217e017899c8edf1f7c3f4833b0fa626ac3e78c7310bd15fe63987e8836f0cfc19d8335036e223446888b510a231cc401857f1072268c40f8f0f165e133c52288a110f61f9419a8f4d0e62037c1718d5516f222fc57e88ce8aff1f9415782dd055a34e446741b7866a06dc3ef888705f20b8c6aa8b79116222dc2b38ec0836f06dc2bf833b066a) (ReplayFast.packedGroup 6 0x311c06183e70f6220ac4cf42c9821a048c1b981970ab6201c18887c903220dc403f800d0a6e305c411827d059206a22adc12306e606440cb837100fe04341f6868f165e291437084cf09c217c413085d9188e316c05583110ab626ac5058c428ab70c4413d855b1889048e19f833d02461b04639833f067a048c30586c1821a0fb43e4883d10fe030c53f8b65146a004c30d8cd7187a0ddc03d8ae68c17048c19e833f021a0fb459784cf09c2182c67f86c10342311c06187b110563332360cb2f09c2133c522810d07da0ddc6098233133e29fc415460b948a2cbc27084cf0d1e048c19e833f021a0fb400685370c1606841f38bff17aa311c61e871d0bb617643c986df1802116c4ba866316ea186e75a8a7e8c17048c08683ed02c60f9e0618b7482470cd408686c102462b5c403412382461b0408683ed067a0cfc5978cff1356133c27083e70342316c6238c43062202ac50543e799fe0ddc13f8c5b15ba310a091c6c1021a0cf419f812303420f9c5978a45099e13842f8860b052e3c72305c7ed188a2b746b7881e82470abc3608f5d02460b2605582c88c0307d460243ed97d61a3c45443e7982e208a1e7c5790b15048e1bb827b066a1b04086812302c61a3c5f5416386ee03e403d8c131eb1048e1578f5d100e208c5b781ef1af1043600685370d660434091816302ce0cec34d8bf517fa0a1c1b883730dc21ec4415807f04c201a437241678fe2209c3a58a7f101a076c0ef8b5510a1058e091810d17be058c1e78826824719ec091816717aa1eb4055860a82cf04340918f2d06e200341b9807f032214dc0b3827d050e1acc3008725035233b41f383ed09d63122305c32b142906a61438bff0dc9059e143867b1816059c40687af0d362a2a0b3c9790e963b82091c67b021a00340cb80bd17be3c0c1b98377182603e45ff884701b20cd419f833d00f63a7416d8f2914320b144288853109a182c2dd8e0e821b1acc006853701d61c4c0d481230c360a1c1b8837300fe06240c8816704fa04340618b4317aa1b92086c2870d6614dc3d8882b0fde1b9427c8319086e02ac71686130219186e09181a90e26003419a8167152a29fc0ed81df16aa2c7440141679d6e202c3d781670cf2186a11acbd1187a3b7a091c7130d4e0bb40cb80bd1e06058c1b98377182603e406c8335067e0cf403d8cc3046a028c1e7882f0e3205a439981231571182e03d86db1b410f3e05e8bff032e304c1b98b650e6a182a11ac0bd027204f411a8231098e29fc5338839149a20ea0d4c713001a08b418b816303520f3a0b1c197017a0dcc1bb8c1301f20cfc19e807b05020b143ab8163105d1c4e006867b06261b0430d46e58d321e1c37146c1832e3c0c1b980d9066a3c9a30dc6a70d9e1b4471f8ebd136108fe370823f0dc5169e01680988b2718143fd450183d60bf616d8eaa859307ac602423f97f22ed20bfc17f05ad089650382fd0cce087c1648155047d059e0758b4301861a9c35985370352207c3f6881509f210dc34c8e2d1762388c094833502cd06a630a82970da6089426381db1711059e25380eb1686030c3718d7b154638ec6038c19074213ac2b48ccf0f1505365eb88f481731b040b381310172023c3b7836b029a183433c8e9d0b26174430d832f1145059e05c8111011e1dbc29b81a90d82059c280869b029a174430d880c835302e4088808f0ede1b040b3837104fa09ec047876f0a6e18340a68ed509f2299c34686e10c42174432641678db20cd419d86790c1a226c0a687f10b261744171871307561a8c2248b7904e1053635389bc81730444047814d0172059c45487c910463d2c1b8837300fe06a442a869b0dc22fb45da41a98b4e06a441e45a78ba207dc5c88393146a03242d3880682cf02e40a6876f0a6e059a0d4c2e91971059e3478c730a0102e60a6808f02221dbc29b836b045a06a445487c90172215434d86e306e20dcc0b3827d1df63b3409881630662252441e46c1811e3d2c08840b983521f24454814d02221dbc171837106e609fc13e80b91d9a058c48a883c82c703247838a3481730dcc3e488a90a6e2e1405c81631476378c46141a9829a1a3c5f5876f0a6e1a3c6398b2f099e13841b8837319fe09fc13e8bed03522e1439e82ad8f6e1d7a0a6c76f02220ab40a6808f066a354c19a82e316f229142f886e50d823bfa372c5d103ee379c56146c190261b0441045a7862a3cba156c33505c635546a98b791186224477888d4829b1a3c088876f17d6053419a82e31aaa354c5bc8c730b4e0ab44d145a7906a20b4360883a829b1dbc088814d066a006c1718d551aa62de43e087b90b4e1f1a0a6c1110ede0cf419f833b066a05341718d551aa63c0443b86c110dd15fe35284ef14cd04462bf808f0ede3a745aa87d103b60444047876f16aa076c74e87d10cf21f3475e88f70fa515fe3ed87d70f561fa43d4857f0f9a1fa43ed87d70f56023c19d833f067a1f4c02287cf15ba05343e843a991f6086e065819b83ba0aea0a6cb2f099e13844cf8f0f148a33fc1bb8f4d129e1de43a9807311f6077410d413783da3892085c3a91ea5023e04781370ffa1dbc0a684f902161c9c40c410b811e1f7c09b87fd029a27fc41988b50f7e2254085876f0a6e23820a6c08f11721a3c09b810b0ede14dc280808f0e7504de04787df0216))) (q (q (ReplayFast.packedGroup 6 0x209c33d86ef0dda141c294862d1c0e38fc19589470fe11cd63428003000a0cd439a80ab017a1edc41e87ef0632388c3c886ec8f6f1a144518f31100d1cd60868003000a1cd441787b1106e0694297806f06ee097c3db47918c5a1e445e548df800a230c41a884d0cf60c4c78c8e3f0d9e2dc43ac48a38cf60c4c37786ed1c7e14a440ac62d07fd079e00289f3118620d4426867b062638fc3678ecb1e31001635086ad10a9000e086800503ce000c41f43c9821a37ac46680c3110222b43e58b2716ca131c26784e109ca0aa44048a7f146a004c1c988df11e220942eb8c39062a388c6f641e783ce205435683c91bd62fd4427481583ce1b041e447b78b5229da3a2c44d053a3d12360cdeb0f8621e444e80c3056a2c9c32d82a709c21394427880114fe28d435c81db002617c446f89ef10390f2600281e7106e2eac00281e7106e20bc36041e78792000e061810d01d60ad4593865b054e0aa42708a7f0b522f545a18a350d72004c2c286fb00062c3c3b087450ed20d1c1d2805d1e9e079a3d4c42f0e391e1e23e8ec28e6705cc79e45a982ca307a1e4c005066a0f2435688270b521aac3548bcb0d0a1d543a98713106916a63bb87ee8793001434283350b4e360c4f986ef0dda018422a88350a0e18c43168cbb147620ec5e5816f0766100441683c906ee24ec0c487330fdd0f266da806f10561ec4417827b04be267c112880b0c22173c50643b58b52168c1e483b4855b22641564225905e1ec4415860b10710106020822514411b9e373875c8e7b1aa4355868d06d603ac16d8d2d0dca1aec35c84c70be21e1c39e8449089e1fec2518dd88e7b1bc439e855f0ab2334c0e589f10946175450647878a4e1b9c4c78a2c8ecb38343aa86e50fe11d7645786508eab148c3a9c44909ee1cf6378855f0c6a055239dc15509ee242a1b6c66d15890016002810d0e6a215c19b8339021a215c34a8881115a1f2c3bb8db50d762024270836d104a0c9c39d81a10c16234c16d81f512c51cee0868825115a1f2c1bb82db03ea0b14160807b19dd1cd619a868515891cce02081a88e3b10b438accbb11311b060d28cfd04be1b040b98cf28d83135c08686c08e27141c34ccbd91475169e37786ed0a4e37821b6ccff133e313c4a7423b85ae03ac0744225894606a64c785a6800b001419a81a9113a075e0d28c0883530434456842d085e32ec0d488988017130c4a84005866a0434002819700163d6c11d81d7066a04340028197001608ec7ad830101d6089423e8d871cc508960cb81a5021a08ec7ad8a1b0449002e0028197021a1cec002836d034a06840c8819705da0cd4086869908fa3b0c6da8cff02c629dc131800b062220243fa875f0f1e146451d80d91cc5002e0b18cff1b6a06840cb810d0e26220400588088e270c04075847d0e391a6600281a5032e0cd40868713000a0db40d08197066a043417f82130d3222044048db519fe058c005c77d0e2a1cd40054699866a00141b681a50342065c34c8bc713e61ffa34cc335060203ac34c871d9b0e1a1416b4699866a0bfc10989f310f236d467f81630efa1c5400585fb0e6511ae33e8930855b21dc3e0894e82c713840b1423b8d5a2094022880883af286c412403b8d5a388c17f846b03ae19da005c23b0472002c01d40058dca00120b1c5ff0d7d001634c837702c6043413f82ed1b6a33fc38e86bf0bfe0ab45a0805502de0e2c07b80f30f1200141f3471d8e7633fc6da82ed066a1384156805502de05cc51d871c8e771a3435686b910121cd62fd87348e3b03cc27084d71b6a02c40608cff0e3a23c239acadd11a51cce56e88c68e3b21e444089f310ed1c4e17683111ed620244f98800855b0d1c53b82ad0ec1058e0b186e5926619646ff46c1868e0b243b2416382c61a6612f83768c1736d46b7894f09c2156e2fc86be82c7058c60f816305da04341a3876508721c743d780450f5910e61bb807b01f10f9e6da88f0859336d435d86bf16823124348840d0e05058e19a816302de05cc0868a3b19e63084112c825103a206c0d4c6ad13e5058e0b182ed021a304c53b4163821a36d40d482251682312435f840d02c5089603781a901563d6c19a84d709c2058c43c87f51022220411281f5134e1ab409286650dda0bfc13a806c835302ac7ad8d6f0c021fb456e881e82c7013c0608c368247202440088051c7a1ffa086c10d07da058c1b8837300fe0644091868f165e291416486e1099e13842ec8261188e030c3d8882b129d048e0b183730322065c1b8807f024604341f6800d0a6e1f2442a887f0d361b8413081a9187a02c406088fa8593058c1b9819106e201fc08683ed0d1e2cbc52286e1099e138413085d9188e02ac11f89ab18860a0633e8c9a847f0b1414087b70eb9058e091810d07da0cec19e87b31086215459784cf09c20b2411f882701862d9451a81630c3630f2164c33f19fe267c77a423f821a048c19d8855165e13842678c730fe2210c3d9833d067e0fb4406823f02c606844a78d6f1d6508fe091833b021a215463987f1064e2cbc27084cf10861ecc1f680ab0162030421c88511ade23c2091c10d07da003429b812306e20dcc03f819703220b241f387c9107a21fc36080c304fa1a6411f43e78592048c1b98191032e0dc403f810d07da1a3c5978a450dc2133c27082610bb2) (ReplayFast.packedGroup 6 0x1aa45e542258696113c112876d8186000c1b9818907361db41c5897510ed1db6001837303120e6c06183c30eca1e1c5c984e116ca196c1548a7f146a1ae400985850ed91d96001837104f6030c34287c111321ffc5b28b270cb60a9c26784e1109a24ac356835f103629fc35c85a703b632fa112c003105e1ec4415883b06e60dc40c881a104f601a439e87650d7217c432a85b90b9e34ec112476590161fbc34a8045104d0e6e22785231ca10d2e3b9877b0ee603ac1cd847d09461e1c0018b9306e6131c0c4855d0ac62884283851f08922d9465d865b054e10b47768c771c1a0d2c1ff83b3190a21121a5c853069620821cdc0030eca23043e0889910ee22245b283710b7e197c1b98a370322068469d839b19ad1dee1c58a368ecb148c001837317260624263890b11f214bc5b286ad054e1d923b9c003105e1ec4415882d107616fc1b98371032201a439e8d3b07691cf66da86570ace15ac35d8f610d710ed6001837306e206440d0806905890db6508836d05b61a140758003100e1dcc69688c31d061a141da8733921e232a1dac1550a46242c1d283b509e2306a1b6c2af00060db43fa87ad0ff20dcc1b88db5032206840348f5d0fda1fc434a82c505b607d412d82c705e20bd40558661055611e43a0839307360e843fb88030baa31f21b6c68501d61dcc3b487810d2a0db43bd87690d2a1ae42f885fb1e6e231a1b6c36d06ce1ccc47c86e908aa263c49a865086db1a14075836d0e7a0b6c37782d10a4e03a21b6c36d13e51e0618887690d0a213c7b585230e661d94377477388fa328a1dac3b509e2242a3b4c003121d1cce1b2868511f2055448584c709e20ed434686ba8b3715c42cd46fd8a0e121234cc5d511d5160e61484a30ab913ae34189f31b061d5460d43b58dd618b41ff83a589ee30b2038c37100d3058c6da899e80070434001806911b20e9433d867911a60ed4086800300d223641d286c70cf620fc061807108fa19940e8833501d6396454743a580d2043403884eb107e160c0cb83a48b0701a408684eb107e030c00188d91012160c18c8a8e89d701c4034810d0006236419a84eb032e02f434c84c709b2233464b88d308fa3cac1e08aa91126113c2ea80f912ea007c37e469980e2186e05e8ab88b070434001806911b2074403886d1098e2ae2275c069021a000c46c8b73101104f671f86cf09e6271a038c069021a23140388069021a000c46c867b107e030c33c88d309d623341da86c5027913ae0868069115a1f2c27543b580d2043441f80c3000623641da81690da50ed6034810d107e000c46c8a7f17ea077c42b8317104901c6034810d00e220fc45687cb076a13ae0d28582876b01a40868071107e030c462800311b223341da86050c2637b4277813c876b04340348071107e030c00188d903a21b340b4c4c715a501c6086806900e2233400188d914220cac40480bd00d2043446283351ea22ac2038c069021a000c46c8753101202f4462807114221b2c09ec10d000601a446c86130c0a39c42f8860d11a62cac718889280e301a4086800311b21d4c40480bd066a07441da8857032e0cdc36684c701f201a408688ad017a065c781813d028201c40b443b586261b4471f86cf09de2d9c6f640e189f20cba034c0690186000c19a80eb01c2116c3c383b5032e069434282b515a62d0c51a8c070c361e2c27584a90d310ed60708069074b1e1c2c1842d085e32ea070c10d074a074403480c3066a03ac399819701c227cc3ff82b5054e1a1472b884c81c30cd41d2810d0e6606940d0819100d2030c43c87c3113a0ad432f8661054e0aa45518a7714fe004c13582670e021c1c397877301c203d41da857b11911cce3b488990f821cca3b4c76900d2304c60485828ed30cd408683a503a227cc44e87c30e6701a42c1c0c3021a23fa1d2c0690186000c1d2891300090e960018069074a201c3c080c308b61ccc0cb800311521f2408682b512760a9c12f88e0874b04c43c080690186000c22d873310fe1f2419a810d056a2b4c32f82a7055229fc51a8c070026186c58787630f161da41a3826b04ce097c1bb81a509d612a451d80d9198623542d18bc30b060e923c0c00311521f2403480c3021a1e0446581a511ff0ad41bb82a704be16a4470cd5115cd1e0600188c3066a27ca0f3c4c7195101a60f3878100d1237e30984fb136d1e06342810d03a21e02451c6ed0da22dec71f86cf0bce0ffa3c8c32912cd1d4e33d832b1c7101a603481e68e27141c51d406980061a14034880715e63c0a034c7910006001419c83370d0a21fc45487c9066a1c4c46581a506ee2bcc07980f700f601a2389c6a90d5630d434287130ea520565ec84848f231a143c0c33515e61cd65a48a3a88830ecc44840418d0a11f42d38061037e11543768d830c5a30d427b804083cf0cd439a81e7106a0434342867b03a21bbc37685070c5a11043ff8503128e22f2281cd8307fe184c27a89b6888319ec195879083cf1cd40f38503066a04340e889f3106e06943d8882f0d060ce419b857b0a5e1bbc376883b00de141c294862d0e422f2c3c0840106ee251c2a285410fde11042638727192e202c36d88388f6f117423b47919a523c643768b7b10291cd6001883d0006230c19a86831589079e19a800303ce1a14001833511be1cd4002884f10aa)) (q (ReplayFast.packedGroup 6 0x1403482af01da15dc33f801708b61e1c1af8bf505aa059a076c0ed0ed200140aa88c70cf2232a0aac069000a08ec33c815506be2fd4428423b81da01a40aa835f1035055600286670ea601841d28665047503b603480c3055e0e94002866701d61ccc1a58b270eda13ac26384a303121e4a00bc3a5000a03b44618679117e01a43b488bd0cce1d4c037887701862d9453f8bf503c6213400b8bc91cc503b60348769074a22f443b87330ec9030622d8c0715522ffc3bc875f0ee21e3c1db8519197501a63b483a5000a19943348069018220dc43c889d0f8619ec465860b0ece2322060c0690f7a116c1d280050cce199433480eb0592030406e86310dd61bb4283836506de02f4076883d0fde1d4c27c81551442128c6918b0881db1994333863101da1baa1b7c6650cce18c437585070cd20dbc65d8aa907622c24416436f8cca199c31886eb08b603b638b86fc81bb235433d883a818301a43de845b074a0014333800301d616ec2b387870f520d941b780bd018203b433d882b0fde1d4c27c815500de160c28380dd147503b606080bd000a116c2dd85670f0e0d941d287a90592199c332800301d621fc403875300de1a6437e80dd81da037234cc15518ba160c39d8e8a86df00143de845b00d216ec3c383a50f52199c0758ab912ea2aa426383a10fba19ec416875300de0dbc0c4869886df2ffc2b3800301e603761b78d3b01b91f760028ab9098e2aa422d878706ca0e94164866701d622443a98733100e055434cc5830dd21a62164c76908b6043407584eb031206443d48ec31b6a35bc1648a3b197603b41c68c071552182c5dd877880d31da4002881500d21f741a54069874a1ef400288150f5213ac0c881890ed2199c334810d01d60b2451d8cbb01da0ec455c84c700d20ed458484a30f2728843a943b5919e19f441d40698f7a001440a84eb01d604341d28769031206443d482c9147603b40348830859336d428385190b061e4c26382c880d3000c002837104f60e9476187a909d606440c4866701d62ffc55c8069098e1cf42c186e9076a34ec2dc865308aa1d4a418c0050f7a116c3c347bd874a001441a87bd0cfa22fc1d2800510ee22643e0860b11821da445e86670ea618c42218455132e2224708835f0be223b4426425d84ba0dc240ac9c9187620f23dec8350cf6230a3c3c6670cca1bbc283866510291b060758ca28aff0d7c36043a58afe1da41d280050f0e232c33c88c710f2030c333852f00de2b4c2638b6514fe078c0ef8017103a1c9c575477f80da23cc6cb457f874a1dfc2bf43a58f0e1dfc00286670cca148c71e8d0f0dde140c310863503060364036806f0f7a0e941af883117ea214a418c0c30b762fc45b28a7f01ea078c00b43a58a46199c71e850301b219943778c5d06be206c33c8f030749206e5fa88548f7b20f478187ef02aa13e448547878efe1e1c1a545038cd61994281477f800a19ec3bf867d11a219ac33386650f7a1da446547bd8a4638f4687875318ba2354310863508aa159c2dd85a10762125c06c8f03100e06fc39d8e8b0abd1dfe002867d08fa19a43c3876910f222743e188c70c162324221888b18da2c22221c76900060e642e08db5168213841b98d6f03421de437c87710efe0ee422183cc8c17000c2b385bb09d606440d083711a76182a3c3c0050cd6199c33285231c7a140c002866713e60d7c68786350cca148c62e8f090e6613ac0c4890b098e269453943a59a1e18d4291880302aa14bc1d2890b09e20ffa3c0c66b0cca2d4a3bdc6310b96263c04886528ee7114c52947538d0a23e42d34005800a1cce0cb84ea8a07140c24b43d7892e0f5c1df47138c263a22281cf2509210db60558900800b140c002836c82471a1418c835f1145001609180c302d2140c091800513ca1b065fa8769109d140e28181230186043400281d115a6131c53f8bf50da226dc3f88eb703be309a281c00509f226dc30288df0d0a0ffc28188f90a3e06fc485464f89aa1ef2275c00306e5048e09184eb0aff1da441b44eb82461fbc002868509f226dc46f86051796147c73781b78c6a19040aa855e8247048c0db836d8006193a112c605149d06de002832b021a07445ee8ef70d9d048e08680050ea607440db80ab02461fdc342857f089e0b6c74e85d5058e200c53281db13be08947148655078207fc1ee42258be2184c52687fb100a147c3188e6e82471a14086875303a2048c22d82db1d3a0b1c40181db073232ac4e28474824714dc0e887ff0246148c62e822510062acc2f884eb0d9906de342810d0ea607441b68041036e1fda2bfc523174a3174275c4f51d7d06de227868505b6175453281b70ffe2ae44ba84c7072626dc30987fb1b060d9c47c898f1d3600b475641b78baa113c5158e83174a0a8c0db436d984e200c366889b10610896727857f0ff501062e083991c5e271423d400580060db411288070e6620f40758b65054e001442a835f008213ac461422586da08941a545858a5a1bba1a5c769106e2d9436082a70d5a213a112c36d044a0d2c061800316ca0dc432d82a714fe28d435c81db0b0a17c41198aa51006207c42886ad13dd0d2e00187ef0696113c7868b628697000c1b9882d01d606241a584a3077a20d4596883907322ad426389750aba03b4389434b8c62148c71e8e93074a) (q (ReplayFast.packedGroup 6 0x28aa1b6c39b0a9a2e9215fc6a507bd037626c8ace8183030416c80dd10a60d2457180c101ba214c1838a7d06920b6464e843281bb0afc06082d911aa0c7c15780dd11b50afe34a82bf03ea07e441089a9119d0afe15f88050eee22da15fc2bf01820b6418e83f3169a0b0a15fc0c10d1611cc157863b01ba22dc06082d90692214c0f582bf15d21ddc40242bf857e0db45df42bf8c760afc0608b05100918ee45b80c10c76303c6d2831f100a2354272899706aa258a4cbc0c10d1611ca31dc36d01820b64069831d11b50ed616c890086db030416c8de2818321a44cb88c9134622dc00187e706da0ed407280c0876b21a4157836d01ba0ed445b80030fce265c46488c108b618ec24f888f0b820e6423a84e5100a33e441087138bf6344231dc8b710d20abc1b680dd076a000c3f382dd1346265c4648e8100521c4c720888f0c762012389c3c11b590db643488b700061f9c4d1899711920db435087130ea6115403081c50eaa0ffc302862d00090db643488b700061f9c16e836d01a224021b6c86911aa22dc00187e705ba268c40284e513620d7c55088c106da2ae24d8c9b913620cc24dcc869116e000c4bd87e6936321a445b80030fce0b744d18e8100c200a452349a7817222da4d1c8d710d222dc4cfc0030171265e4348537132e003445b4997932e235a4cec1eb17a5265e434899712a325443f349978a6e265c40280d105ba34b474081eb1e3601840148f23022e039475584a0932f07ac43482dd033e1a141678981066a09ec1ba47178e2e3072484ce8100520b74151890893030b8c4bcc7751d01259e16f843292c72cbc46b406980d202e24b0c913054e1aec20783e708de24aa4afc19701762aec1bb833f067a26ec15d4951800622da4a4c2c919b124ae2ed86628b9b02bc78543e79e1e0f9a106c02f0b9a0832492c2a716ca248e34a82a7134a35bc35c840f09d215f4490c4ab0cc5058e67f81631b6a1de220fc41f075d178e153869b0cc508561c483810386057208dc69b05e628c408d811d042908664978386813b09940078a3105e61b842f1809d043118e63548638923b003c66b49158dda09cc2f749118c6236e20d1c023034603da485c1db03be25a410848ff8b9e2732475c7f30c0a2e7a470c8f30efe1bbc0c0830091bf00f443648a38d2217cc35b489f88a6194a43bc33b10631a3c58886e118c60dc240dc50d091108a611485ee8fbb170466a411182221f7a3dec6b90d76103c7a483f086870d0c179816d0dc51e861868eae8f2733fc3c3c6bf09b61de21e7c2a70d2a2eac47b891315ee1ae40f187230afa0f3a3c0c685059e2c6447c476d95961a8401e4769818621821a0c9ab10d509961a082f104ca1b823b3c6a70da11d961fa83fd0c3d0906182824106011d5628f84ef12151cee2e88c7483e31a140f882d68e671a142e58a588e2f069426f8b2f19fa097c6098af71242151c6048173010629da0adc3990b822aac05b80cb02b611c237ecd6f19fe207a360c6bb0d7e1a5467d469982ee03a2305c98110cd160e4cd88508aff0b6c480452d8d56131228cc1c51d2e01d2239c2d9059d05960b28ce0888710c43d08628879f0284331434b8696077466c43b7871a0e3c243436f899623c217dc0031172206443a87bf112a0edc41982fb06de22ca17dc0031032332c45a8875112a14dc1e782fb10950f3e67f86951c6a269436186b9095e17fc27442fb8ba21a14356835f0dde1bb46c1852705f50ede1db800311722064221883308e622cc0d2837704f6243c6658335116a174428c884b079e23b228cc6850d5a1bbc37685290c5a14bc618844d09d7183c32a447389d6212c291868501d631744898d810ffa14641b2836708e6257a28cc52318ba360c3aa8c308887000c45c881905b634b4741850310961a5435c85f1120a110a281c6851b3d11ce0df873b08e6242a275c6ad1cd511ce2788c30876f1a14360436f86de0edc67e4443917217ec45a43cf846623da1e4c7790d2633921a5c79f06950ede2ff85f704660acc66c865b0ef2132c35d436f923a0ad405f836f0d710e963508a6686df1a4c67f86b90d7e196c26d877906970ad405788fa85f718d4316895f18620a8c3078a0c8593078c47d423b808a20920b3c911007e01b2093c52d024d056e26a84c908e60f3a086c51f1dc90306291850280e3056c0448156800b263c3284003821a001403880030cf620fc3b488cd0cf2234c0768893089e17544e080c081db0e6451b40c1904a005e0ef8a7e8007001408688d90e6620240388003018220fc33f8b9316ca0dc400b84eb098e0a9c13d88250312215c308889f07920c5417d81588183001408687331012005c0608825015607d41938c048183043400280710cfa234c44088ad0f96182c46b873310121da4466801709d620940c881f5064e347c6da8d6f0182231422188930f022e047384071821a0014038883f0ed22334061806911b2000c55d82b510120a9c75e885680e30434002806911b22dcc399880880d300140868733101222b43e5800300d220fc5b2837109d6005c32d82a704f606440d0882510ae0b141e48a7f0d7209641ae81db0be224940364069800a0434399880914220c9c4128017821a001444088ad0f96000c275819100e10016076800500d2005c22d857f0f0d0556309875881db) (ReplayFast.packedGroup 6 0x2e24e2cf2b017126f65bc80b89377379405c45c78b8e02e220dc41b0171102620480b893673a1c05c49a79ab202e24b0cea7017124fe78f80b891df24fc05c48e38b3e370246bce9b0171235668080b8919f3a1405c48c996fa02e245bc9cb0171229670880b8911f38a405c4245848a02e243eca5d017121de56d80b8851b0a3405c414b829602e22dbc5b7017121ce43980b88d5f1abc05c486994b602e22dac5b5017109c62cf827090a7294405c483b950202e2410cb810171201669280b88fcf2a9405c457b8af602e23e3cb0b01711e8e4d980b88eab2cb405c45ad8b5a02e23a9cc5701711d2e51e80b88b2f165c05c468996c602e2343cb13017117162e280b887770eec05c46338c6602e231bc637017118ae31580b88b5716ac05c45758aea02e2340c681017119c634380b88b97172c05c463d8d1202e22e4c5c9017116c62d880b88b5f16bc05c45b38b6602e2318c631017115ce2b980b88adb15b405c43c18b3e0f022e1c59f0c790efe2cf83be8b4f238c05c44fd8b8602e2222c67b11dd0be633d8a6c857f133c3db42a5817e323a10ac66d141d063e455837917310436149838881830a8454340b981821f9c0c788c9116e02e443481c71076043446a82f91042085442982a70dae0ad446780ab019219e440284f9057d0856175830d042a0a941c142f9821a23543f3818f119202e45138868821b030441d87e7031e232445b881b017221a40e388a510fa1f1c0708c591041038678787a28173043442980e111aa1f9c43e80b9118221dc46b40b98fce02e446782e305f2273c41040b985f2208407088d5021a214c060883b0fce03ac0c788c9114a21f43e388b70172235c21b888f093e063c46487e705c6230473f8a46886f1a5469f86b90196258217cc0c11076043442982a701c22354452887d0f8e22dc0dbc2b5019602dc3d1410d8fce03ac4e2818f11920be43568437119e1744086844500c20d8c09285a71bce074c182410d831e232435686030c1e0ffc08684f10a3e19c40db86ea888b263c5068de10c9910de07088d5018220ec17c8ccb1ebd0be617c880480171ab4377800b06010be607088d5018220ec4f688b681c322dc07082f910420c5c0c788c9018220ec3a58615100a13f436942f9916e1f9c07580b911ae0384060883b031e232421b880501921a9c3f3875306be32140e2875507fe13d47278445119e223c17c8dc2886f063c46484370be21f9c0c788c9018220ec30689d7119e223c4cbc1df195503864de80c11076214c4cb89bb0fce03ac33c80e1134e2b2a070c853132e08b4060836b0fce03ac0c788c901c227164d388d6937b030441d8853132e18344ddc6d7119d03864db80e10d9d265e0c788c91042030441d874b132e2012145c28b1c291f9e3f388b692470a9c49182b2913709dc31e47e78fce000c43482df113526e605d85f30bf2173415d81e311e2134c593495195ca263244dc8b712a207b44dc414d8cf2183444d8973029926e64a887e7000621a415089678ba208224a8c7e7000621a4060883b119e03b444789511042259c0ed82931363175410449678fce030453f883a92a3030441d87e7002e233a470c92f059d109634286a106aa1bba04ec69b01390afe2128325057e1b4246ec3a70022004c15c41019d2e04044c648c18d0a0b8c0148e7a9037032c51a801305751e8e47d81628f2b00bc17582108eb70b243bc429987120e0c14c815c8ea30d244b38a7c854b0a940ae44338d5a1994470442985d60852202c3251a29063e4a8886905be0a8421980c1107610141c383890692214c153818f056620140ef8321104110164a8886908661014402818f831e1f9c4a8886905be0a84060883b19a22354361828510a5101616f80c110761e5456a88530dae208211cc45300c617543298d8f0ee5063e4a88869031e0d5446b834910a61a6c060883b054e24bc0378335114a1f1c178826506861d44370419d925e00a450e418f92a221a40ce88d7031e25444ac8868833b29ec740418f8866223c2e08429100a254443482df0542229443e87c71dfa2304286819d0472214c0c7868f11aa0a161868d9a831f14340ce89e9190238ac50b818f02de151446e840510363aa41e28a3e8473030441d843312a221a445287c7054e2bdc34d8be304ca2354640872100be2c0c3d1875b1042189c14281df0bb2085c11c442992a221a416f82a1086606e44728b4510a6235c34d842905be0cd44f48de3118110a62148325064223544d5882091cb0c2c1a484288867233c4a88869018220ec2198805116e26c446a88e51bd61f9a472c95110d226c446a81b91c12235c4728bab10a526c630686791bae0c9415f86ce93470a9c17b419b817e066a219c8cf0ba2254443480c1107610cc46a860d0cf21e844298997854e0ad406488b68867254443480c1107635fc26f8cd111ae1f9c175843292c7141c5904951818220ec1b5853712a21b6401e495191ae25444cb896283030d7c3568685063239843778e231aaa06024cbc35f1ac5258e45287c710a6258c1bb81931c0622dc060883b122623dc007887d0f8e3c3c47d4963818220ec42988f703b609ec4c046b786be355231dc2bb034a03cc07c837306ee05bc03d8007194d153634984cb0d6d06060c0853088670a841aa892d14f60e1c03681891bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b410e806c851700343e18865069e213c43c880100020a4c145864d0caa18b4493835900da161449683ff0fc6106412b831b0d8620da2c2c6ab0b09003646688791002003463988b2869f00043e1886505260c240f48221069e093c466800d111717c4522487980021f0c4328321160901c6038878302ad1f0e53687e305c60dac53687e300ea140c53687e305c600344278a6d0fc622f4000889d10f21f0c14b88dd026233e441b88e3111610dc4b388c6886f10dc49148e38baa363246ec00d109e20043bb88b2917b07a40004853924a23da40ec0bb056a196c4dc86b881c30cd455d400181c21f8c0008a6d10c90ed631e8d9c8003000441b8731103a0ed40008a09106d2076000883703d6000441b88c7001a20742fd88b31a4e1754471888a876b000441b831d01c2034c1da476389ca35ca1dac763000220dc006881d076a19f446385fb1166238c526888b03b6175469343b580020ed441b4763800220dc398c1eb0b96349a28ac5750e65144e32b8588874f034c578428d96960e040e18358846b22ac42940e181c201d40008909106d0606014899c829700a410840e1800220dc16e800d01c21a54347884f0a062332070c00d01c2200449988b281c3000441b81eb07e5028e49782cc8003207400680e1119a00044d588c68003207411a80e1119a01d40a582e11326207411a80e10002173c03a82e1030100062bb88cd00ea052c051800106a60b840a582cc81470b844d34001919a01d40a5800d0d1e000420b884f11661aec15384e1099e0d0c1328cff18a2263451e400191160b84006868f01d6227443c87c3117a0ecc35d8f430a2614544558a451e9a1cc40008b3d09ca332406f8801014a028c47282b9109e08bc17b40018a2616fc67f8a450bfe1de43b58f4d0e621c4428a83b3051a037c00083a71d490a361d98cb7090e189433087631715052e170800d113a21e43e180d901c6039445e814b1356231c146888b0b7e0ecc7a18513196e121c59e86230c4a291433085ff0ef22e2c3b5876391ba28e2146c2e10b9e06064558a86829703940a585c9005e0a320a5c00d077a26ac4dd88c681c308d4070814b01c6060439fc2e313ca233c01783bc829703840a58234830303940a540e181c208d440e800d19961cfa070c235103a003444e88790f8606040ee80e11165060644582e311ee0acc42786610302278c45e80d919b508d6006881d046a332c463434585be2c6449789bc846b1f8c006881d113a21e43e185d106961d8c54788cd0d1e2cbc5228cff0bfe1de467384a9095e20045888e2b1c6a0cd4427823510ca0d1416f82a102ca2cec00f897c951f1f8c00686b301820bec43241378ba204da060c5d105be0302545c26b0c512a166cc806c95031a0431886ec94ef139435f4a7189ca389a1a8c351036306c445548cb8c1a1f9a3b7c6310dd50036006883703d629c407588cb10ca1dbc46684038d0a100c4c04a738b9616c2538c8cb10ca1f8c536c0031165232e465800d12ba20da2c2c3590b0a01b2520ca410ddd296616f8a58936b172c15086050c5619323b6ce9702291ade31e8676827f159c091813f066e34ec1b844338d861f8a114c6a1033b1a04362418d877621f2091c339031a0dca006c8cb033a21943b68123045217c4459800d119a1854306881d118e1b5c0ef884f19aa32ac2dd888b0af61f1c479898f11ad08a645982290da6131c55c8433117908a61148679118e0aec0ef8913136a2072219c8b310ca003446680030fc6060415a42299166219400688cd02d226da0c0c2a70d6e213a091c8b3033a219400688cd00061f8c465876d01560324400812303020cb436786d30cd213cc27d83ff045204ba0c0c8b301922004432800d119a000c3f1881d086619e446381df11ee060442746c58c62172c1424433903a22cc064880110ca00344668433118e26dc27d84f31eae0ffa219c8b3019220043b686cf06321b5c42741239166032440080ab033a219400688cd11961db430688c714da213c30981230d8a0c6471683ff025201c42194a6d8dae185440e42298c5a08a2142c6ed012e23e20cec19d11960a8473282df10020a14361884e94bb18f42d382d3003e2f2252dc15d06012966353830d06920bfc53e89f71b3628be1368a70833b232c3f182eb11660a840ce8a7b125a0e1c4de82cd00da03fc4be82070ba217540ed88c71bf6222a0cec2eb05420d4452c884f054e101440080c9033a174451788c686a3293c1c083511d2d2966186842894a33a644de4a4f85c227da304c6790c1128f6037806c946b0b8c4de4a3185c60832097c2e31a5a3a0478d8061025d28be1918ea3057128b64f580cb0af1289e14f86f2825b0884022812c9443135c35f4a1d89be1afa48ec91d143309fc627491d854e0acc15a8bfd123a0cdc13e8370942b00645f745118a222fb42a04a0f81763282506cd6f0b9a332c51186bb0d7e0acc15286930f09282e189876688a717542298d048b67172c31e85b283e339f40f84a07863e0b941c443578c6a0d5c37849f389ca032415c889b8cb61af22cfc59f113508e62cf82389223167c5d940b9922202e2106c20d01711cce39980b88c17167c30543d78b3e0f5a3bdc77b017127965ed80b893af353405c40218b3e00824eaccc30171272e62a80b893932a1405c49c79e52) (ReplayFast.packedGroup 6 0x3cec417414d829a228401e88a9085e10c4215888308520ebc6d38413114a19da2c8c9e70ab110a60a688a10856220c44a803d115210a42c8844e88532254217871d029a228421588830b920db41dd849907b105362148883029a20bc33e856d09fa07e4498437989fa07e450489c506f208221b6c03d06da22a233bcdbd1159130626084bf0ced079e29181e687db07e471241e787da22b20ebc45506b102562ae80950ab100f60f3885d03ae1ea401e8847106e22b43cac6830a46317201ec1d703ce21743d4803d0a4620dc456403d83ae1e542ac844f110600f40f3885d07d60fa41f2805d00b6014c44a839b188620dc64b479583ce21740eb87a909361e52423c1d70ff313d43e1470b89ea1b4a0ebc03d00ea20bc0eb895d10b9075e01e8075105e19ec60481d7033e1c2a3d4c7a911291c2e3ed89fd0ff107ce2278654807b07cc01e888308571704216842b0e1520064c381b503921f8e45587bb925e0e020f9c3eb07d20f9402e805b00a6310c01e8883029a1024417403d83e600f441741f38f7622540f3885d0006023c2b681f312811eee28a88ac83cf10bc3dd842b007a20bc33d831f03ce1b44263853e83cf10bc21586a30d4a0ffc0f3853e8f7700f4417831f0cf61eec3f186a507fe13d465447e38da238fc3e1c4ef07fd1eee01e882f063e19ec3518e1e807718cc329400b8076002a132c69b04c90d0e34d834282b705340ad47a386d6316200dc01b1a191dee030877a84a30bac128435185c20d420d4c061035117160e18a268ac30b7c4fb451980c6146229bc5d11705128629b84a0894b14dc25241cf8a6e073a27fc53709fd115e29b8456839b14dc0e645338a6e14ca298c5370a6100062b080008abf157c000455d8aba00022acc5590001158e2b18000838b071400041c9839200020d7c1af000106ce0d98000836b06d4000451d8a3a0002278c4f1000113be2778000838f071c00045518aa2000224dc49b0001126624c8000893f127c000454f8a9e00022aac5550001155e2ab80008897112c000445588aa0002228c4510001113e22780008a97152c00045258a4a0002293c5270001148629080008a3f147c00045238a460002224c449000113de27b800089eb13d400041bb837600020dfc1bf000113e627c80008a93152400041c1838200022dec62b14c500f60a6888300ea00f4214c42f085a225465d85c51131091618682a1085100f603a814d11060d14122800110ba00f44238075029a220c2e488f703ae076c6ae87da807b091401e807509070d7c2bd424580ea053444185c9085e10b41228beb0cb2120c0c68898848b05344418895115a01d42e4824510ba000c3ed849f005e223c6d38c88848b053444188ad00ea1e8a0a6c5bd00020f0c03a85cb029a22b43188245050f0ef42d8400d85420bac006414d885e10b40a6885d17d60a1c32c8335090622646aa879590021f6a0a6c0750b7a00041f685cb085a10ac0a688a10b821c2e1e6839911290536150814c8b7b14dc2de86d9007a0a841f68beb050e302434d833503120e1418688468b7b22b444a842d085616f445085c119bd16f603a856d00ea1cca2c8c4d718950e6e216842b0b7a337a1b6c42f0856164429f407580ea0004217842b112a0db445484d70a7d01d644a80750ace2284385865f16ca0e6c3ed470b80ea197c43880530f7610b421588830b7e225415982b516ca3c3c1e8800f0e150db603a85671142159472a407580ea22842dd87c280eb17443e185bf11060db436c83ed0f2a0e6c52b80748f2b1f6c3ca880110b91e5630686790fc627321b6c8ad0f2a0e6c3ed889500061ea41b6885c8f2b000462584c7192e22a42c8c4d711290e6e2e8849f005e113c64483e107820e6c456883710ba0a844b985910f2920de4cf88948737113c51588970735200600188948fc71e8419288470d861fe23e1c42d086216823c3cc091a8a136c671436f834a30246098377121e0dbc35f86bb0a8e35145068693080e0d2c1f8436f834a304c604863b017e173426d836e8eb7132c26d81a51812304c2e680030bae212c2d4c695054e23dc4768be9050516166b78786886704a470b403d807a237a1a7c5cd141e1b0c05d8199056a03e415d865b000e0d3c50a850d13d201e47158a16869f16a46ca4293834a3b24487837704be0d3a01ec03d05250d3e0d2837704fe3024609863b017e335a149c07502221faa01ec003007a22ea141c75b07e1059622388a480b303dc50a805900a205941b982828517075462042798cd216ba128ce9715222632006ca510b4d000600081e90019092e3b98df911ad00363e18865069e213c43c8801001a0b941758433106d090e016820a801b090c128800d0f8621941a7884f10f22004000824b0fc61b0c41b831b074d092e149828d038600a412582110c8e0262121c00d000209443e18865069e213c43c880105260d6444e883708660bac146892d048601b431a827884a30034342800d0f862194000829304a20a2c41b831b05ca095c04489d085171f0c432800d069e213c43c88010d862ce2128c28b0baa00343e18865069e213c43c880100020a4c1ac889d106e1b0c3f1892d00da18d4328858504a12276149831b120d161620c845684a300343e1886506b20d3c427887910020004149825704a20c6c41b86c30fc6)) (q (ReplayFast.packedGroup 6 0x212c46b81f505b60a5c45e865517be2aec45d83350d0a08145e948d78066212c34a86bb098e0c9c3fe8af7119b1154019884b05b623340758bdf157622ec19a86851a5a3a0c168806d0946334c0c2855c919b1f7c42f844908aa3a0445d808f075614da45ec2970fbe1cec0478979117522b6194894a914f18c446a408984ae093c04483cf82f20f3a3c8c03310961e4447688b88f230ca43c8867b103b1b3c36986a30d4a30c414b872c8f231e4430a88b88d6f162452685650d6d1e4601988ed10950e9e0fa831b02920e9a03ac32705b201d2019c0330f222182120c4990ab1046619a89c48067207445d8cc10cce19f4047830f03ea0a5c02287fd032e229c55d8257066a00cc12081190c0202ac09c48a78be2185444eca45117120761878b8c8f230d2444e477d836a0724036448195961e4202cc4a706d6016419d86c3114e1ff445c84f31151016625388bb0d56040c02c88b50242147c45a82a710ea2ff436185cd193e1a5435d88ed081e13a419a8a688243206415382b50176327c47b812111d9040e355876f1502147c19a890e80b3206415387bf10ea16ec2b3877d034a0ad41598377015e02fc69d82c917fa0b143ab807b0206006c07b848100b11df63df88750efa13bc27888b9103a1ff23bec2a710ea0acc36187fd0e4e1df445c48a991721efc43a88b3116a023c45688a90c2a14e440c88cd0ffa2f7441988bd0f5206ac42580ab00e1233645c88b3011e22b44638bdf1066212c4ab8df0918f1efc43a87bc915322b445c88b3011e1b4c3668957106622f43fe86c31152212c18b8818917b22cc04787bf10ea0c64196884b0f522062456c8b91166023c3df88750d4e1a9442585390da622b43fe832d065620643d48832915b22e4353884b0d4a22cc04788ad0d8620ca459c14d14cd22b645c85390da60c4c4ab884b0d9a0cec0a68abb011d22a6116813106d61b4c3df887510660cbc3538a670f7a023a29cc6130a71229e3478861148a1aec207868f0f7e21d41b9837100fe1b845f685d904c2112a438c6cf0da238fc3028870914b22e44ab89888c5f15b40fc867d09fa255449843e1889e0f822eec44908aa01b4618862f0c0a19322abc4550001136e22a85570431132e22a865088ff185c3038c30879f09cc03641f38baa07ca1e4c6830a461bba090c297045a17c40ed87bf10ea0f241e7884b054e1a544c087df034a334448786bb056a0ddc19b83390996136c05782c50506040c03d80f70bba176c4d1866308fe04821e7c2970d5a27bc3fe87170fbe0b8c0a58e80879317c40ed87bf10ea174445a81e30be617e41b783c9079e1e7c44788fb10960ad434680b313de1ff2450c5270dd222664c78652912b180c3078c3085330c2414c838103920572447c2c90afa0aa433180a105691f6e31e88ee8d6308b43df8875111e22d40478a450d621f6c19d88950ff9225e3ce8626911f2cbc2bb868f045a21d44478a451106134c3fe86e306762256022884a911f1a3c43a84a90d72220e20785d907e11ac6347837106e601fc1308bed058901c6358812900e121e627a83fe90e313bc618476f8d021dba432c31f15e11dae3b583da90bb2cdc367485384f622bc1b8852718e1213e28f83fe908f2a5c69545a980c6170c328403d807a16a22c2c03d0b090f2601e83c8869f00f41a74283807a0a0a21bc03d086d20de01e8852903b00f440e41b7807a06da09fc03d027d20be01e8a2c8fb700f44dc47bd807a257a3d4c03d123918ee01e863a87cf00f41f34793807a1e4a0b1c03d02c51e1601e87bc8efb00f4492411b807a046a3bcc03d179d1cf601e873c8ebf00f47a64739807a23c211fc03d047d1c8601e8ccc8e3b00f461e42c5807a0b1238cc03d1df515e601e8578846f00f411b4715807a229a382c03d17091c0e01e8e028df300f46e24677807a350a2c7c03d177914ae01e8ce48a2b00f466b44e9807a1ce2228c03d17a1112e01e894e87e300f41f84431807a13a2217c03d0df110b601e8702885700f43af43eb807a1df21f4c03d0e410f9601e871880bf00f402f43db807a1de21d7c03d0e090e6e01e878486db00f456c435180c2112c2af8563093614d212ac5250abd088e2248562829b07b40a641ef839224ba0f3c31f1285059e3fe8b650f9905363398c9482930d44527412788a20f6a03acad50219017602e80d100b601d409382db0be207bc19388db0cce19ac4b48ba71322095c1278149007e054410e84c50a5601b2093c0d100b60c9c16d8b4d11b501d6068805d00b602ac03a8045108221ac34a814d10ce059c4b088590f6a0abc0934167829a219c02288410d2a21643da82af0a2a049e0938567149a35a463280130b1d05362e88c78824f16e42dd8c7910cd01d606886f500b50176068805b000607bc02e87e904aa1c9a02ec05d0be20344001804511da1f4a02ec29701a2000c0f781110fd60c9c1278257151a0874111815107fe3a7c0b381270cd62ada02dc7cf0006203a029c4d7171d00f61b6842d085e225438a803d03ce0ebc441842b10ba0fac029805d07ca0fa402d8895029a0e6c6218075109220ba215c14d112a0ebc1df80030fb6126c5cb43af8932053403a882f112a1a2c1d787db00062174215892f08e510ae22881c9000110a616d81eb059e36fc49788ab005a081a1d7c14d00ea) (ReplayFast.packedGroup 6 0x3be3168c5d0a4e1d7202cc123001620cc42582a701de22d42dd8567056a23dc36b800f103201644438121001620cc07788b50b761b5c40c88f7054e0ad43df8875020e10dc097cd6f06dd041e005883317fa02bc00785670ffa22e408387271b46373c0d282f306e504863fe800b1066212c15387bf10ea023c39188bb0142198c34a88b9065a04ba02cc00b1066212c45a86d710320a5c02c87df011e096c45d40598baa002c419884b0dae206414b88f7054e0ad402c847f0caa07cc21d8447034a151c618875b020d03be00588330f7e21d409980ef04c60cdc40c861103e604841eac71511750cde00588330f7e21d43d4426381de174479a87de84b723dc0ed898081df04cc0058833054e1efc43a88870b7e0ad447b81db01de1f7c12d89811175096e153833b06861c5438c809c81df002c41982a7056a221c2e887bf10ea1ea440c80590c2214dc39d864d072610ec20983d3186203bc3168817117504ce00588330f7e21d413d829710320dc419a833b11761a1456187a90fbd048e425800b1066048c489833706e20dcc03f8133001620cc48980b311ee003c153826304b60bba09fc5bb027d0cde0058833122602cc6c088f7001e048c19d83371176098c0378e8084c71efc43a826285e71efc43a833704c71bec1f2412f8ffa02ac09787de846b0a9c0b0866301421d0437d89a305e6098c1f24107801620cc0ef8819098e22e415387bf10ea1ff41968de90da617c430e85871862102c25384ed0f161e34164842d01421a7433140e1837e01b2019c4f317b9002e07082350c1a22e444a85f107aa00cc08388bb0d0a19f435c869510960d7c00586bf0dde0c44633851e846b08d407043d5820e22ec07086ab112a08d61ea807c8067038408388bb006618340a6852f02cb0b6c4824033846a218408388bb01c200cc0fc82db1a5a3a0c151898102c90f562e880e085171a3c35d8af5098e1154619855e846b21240704107846a03847b2810701c208d436c867d03f217442ce8e2519ea09c211ac0e10be2183444e414b8a3e1dba083c1070fbe18bc070410781c219f40fc87e7112a1024019814b11761d5431882fb1d26218408383bc8297038420488b90cfa07e444587e6820f03842b6867d0a0a041c3018c310d561f1c2da8234820f18c43aa84fd07aa22da070c03310320384359810710c21cdc45d814b02cb0bec3ef414b851622d407081650066206439b88bb0bf6172c17486b915061a3434a81db15021f1c4258361131e052c0364165851600cc40c80e1020e218439b88bb0d0222d42fd86b30b72170417d88870fbe05943b2857b083a1ae4346876f0f8e14c220ec8771042107430f457b805e113c24f8da707c5041e145873081c303843ef81071176023c4528860820f041c4ab88b9051615ec31c8335063e0cac4308c1d0ff9041e070895711720a2c0838871063e218404785dd1175041e56586a30d4a023c29c8c3110c20c7c38540e192ae22e40708107051622e42ee88bb0b960c7c43088a90ff215cc315863d0b5d17762e586a10af61dbc3e3851f1142263c2ee40e191720a2c10b88610d960cac18987fd10963ac445d80e10af51b2e50988b88c731a8478c876f0d9e12dc29c42f189de13d4618428b851601d444382db0f010a2e03a8887051608e61518238851722ec16d828b0fbe22d401988190c7221844d588b912ae0bc446d463985b622d40198819054224bc4668380851701d438741ef84de09b46f9863882db17541508b1a820f21c435186a50a721c2c618407585b622d4019881900ea17ec4d586b911761a54281884a80eb05b4430807511621a2c1e183bf1172255c0f788bb159614bc145832b06261ff436586cd098e235c4728c5d0dde30c419a841508462aec3ef82a303d61bfc5cb81070de5239628389450a45235e34584ef096e11a425c849701ca1292365c68b0a721b2c294846914821312145c2c30d9e0a2c29c41ef92ae22e40b6886100ea22c41e183bf116a023c45480eb05e20b0c0ed8a4d0be21b3c35181ef094a1fe2178c32b06261ff45ef884a83df1a2c25c86d90cea1a8c249848d0ff2039c299416d80ea22c40b688bb03de085e45c895703d6079a0f7c8b5006626ac40c416d93f6039c4558d71168a0c1c18f831d109622e43fe869515ea148c0e48357162901d603a88b50066206416d88bb0d0a0ecc1e185bb0ace1efc568850305a60b3c42580d9066a23e42d08e8f090e01bc13486610cb20bcc178816d042e110a03ac3b3116a16ec2b380331032235c03a88610b4226ac45c88a905b63d1c7a18da30dba2aea03ac8d701d622d4019881905b23d1c4d588b9063e261c0f7807491af22d401988190fbe023c4308149119b0c7c7b6481d83c20e742c54791925e07242b0411f823a047c39c428587020e0c0da88aa80eb0b641c181c11c9900ce01988b912ae0ca43c885f1103900ce0198075074d00ce019886082cb18c42e48165050a1aac3548c30917b18cc3188368883307d416d85cb1b9500ce3c885f103ea235c14b82570c020b6c7b1803310961a5435d84c711ca03ac67c88bd0ffa022c20c84571199239606982db03ea00fc73343398672324a46bc3270ffa235c472844f0e2e217c3ef48e591ae1e442f888dc91bf0d9c29386ee91bb0a5c52948d7864e1ff43c885f10066))) (q (q (ReplayFast.packedGroup 6 0x1cc03b854486df020429f4245838e0e1a11dc2df05421e441c0423583be17ec3ee415b85be0ed2045c4490755021e045808707b904f6089883e82131f2c5658109027a20fc122823510da0c9445d86d30d9e131c27c867911a6056c0ef8969080a2dfc5534235827a20fc1228109159604c444087cb06de1b4c36788bb098e134427c867911a60e640ad847b03c611d46e786590cba117411d823510ad0dbe09e883f065a0c644128857054e0dbc33c891f11a50dbe1968825027a20fc122810907862b2c36684c709f6134445d836f11a615bc1f6c5d111e9091609e883f021217c4306861511a620940ef8cab117504f6565867b17ba0cac09e41099cca21b444981090226175441f824511fe22ec1f688d2848b0c6442b82a7065a209412286c91176131c084836f11a6173c52f8e24848b04247168de9192e0c6441288d30dae215a0e9c44f0376127c2b1410989a2074c0848319195237b2084c4d115962f7441f81d306320424436824501aa01c20e9c85709a22b2c5ee883f192e111c469410989a21c9c4128acb063222ec00187eb0da21b4c33585f10c2637b4711812900e21e941818187131e39b40ef8cd50b72074c08444d189e63bba223c6d711ee20940ed832d0e4e347c73b43ed8c0a08ec42b86d711ee20940ed832d052e093c2f6864c84770c6471684c704760dbe0e880030fd6077c36b8ac70c0a215c4498319143e1b3c332833705c608e4501806c85e31acc178836f10d90bc63e583ed169e078c20e85c10b760bc220ec6b90cb6195c3488693056a161c35f8a770166102c37c8d3c87db332c44087cb0be617e41f688810f9619da1b7c8d911021f2c665882506de19dc204c5f90be60fb66738d3705050dbe46c87cb07da0dbc44943ed8b821ae432d86570d221a4c15a858701661be21b7c8d9045a0fb41b787ea87db209414b85d511021f2c01782e30422273c0ed867711a50f563a5806c874f1a4435c81b78bb61764083411382261fac0db836f800622ea0dbc86d036e0c7458242f1868a224a0dbc86d05b60bc446c81b706de199c0f58a7886df0c1c089875085e3257443641b790da202442b8af70d2a0b6c1d3882505e223140db8379120a0dba1bcc68b11c106de0db82db02260de422a86471bb62c521bcc1b705420b6c08983d50cfa17441f683791bb6170c32943d5904a0dbe4698a7111750bc642b8af70d2a06dc150847d03d60b6c089894d0cde081c0ec803100c6115411585eb15f106de15081f30be236dc45d413383d62192089c8bb02261a2c462845b0cca04cc44982f111b2262c4bd831312c227fc40481b711a60e6423a83d51565073e1d9856707322f0c59e8ad10b4228e40b88269147e110a099c1b711a622ec01781cf093e1274462845b06de16ec1e084090266202443684d9033e11d42a3839308763d9a1b7c63d0225073e089863d039e00bc0db83c11965073e345811386de224c0178113072610740e7820d8baa113c1f141cf86de224c20e820d117606dc469811307420e7c01782e90812202426c844711b2228c2688d4b022e1afc28c85fb039e394c41244d191021f2c05587b708ee117c39c444791760dbc449841d041a102440484d902260e4c017898b10da067c2a3843b153d10761b788931176127c24e88c5083a102440484d9157202ac22388d90cf615fa223c8bb0812202426c81b711a61afc2fd885f1049102645d81b711a60ba4068840913fe236453a86950a26215c0ed8c6a883b0dbc449802f036e234c17485bb0825044e1b78893022608360db88d30b760ba40f5820c882736fc467411386de224c089802f036e234c2c3858d0ace076c2e48d5a822710240898808881306dc4698cf9104a17ec4ff88d8822700bc45d82e907aa11d423d845b0156231424e80e502250fce2fe85f50e710f562f888bb098e139446c867b03a21b321b7c8bb036e234c44087cb07320dbc46c867b03a225ec194832b104a20241d485f10bfa17d44e180c6875317041cc85871c5e1634630865d001e02d423a870709a2138c1f5436f917606dc46985c107322d04272880919f21c4c4124133826607ac46c81e78cf6079a19bc5cb10090bce1348442818f11d423d845d08be031c39c42f192f606dc46982f110120c441938857104a1a544d442f1917606dc46985c107321394178882514e217ec66e42f185d232345ab4263885637320dbc2e90ba207e433e85711e6624c2099c2e503d60fcc404813301c622ac0db8e530dfe2bc4412867d060e22ec469885709ca17ec12dc6950d7906de0f58516826707ac17282cd125e0a7c3ba40138026004415d41039e1e0ea201ec8810f96040c46c8db51e1e206c09184e509c22024099846f007a23ec0b1403d8f9620940228857054e1a54476892b007904ce40d88810f960ad4489879f10ae058c11d41239e1e36d435d8b410d7e288c348840d056606dc1414103992e131c57d8d9080b3212c02c800b10661efc43a812307aa002c41987bf10ea096c3ef81030f52206423f88a68247048c09988bb0d021ccc12d86730fbe1b14081847f05f5096e171877b127d04ce09188b90d2a002c419833b0dc2188435887db0e6e2062091c00b10661acc2ee88bb1152368c27a84ef05e2172c36185390ae616f4047844f0cf223d2090c6ed08aa23e2083c5bf1961) (ReplayFast.packedGroup 6 0x17860618e308bbf25a42ea864c8a6b1a3c52285f30bf20acc597888f0afa24841ed446f81061de21d1c5e10bbd00261d18011001203e21c1c003011d0d4e237866284db1a4434983da822b113c24f800080b7016c16f8114822f053468b411580b614d413681db12e229fc40c402b88b6127c031802b022a246c08b426d9032016c1368349101a0d4c1c1880b189a079c3bb882286a709b434f805b06aa2094497836b10221ebc0e481c3037a1f3c3f68353069e202a1a9c05b125e07240e187cf037a1fb440c84d9017a250c33e881f00b60d4c40c82fd154e204a34fc56100b509b634f880b04da0e0e02d881907060ad4153880d061a0c2c41189ed0fd90e0e02d86b1103109b634f8ae300b6202c40c826d0fda03241c083830d8a244c40646c594fa28bc725426d80b61b144068e4b07020e0c13689f48d8b202c153805b10320ad4358c0c30a691a7e02d869f15da250a34fc05b03ce208c183880d0d2a20641578933189903a6250806300ce26341bc80e88cff24bc1aa823905eb172417a435786ae1df42af46738ce61cca337c6a91a81160e2b385a31a76099c1b842618c5209ac130837082bf16840af85a4844f1d1c0afc26903f9054e2e6801a80b7054c02d881882a7160c40f85d10b06207c171815f0cfe19bc0a98227132919fe1718a01005225fa31cc2e30c7a13f45448a008b0715dc075880f0b06023c41245eb856634cc66a82a9002630522c1c2e30a06057a0a7cad1029e041a0afc80f0f5e203440c899f00b620940ea847d0c72057c40983bd0b82073c4f2415f80b607542c182a708b627e440887af005e17ac15981db14623c3c2b387070cc61a7c34e83eb073e057a31cc8190b06203415388110f5e0acc4898f0f01961bda317c1db1d5517ae2dd8e810546275a057c2b5017e02bc37b88f68b07160c40c45d9929a06362e4818c8b5b36fc17e45839016016c407899f121220922abc45b0a1a16b229ac00d0f9d12863be8386891308e449742b983be0ae2202c5d70e710a0e2f985f905050f8632986550bce167a166c2df059a1a641c3435d870e0e040e0833285eb0b7c1a9892f11562c5a179c9171d0109262ea8248852b0a5c47142078a3e13bc2af41279816201a08ac06d1cf20714093811507623be20d8c67d011d0546179815100520b8c14a4151840e0bcc0e2802900c206c4075808f107e1a140ea883308b611f4171873f131e11541e08099083e114c41683b302a20bd4586810e85eb0b8c55f4151838a00a404c81170c5e05442b142f3836203ac0478e81107d0bbe3a783ea85a726ac41e42cb980e2fdc128c42b19ed0926017849f07c106c62bb81b100a5081e10382198ba2014a103c21901c60924036815303aa081c41f850d0432036417184850cb21b8c19a825084930754103883f0432038c1718249179a209c1ad8251946a3d1c4d7424983aa11f41718249005e0ef44168f4710f909261718f10840f3a040a985d503aa16e436c88390432038c06c87b108fa0b8c416873f131e0ecc65b84890a1e3a04037802905e6081c2ec8d1c84570bbc32d82f484330b8c1698685041f20cc4cf883e83ab3bf417181d50806140c0ed81eb041e21320a9c02905c6054a107c8f71069080634282e303da23045e941d5801a218c0ea88c483ff172c43e41d5933e22c20a7c269003504062e888a081ff003442d80eb029e1744080840301fd0406080882d029e17440ed800d10b603ac07f82e30d0a0b3c47e82b2820307ac0a785d10202003442d82e301d6023c089818f8d0a2f4a080c00d10b603ac0148100829f0b8c48b814e82a70a8c107414f801a216c075805302033a0407fc08f112503f62dc85bf0b76014c44640a3933e221a029c2e303da1e64543826d131e0a5c0718dbf059a19941ae8e2504550036171800d0146063c0ff80ff043100361718de305c617ac455820f0baa0b8c2f588ab031e07b40068b3503d608040a78101049203640ed8053022e06e407e8835118a1ffc45f8889019218e41cc8a590b0503f60a98f4701f9054e1fd889280a707ac0f681db0156035c029840511a237ec448414f82020b8c2f588ab038e2cd42ab82450a6a12dc49784550ac5040608082e30bd622ac0c781e903da07ac0ea8959166a128412284db029e08ec49782cb0de60944026840502a619fc2af84c10a6918e626c8b2f1da6230a100c20112b517ae1a98b9884031754100424985c609222c1c99b0b06290c41c4201910e063c100800d05c607a40f68de3103222d44588b3511763d1c4d581c7048a22e44978e6508aa17ac2e24557838e09142ab892e8c5f2e842b142f398be0bcc65b4249931a1db20a7c92f053e063c4c68e9705c6028c087823b09b61bcc124814f0bd5028e1718029014517ae02682518846138a0d8c5d11071063e0d8856105c6063c2f541b183620942313c4b70a6117ae171820704a208660148218881333fc0ee8738836707140d9806c82c719dc0f184088207040c0b145dd89ae048a0e8c00303a2053404745db867223ec28b87028b6b08b4197457f8cca15ee47c86ee8a2f09fc13e83ae8813102420e45138abe157422784a28a0b113c2b144e387ea11242af81870a69134624f8936888f0ba417287d486df0dbc2a043b58bb2189a1d5c7d310821fc4150840480ef0c4c18f884080e7)) (q (ReplayFast.packedGroup 6 0x1d43f2812108aa298434a86bb098e04042af40998db212043e882a71b020ad203ac07506be04fc3e9407581321fa403a819d03e21f54012805b0c2a1a8434286ef0dda141c3108ac907661f84297829d031e1f344a387de827f02643f48075033a07c43ea802500b618543d587d711f201bc14e818f0f9a04fc78b418f865a00fc12b87df03b637ea04cc075013204861af818e813301d40ce81210be217ec02d8099031f1f4c5d587de813301d4342819d0d5a36e437786210c6a18b456483b3059e0b5c3f080e71e1214a445783ff089a1d1402182df040a080c04c89ef0399048655987de80eb1a140ce80750fd2063c1e486ad0fa62c7c342819d031e0f2435486ab07fe112434680750fd21aec35c85fb00b60484263855f0de218d407087cd09ca1f7a0c7c0750fd20d7c3e986950d7217c412e87d111f211541b386bb0d72131c2fd805b0eba1ba40fa855f05b602340c743c98dda0f2431084ab0fc1097603a87e9033a16fc3d587d71996016c0b187cd086e39ca03ac19d0ace16fc34286d90f561f5c35081f10faa01d43ef8399039e119c3f087d10a460f244f58def0dd60cd431085a304ba006a03ac1f10faa1a840ce86850c2a1814309805b07fe147c27786eb0c4219042af818900ea12ae1d98ac888cf19ec45689b700b613bc27a805f07fe1e543f041f18d4206743428355084a19bc4cc862103e20ffc2948b7b0fc20e941d98ac90fc907c63098dd705f21f343e88d8103e20e945db86d30fca016c18687d305730a9c15c41f18c26375c3e682f90fa236043ef81f10d4210542338679155a1f92233c6131c7e1e8419187d300b60a9c15086550ba20ae43f241f1884a19bc0ce85070a46147c29387e107fe22ac22481f10fca183c32884670cba123a0f8c3b306aa159c0f884678c42041a0cec6730d0a02e43e984670fd21a5449a819c88cf0f0c23383bd13c9119e3188e9302aa08a2232cb6b00b5112e291876e83f707ec02d433d8d1e36c419e88308887184402d443f8c5a019220dc0b507e50e8e22783a287df20cc001822681130a6c191861501120e02143c8050c5619c414343eb88420ffa1f4c0030fc90f4648c805a878b1f8400188b083ef07dc02d43b78a1e3cf213ec49f04f90e8e0d98000873b20e42e0882c871f1a2c246436f9c560dbc1f2414d829a106a1bac96d00b50c261d98c83178509fe05884e10af109f6419826f80061f42135c29b00b5048629386e681df18b409080ee84c7181476d42378612016a119c4df0a8503be30380ee846309bc37641a78646016a0b9c6c31da105ae52c82df1cd2003408987eb10ae20fc08481398d862022052c0bb03550206184832310a9008e01183d1010203da02fc56700e60ecc2e08a3915a217042b383b30b4209a4648815f079a1d341c783b706ea017a03cc5671922267c0e7407580ea1b6c1bb40758ace1704648837706e61b544588335004a08b403a82fb0d420f2203ac27f1176159c039857708a221d403a883303be2ea2039c5c1103900960398c1d046e09f4039819f0b8200941ce83970716159c03c81a71d9205cc0b58545078a2ee42d080a5149a17d4215879b1515029611881fd003604e43a3809f01420e8c21540798b82159c11980790149069e2b385c1192208dc13e827f075e1d240fe85670b82324411b827f04fa0fa43cb8073033e00945dc8ad10b460f140d385450dba146a11bcac100e5089e0a887d0814b0f142d040738b8201cc13e856704d60dc2039c5670b8201cc2d18d0b0b8200942b380730b420f1c1e28227073a0e5c1cc838b192208dc131874d07d6198c37d80a507dd08ce119854687d70fac23380a707df2f8436a42638b82159c03981fd0b4508de392826308561a4434b84ed0a8e14fc0c9823717450fae25884ab0a7d098e25984ad0a7d01ce0128227073201cc0d381a50da9069e012837300f3170413183ef0ace32441f58749034e110c36e8078834f17042b381a687d71e74228862884c7373c21f8233895215120d3c17300f301e42a240858326069c1f240738b82159c648802507160e641cb82630466188c11380730e4a13b4042819307d61502042cdcf1922188c1f483af0f2e1d2428d853f00f30f140af407399221d1c3c7844b0a360f94039827f034e10fc03c80848897064c0af83c50a8a0fae0b98372846710ac21682330f361e3413f862909da28942254263845a15dc2fd89ab0a9a1bf41314227804a0e2c2b385c10766142411385fb0b0a1d240af42278b82159c012838b07320e5c1d985a10a122b441ce82270e4a13b46e783cd876616841348c9102be006c3a6846300be121c1bac171091d08ce215842d07d61e6c3c682370c5213b41ba8dcf0e4100962b385c11922162c2c381e10bea17f41e68233034a009421586fb08ca0f4c36a83b30a110f4e2648474804b06940d38c910e1a3a9401283b307a614f436286d583aa1f7a362c47508be117439c426b84d62eba119c5670b82161c2c5823306ed099e13381fc879b17ec2f885c10ace0e341c5887f0b160f340ef8233105619ec36284c70a7a26dc36a837502260cec42146c5989221d2304c5fd0bea0e6462480c683bb1e4c35c88fb0cb6077415940e1835e0382045c44f01150f2e00687d8822f053408b83cb1b121a8c30446b183be163234fcddd0da5) (q (ReplayFast.packedGroup 6 0x1fbc608809905f21b4c1c086a307ce3b7209cc2a71532076c0ef808906e903e6401800d0f9a1fc430983151dba02643f782a703be2a6204cc2df0542200c1b58c1103ce29ac689838103b6131c4978ac701321fda04fc5790ded007e00f80f911b2044c41f8deb1175007e04f88d301f2236400f8113107e04e443681971012220441b88571996011209cc2a101f22364089883f013e234c00f818904760b7c1c381cd0692224c42b8235057a04e204fc8bb000621b400f81890416224c22785cf05420d1416f809e8417000c43680eb0786044c41f80c3041514ae15082df14b9082e489866f10ad04f62b1855f0a3a128a07cc01f021220240cb886d033208ec089883f003e0424404819710da0c343618856803f04f400f80f911b2001c45d41dd99fe23ec3c340f9803e22043e58109101202ec07c863b10d903e608488090d86296442b402783ba33fc47d80270a55007e45d801f000621b415080c30b45007e45d80c301f2007c001886d054217440f6820a89d71124275466f86920a842e882df1bb612822d1c9130b46215c404830b0475191614b81f28b47234c0b981ab05be0a6220ec41d05722da22c1c15d0392391a1f3c59f17290f863f4800311710b2e3ec8003110d099e52482ca84c31dcc6d3845282c71eac00687b48143028438d409f87c20e1a03fc1e30ace16ec64882a90f3e1bec3ab879d0e8e027c1b883731a7601fc698409f9516099c2d140138b7635bc2b38c91199629344cd82bb056617e41c58013013e1e7c1f381630f3a1c8c130858302a6168a314c2b90911187e2e88e248c3319e430c84f5136d18762778bac87d316ec20c40b588be02d423b4101820222d21aec3b107763b14431410187d2219a02ec77700ba1fca02dc10100b50226044805a81df03bc02d422d845a0d72040c08100b50a5614a805a8c2f1cb402d46158eba016a23fc47f00b50a6614c805a8c23237402d44198832016a303c85300b51806453805a8b8f372402d42fb845a0bea096c12d00b510ce219805a821b043402d45978b2e016a2c2c6af00b5085610a805a8a9b235402d4545845a1d922a1c22d0d81012e116804a8a7b1cec02d45378c02016a126c24d00b514be746805a8a5314dc02d451b8e4e016a284c85f00b513b64d6805a8997171c02d44c98dea016a259ca4700b512c6729805a895b384c02d4045808a016a244ca1b00b512065d3805a88db2c0c02d42898512016a233cbb700b5118e3d3805a8287050c02d444d915e016a20ecb6f00b50f26116846c86672a3402d4331940a016a197c9c100b50cb64b5805a807f00fc02d421d843a016a123c24700b50136116804c865308b430f42218442016a193c32d00b5011e116804684a7094c02d40438086016a127c24f00b5095e12b805a864708b41984321845a0cca18dc60700b50c5e30b805a862b185402d430f862e016a17ac30f00b507a60f4805a852f0a5c02d41f583ea016a15ec32100b50ae618a805a853b0c9c02d429b8636016a038c4f300e104761cd841c804f17fc47d826c800f030c51484d715ce001c01340ad8f46016a054c2ab023a02b423180a8843f087c02d425d838e0b9c125cc7f00b5090e0a387f303a6216a102c00b1065080e336806483df18f403241b58b820e64063860918c1040630e832305361cb45db40c182221f5203ac32900b5019603a87e500ca1f543ef80cf05be0a8473287cd09b203042b08e69070224bc04c808d0fb2359456340c180ca1f5473287cd14b21f4c03a87e50fbe0c7c19187d100b6032415c409984720d1203ac06501821f52032c1110fd602643e9835f02021f4435080cf0dda18b403a87e5116601943e68d5f0fbd01d608887eb06be1bbc03a87d91cc606144c7877f0baa092c0ed8242813304043e881110fd61a8406787ab0fae0a9c3ef8d5f056a1f3405b80cb0bb6016c3938099087e1bb2080c67b05b6240433d81110fd6284415e82db059e0d9c37a82fd02021f6209fcc251475048628e8469098a15740da812a819f025c3f581110faa048406787d1176e016c45987e5027e0c3436b87d2839b122417a413f812e1fac088823b0fa9033e535831f019d04863fc8605012e1fac08887d5054207cc09086c9047504863ec87f90c0a1f7c27c87cd09ea276c26380970fd604443ea86cf063e1f446c08aa7024215bc3f24121863e1f446c087d90fbe2a9c1f687e4812f1a8409f81210ff218143168a650c9a025c2a581ef00da0d9c37841218242184c30283ff0a3e07342ac82070d421dbc53387e5027e1a1403a86ef0fb223e424c808d078236a20e6c6130c0a0ffc28f86a10c8223a2090c6a114ce1f940e6844f02410736350813f136e199432a898f0a4e1bbc494855e827f1a840e6813f0c0a18b44db86690cca17bc62e86ed04e6149c0b2c06d131e132a09fc6850d420734533813f0dd6191431f8164827f1a840e68a670fca147c29383ff0c2607c4322813e83e3112400241cd8baa1f643fc862d0d421a1407781010dd906762dd802503be17aa0c7c3e309320f020b2c7e5027f07cc090c0750fb1026630a88f9053a02643f280750ee61f6204cc35f0fa61a8463480990f9904061aa835f11f201d43f281010fd21a841d2860d0cf21b3c0b287d30fa20cbc1538065168e0aca080c3550faa0d7c3e988f9066a) (ReplayFast.packedGroup 6 0x20a4721886a80e70ecc62f404187520104039841a83a7277c1ec41c18c120ea20ddc0ab01a22ab401541b18156034455c84d90055066e22786888297052c00f40d7803e066c2bb8383019206c409882af03aa11f4769802f093e09241e080d7107506c642d8aa903a9066e2bb801f070606ec0d8885b0336159c2e486570aca007c0c688630a1a18f42d786210dbd066e2bb801f070606ec0d8885b0336077c0ea82e3005e11f40e083c10c7a104a0e0c02f05c617542bb80eb038216ec4d989768383116c01585770706178c1fd83ab0b16036418c8393047a1c240fd41bb805615dc1c1819b03be13e40e9885b0b820e640ea847d077a162c2b285670b6506c61cc85c10aee0e0c3da885903be27ac6fd86b11556162c2fa85fd019620bc32b86c5095223ec36f8e2b112d066e2bb8383068105c62fd81df13e5057e06481aa822706ec01541098ac637f4000403d857a00aa00fc113107e22043e5801f007a23642ee88ba815b0cd44de403d9176007c089883f1abe02b200fc17103aa007c01e8113107e0424459802b098e35d445d401f822620fc469803d003e1fac0cd885702be244a0cdc463007a044c41f81ab02bf22ec06480ad821200aa01ec171022620fc46c88810f960b8c01e849f005e02b446982f1005606ec6a788bb020612ca056cf4b007b00f4089883f03aa23644408893056a2c9c32d865f054e1ae442b840f015a234c31c80fd07660e9c0af846105dd02b6089883f05e206ac0cb403d822620fc46c80ab015a215c01e88d305e2332c0cbc045005500f646c803d117502b6089883f05c60a9c05684d1117606ec24a802a815b2364171819711a61a54089883f03aa11f43e583bd13761aec05688ba832f044c41f88810f960bc40158437037613444494171803e1faa0b0c0bb005500f6089883f11021f2c2ee803c8273070401541278b7618c207cc5b90b7611543188652819b0a9c29a40998baa227a042c5830509009e2e6819b004d01be38e843880d3291434786e1162212a444140518e0a0d2c1d7402b8ffa0144403802b0fea1eb42e580850fe601a43f7899f0bba040c404829700de180431886530be2115447688f30fe101a604287f300061f340158051100e0ba40348091101101a600181b100d102462e582f2800f001c0c48142810b014440382a10056172c0ad800d068a0b7c3f885a70062024458f865480df18c454088c90de21aac3fd8527062e112430a40518056014403780510056267c241880880df056c3f940518d6600ac028806f0fde30440938003133e1f34404868103aa11f42ba85b703d626040ec8637079101be028802b055e01bc40180850b6a132a042c0f90fe101be02887f100de1b5c0d3406f8aee1fc415787f30b6a000c1c187cd010a2022028c7f100a219ec33c87ef100601bc3f9800307061f3440486d7010b23dc0ed82e302c101be028867b0fde00ac00687cd018614aa028c0510fe61fc409c80510fe605247264051805607444cf88090ede3c643678e3f096e164a015c0990fe6267c404802b00061f3420181eb0fdd00ae04c87f3133e2024342802b100e074400187cd0fea1eb4787881b03aa1c0437d872f010a014403780df11f21cd2042c0990fe6000c3e687ad1e1e03340b881d508fa0f0422d802f05c61cac0cb81890326021406f8259147614ec5698ab501560e4c08780e303f7114c03641978f5a0ddc1b9825f076e0f920b8c0990fe6000c3e681d50fee16fc06680990fe6267c40486850056201c0e880030fea1eb422d8eeb091e0c2459e850f0cbe292415a41678d0a237a066c0990fe6267c00187cd03aa11f41e0824901321fcc00187cd03aa116c015880710121a140e887f50f5a1fdc77580fd091e0c2459e81710ad6099a015c0990fe6000c3e680cd133e288440488ed0fe21a141718a0303aa3a040d9816700c200aa0b3c0990fe6267c06687f50fee3bac5e18b3d0d7e1ae46da817109c21a4412840cd8fea1eb4066816702461fba0b3c0cd01321fcc4cf8809055e082c0b389a50fe1033604c87f3133e202435980030f9a1fd43d680cd0bf6200c08187ef0cfa07e416e82c30a060c8a0b0cd2d137e01b42268774819b1fd439e80990fe61eb435a81970fe202b43f784cf09c217c400187cd18ca058433082dd019a087423c80ab001e266c401867d03f60b1a10ec3930742200c33e81fb14dd03363f784cf09c217c43fa87ad0e721c042f987291006033433e81fb0b3611e20b0c0990fe6000c3e687f502c2198c274845b066a2a843ff40ad899e138415382b5016e032c056419781321fcc00187cd05c602643f9899f0a0620220b3c35f0d5a3d7424440ad86da0d4a04cc0ad0fde0b940cb8099100e29140b34197832e02b43f78099100e0a6c105c5fb1e72200a0cbc0ad0fde065c6bb8802832f065c04c8807015a1fbc2fd80d30961065e2f88099100e02b43f78d77100617ec13581f5049e087474b824a82cf2ccc40440ad8132201c3fa87ad0206026440380ad0312059c3e68197000e1df20cbc099100e02b40b387cd018606244a8416784d6059c3f882370132071c1758ebb051a20220b3c099100e1a54153816718de071c05688070fea1eb4081409994b21fc404c81398fde03e6153800d02cd02666528a5910060dac3f882a1001a1f3416f80f90272))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0158a0b09920abc0498005003e22cc2538165011e002c42c87b512ca05ec0aa81db11c6216c02081c58b960822020c567008105ee28e8469093613142ae8175025505561578965008613bc352867b0d9a17c40498cab10b609241e085cb14a9024e02184ef0d4a024c0aa867b038a1b320aac04309de024c0aa81c50da50556002801f008613bc459816502aa024c13d81d310522184076885b089e05ea0e9c01f0706016418c823c838b19240bdc55f0a42263a0aac0cf000a007c02184ef11660594047882910c2035c14b413782ca023c41480d710c1024e02184ef0d4a024c4c7817502f6156426286490cd61b32049c04309de1a942a8898f125205d40bb8aff0989011e03381ca8087055409b81c507fe112402185cb0ca9010e0e981c507fe1fe40eb8043019e1b4c19584c908920a8c14780470446109c24f83ac80871b4c1958449026e172c32a8043131e09541384043808603ac09b8093039605dc4e34271800a04dc13884e3138909c649489c4844711242c8822283af010c002801f03a6075c103423d927600aa0ebc04303a6001400f8383105207141ff844902ca04dc2e581d7065d071609b85cb026e071414341d3826e22cc33c860d0ada13f427a87f9038a23d209bc1d3116619e409b87f883a70a1411e844f000a007c021800b070630bc1388005003e002c1c181650ace16ec33d86a30d9a1b3c2638c1105de186c4318499089e1754325862103a60ec42d042ef819e0bbc1e0824885df127c0f9828f131e14941d142918f6a21642b385bb0c16161c146c1e107e50a1611e8005003e010c146860502ca09cc36984f900560a1414686050c8a08f2139c6450453001400f816504e621841288833011e0c64114428d847a113c00283ff0c2609c62ea8270850b09cc4308833014a023a139c01f02ca0e0c0eb8828847b001400f8043047a0ffc3098273040d07661e481d884e7010c002801f047a0ffc30984490ff21b4c1c1816510b609cc41484c906560a1423e828d075a109c023851906a10a36251828c850b184c00287f90da60cac583844910c6075414682850abe1494245898f0ca2167c16b4285800a1fe433d86cd0cea1b4c19582710aa20f5c0bb8284851b112430980050ff2088c2ac817b050b263c2d481ca847b001400f86050d460594103838310b609cc414867b0d9a1b3c2638c11047a02f4067827d83aa0e6455a4273800a0e640eb82350056032413986d3098e11ea139c0c907320c3c42086c3019e25d40ea423589f2146a103c86104a2002c41987bf10ea023c3de802b1b4610d20ebc0d703be29fc067416590ce0e0c45a4043808618143518207005608ec186800d019e05940eb817302ca1114102882d107202f455384c70d9a199416f8aa9106a0de422a81c90abe36ec2b14231838e2d72103c4f9064a38b20ebc60507ee15bc33c83ec838b113c2e485bc82cb0a840f940978ad217d42c440439dc600141ff84f508922c1c15086550ca2172c2cf88e6800b001404b8613109e0594021835703ae0a120b2c0970c2600143e140978086025c0e2854b0849025e0218165038e001410388790086025c0b283570a4e22ac03686510dd229ea0b2c0430462025c3be823506ae059429388ab03e508d61188043012e1df4103800510f108c600287f9038b010c22a83590d4226dc14286650a4e2a120b2c3570ac6148c251409785222e6a021c6a10086059404b84f50c3211245838223038a08d4118817b13ce148c3108631036601b432a83c11b5a16e408082670ace1b6413987b510c2073c4314273820e0f12118c635046219420e2c16500861a8404a857f136d059630980978086001435083ff0a3e13bc04a8272808700140e2851f1dc61a840e2854914ce153c29189b70da619ec0218097094604040b2800304fa094418c830f0453029401541659052218406182bb03be1842021c229093e07142a489b70cf61b4c3508a670a46141c021830f02ca0a3445a8bc311190a360e285230d42152453389b70cf6127c3698043061e0594283828d1066221c0ef8a4b091d0a360e285230d42152453389b70cf6127c3698043061e059418c802b0a0e2f0c0af882c82cb22fc44488351162077c6fd4043838a15244db867b0d42299c2a785510a3e149c2918005051a22fc1ff8165109a20d431a82a7056601b40ef8043057b1134379428d8d42094424f81c50a92299c283845b051a123c446428d84a2071424f85490da626dc33d85071786211441682a70566077c1938a9b0055071635081c508aa09ca142c6a10dde1bc43328641136d09ce342857a838b1a84534800511f2018c14682850abe071449480e106be00ac04b86a10ede09cc002828500c2210436188290cf626dc61782bd08d204ac29642bd87820984251428d91f200141468003019e07143fc855e851b0d7c128428589de13d45d64273800a1a8453386190c390016350862d000a23a2133c2cb10b5094602c8860800b18143168527000a149c30286a10a9611544db806d0cd2199448a423d954e219a0b2c165047907c61e2886282cb147c293816507fe184c0f841658d42149c3028251136e19a433285ef0dda09cc0b242518c0a149c2a58004847b1a8447442358c2613d43288223160e08c44f3421d8f561f5c08187e88417030c44d82b483f7) (ReplayFast.packedGroup 6 0x22d400987bf008a06741024045802622d400288b919960812009c0130fbe008c00f802985c63a0403080290965004e011801f002622e43508005062a069402c852f061e199436984c712c61502009c0131169008e0228023116a023c009c0130409008e0288875008a013c037868f0046243c57a8293066a00ac077805880a321d419e8044804721d4022857700fe0144011868f00d21aea011c7bf10ea0114027806f00fe014414b81f70886008c19a807b0f7a00aa028c7bf10ea013c037805106961142028c7bf10ea013c037805106e501fe02781a106e60cd419d884b00fe00ac05f80ef888607dc14b807a817f2864027407f809e1efc43a87bd00dd01ee20e82b90665014655d819100a101be41985d1008a1a3c35c85f100f9013e10c8110808b22e400288b900de013c425831900f620cc43a8117011e0a4c022407b809e212c45c806f06321b2a037c02b00f6023c0378ac080f700ac43a87bf0f7a20cc45c804f1e42212a038c2af00e20aea037c27b1172013c42586d90cf2001430685d10e3e22cc32a864d082a13fc1fe84bd03da19e435388cb1222167c182404f86d60bb412840238046212c19d88750f7e0dcc19e81a103220b141b8402390961a6c35d833b10ea023c2bb80688027000c43a812f01d62d0c00982b5009e0582009cd6f1996000c32d865f054e288c35c85f10bf201bc15d80bb0862129c2548023003e004c34086310c0e19442248e0d01de0ffa011c6b916221b7c19f82bb017600ac6658023008a1eca011c33d057602fc2e68003129214543ce871d076a0ddc2dd807b0bd603dc0118a1480df196c35c8a231ade332c2e681e305622f544a4839b095201fc00f833d162201bc228407f8cb61ae42f88d6f19961b6403f8600809f35bc66585cd026204dc00182b3054a051434686570cb21a3c349801f009e1afc218840b0b0e17042dd81270c0e066c07c85c71089013e2fc85810736006400e804f00aa015c648844b090e0ab20a2cd6f0d761ae42fc857d124210c209bc695054e2fa441b41218a46007a084c69510a10396150823081af1ddc42840a382ca22d40518851061a0c2c4688c730055028e15380a3001a0592051ce450569025631985b0810f17d42f2408589321474000404b85b22002023c4f30055010e1838084808307e430f403b85be0de2010c3e110d50016002804304760082002c087007601042518021000a018422a81c90211010e0208043004224bc02340438076008402184ef11560df42908512808f010401d82cd004101060108a59012a00840208649008613bc352804b02420b7c26d4041810e012c021851d08d213bc35284c50d9a199401086d3061a01041df809508aa1d2c036804702fa0b5a04ac021010e010c277803b027a1df40c486a5009600ac0678a6b00e22542043c04309de113c04380938a3a0902043c03b0042001415081cd059901c605e80bb1065012e01083250475011e290893880770034010402387662b442e0814f079a036c01140338556005447d4021808613bc4598005003e0084023803302ca00ec047838300b203ac41987bf10ea128c3de80e500560c5418c8071015606aa01dc005003e010c27788b302ca011c010882910c2218c01d8315046a039404a802a8077011c43080211052001400f804309de22cc0b2803301260fd406b84a302aa113c2f88d6b0b7200ec2dd86530c7a028c29084c30aa201b40d4841f010e16ac02684c10d8e035402540a3800a007c02184ef11660594010882910c2035c02381550be235ac04980330946113c01d851301c2057c015403381460084002801f008613bc4598165026e0c540728032826f028c0108005003e010c27788b302aa17c409b844f0ab20514015817510c2231c419417582ca0e0c0af882882ab008402184ef116608a436941458086130c2908005003e13bc45981650146011c01080930d4a04dc227810901c206fc0a28251070600ec6b58828807716e42dd803a828b0c643c1413782ca039c4198887025717046b540e782ca0e0c41485e110b5028e0108005008613bc45980cf0146039c28d40a38086033c0238021000a13bc459802b0146039418a80e7826e007a072c021008613bc45982730da5028e00f88b302ca023c414886110c60256697885a808f010c28e84690d16011c06780e509361242023c04309de008400288b3012a146c023804309de14743528469098a1a2c2ae8559091a03840a2844f077e18cc36986d10c8e09e204ac0eb008613bc28e86a508d21314051855d02ea0252051c005003e010c27788b302ca008424c8047062a00ce1038383014600ca023c499003e059401980470be2081c1c180a381da216a04ac55d012a072a023c01f02ca00cc0ef87dd0146216a019c20f1051008602184ef0d4a00cc010851d08d21314345804701ce05fa023c67b141604aa020c68b092e039c0954021808613bc4598005003e002c1c188630d4a0104019802b017a0594075809302aa144c34c8aa910b6113c2ea89c7004208e40234155800a010c27788b3003e19ec0b2800b07061484505809305b605542dc85bb0b8226f442d88bd089e194a0aac00500861a9427788b3003e19ec36685f100820594005838310c612fc2908033005602f416d8aa90d6e18bc42d4041819e010c35284ef0cf6)) (q (ReplayFast.packedGroup 6 0xe41cb841080d7036c051405b829a016c0468089016217c418a806b025622d2035c0050d4a357c0d48047132e0abc150806b01aa3914489885081ab04a452d81bd01aa055a058c00500b60224082814904522bea051c00d0fc902260448005011a081402d814d014620e455681050be238c2051c2a101450226102808d00b60534055808902660e72044c0050d4a129c04481a9008e041453589d90be230ac3d8882b0cd219941cc85cb0b1a31842c3800f0cae19742ab847509aa163c2bc83db0e2202c43b883b91d490226055800506d6136405e8c4902661ec441c87d105422b1c0e0896503b6069c0448388820b06a40824179845211c2082c0470da50236150808d105a028e1728a07026604142d3408d800a21bc3dc808d0352036c1e5408d829a016c446888705be0a842e5800507ea15841c0817901461364046806304ee115c4a9408d86d63a5c03687d9011a242c5c440a38d4a011c0de83d50da101ae17581b90711016e4da805b07fe0c7c309806b0b962a4a02dc14d000a06d4051888d07fe221c309822900b6077c5c483ca814705340da80a3186214e40d081498f7e21d400280db001a07ba051c14d000a08cc3e2887b044a0ffc05181a101b605243f2423387fe016c00286130452077c56341a1835206843694229898e13640d486d2836b00143d8882b10662f2c416883904c6100411481a7035213640da422988021b4c263842303422b1c0da81db04d6095a113c00510d501d603a80ed1051088e0aa8a72844312741e0412d809e088409681290605066e0eb81cd0dae21020c2c493030a066a10dc1a1008e2eb210ac50702422f0c431420f8cca2b0c104c17500d904766b78d6d0cee34dc08e4207829e0b3a0dfc16f0325063e0d7806c80a706fc0e8855e805b1754227806d131e081c0168053031d081e4c785d500a6114a100c98f1a1107de31084ab02a904c609885b482b304c4190404d82620132024c131009100ae0ac802a82af055c01541ed853a00aa0ebc327005506be0d7802a837f06fc01541d389ee00aa0e8c4f1005506b60d6802a807f00fc01541bd837a00aa0dcc1b90055073618c802a83970c2c01541ab865600aa0d4c3250055069618e802a81a3034401541a189f600aa094c12900550496092802a833b1b641b4419b8db214ca0cbc6d90b85007e375801e83271bbc00f41918dda007a0bfc527003d05f61b0801e82f70d8c00f417586ca007a0b7c367003d059e1aa801e82c318d400f415f8c5a007a0aac631003d053e1af801e828b1a0400f41418d56007a09fc683003d04de342801e825f1ab400f41278a220dba08bcc490d89042e1518260813f0e4404f40db80b20d3a054c0db015103e6038887280a3136402840878d3a021a07bc49f074503be22e83d281c31a3c37040df85b6104a04cc2a30131034e02c8768817f0a5c29e40b98b9e042a059c1a7042902be31e83368123069c750408f8706004a03fc99f002501ee009886080e307544dd847d077901be070802a80d33a7c00f40618a3e007a02cc0030025015e0098003003a033a02ac0c501661ce2029c4491b5d014605e8199028100a65f282b715562e1c1ed401d80460fbc00e80510026000c029868500520192028c0130006014c342806500ae01540c9837302de014202bcee903a9015600180530d0a019402a838d1976075202acf0f0436000c029868500ca1bec39580df00a328ec0ea4023803a004c1f7802300061fa43e4887f00a2086c4cf8f0f003e176c42a868506be0b8c09f81d480a3008c009801d07de015442a88f712262f9c19c8051003d01560098d5f032d00761f7802300aa0074009899f10aa268400f85071645015601183ef003a141c0098d5f00560744029868518ba1bbc19a835f0f66210c69088b30a36214410d891f06e60dc43cf81930a2d014e4cf801e803b141c009899f003e244c40d8f0f067223dc00e87c910fe176c028c1db000621fc3e487e905c607545248091052a116c2208486803b206c78782a71abe00ac00181d100a2247c02983a5098e31242ed80190039014e3e2887b0bb5014619383150a3610fc42e40238026135c6248bab133e1aec6748a2116821a44206802308561d841f7805100aa015c1a3405189ae31242ee402389ae000c35d8ce914422d043488b8f071610341b9842b03261cac6648023003b00743d58b3d03a9008e00185dd044d004e01187df00a2004c02980610cfa326c02c80d280c3212c009857710ea1efc41982a7015d016616d829d1aed014e01187df00a2212c00988750f7e1ea402c88330cf20b6c64d8b291aed008e011801f0402004a028c0510046007c029827b05463a0467e87de80a7018400985d10046007c1af86ad00a2014c10c87df00d222e402c87170c5200aa034c60f16620e92030c023190a007a029c0531861016601182fb003d014e00985d10046007c1af86ad0d0a01443778b7b0a0e0e9445c805905f6014c3ef40598a7a10cc21d8233005501460098023003e0164356868506be17445ad81670dde263c28f84eb1861013e15c802a808b0c440154013802622d4011801f0f7e1a1402281d50fbe0bec002820500b2067405c4045802622d4011801f10ea1efc23e80450e66279433483bd0f020b6c17188330fbe077c3d482fb00e2212c38f802a808b) (q (ReplayFast.packedGroup 6 0x133c270809f05650526027812f0911051e1b5816500b21f94089816f02ea01b401f8455057904ee433803d02720434433803d0f210436135838480d701ac433804b003a0012035c04b107221ec3e28005021a01ac0d482df0ac206f40d687e2821b012c41c800d0fca29640b581730351035e13584808097012c46880d710ce0c7c15788151579012e06b886705b2012a080c137059d01ce345842880970404086804b01ae219c03985b905423742039c0d710ce069414d887b165e134c52285f10ebe0a840f9874f111a01cc19a837b051624ba039c0d710ce0a844e283870942072412c898d0076036445f81fd00e5043606b886700960c1c428869515ea0692025c10d01ae219c49781010d1e012c2b08af50379043606b8ddf10cd040606b886702ce04dc23940e3821a06b40de82890f75012e06b804b10cd035e06b80e3002604ec46884e50a860dac0808165026e053c561413b800a004c1b581010cf6075416e81eb03620b1a094c1371945038e1b5810106d604a417481650276240c64380e30302083a09dc36b02ca04da099c175059d035e0998013027607b417a80d682770dac0808165002604cc0a381f50eee21440a7813a828f0dac69a8100816b04bc0bd80b481cb04bc0be80e482671324468412981a2040205ac04f024a0c02034c0590fca21ec03480b5106101a602c87e5139218f4094801f029601a40bf83ff08ca01b2095c14502aa172c4e5412990f615cc31585d70b0a0c6c42885ef134a0a9c47686950426103c17b84af07e101260248252823b0034414410f85ba043c1408128821f00bc08e8c990cca04ac16889e1021d04ae07182fc8253224401288d0823b09ec471411581a20b02004ca4d0012266a01cc43d007104460aa8190820f016443140e5843e0bfa048c8d1011e21ac3e48091020e17ac53f80e4820f21ac16f81df04d6076c4d8889081cb00343f4409d854e056c42a409181222344047886b10fe1f240ad8855054e0ad415986d705be02b404e40d5801a21aa048c8d10ace37bc047886b10fe1f2400687e90b9a035446180e510aa05cc36b82a704ca0d0c0488a150a2a068c11d40e58d1600343f482df069200ec4e98a03053e03642508a0f037a072c1bf40d58ace2b44083862502a502d619a8a34810b307400240098bfa0022026c005011a013403f8e19010a023c4354085810a0014026807f1c3217c4263820c810b113c026816c80ff02342f884c716ed013604685f1098e2ddc042808d00fe12dc002886b009a071c08a404d811a17c42638b77010a074404685f1098e0014106807f10d6110c002808d0842039415082eb046209140ac804d02ba11542e2408583a202342f884c7000a021405a80d516ee03943f4883d017a2b4a042c08d0be2131c0028085016b2ddc45c4085811a026c2f884c7000a035404287e9028e08943e8408582ae02342f884c716ee074425e84bb000a04a441e808504ee09d4361830510a9021604685f1098e2ddc00281d1017a113c3be80851572230a04dc0590221023600280110136058405a84b701ee023409583e0811b026c05a84b709760014094808d03f502d604d86430c7e00442278b1a8137026c1f585e90022113c100817f016101a609b81750321004621080690c060ffc008809b896e12ec058401180d20014094809b0022180c21083ff096e12ec046807a81373864099883c80230554094862100d2110c008886f0f720472008c603084217c41ff85bf17e2131c25381d113da02d43b187b11a061af400883950d221ce2034c4210be2131c002820d013622d403485e702520ffc41c89ed03a101a6210809b00d222d444681ef117e05245e185070161026e210809b196a05540348148823b040c416409b800a108410885d7040a01a408e81ef1112131c4438ab5157217c4106839f002207bc444845b0f7221bc0588507090a026c39c86930d7908462108069023a0ffc25b80b0823b08143dc886f000a131c2f8820d0842179c094815507fe20b452684a703a2078c08e4205800a131c2f8820d0be208441cc820500f608cc2c481df08fe12dc25d808c846717c42638cc6842317c42638cc70b0d083644888d1117217041cc8c7a83df048409f801e837317c435f4133898e074457d88b881cb04cc12e82e708420a84072800507fa15140dc85d103dd04ce15782050252083417282a10ba207e4099420d841a17c4263800516ee0844468420d8b960832112c12902ad08360948421000a0b941508157036a194c5b0855507fa092c0dc832903de04ca094c2db02510356060800301a904a62f38005084204a4194820d07fe074433e8bbf1219083621085e7000a04a419486430bce18fc00281b903dd04a609481938536012a094c20d0886064c00285f10016023c0b081550252234425684b701ee08465598890841b17c426380050d7e21aa0c9c0050bce10842f884c707fe12dc25d820d10d62ddc09b8193029e096c420420d8d7e0f820f7c8e30ae211aa0dcc1f9065207d20dac139034a0e22072c00501ca2d840d241578baa113c4a9414d893e00bc65e820c8293172c0a2801f0322152c0c388988267194c1088455006104ae2f88129898e1afa06acb7710d502c609b801e811b04dc0b381928113016c0a28acb02aa059c0c8405b868a016a01cc5fd09ba) (ReplayFast.packedGroup 6 0x1ec0098053019220a40ef81d508fa033c42d83bd1bf6088a067c2e3019704dc54e40c980be0074051c1ab1309007600e800080bf014c00080130176017c05183e080bf0324009800100a602ec01180d100f604dc0ea847d00be224401780df03d6043a064c0130002028c02940bb80a60004009886b014717ec06740538002014c05184c90039003e1cc80ef18f6135400740a380a6000400984c9062a20a406580a30faa04dc05d8173141e053c5ec40bb8faa21643da81d70da601ec26380d3043602ec5f2864f0f121012051c4c9105225a40ea847d014601ec17180c91552260c42d40a3826e0c5456581d70da6086c02380a281c703644ea40bb8742078c4cd4069873e31ea029c0bb00a6000c03d405380d21fa405d8001002601ec01181f505d2014c26c850904fa2242034c0bb000201a4009407f85c6260a034c07b0046033c2f885f30bf207d414b8bab1cba038c03f81ed0fa6095c01f806881c7135c624819f1582151c674846e819f288403d40bb8002004c43580cf000201ec372807b12d2001c41481ed017614da067c7d500f621ac26b80cf0a12396c42d40cf905221ac42c87b50bb902360aa808d016f051408840b5826e0192051c15f0322007c0b78530811b007c0b7862680f3304433d8acb00d623ac367400181fa0002025c2d5104d00b617080e280030014016807b0006004c0008079043a020c3e8804b0596023416d806780ce1402046c02d00f2004c03d80010006020c10e804b059617ec3e882db009a113c04683c10d7e042c26384e5019e01b2046c13702aa36fc1004079800201ec77e801300f2230c171804d0366017c448849f005e353c789405f87860e641de805f03fd01e600982e3009601340d980ff029a028a025c5c107321c4a000c02d00f6000c0098001024201e4041804b03ea0b6c033804d1b1601b416584551cb6131c272806f0abd01e6009802d1dfa000603d80030002020c3d583c5026e012c0fa82db07d210640e785ad0595012e00187ab0fae1f4409184cf09c23c3c40d8d6f0e71000603d81d5000201e444885c10095000600084e51cb606e432280fe800301fc0a88ec300020ef404685bb044502360ea80b50be2032c0e780fe80f30a5c24f844f011a07ca000c113093e0002025c1f700f2153402584ac816b3c3c7108cd50d7e1ae416484e104d901fe0fa82e900a707b408a402d805a014c009807b044e05c441482db14e21a5405b8840805b0014016406782de2e72026c137026500b643580670faa014c009802d024201fc42d85d5089e1264026855880ff01ec3da80b4805b01ec033805310c601fc2ea844f009a033c4c7820103e6057c0b08155005a0ca2067c1af02fe144a026c1d103a601345d6815f0c9502d61cc85c10bf603ec6558e3118f6161c0f0827e80cf089c03d81d505c6014c009807f016a05c44148067159902d61e1807b016a090c414407f88fa004c3da885b077a17040e781f714e5014e11380cf105201ec02984e50026039442d844f0c8a142403f831b062e1f545d680bd00c22ae42ac849910c50396272839901ca1f5405e847a81cb139413e40cf80f627b402940cb82aa1532029c01312d2033c065885b0baa113c322865300fe014a065c07b03ea07b442c87b5019617c412b803f00d2210402e8536819f25a403d86b3105207ec06787d501da216c2ea844f0c8a194c029c31b062e05845d6806100a6063c2af40cf90b21ed412185c1073227ac07d8d330506032e1cc80fb001e138468140bb80ba032c42040b58226034417484d0815b02b433b81e319ce35bc39c80551e1502b6273855a811b023425680610ab1019e03380f68147127c2824083819e1fa2035c67b03561b42000c44f0002158c0bf806103a601341ff815f0c29003e1cc85c11c6216342c38c61001e20bc217874303c901a60f680e5016a01b2025c1410295004e041804b00d6234441c801300d23344051408380d62344009806909be012c41c887b0f8a219c02c819f0fca075450e8ce91a6e1aec593854706ee307432c8691018a101c04181dd04be0edc11f406980d2003416f80ad06920a8407440ad80d200343f2804b107205cc009406980d2219c02c87e505c600bc77e8249078218f41a688ce80d301a403588d1009620e4009887b0f8a22340568867001a1f9405d8b2f1a6e0ad427384d3054e214415d8409069208dc37b810d03123612056c88d00d201ac468804b1072004c43d87c500b21f940ea82e3165e34dc27384d3148a02b467f83db0aa60fe2056c88307e203840db80ac80d301a443380fd82ce0b7c080406980d201643f281d508fa09241e081550ea501a609b806b009601a443382df02ce03f415084a1140608b207ec06910ce00343f28013009620e416f826b053205ca034c06b11a2012c41c801300b21f941718069016e21442a18913026a38d2034c06b11a2004c02c87e503aa223467382e310f601a407e83b3016e04243c2412f82fe157a07bc17f01ed01a603588d1009620e40aa80688027004c45a40b7826e081a009c01300d62344025883910f61f140814013816e012c00e8012819704bc09640b790ce027e01e82df01c5004e0258839027601ac468836b002605940a3814910a20a9c34a804b107201643f2806b11a21f140ea845b0cc60ad435d80cb016e)))) (q (q (ReplayFast.packedGroup 6 0x2410b800b00120004047822705ca0a8400a81eb038900560058001011e089c00482e5054206d400f80050086215443f87c9002600944488015006600ec49788c309422b4412c80a9003500ce009839900c6128419a80130b76159c2c3899b0bfa17d4117811f0455009617282a1036a02f42ea867f09420e1c4c6897d031203c200fc0010016023c113800d0105002e005801f1afe000200fc009003e085c03d801f801600046bf80130016000401280bd155a007c019805b068a2242019c0250026002c019819909b202f455c8aad01d6007c0048bc501ba150422c8507006a12941df838f111100d621d82e50002175415089530caa0e042f38277032d00ce009800b004a02f4556801f00120c7c44884d9017a2ae418f8073118500960098019003e00040478009002600943f482030cf60c7c04486cf0be229340ed844705850096006801f8002023c0098341001219ec00f8024805f02f40cc8884804b2844004401f8002023c009800b10b21ed4012885b0baa007c26c80bd1572218c004831300ee00bc1dd89c7138a060c04a819c805f06640098001011e21643da802509b2159c2dd84b500d201445e280dd0a8200dc01a866102361de436e8086803f002433d8001018225ec000808f0016002403b8001011e004c42c87b5004a216c2ea802f003e18f406f401f80021a6c047801310b21ed4012885b09b2159c25a8c6505220e4c02f843b195e0752005c06b001500664d58000801700240058019003e1cc4004401f803e002400c81a505b2277200fc01f10fe004c2dd85671922002400c81a501562f9401981db05ca0b0c332842911222acc570845f051900ce0048013034a37ec4488a110cca10a200fc0090026006400f81db03cd007e33d81a5149a17c4367810503420f7a00cc0090002023c435867b03562842004c0010026002400c800505a500660358019003e002404180a50025006603580090002023c03340098002004c4d58019003e01343e880130002023c414883d011206646b3856710561ec416f8a5900961a6c004802500723d1c0198623010d00ce2b383db085a00cc331871b0142029c07940098002023c41482df054220b400485d519d500260098001011e20a441e80890b7620ac526809700da00242fe876a809b0064000808f0239006600f8019009a004a00cc01f0026357c00c80a50fbd00a63e4887f01b61fa200ec8590f6a036c0604019803e0074000801303be00a448f82bb11ee34cc04b8cd50cb61984154804b071617f420b8053003239d43e04053818a014c02a40298002004c2dc85bb0b82016c52b8890803b0004047801f0026077c42c87b50052007401c8d3705660aec1fc80970cb603141ed80538df6142c26681268053004c2dd8052803f0004014801f0002023c414883d0352004c00280890b7620cc03487b100da076c042882d0ac20b7c0d68eaa810b07841cc8ab30be217d4114811680d313542fe806880db0a840008013011216ec0028a4d1bf6025c2f885fd105a08a42ea86550c9a10ec310853f19162b2200fc0010052007a035c001005326ac009401f8002023c00981df0052007c002886b013a0aca00fc029003e0004009806d00b6056c035406d8002023c009886b015e03042e5821b0dae066c42086d30ece17c403d868706ba039a014c001011e004c014800510d608ec0e5806b8dae2152014c0130b76007c00081df00d600a404882b314b20a9c42540298b76159c0ef8a4d0be217f42fa8c91168601b43f480c3005101b60d481a114fe276c724806480d700040608a7f00f5007e000808f003e019e00280d4803f007c00680538002023c2e581d50c7a0b8c48b8a01108226f419a8bc0805b0b8c31e8a9c803f0034000808f10d601ec00080050026159c0ef8a4d0be2182c6fd839310b61754017805f0876075422d8caf0bc6131c42081cd0da5005e01e802c8007308c0d08bca800303f403d8003003e216c42c87b5002e014c0008013004b13640e0401f8026000c00b80530002009400f804d10d5007e0aa8145159602dc04c801f030e0822026c5fb14390096001801300a61ed41e180250faa013441482db00ce04a2026c5bb03be29fc2f54025804a0ba40654025800602ec00b805300022b2c012814502aa063405b8099003e02340c3806d02fa1d2c09886d0804b000c00985bb002e014c41481df07861ed400081d51da617aa00ecd5f0bd5000e0018001003a005c0298013009a01ac042802502323072042c8910e2e1f62035c04d00060004009805300d62b2c00b80b7066a0212035c02505950136001800100260074029806b028a0ba406f8a35009a05bc748406b804a03fa001c0010026007400b8053000601ac05185fb07c1028e50e83e080d7004c0008053002e00742ea819f005e01ec03585fd0bea031c051406b805e17540cf84d900d6028e0a280de8007067c051807b000602d2051c07b005e0ba433d8acb0baa136405185f10bfa17d436680c7028a0554434808c818f13642b385bb192231242a380c708760e4c02f40a3805e2b2c2ea8983131e01ac0a28155016e061c00f406b8b7631ec1c985470876017e1f1822107b9005e02f806b002e01e44144017814601ac029801300f6005c3ea406b80be00740d5867b159601ac71f86cf008e1d62051c05f0146) (ReplayFast.packedGroup 5 0xae13788288053050c226812500563464123804c803f00a400f83930be2135c59f8a748067172c019405580f6008c704886a804f33a4013404b85b6012a000c0b90001014e038800080a313ac000404d8b2e0002025c0f90001012610c8000808f1f6c000404180820002021c847000100fe6d58000807b2a1c000403b817e000201cc529000100de03e8000806b379c0004033939a0002018c8b3000100be30180008053166400040258c1e000200fc595000100762ce8000803715c400040198ade000200bc3d100010056221800080271744000400f8c1a0002006c1f90001002e33e80008013174c000400380020d1416f80f88003000c04780008007000c004800d00f50026009800f0016000400e80150012005c0078a5902e500560078001001635fc0144013800601ec00488330536003c5df8536801f000c03d8009013d000e001800b801e002c00c807a801f000400f800f011e006c41487b510b2002c004801312d2050c0c4811300de030406180cd108203cc02780d906620d6c00a401f8002023c113801b8016006609c8009007a1582007c001011e0064113800b00120b6c0fa81ed0582017446d88410cce04b2005c00f000a22e443a87bf0026002c05688328017002c00cc0090325003e00580090326003c6398000802b19b416b400f8012002c0078083002a00643618080803308ec0054015800a20f2007c00d001700040478227000231cc03d40038006382400040038002002400188b900f6069c18a84670166016c263800b001e0efc2528019002a22c449e818905be0dd200ac4b9002900663358cac802b0614246400f80f6002423384c7062a069c00f400b84d60bac00540038002023c00a8009002625a401283c30032006c00187c90fd220f40078dd5053607d42f88257007e00c4196400380260e642e08009034e0c542338179098e13240ed847b0fa202f402380d700050066004801312ca0064005883d037612c2012c00900360094448883d0baa07d469340258012069c18a8467098e1324416801f8c2210ec2a381890ac1006e004886b099220a2005c1a7062a002a00cc86b09da20a200ac0010026023c0048015155e006404f80090002004c43580c100ea0c54061869e8033004c5578399001203ac0b1800f0be2003443581d503ae351c55a40158012000404789690036005400c802f013d00560048969000221ac42d80c1062a030c01785df0576075c00a401b801a01fc42d400f802617040048e21001d006600487e9002f02cc03240158da6086c0ed85ed049d002e2338617002e11b41ba81c3079e0122004c0130032002c000808f044e)) (q (ReplayFast.packedGroup 4 0x1c227803f0caa0144329802f07fe0584030809300de144a007c029000e1f5400d807b00321b94435800f017a004c00f800d003a0e4c4b7401f805201ec00387d5003600646af8828803300a4009801900f2003400f886a803300a44148027007a030c018800f098e086c00c8042807f0a3c4c7806f025d006e01487d500f6004c01c8017072628dc4144015808a006c0ec8dd0800f00a40038013013600fc00a8226802f006c00b403f8052011c010803f000d011e0148e0900f5005652285f1006d001e01480c100f6026c01588590f6a030c003822718e6040c48988410052013c00a822703d20a5c0a1824f043e01ba003c0c3000e00f40b48030800f001c013c02910b21ed40138828800f0a5c003403d805201644354033832a30fa014c2df002600a2016c5f10039007e005801b003d00a6150803c8007000c0168046800700b4001802900ae20a401986b300f6357c11340338c7a00a4032807b018600a44898841039a00ca014c02d0052011e31e804b05b61762014c029005b00b402940298256026c014800300f631cc4354029809a026c001807b10d620a40fd80c110b21ed406181031226210402a804f008e172c01481e9035e01bc4f88a330499015603d80c1008e07fc0c686210762041c0708b3d066a038a026c00300a9) (q (ReplayFast.packedGroup 3 0x6c03d800f044e004405e84e50002099c1df85bf157207c43b1813f024200cc23d82bf08ee17fc2fb84590cba10ac24b80d901ea03cc1e3818b0b42169413483e4800300a43ea807b017a001c002800b0082003400083ff0282018400485f10ec5002600481f3006a06fc4c740058052113c004807b09ca1f5441480050caa17c41054005805200140fd844f000e263c0bf816f0abe05dc09b82d6802300a40018007001e01ec009801d00160104006801904ce085401b802507fe0504058800700220584320806f0279006600c800103a20ffa00ec0030052001c002807b0faa20a40fd801904ce08545fa8b248033) (ReplayFast.packedGroup 2 0x248029000201640038003016a0082001c02900f60014006800309ca2d0435f8013072600b2001c00500260b6c00140058052000402b802300b201ec015821d0072022c01d4003801a002c1618041002a005a000c02900061f543da8859000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h81 h84 h91 h106 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3973,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1009 84),Z1905,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z343 7),Z4101,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1205 u20 20) u56 56),Z2188,(R u121 Z3036 121)⟩,⟨Z579,(R Z1496 u89 89),(R Z2378 u106 106),Z3323⟩,⟨(R u71 Z746 71),(R Z1654 u128 128),Z2554,Z3696⟩⟩,⟨⟨⟨Z156,Z4012,Z156,Z156⟩,(R u81 Z1054 81),(R u101 Z1939 101),Z2806⟩,⟨⟨(R u1 Z396 1),Z4120,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 (R u84 Z1226 84) 120),(R (R Z2270 u106 106) u124 124),(R u121 Z3132 121)⟩,⟨(R Z621 u5 5),Z1540,Z2412,Z3390⟩,⟨Z775,Z1732,(R (R Z2615 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,Z1110,(R Z2034 u56 56),(R u120 Z2888 120)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R Z1335 u89 89),(R u101 Z2316 101),Z3193⟩,⟨(R (R Z678 u30 30) u142 142),Z1568,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3472⟩,⟨Z800,(R (R Z1817 u67 67) u97 97),(R u60 Z2661 60),Z3923⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4070 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨(R Z519 u27 27),(R u91 Z1426 91),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z707 7),Z1594,(R Z2486 u128 128),Z3608⟩,⟨Z883,Z1869,(R u37 Z2714 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 (R Z1018 u83 83) 84),(R u37 Z1909 37),Z2784⟩,⟨⟨(R u71 Z362 71),Z4106,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z586,Z1528,Z2383,Z3328⟩,⟨Z758,(R Z1658 u128 128),(R (R Z2563 u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4019,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u81 Z1067 81),Z1958,(R Z2830 u56 56)⟩,⟨⟨(R Z410 u137 137),Z4128,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨Z635,Z1544,Z2420,Z3417⟩,⟨Z780,Z1750,(R (R Z2620 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4055,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1119,(R u120 Z2051 120),(R u120 Z2901 120)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R Z1339 u89 89),Z2330,Z3203⟩,⟨Z683,(R u91 Z1580 91),Z2462,Z3501⟩,⟨Z804,Z1828,(R u120 Z2679 120),Z3935⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4074,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨(R (R Z541 u67 67) u73 73),(R u84 Z1434 84),Z2351,Z3257⟩,⟨(R u7 Z716 7),Z1603,(R u57 Z2493 57),Z3632⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1879 37),(R u101 Z2734 101),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1022 84),(R Z1931 u166 166),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1217 120),Z2219,(R u57 Z3110 57)⟩,⟨Z595,Z1532,Z2392,Z3359⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),Z2586,Z3753⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4024,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1088,(R u37 (R u7 Z1974 7) 37),(R u120 Z2837 120)⟩,⟨⟨Z444,(R Z4132 u106 106),Z444,Z444⟩,Z1296,(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨Z652,Z1550,Z2430,Z3430⟩,⟨Z790,Z1765,(R Z2643 u83 83),Z3903⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4059,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1125,Z2055,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,(R u91 (R Z1390 u89 89) 91),Z2336,(R Z3207 u128 128)⟩,⟨Z696,(R u91 Z1584 91),Z2468,Z3524⟩,⟨Z810,(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120),Z3942⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4081,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),Z2126,(R u121 Z2937 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),Z2359,(R Z3261 u128 128)⟩,⟨(R u7 Z723 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 (R u81 Z2523 81) 121),Z3645⟩,⟨(R u81 Z897 81),(R u37 (R Z1888 u5 5) 37),Z2753,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1046 u5 5) u17 17),(R u101 Z1935 101),Z2796⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,Z1222,Z2254,(R u57 Z3117 57)⟩,⟨Z599,Z1536,Z2406,Z3384⟩,⟨Z771,Z1726,Z2591,Z3810⟩⟩,⟨⟨⟨Z267,Z4028,Z267,Z267⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨Z451,(R Z4138 u106 106),Z451,Z451⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2307 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z673 u30 30) u142 142),Z1556,Z2437,Z3449⟩,⟨Z796,Z1791,Z2647,Z3915⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4065,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,Z2064,(R u57 Z2924 57)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,(R u91 Z1421 91),Z2342,Z3211⟩,⟨Z702,Z1589,(R Z2482 u128 128),Z3548⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z1865,(R u37 Z2703 37),Z3948⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1177 u83 83),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1475,Z2371,Z3318⟩,⟨(R u71 Z739 71),Z1634,Z2542,Z3665⟩,⟨(R u84 Z905 84),(R u101 Z1895 101),Z2770,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3974,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u84 Z1011 84),(R u37 Z1906 37),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1206 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z581,(R Z1498 u89 89),(R Z2380 u106 106),Z3324⟩,⟨(R u71 Z748 71),(R Z1655 u128 128),Z2557,Z3703⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,(R u81 Z1056 81),(R u101 Z1940 101),Z2817⟩,⟨⟨(R u1 Z398 1),Z4121,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 (R u84 Z1227 84) 120),(R (R Z2273 u106 106) u124 124),(R u121 Z3136 121)⟩,⟨(R Z625 u5 5),Z1541,Z2414,Z3412⟩,⟨Z776,Z1734,(R (R Z2616 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z289,Z4051,Z289,Z289⟩,Z1111,(R Z2035 u56 56),(R u120 Z2889 120)⟩,⟨⟨Z456,Z4145,Z456,Z456⟩,(R Z1336 u89 89),(R u101 Z2317 101),Z3194⟩,⟨Z680,Z1569,(R (R Z2459 u64 64) u176 176),Z3488⟩,⟨Z801,Z1818,(R u120 Z2674 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u91 Z525 91),(R u91 (R u84 Z1428 84) 91),Z2347,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1595,(R Z2487 u128 128),Z3609⟩,⟨Z884,Z1870,(R u37 Z2716 37),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 (R Z1019 u83 83) 84),(R u37 Z1910 37),Z2788⟩,⟨⟨(R u71 Z364 71),Z4107,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1212 120),Z2203,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z589,Z1529,Z2385,Z3351⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R Z1073 u69 69),(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,(R u57 Z1254 57),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R (R Z646 u69 69) u73 73),Z1545,Z2421,Z3424⟩,⟨Z785,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2632,Z3895⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4056 u106 106),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1122,Z2052,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R u91 Z1386 91),Z2332,Z3204⟩,⟨Z690,Z1581,Z2463,Z3503⟩,⟨Z805,Z1831,(R u120 (R u84 Z2680 84) 120),Z3937⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4077,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R (R (R Z2112 u73 73) u97 97) u106 106),(R u121 Z2933 121)⟩,⟨Z546,(R u84 Z1437 84),Z2353,(R Z3258 u128 128)⟩,⟨(R u7 Z719 7),Z1606,(R u57 Z2499 57),Z3635⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 Z1880 37),(R u101 Z2736 101),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z368 71),Z4113,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1219 84),Z2220,(R u57 Z3111 57)⟩,⟨Z596,Z1533,Z2394,Z3372⟩,⟨Z768,Z1712,Z2588,Z3754⟩⟩,⟨⟨⟨Z247,(R Z4025 u106 106),Z247,Z247⟩,Z1089,(R u101 (R u71 Z1988 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z446,(R Z4133 u106 106),Z446,Z446⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3158⟩,⟨Z653,Z1551,Z2432,Z3443⟩,⟨Z791,Z1773,(R Z2644 u83 83),Z3907⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,(R u120 Z2056 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u106 106),Z4157,(R (R (R Z488 u66 66) u73 73) u106 106),(R (R (R Z488 u66 66) u73 73) u106 106)⟩,(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2339,(R Z3208 u128 128)⟩,⟨Z698,(R u91 Z1585 91),Z2472,Z3525⟩,⟨(R u81 (R u65 Z843 65) 81),(R (R Z1844 u44 44) u164 164),(R u84 Z2689 84),Z3944⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4082,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1169 71),Z2135,(R u121 Z2939 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),Z2365,(R Z3262 u128 128)⟩,⟨(R u7 Z725 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3651⟩,⟨(R u81 Z899 81),(R u101 Z1889 101),Z2758,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1049 u5 5) u17 17),(R u101 Z1936 101),Z2797⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1223 120),Z2256,(R u57 Z3118 57)⟩,⟨Z602,Z1537,Z2408,Z3385⟩,⟨Z772,Z1727,Z2592,Z3820⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4029,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1100 u30 30) u150 150),Z2011,Z2850⟩,⟨⟨Z452,(R Z4139 u106 106),Z452,Z452⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2310 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z674 u142 142),Z1557,Z2439,Z3469⟩,⟨Z797,Z1799,(R u60 Z2649 60),Z3917⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨Z497,(R u91 (R u84 Z1422 84) 91),Z2343,Z3225⟩,⟨Z703,(R u91 Z1590 91),Z2483,Z3550⟩,⟨Z864,Z1866,(R u37 Z2706 37),Z3949⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨Z574,Z1487,Z2375,Z3319⟩,⟨(R u71 Z740 71),Z1635,Z2547,Z3666⟩,⟨Z908,(R u101 Z1896 101),Z2771,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1016 84),(R u37 Z1907 37),(R u120 Z2781 120)⟩,⟨⟨(R Z360 u136 136),Z4104,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1207 u20 20) u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z583,(R Z1499 u89 89),(R Z2381 u106 106),Z3325⟩,⟨(R u71 Z749 71),(R Z1656 u128 128),Z2560,Z3704⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4016,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1058,(R u101 Z1941 101),Z2824⟩,⟨⟨(R u1 Z401 1),Z4122,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1228 120),(R (R Z2275 u106 106) u124 124),(R u121 Z3137 121)⟩,⟨Z628,Z1542,Z2415,Z3413⟩,⟨Z777,Z1735,(R (R Z2618 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,Z1112,Z2048,(R u120 Z2892 120)⟩,⟨⟨Z457,Z4146,Z457,Z457⟩,(R Z1337 u89 89),Z2325,Z3201⟩,⟨Z681,(R Z1574 u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨Z802,Z1819,Z2676,Z3927⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4072,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u57 Z2083 57),(R u121 Z2930 121)⟩,⟨(R u91 Z529 91),(R u84 Z1431 84),Z2348,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R u91 Z1597 91),Z2488,Z3610⟩,⟨(R (R Z885 u17 17) u20 20),(R u37 Z1873 37),(R Z2722 u181 181),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 (R Z1020 u83 83) 84),(R u37 Z1911 37),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z365 71),Z4108,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1213 84),Z2217,Z3105⟩,⟨Z591,Z1530,Z2388,Z3352⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4022,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z441,Z4130,Z441,Z441⟩,(R (R Z1256 u17 17) u27 27),(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R (R Z647 u69 69) u73 73),Z1546,Z2424,Z3425⟩,⟨Z787,(R (R (R Z1762 u66 66) u97 97) u106 106),Z2641,Z3897⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4057,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1123,(R u120 Z2053 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z461,Z4152,Z461,Z461⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2333,(R Z3205 u128 128)⟩,⟨Z691,Z1582,Z2465,Z3505⟩,⟨Z807,(R (R Z1839 u44 44) u164 164),(R u84 Z2683 84),Z3939⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4078,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u71 Z1158 71),Z2122,(R u121 Z2935 121)⟩,⟨Z547,Z1447,Z2354,(R Z3259 u128 128)⟩,⟨(R u7 Z720 7),Z1614,(R u121 Z2516 121),Z3641⟩,⟨(R u84 (R u81 Z894 81) 84),(R u37 Z1882 37),(R u101 Z2742 101),Z3961⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4006,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1025,(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z369 71),(R Z4114 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1220 84),Z2221,(R u57 Z3112 57)⟩,⟨Z597,Z1534,Z2401,Z3380⟩,⟨Z769,Z1723,Z2589,Z3756⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,Z1092,(R u101 (R u71 Z1997 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z447,(R Z4134 u106 106),Z447,Z447⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3166⟩,⟨Z659,Z1553,Z2434,Z3445⟩,⟨Z794,Z1787,(R Z2645 u83 83),Z3909⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4063,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1127,(R u120 Z2057 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u106 106),Z4160,(R (R (R Z490 u66 66) u73 73) u106 106),(R (R (R Z490 u66 66) u73 73) u106 106)⟩,(R u91 (R Z1392 u83 83) 91),Z2340,Z3209⟩,⟨Z699,(R u91 Z1586 91),Z2476,Z3545⟩,⟨(R u81 (R u65 Z847 65) 81),Z1845,(R u120 (R u84 Z2692 84) 120),Z3945⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4085 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1471 u30 30) u157 157),Z2369,Z3263⟩,⟨(R u71 Z733 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 (R u81 Z2529 81) 121),Z3661⟩,⟨(R u84 Z901 84),(R u101 Z1891 101),Z2760,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u81 Z1050 81),(R u101 Z1937 101),Z2799⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1224 120),Z2258,(R u57 Z3123 57)⟩,⟨Z605,Z1538,Z2409,Z3386⟩,⟨Z773,Z1728,Z2593,Z3821⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1102 u30 30) u150 150),Z2022,Z2858⟩,⟨⟨Z453,Z4140,Z453,Z453⟩,Z1331,(R u101 Z2311 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R Z675 u30 30) u142 142),Z1562,Z2450,Z3470⟩,⟨Z798,(R (R Z1813 u67 67) u97 97),Z2650,Z3918⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4068,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z500,(R u91 Z1423 91),Z2344,Z3231⟩,⟨Z704,(R u91 Z1591 91),(R Z2484 u128 128),Z3551⟩,⟨Z881,Z1867,(R u37 Z2710 37),Z3950⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4093,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1184,Z2170,(R u121 Z2981 121)⟩,⟨Z576,(R Z1494 u89 89),(R Z2376 u106 106),Z3321⟩,⟨(R u71 Z742 71),Z1646,Z2548,Z3670⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u101 Z1901 101),Z2772,(R Z3971 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 (R Z1017 u83 83) 84),(R u37 Z1908 37),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z361 71),(R Z4105 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1209 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z585,Z1527,Z2382,Z3327⟩,⟨(R u71 Z751 71),(R Z1657 u128 128),(R (R Z2562 u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4018,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u81 Z1060 81),Z1957,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z402 1),Z4123,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1242 57),Z2276,(R u121 Z3138 121)⟩,⟨Z629,Z1543,Z2418,Z3415⟩,⟨Z778,Z1737,(R (R Z2619 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4054,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1118,(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨⟨Z458,Z4147,Z458,Z458⟩,(R Z1338 u89 89),Z2329,Z3202⟩,⟨Z682,(R Z1579 u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨Z803,Z1822,(R u84 Z2677 84),Z3929⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4073,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2086,(R u121 Z2931 121)⟩,⟨(R u91 Z538 91),Z1432,Z2349,Z3251⟩,⟨(R u7 Z714 7),(R u91 Z1598 91),(R u57 Z2490 57),Z3613⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 Z1874 37),(R u101 Z2729 101),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 (R Z1021 u83 83) 84),(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z366 71),Z4109,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2218,(R u57 Z3106 57)⟩,⟨Z593,Z1531,Z2389,Z3353⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),Z2582,Z3752⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4023,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1083,(R u37 (R u7 Z1973 7) 37),(R u120 Z2836 120)⟩,⟨⟨Z443,Z4131,Z443,Z443⟩,Z1288,(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨(R (R Z651 u69 69) u73 73),Z1547,Z2427,Z3427⟩,⟨Z788,(R (R (R Z1763 u66 66) u97 97) u106 106),(R Z2642 u83 83),Z3901⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4058,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1124,(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨⟨Z462,Z4153,Z462,Z462⟩,(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2335,(R Z3206 u128 128)⟩,⟨Z695,Z1583,Z2466,Z3506⟩,⟨Z808,(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120),Z3941⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,(R u71 Z1163 71),Z2124,(R u121 Z2936 121)⟩,⟨Z557,(R (R Z1468 u30 30) u157 157),Z2358,(R Z3260 u128 128)⟩,⟨(R u7 Z722 7),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2519 121),Z3644⟩,⟨(R u81 Z895 81),(R u37 Z1885 37),Z2748,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z370 71),(R Z4115 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1221 84) 120),Z2222,(R u57 Z3116 57)⟩,⟨Z598,Z1535,Z2404,Z3382⟩,⟨Z770,Z1724,Z2590,Z3757⟩⟩,⟨⟨⟨Z264,Z4027,Z264,Z264⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨Z450,(R Z4135 u106 106),Z450,Z450⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z665,Z1555,Z2435,Z3446⟩,⟨Z795,Z1788,(R Z2646 u83 83),Z3911⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4064,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1128,Z2059,(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u106 106),Z4161,(R (R (R Z491 u66 66) u73 73) u106 106),(R (R (R Z491 u66 66) u73 73) u106 106)⟩,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2341,(R Z3210 u128 128)⟩,⟨Z701,Z1588,Z2479,Z3547⟩,⟨(R u81 (R u65 Z856 65) 81),Z1852,Z2700,Z3946⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R Z2945 u89 89) 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1472 u30 30) u157 157),Z2370,Z3317⟩,⟨(R u71 Z736 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2541,Z3663⟩,⟨(R u84 Z903 84),(R u101 Z1892 101),Z2762,Z3968⟩⟩⟩,⟨⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z1051,(R u101 Z1938 101),Z2804⟩,⟨⟨(R u1 Z395 1),Z4119,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1225 84),Z2267,(R u57 Z3124 57)⟩,⟨Z609,Z1539,Z2411,Z3388⟩,⟨Z774,Z1729,Z2594,Z3823⟩⟩,⟨⟨⟨Z287,Z4033,Z287,Z287⟩,Z1108,Z2029,(R u120 Z2886 120)⟩,⟨⟨Z454,Z4141,Z454,Z454⟩,Z1333,(R u101 Z2313 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z676 u30 30) u142 142),Z1563,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3471⟩,⟨Z799,(R (R Z1814 u67 67) u97 97),(R u60 Z2655 60),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4069,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨(R Z514 u27 27),(R u91 (R u84 Z1425 84) 91),Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z705,(R u91 Z1592 91),(R Z2485 u128 128),Z3560⟩,⟨Z882,Z1868,(R u37 Z2712 37),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,Z2183,(R (R Z2998 u106 106) u124 124)⟩,⟨Z577,(R Z1495 u89 89),(R Z2377 u106 106),Z3322⟩,⟨(R u71 Z745 71),Z1653,Z2551,Z3689⟩,⟨(R u84 Z1008 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2773,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
