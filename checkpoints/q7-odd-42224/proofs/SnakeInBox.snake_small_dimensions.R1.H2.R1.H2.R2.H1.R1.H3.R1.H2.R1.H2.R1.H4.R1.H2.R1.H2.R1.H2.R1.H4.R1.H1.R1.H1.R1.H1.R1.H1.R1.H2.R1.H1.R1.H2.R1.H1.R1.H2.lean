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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845821996) (lf 57349) (lf 57349)) (lf 1400875) (lf 7315628109) (lf 139104127639725)) (node (node (lf 9731940489) (lf 17046683727) (lf 9731940489) (lf 9731940489)) (lf 1450157) (lf 51682885550102) (lf 17114783959)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 69825498701911) (lf 3293449)) (node (lf 53330676293663) (lf 869298094524989600) (lf 8707908163813707907236) (lf 3178861))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 26941055131685) (lf 778319) (lf 13503584176538449985582)) (node (node (lf 3025491222364862709779) (lf 139654889193596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140413874196) (lf 15101272217) (lf 16980599019)) (node (lf 102265185861787) (lf 9298023808194401697964) (lf 140202699612319) (lf 3326231)) (node (lf 106113677910169) (lf 56630687899719) (lf 1108016365720846534) (lf 12482723847))) (node (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (lf 8707709974640019669132) (lf 15101206729) (lf 15638077617)) (node (lf 1237015) (lf 135252682408086) (lf 14967070875) (lf 1139548161054703836)) (node (lf 121508719763613) (lf 106115691405487) (lf 123710025113761) (lf 3244351)) (node (lf 8265006124671624773776) (lf 119310502125765) (lf 1925227) (lf 10201096216))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 14832836805) (lf 2007267)) (node (lf 13745371906056) (lf 549473243359428634) (lf 14832853149) (lf 1148555360443547838)) (node (lf 10805829787) (lf 1581121) (lf 1892579) (lf 3211601)) (node (lf 12148121765) (lf 876635) (lf 9224444023324234498218) (lf 10469629980)))) (node (node (node (node (lf 1161964988953313284) (lf 139649520484396) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1342130966965370923) (lf 14832771277) (lf 16980484301)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 9076798002144061571270) (lf 2023639)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 52232909938719) (lf 3162383)) (node (lf 35736342732817) (lf 811075) (lf 1892455) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 12482895930) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055082509) (lf 1827023) (lf 17114718439)) (node (lf 29139004465171) (lf 103915996881045) (lf 1794139) (lf 17114816731)) (node (lf 18143888236565) (lf 1564735) (lf 9371950412022486253726) (lf 3178789)) (node (lf 106113677893785) (lf 126457663258823) (lf 7047274569) (lf 1695751))) (node (node (node (lf 112161730035853) (lf 138551351017536) (lf 112161730035853) (lf 112161730035853)) (lf 3288719399) (lf 8265082710607389065360) (lf 130857723101360)) (node (lf 10256777031044682629126) (lf 12416622745) (lf 53332555816989) (lf 9335178535360133824700)) (node (lf 8117414155484147122316) (lf 12953575583) (lf 1013431976714698912) (lf 3178821)) (node (lf 15167996068) (lf 8560262142083443769540) (lf 7449960547) (lf 117657945423896))) (node (node (node (lf 113261375897744) (lf 138551887888456) (lf 113261375897744) (lf 113261375897744)) (lf 35737416622125) (lf 1098999269854691524) (lf 2023635)) (node (lf 84122774184073) (lf 138001394393259) (lf 15101304989) (lf 3162371)) (node (lf 10671579287) (lf 4362584096) (lf 59930162520133) (lf 3227987)) (node (lf 11879620745) (lf 1925325) (lf 68726792478765) (lf 125354795368476)))) (node (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 12550774955) (lf 13758931085) (lf 139104127590573)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 50031738724379) (lf 106115557073053) (lf 105785658223678075989245982) (lf 3293455)) (node (lf 53328528744465) (lf 11953832472922519257092) (lf 495452590436827174) (lf 3342703))) (node (node (node (lf 109961364504713) (lf 125356808634426) (lf 109961364504713) (lf 109961364504713)) (lf 486415151055323172) (lf 44535388905489) (lf 140203773485231)) (node (lf 29139004465157) (lf 1098981675520925844) (lf 6241869851) (lf 2072701)) (node (lf 414348759850500116) (lf 69823350956079) (lf 53332555735073) (lf 3309863)) (node (lf 123708011454621) (lf 40136939708425) (lf 15638257893) (lf 15435874311))) (node (node (node (lf 253959) (lf 14362001475) (lf 253959) (lf 253959)) (lf 7449468971) (lf 12470404365078690807826) (lf 1007699)) (node (lf 117658348617879) (lf 12953526453) (lf 68725987057693) (lf 69827176546398)) (node (lf 2214846487) (lf 12819325103) (lf 6913040483) (lf 3227975)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 16040960235) (lf 138548666662936))) (node (node (node (lf 5435957261) (lf 15033172047) (lf 5435957261) (lf 5435957261)) (lf 11215908654132681342992) (lf 1098999269451923604) (lf 1126035163149254866)) (node (lf 119307817394327) (lf 1126004373065261210) (lf 14832738461) (lf 3252619)) (node (lf 14966579351) (lf 106115691421873) (lf 59930162274341) (lf 3195229)) (node (lf 15637881009) (lf 128657491869900) (lf 68726792233005) (lf 98967589650476)))) (node (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 15772016811) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 3422724115) (lf 138553766936676) (lf 3422724115) (lf 3422724115)) (lf 29140480991253) (lf 14564384921) (lf 8523833403)) (node (lf 102815008792731) (lf 139100905971885) (lf 140202833862871) (lf 3326229)) (node (lf 87046201075363972919820304) (lf 15369576645) (lf 1108016365787996386) (lf 10200743943))) (node (node (node (lf 9887797112474236461060) (lf 12885450816) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6936768500368374268044) (lf 14027432137) (lf 16040960177)) (node (lf 10537345173) (lf 12752191638) (lf 14967087323) (lf 8389607516)) (node (lf 103914654638235) (lf 11732417495893935505438) (lf 53332488618016) (lf 3178801)) (node (lf 123708011454609) (lf 468414498119122952) (lf 15638241481) (lf 94568200896536))) (node (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 11879702699) (lf 14832836819) (lf 679987)) (node (lf 18143619768329) (lf 1531963) (lf 15101305051) (lf 140204578824415)) (node (lf 6375596059) (lf 140200551866527) (lf 15504023779) (lf 3260747)) (node (lf 1482917) (lf 745551) (lf 16040943843) (lf 102265050841116))) (node (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 12953460911) (lf 52232641372183) (lf 2007269)) (node (lf 101715094446217) (lf 106115557187757) (lf 1826911) (lf 3350935)) (node (lf 35736342749213) (lf 869299194305118384) (lf 486444291670442020) (lf 3244383)) (node (lf 127555161325704) (lf 7315529805) (lf 16980484331) (lf 109962706092076))))) (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 7315496973) (lf 16980484325)) (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 122610110881991) (lf 2089207)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 53332690001951) (lf 3326217)) (node (lf 18143888220177) (lf 565315) (lf 9003056068993060733092) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 105565599039546) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 909391) (lf 16040943847)) (node (lf 1220629) (lf 3557064724) (lf 14564270233) (lf 16980599003)) (node (lf 119857371906203) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3244315)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 1908841) (lf 12885426183))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 123709085524113) (lf 130857723298000)) (node (lf 47830433718291) (lf 16510337174) (lf 9224371956933029675162) (lf 1139548161054703804)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 1013431976714764496) (lf 3277119)) (node (lf 8265006124671490523280) (lf 110514274869385) (lf 7449976939) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14832836757) (lf 2007251)) (node (lf 17593863946248) (lf 549471593488007194) (lf 139103053766813) (lf 1148555359906676926)) (node (lf 10805829783) (lf 35738356162593) (lf 1925347) (lf 3293521)) (node (lf 15369347237) (lf 12175328519692063703106) (lf 1941613) (lf 13892812828)))) (node (node (node (node (lf 1409359877) (lf 102266661453876) (lf 1409359877) (lf 1409359877)) (lf 11745468587) (lf 15906513101) (lf 16980484269)) (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 1581233) (lf 8191327264458147414166) (lf 2056315)) (node (lf 1269787) (lf 106115557138605) (lf 69825364418591) (lf 3211535)) (node (lf 53328528777233) (lf 1613893) (lf 495453140528414790) (lf 3244399))) (node (node (node (lf 10268844169) (lf 13893058618) (lf 10268844169) (lf 10268844169)) (lf 59926672416805) (lf 1958095) (lf 16040911023)) (node (lf 15944596496389) (lf 134702859460773) (lf 6376104027) (lf 17114816699)) (node (lf 51129237069845) (lf 35738356244527) (lf 1843297) (lf 3227941)) (node (lf 123705863938201) (lf 126458200178887) (lf 7047258185) (lf 14362001415))) (node (node (node (lf 139271) (lf 139650862661696) (lf 139271) (lf 139271)) (lf 4228259887) (lf 1728595) (lf 130857454665904)) (node (lf 10671562903) (lf 1581241) (lf 68725718605853) (lf 1139544861982818492)) (node (lf 8117414157133615890572) (lf 17114341567) (lf 1013431976446263456) (lf 3227973)) (node (lf 1351717) (lf 8560226109437932765320) (lf 8255299691) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 990910679371776148) (lf 2056419)) (node (lf 101715094462613) (lf 105015911211163) (lf 139103322218701) (lf 3187075)) (node (lf 12819095707) (lf 35738289045536) (lf 59930162520101) (lf 3277139)) (node (lf 15637815461) (lf 1794255) (lf 68726792429645) (lf 126454307012636)))) (node (node (node (node (lf 4630683653) (lf 12080242740) (lf 4630683653) (lf 4630683653)) (lf 15772000427) (lf 15906611405) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 50031738707987) (lf 139101174472877) (lf 123710025195735) (lf 3326223)) (node (lf 53330676293657) (lf 11953940561512599404548) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 126456320278586) (lf 24740957921293) (lf 24740957921293)) (lf 486415151055273996) (lf 53331750363153) (lf 9372022478413690945710)) (node (lf 10182728842672787832836) (lf 1098979476296204436) (lf 6376087635) (lf 68727732019293)) (node (lf 414348759850500108) (lf 69823350956063) (lf 53332622934096) (lf 3326247)) (node (lf 106113677861009) (lf 44535120437257) (lf 15638257865) (lf 16912449543))) (node (node (node (lf 385031) (lf 15033172035) (lf 385031) (lf 385031)) (lf 4228243495) (lf 1761491) (lf 1007667)) (node (lf 1253401) (lf 106115288703129) (lf 68725718491165) (lf 69827176546366)) (node (lf 4228128799) (lf 12819325087) (lf 7181475939) (lf 3162443)) (node (lf 55528894275589) (lf 647245) (lf 15906726115) (lf 139648178307096))) (node (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 1369129474381430800) (lf 1098999269854576788) (lf 16980549861)) (node (lf 119307280507017) (lf 1126003273486385306) (lf 16980353181) (lf 3285391)) (node (lf 14966841503) (lf 106115691421857) (lf 486445941139456068) (lf 3244381)) (node (lf 15637880969) (lf 1679437) (lf 13429720636300764741676) (lf 102266124582956)))) (node (node (node (node (lf 188423) (lf 125356405981236) (lf 188423) (lf 188423)) (lf 15772115115) (lf 1695823) (lf 69826438324327)) (node (node (lf 5570207763) (lf 139653278580836) (lf 5570207763) (lf 5570207763)) (lf 3557179428) (lf 123709622509769) (lf 8255266875)) (node (lf 120407194837147) (lf 139100905971869) (lf 123710025162911) (lf 3211543)) (node (lf 88521357631641) (lf 15369609413) (lf 1071984270166999238) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 109964048269376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488486564) (lf 15101206733) (lf 16040927409)) (node (lf 12147957909) (lf 16510337208) (lf 16846135515) (lf 8389492828)) (node (lf 121506840682651) (lf 11732696719620923834398) (lf 123710025212113) (lf 3244337)) (node (lf 7084274890716363292816) (lf 468418346611163144) (lf 1908965) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 14564352197) (lf 67076786634802)) (node (lf 18143619751945) (lf 279255615845777434) (lf 139103322218715) (lf 140203773386943)) (node (lf 4228112407) (lf 17114325167) (lf 15772459235) (lf 3293515)) (node (lf 1876133) (lf 876623) (lf 16846282987) (lf 105563585773596))) (node (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 1450159) (lf 51682885648454) (lf 16443547829)) (node (lf 119307280490633) (lf 106115557187741) (lf 53332690034775) (lf 3178761)) (node (lf 53328528793629) (lf 869299194305118368) (lf 486445941139210276) (lf 3318163)) (node (lf 127555698196616) (lf 5436448781) (lf 15906726061) (lf 11543371820))))) (node (node (node (node (node (lf 548869) (lf 126455380754476) (lf 548869) (lf 548869)) (lf 58827831877675) (lf 3984911095072614285324) (lf 15906676941)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 122610110881943) (lf 16577781975)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 69825498701855) (lf 3178765)) (node (lf 35736342732825) (lf 581699) (lf 9003074083391570215076) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 12482797626) (lf 40133852274697) (lf 40133852274697)) (lf 24741897609229) (lf 1712335) (lf 17114718443)) (node (lf 15944596496403) (lf 103916265447573) (lf 123709622395033) (lf 16980598971)) (node (lf 119859250970779) (lf 9298010295745849426076) (lf 9371954918371161129118) (lf 3277083)) (node (lf 123708011454623) (lf 127008023060679) (lf 7047274597) (lf 548871))) (node (node (node (lf 112160656195725) (lf 125357211287616) (lf 112160656195725) (lf 112160656195725)) (lf 1433647) (lf 14027399313) (lf 130857723297968)) (node (lf 47830836387863) (lf 12953526453) (lf 1810525) (lf 1139548161054572732)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 8302034753247350751392) (lf 3326271)) (node (lf 1400997) (lf 119311039013061) (lf 7315742819) (lf 10201194520))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 1071961176731410602) (lf 14564237461) (lf 2056439)) (node (lf 17593863929864) (lf 105016045559979) (lf 15101305037) (lf 1148553160883421374)) (node (lf 12819112095) (lf 35738289045536) (lf 1876069) (lf 3342673)) (node (lf 15369412773) (lf 1695949) (lf 68726792478821) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 14832738501) (lf 15906480301)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 1450129) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 32437673631771) (lf 106115557138589) (lf 105784551419033653416149022) (lf 3244303)) (node (lf 53330676293661) (lf 55530505183301) (lf 495453140528414758) (lf 3285391))) (node (node (node (lf 13490069641) (lf 117660227125306) (lf 13490069641) (lf 13490069641)) (lf 59926403915789) (lf 1712209) (lf 17114718383)) (node (lf 29139004497941) (lf 846777897163456660) (lf 6241869907) (lf 16846250171)) (node (lf 51129505521685) (lf 35738356244511) (lf 53332690051153) (lf 3211559)) (node (lf 106113677893777) (lf 1646665) (lf 15638257893) (lf 15033171975))) (node (node (node (lf 253969) (lf 13422362691) (lf 253969) (lf 253969)) (lf 7449485359) (lf 6107619411) (lf 129757943038128)) (node (lf 14429659287) (lf 12953526425) (lf 68725987057741) (lf 2089087)) (node (lf 1302559) (lf 140200686117039) (lf 1013430876934635680) (lf 3342661)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 7449960491) (lf 125354526933016))) (node (node (node (lf 2214731789) (lf 14362001487) (lf 2214731789) (lf 2214731789)) (lf 1369129474381430828) (lf 1098999269854691476) (lf 2056403)) (node (lf 119307280507029) (lf 855787295844155546) (lf 139103322218653) (lf 3195139)) (node (lf 14966579355) (lf 35738289045536) (lf 55531981545509) (lf 3293523)) (node (lf 15637880997) (lf 1925327) (lf 68726792429613) (lf 138548935098396)))) (node (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 129205167038635) (lf 14832738445) (lf 139104127393965)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 15101272279) (lf 8523833451)) (node (lf 10404368998033204142098) (lf 139101174472861) (lf 140202833862875) (lf 3178773)) (node (lf 53330676293649) (lf 13758963909) (lf 135805726941383) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 138550948364346) (lf 24740957888517) (lf 24740957888517)) (lf 103915728511147) (lf 12396576851988690042896) (lf 16040960233)) (node (lf 10182836931262867980292) (lf 1098981675319459988) (lf 8255168603) (lf 68727664902236)) (node (lf 414347110381682700) (lf 69823216705583) (lf 53332622934048) (lf 3195179)) (node (lf 123705863905425) (lf 468418346611163204) (lf 1908967) (lf 17046683655))) (node (node (node (lf 385055) (lf 15301640259) (lf 385055) (lf 385055)) (lf 7449468967) (lf 1794259) (lf 811091)) (node (lf 18143619768341) (lf 12416622745) (lf 12839366271999406604316) (lf 69827176415294)) (node (lf 6375612447) (lf 17114325179) (lf 7181492323) (lf 3195211)) (node (lf 1315106069726666756) (lf 630851) (lf 16846266603) (lf 94568469331996))) (node (node (node (lf 3288473609) (lf 15301640271) (lf 3288473609) (lf 3288473609)) (lf 11879702701) (lf 1761367) (lf 2072821)) (node (lf 88520954912905) (lf 1126004372998013082) (lf 139103053652125) (lf 3293443)) (node (lf 1318945) (lf 106115557105825) (lf 486445941139456036) (lf 3277149)) (node (lf 101166882259080) (lf 5436448837) (lf 13429788191944845393964) (lf 105564659515436)))) (node (node (node (node (lf 319495) (lf 126455917625396) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 663631) (lf 69826438291503)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 3557179412) (lf 123709622509721) (lf 8255135803)) (node (lf 120409073885339) (lf 139100905906333) (lf 140202833862815) (lf 3227927)) (node (lf 106113677910173) (lf 125358017413317) (lf 1108013067185963206) (lf 11543085063))) (node (node (node (lf 9887797121271134789636) (lf 12885549120) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707655931444491223180) (lf 123709085556881) (lf 15906709713)) (node (lf 12147990677) (lf 135252682408086) (lf 14967070931) (lf 139105067180221)) (node (lf 103914654638229) (lf 11732696719070832476190) (lf 123710025179345) (lf 3309873)) (node (lf 8264866511433774596240) (lf 468418346611146760) (lf 15638241481) (lf 102264782405656))) (node (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 14832787653) (lf 2023669)) (node (lf 144128933447761928) (lf 549473243359494186) (lf 123709890977949) (lf 1148555360443678942)) (node (lf 6375596055) (lf 17114325151) (lf 1876195) (lf 3342667)) (node (lf 12148121765) (lf 745539) (lf 16040943787) (lf 10469531676))) (node (node (node (lf 5436219409) (lf 16912449615) (lf 5436219409) (lf 5436219409)) (lf 12953460909) (lf 51682885648406) (lf 2007221)) (node (lf 119309428007061) (lf 139101174472891) (lf 69825498701915) (lf 3211529)) (node (lf 35736342749209) (lf 869299194305052832) (lf 9003074085041039229124) (lf 3342687)) (node (lf 127555698294920) (lf 6241755205) (lf 139104127639781) (lf 13892943916))))) (node (node (node (node (node (lf 155655) (lf 138550008840236) (lf 155655) (lf 155655)) (lf 1342130966160048171) (lf 14027432133) (lf 15906676909)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 122609976533143) (lf 2023655)) (node (lf 7969822190145161576584) (lf 139100906021037) (lf 69825364451415) (lf 3244301)) (node (lf 53328528777241) (lf 680003) (lf 9003074085041038983332) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 109963645616186) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 59926403964965) (lf 1695943) (lf 16040943791)) (node (lf 29138736029715) (lf 101716973625493) (lf 1008925627905540248) (lf 17114816747)) (node (lf 1286173) (lf 9298023808193998979228) (lf 9371954918370892693662) (lf 3178785)) (node (lf 88521223381137) (lf 117661570236615) (lf 57731273498697) (lf 13422362631))) (node (node (node (lf 112161729937549) (lf 126456722931776) (lf 112161729937549) (lf 112161729937549)) (lf 3288719403) (lf 15101206673) (lf 1071986469257216176)) (node (lf 10256524826167014998022) (lf 1515701) (lf 68725987057755) (lf 1139548160517701820)) (node (lf 8117414157133615939724) (lf 12953575599) (lf 1013431976714764448) (lf 3350935)) (node (lf 1859755) (lf 128107668906181) (lf 7315742763) (lf 13892780056))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14832672917) (lf 2023651)) (node (lf 88520954929301) (lf 105016045559963) (lf 16980386013) (lf 9408965512754617893054)) (node (lf 14966595743) (lf 4362584112) (lf 59930430972003) (lf 3162451)) (node (lf 161631296610310) (lf 1794253) (lf 59930565189677) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 129204361732267) (lf 15906480325) (lf 139104127590605)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (lf 12953460881) (lf 9076770979996205891734) (lf 8389615723)) (node (lf 32437539397651) (lf 139101174472885) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 35736342700049) (lf 55530236715013) (lf 468430992672604198) (lf 3309935))) (node (node (node (lf 13490135177) (lf 123157785346106) (lf 13490135177) (lf 13490135177)) (lf 216197523944275980) (lf 53331750395977) (lf 140203773485287)) (node (lf 29138736029701) (lf 1098981675520925860) (lf 8255152219) (lf 16846119099)) (node (lf 144131132739452940) (lf 69823350956091) (lf 53332690051105) (lf 3227943)) (node (lf 123705863938193) (lf 44535120453701) (lf 128108608659657) (lf 15301640199))) (node (node (node (lf 647185) (lf 1695811) (lf 647185) (lf 647185)) (lf 4228243499) (lf 5839151123) (lf 1007715)) (node (lf 14429708439) (lf 1515673) (lf 53332555702301) (lf 69826438225983)) (node (lf 2214846491) (lf 140200686117023) (lf 1859683) (lf 3211591)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 126454038577176))) (node (node (node (lf 3288473613) (lf 14362992726) (lf 3288473613) (lf 3288473613)) (lf 1369121227842879504) (lf 1098997070428668052) (lf 1859795)) (node (lf 88520954929289) (lf 1126004373065261226) (lf 16980353229) (lf 3227907)) (node (lf 12819095703) (lf 4362469408) (lf 59930430971941) (lf 3178845)) (node (lf 15637717129) (lf 1925339) (lf 59930162339885) (lf 139648446742556)))) (node (node (node (node (lf 2508919334607006007301) (lf 117659824472116) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12550791339) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14564384969) (lf 8523833435)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 123710025195679) (lf 3227925)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 139650460008506) (lf 42334217805837) (lf 42334217805837)) (lf 130304812884133) (lf 12396644407632502292496) (lf 16040960209)) (node (lf 99516339658901) (lf 16577454231) (lf 6376087579) (lf 8389607532)) (node (lf 414348759850450956) (lf 69823216705567) (lf 53332622835744) (lf 3309867)) (node (lf 123708011454617) (lf 360328107062231048) (lf 15638257865) (lf 85772107743256))) (node (node (node (lf 647199) (lf 15435874371) (lf 647199) (lf 647199)) (lf 7449600047) (lf 14698602707) (lf 811059)) (node (lf 13745439023113) (lf 12953526425) (lf 12839492372788972978204) (lf 69826371108926)) (node (lf 4228112411) (lf 140200551866543) (lf 13060772241828668530754) (lf 3244363)) (node (lf 1417381) (lf 745549) (lf 15906726059) (lf 98966515908636))) (node (node (node (lf 5435957257) (lf 15302516836) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 52232641470487) (lf 16980549813)) (node (lf 101715631349909) (lf 106115557187765) (lf 9298167940976811278492) (lf 3326211)) (node (lf 18144022470681) (lf 7121298999747529801888) (lf 468429893160960036) (lf 3211615)) (node (lf 127555698294948) (lf 6241787981) (lf 15906726117) (lf 11543273516)))) (node (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 1417261) (lf 647239) (lf 13503516619794991923246)) (node (node (lf 5570224147) (lf 139653412798566) (lf 5570224147) (lf 5570224147)) (lf 29140413874196) (lf 15101272265) (lf 17114833147)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 140202699612375) (lf 3277079)) (node (lf 123705863954589) (lf 1630279) (lf 1108016365787996358) (lf 12080021511))) (node (node (node (lf 95118293082253) (lf 13893107776) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 14027432081) (lf 15906513073)) (node (lf 98966516727957) (lf 16510288022) (lf 16846151899) (lf 139104127525053)) (node (lf 103914654638221) (lf 12953575611) (lf 123710025179297) (lf 3326257)) (node (lf 8265006124671624773784) (lf 114912455614661) (lf 1908937) (lf 105563317338136))) (node (node (node (lf 1433745) (lf 13893173320) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 14832787605) (lf 2056437)) (node (lf 17593863946260) (lf 549473243359494170) (lf 16980353243) (lf 1148555360443678910)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 15772475619) (lf 3178833)) (node (lf 15369412773) (lf 876611) (lf 16846250155) (lf 109961632350236))) (node (node (node (lf 2951695242168969035784) (lf 16913129596) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879686289) (lf 47834259308566) (lf 17114783975)) (node (lf 6789122479188201341064) (lf 103916399665325) (lf 53332690034719) (lf 3227913)) (node (lf 53328528793625) (lf 869299194036617376) (lf 9003074085041039229092) (lf 3309923)) (node (lf 1044936280432214152) (lf 7315497029) (lf 130307900350637) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af4205837b0a9205cc294414782ea220c0c381930fde212c365831506f6105c0a3816b0249119634f88831312197c535840f12561194410830f06360b5442587ef030a1f4a232c69f11062624535839b1136103c35088bf0d4a20dc3458465059e1f4c120c291053a0a6c05681cb039e0902232c883080e05d445f84650a9a225453482cf0fa529ae34f88830d4222fc35288370cda197c23880fd01461f4c53588d3104129ae05e82d10fde06144254a3d8d3e220c4c4866b0cbe168c2d58a3d113529a60c982cb10952996336865f14c903f6336865f08d203f42384a678cda197c2508a658a9a101c2344a6382da0492530c6651481297e21a805b0ebe1e543844a5d84b2087252dc2c7057529660c6836e94af0b444514a558cbe294e0f28a5185a20aba527c2c705651d5e3ab83e2949b06141b44a4b858e0aba524c20105b9291e2a885728483202412087ee948b10ec2a646cb91520c543654a43819a0af2520c3290575070e352869f106e1a8444188a905222624345866b0cbe230414e81cb0146070c1208809039e226c51fc5b10afd090618e8240947b183c2be424180860524120810b04020b8a0e1c69f1106070a51dc28b0c9928e607781f4946f1a7c3528a3591a620da3acc7750de70f8c37987589467010c1214a3182d2049245dc6730cd6156c45d86c0945f0a34516c1db03ed23b60d188ec9457033415f4a298b6207da513c68d1331284e26f8a12944b0cfc1784a2383660a2416b837e94430bdc1574a1f80b60cf450ec70f0f1a1d0a50dc167143302340344715801202cc37487950e2928363368a0c942f0e6c2344a158aba1612509c45508e1240e187890294230c3c3624a0f8b5e24fa506c4690d421a8c1cd83f094171a0c3704a098ce6180c3604a078c4a17e43214a05836e1532501c17506d128060e5829a93ff115423449fd83b615fa4fdc5f713f3156c2be49f7874a1a144fac5610b3927ce314859893e3165c33586de93df0a2c16b89ed805e07f24f5c34b0dbd25ae34f896a927b16fc326428f851e24f24f4c60907e1279e223854a93cb023412e80688dd71bac3a983e293c715442ba49e18f2e1bb24efc3ab0b6e0e9a4eec68d0d6d276e14882a093b305ac09049878d8e1b140e1c5f90c12261a0dfc1bf00ba070a4ebc5c30b9215ca4eac3b900ee0ed24e9c69905b9274632986d4939f18b413d864a939b06dc1c046c78d8e197c36549cb84ea07d24cdc4f31335272630d86d0938f194c35c49c5935a01a44e1c11906a60bc24e0c4c508e126fe1cc857c937b19f4451491d85a219dc48e49bb84220bba4dcc66b0d9126de0ec82b4936b19dc4d9c2c7114526c62ae857e935f1d541f149ad841a0d4417749ab86a601a2498c31b126126a61458380934f0d5c1ac8068934b180c42249a38cd607224d0c21105e5267e05c899d89e619d44cdc45308d9255e35286ab11411be608c835312ad0d0e39083e30df21d721a0c3410685266628086d492fb0bc4179816512f9265e13a8068932b0c2436249938d060d5415e499186a20ae2119c3290571082611782330b8e08224c7c66f08d9263633e898b817a23124c4c6a1130f1a8c1f849858cea13cc18a86c4926b16f449a434f869a0d3c0344983867e0af24c0c211047525fe14081e303fd25f612f806892f70c4c49549798ab215f24bbc1dd056925d6301857e92e70a04305864c92e3103c20686c092df19dc18c82ae92db1a7c360496b8c521b7a4b4c5bf1021259e16a89658cfa258e05d88c492c30e94342848e92bf1a344aec5ed0d6d256e34986b892b300840fe4957857a255633282f092a719e44a8c3990b05253e2a885a50aed25361a5894b8d061b7a4a4c82b00d10d0e1a18068928f0d2415c494584b60594034494384f601a24a0c347057124d633c8934927f19e41cc8910927b09e4034493b8b7e07f249cc5bd126f076c0fd4935873215740ed8582926709e40fe493185aa228a497c60b0d8524b622a846c92571b0c36586a1117d24a6220864c924f07640fd492585020a2c3fa47358f2e1cd2491c5170985248622083ce923f19bc234491d861e228a48dc28b0c8924662dd8864922f0b5c48ac28b03f9244e145864a922315742c1490f8ac619c2486c16d0245242e02d83e30e161e5c3aa490985760afc0b780d088b719bc22d8582920f13a4236490589e61b12481c69f0d852406273846c91ff114c24748fd83be0aba47dc0bb061e0ac247cc5010a6923de0c2836e91eb114c24648f389e61b22042c607050e090c042864c91e3114c24448ef8bc61ada476c1b500d123ae14581a106fd23a602d80290e121e5437d48e782320bc2472c0bd0569238e04581f891c300fc121471380b61be438948df89a214d246ec1cf0535236e0d281b900d12366303857e91af0a3446ac02b03f9234e148829c91a3090c0e2823e919f136427283f0919b064c1b448cb888e1522464c1e5118f16ec14681ff01161932462c1d90565230e004805b0dda1e5c38546f180121bbe37886ee91830a4414d48bf89be13bc1f848bd86960d5418f48bb89b613ac1f848b980120f8c37787930ead22de27386c0916b0c3c36148b38d261ada458c6830db922be0f082ae915b06bc0cf8068915716d40fe48a989c613d41f848a7899213ec29a48a5873211a2451c1d9055d) (ReplayFast.packedGroup 6 0x1c42384c7950e111d9e3ca87868aaf1dfc2ab44518eda11423adc76908a11c463b384508e1b1dac22843e38eb60f8a02dc71100b51c26384805a8deb1c3402d40098dea002237bc6f700112b165628ad48eab108c3aa4a6187122982474c01911d123ae16b88ea954f16fc5534a7388aa29ca0f3c01903cd2cb62d289e292ff16ec4bf4933859624ca595c01d03cd031e00d80c688a30e1c22845578712155a310c4230c4110d620e84348c3f108c30f451188421442286c4210a19143e210850e87270e0c1c9439187060e42014c0190051009e00c80268747007c1d14437883a10da064c01b01912aa62da8aa8964f0d5459349e58856279250dc4291435284e33a8a1288931094224452588521492294c4290a51148e21485228a4f10a42934633885618ca221c44300d12ca641985a9104d290e3448a428b2f1a141d285968e1f1c3c02d49e18012278438d4b278d061aac373478d8f1a0ce2376c6ed001125160518144811b02344a24b258aba0722591c66b0b312c8632b8574963f1a3435a4b1d805607d2374c00903aa1ba43ca87288ea70f8c3a987950f0217ca58dc35105752c6632b829e962f146458ac4410936150a4cbc287132d2c4e18289808427084c0e44115822a1bbe00486ef0e451d561f1861f0eaa1e5c3c44b1185122b3a587cac9082a0122586c21b05dd2c2e144827906f62c260ce8068960f032c15c4b058d12033c15e4b03897612e43704b018d120aea57fc02f02112bf6337866d0bc12bee356821505dd2be631286de95ef1a1c15d49ab85760d444d54af58c0e1602579c6ad0bae0bba572c2fb11ce2b92080ca3102012bc628585071215239e355834505f6239c1474aef8c521912393c72700b52bb629983af08f51c9e38487950e4d287630381e30b01124621484250a95122e245866909211e3650e805a8e1f1e3438749f18c5227c2575c20d05d92ba641788370a0220b2573c60d0c912b961a2837c95c716cc314864a95c305d41be4adf8c4a17ec3244add80420f3a56dc4c515752b662dd858095af2b3c15d491585ae16fc017891495ab192c32684130ba20fc2569c68514552b46060847c959f0d241a38068959b0b2c15d4ac7958e01a2565c35b06ba01a2564c02b01251b960e787cc8dc71b9433286e2958f032c1604ac5885610943254ac386960dfa2c3c5ed0d7516062c386610b012b064e3829a957f16e42be4abd85ae0d2c34182ba95771a3435c4ab98ab22a5255bc2cb156b0a2c1bf4ab3938e0a72558c0c109f21232557c6890ce12ab60eb821104712aae0eb821103912aa632e86610c561662553c28d154b00b40fe4aa38cba19842ce4aa1889a13ec23d4a9f8d1a1b5254ec7950dd200223a5c7930e952a6e060847e8dff1e4c37f4a99873e11ea54bc35d0dbd2a5633f86290b2d2a4e33f85610ce12a46332865d151f1824360494185962502546c48f0922115c2924a8b84fa0de207ac08701ea00c2544c66905852a1e2ee8648950b11c42358453094d2a0e3498a8189a21ae253fc2d105591d763ae83e294fb17443254a7b85fe0ad253cc66908d1266e33a8497133529de279846c94eb114c24b846c94e7137c2614a7186520b0a536c65d05751c2e2f185ed0e1511ce33e82b288d711ac331847294cf030406f4a658cca0aea530c555117128ee33d8a52946f0e842c74277850609dc034497b852224ae051829c8e17090c4044465827a02fa120c21d0391051e385805a81fb1a7c44186a1117e197c4c3869f01fa208433688830d4222fc32f824108e2051c18782a514c2212a120c69f01fa20840a388831312197c207892b061e212c1638a6081fb1a7c232889b01fa1f4c44186a1117e262435288370d1625ec2078a37014609024bdc69f11061a8445f866d0cbe11c40518a3688cb1a7c44186a1117e262435288370cda19ac32f860f073624ac238858503960aa4460882081fb1a7c44186a1117e2624232889b073603f453644658d3e197c441898914ca212c4bd88090d4222fc232882114ce073c51d8a6c94df15442c54a6d8cda197c2348a6d08e125ee30a897a94cf1a7c53282cd109529960a38a6494c329841b44a658cca28f61b48a0d865223ee16782ba88cb0b5432f8962828f1a7c44186a1117e262432f817508ca051c3e98a67112a28f43f7818d1096283447d8820941b1a7c44189890d4222fc0ba81470fa6299c44a846514ca197c51e87ef031a212c3368a6d08d2103c4958313101229bc506889a94df073c51d4a6d8cca29ae07682be94770e2c20784071475299634f81470fa6197c3508883131222fc0ba8a67112a28f43f7818d109619b4238838b081e101c1cd892b11360c4c40481cf1477253c44f85b5147528f634f888313121a8445f81470fa61a9441b866d0cbe02e4238840f073624ac44d831d063620244108417839e23020a3c4650d3e197c20b884b030a1fbc0a388210d970c6c0e1c0bd0561051e34f888313121a8445f81750cbe1a8c3528465028e2254532849f10d61b2c20b884b030a1fbc24a888d106e19b414881c3113e0e8414e80a301b611c41c583b88d971a7c44189890b5628f41cd889a882f1a7c32f86a10d461a944418989117e11940a38895106e105c49586cb061e1fbc4108a69815a234a20bc69f1106262435088bf02ea299424a84650d46)) (q (ReplayFast.packedGroup 6 0x23743f945678c9e1adc2b38569191d32362168c8c991f195c14d856b187932362a888330c9e195c14d81cf0ad61fcc2da89730d6e20d2645c1d3138a1bb4644c0a90539321e05886f0990b0a6c641c6570aed32060e7826e98ff182c18f4c7d8b5a31ee2ac8c798ce615f263bc4f50c121b22584c1ad161131d6311855f0b2d31ce14582d103ed31c6311855f0b3128ce1408a329497078452548bf8cea22fa637c67714ad31b6220864a985f19cc3624bf78cea2fda4f2c34b0d060dec1bc8c2f13c931ae0078392957316b455c4c3d987a1ada634c5190db926fe33c89be952f18a433f8a9680ef01dc039853698cf046c2614c658dda318e3968b2a98c316fc3254c5f8502191262ec26f18b71a3c2f486b698b3064c1b74c578fe617b44184c5580be00c2629c61b121531461d08480989f1ddc2874c4d898e13343b54c39853a30e435c4c4b817211aa624c1cb03ed311e2638c458d221ae2621c6b90d6e1004620c4c70ead30fe0ca836e987b193c2b94c3b874211fa61cc0a3098a11b261bc2a3053630d605789c49867051c37a86ed138a029c14e4c3196420a6a617c163057930560d6819d159e3052616c5e50ead30ae1988c298666242a613c3990b0130960c388de984702540634c218e3a031a60fc4f911e1307605d847298370e2c2b94a518616294260cc6870585305e33b8a4a982b09dc1bc4a8d89162a340b98b0480731c243828038981f1a546074c13871e2712608c45308d1303e34b890a981b0084605c26703e9302623d8c078caa162a602c55f0ce1300e26f846c98031a5c368425d8c9a190c12e863297eb0e842c54bf38d46137c3624b3b96761fca45fc82b17e617e430488bf17ea0fc25ffc1ad05120e025fec6090d8d2fee30083f097f3059c2944bf797e62cec30088be97eb1a8c3624bf38d861b1c35088be97e30c3c51d4bef88a619c25f6c2c7121122fe41588be97d7061c06f440d88da10341ce4be992e20e725f3c5590b392f960f28a4e97c70b541594be181fa28225efc6a10ce12f762dd897497b706041b44bd9814605d40844439887210625ebc1d3053d250e146894297ab078417f82ae97a70e8c3a887569563037c558853497a30e742344a4589ca2912221c5470a9a14742214bcf89b214542a3459f8b3e103459b4bcd815a0a7256bc2cd15ad2f2e226844f11712f2634480cd11fd2f1e10d81c8978b1d5c28486f49787031406188c295cf0a1c21f8ae694f719f405d8a7a978319e41cc8bbb0b052efe28c88f0977b1ab41aa868315f12eee330866f08dd2ee61888380976f0c343ec46318c621b7a5dac28506220df25d9c5010da12ec63eb83110fe117262e4865a975f198c2be4bad86521b8a470c28311c12eae0a8815d0a69053e1968369029e0b7a5d4c24d0ea92e9e32a858e974b189435386dc97471e6c3ee890a974316cc5cfc687173b15842cc478587c61e125cdc18f06dd1d663ac84d497330c3418587d4972f10742108532972b21d442a87af12152e4e22b8670942319dc5084b11858a0e04588837a8807063c37a422f846208bc2018038972319ec44c4b8f808610625c6c683058a0d2c15d4b8b90fe0fc25c4c4f90da92e1e35086a316792e1635086a313d3180c4f44b838c122cf24f4c87713d12e06301881a96ff180c4014b7d8d421a8c5a94b4196821fd20bfc17f16f7056c06f49898f8e26225bcc29105bd2dde0c683688033006c00c80e296eb0c3c18d87da96e70b141584b7186320c6c3ea4b6f883a108429b4b6d82fa0cb41b446118c2219cc36449e193c203225b5c15302aa1b520ccc72703312da621184210da12d9e1c383890cb52afe34c8505157d26e64dc858496cb0cbc36a47638ec61cc255fc3370da90e5e1cb8abe8b5f0e5c2d7857c96c700840724b618d4217f43644b5f865e29325aec31b0d892d6e06082c296b3006c00c80e096af0cc419986f496ab1a64197899896a720541f84b51832606143f34b4f8d3226625a6c5510b1d2d2e1898b3a96930c4c5a3c60b0d8d2d1627e850512152d0e3fe89e8930f20544c34b418d8a1a8c3638b3f8c2a180459ec83f07e12cee4158b3a928b042c4a247378b9a016c3c7861e840f002439b820696771b1436386a10d4618541f84b3989f21b82101c20311852cde32f866d08d903e60fc80f903ed2cd642988710f5a230a599c4470c992cc618288e0931f19844c7427f8422075c0e48667057e0aec065835100d200ac13f81f4965f1a2409180cf02da123256ac6af098529ce245848d0d0a0ea24efc6790ab619c2452c6791149271614986f083e707cc15d49af8826103c238492382320d4c17647978d560bba3cac4550d5e047c26c89228f27154c32d478789fa22e23bfc6790b091dee35d86b70996134c34787568b3f197c336846e8b37166c333859e8e532a7437887290eae17ac0ea4771860a27123b6c6a314e51d1e21389de8757109c1d543a7884e0e9a1d4c42707510e8e20f838507451bde3a386f68e8b1d1c3a2473f8e8e1cfa399c7470e651c863a387208e331d1c38c47038e8e1c0a228c77b08a10f8e3bd83e280b71dec02d40098ef600223b1c77b0ec51c063bd87008eb71e4c3ad472f8f261cba395c7930e551c763c9871c8e2f1e4c38b47518f261d423b5c797135d1bb63cb86ec8ed31e5c3b847118f2a) (ReplayFast.packedGroup 6 0x10440224d0384be098c2f04d0186ce0dbc19581950de933fe25c852899fb0e642374cfb885a14e267cc6010d8533de1c781d30aed33d644183f099e700440594cf18aa2169c2ba4cef863a18043634c07980e11fa676c6670cba15fa675c68717cd33a634482be99cf1a2464d4bd38a0213f45e949f9873216f44fc4ce596162ffc5674be78b622f9a671c5fd0d85338602f80311265337e5678b0500d12a2e1898a8a96172c2c1bc4b4d8b4e2d322e7c2050b9d33360448ccc99bb07640fb4cdb83ae07da66cc433032a14e266bc4330a6d335614081f6946f169c2a88a3699a72bb46214cd1871a0e3c45c4ccf8a022664328847a999b00c40fd4ccb857e05bc15d4cc98d1a1b42663c6ab06aa1b7a662c80d0fb60a840e7831d0fe9330e36f86dd02e6148a605c1cb18151036206846e99830d6c15d4cbf8cde11c25d3cba708fd32f6198861d0da532ee0c687b692a307944a8497583ca25d265cc30d16e532de17d8b0906ed32d639f875c99670d5415d4cb1867e0aea657c33f06f132b61a68cab8c5a1b7a654c5050da9329e18b82ac994b10ac21486dc994717443194ca1805e07fa64fc02d03fd230e0ca836305ba091c4614c9b82d20342649c0af00460392480c4951201323e10b81c885d30ba4121408983ee02240fd4bcd8d1a2a023f1c7e307e12eae1d085010b16193c3684b5d8cee2d7250cc16114312e4e35286af17152d2e3548681172523f633d88fc963319f418b88e495db1a3c2f286b695af17b4563c1cf186127ae33f862913d529ae26484fd0a6924a60e581f48ddf1a1c15f42c188e229ac23441bd8aa622e2037cc9b106a0b0433a84c500de208c0de86ef053506f60de8c9b106a0b0433a84c50cae24a415185750aee028c2f1838b192524a664d88350cea131403788230ddf073c5a587f2858324a441787a1104a0b043de80ad030e2f3415180df026214d414981d3175612dc37742c180de208c41582c110661a1c563802b15ad2b1e415806f10460b04419868704f20b5c455427985ae0a2413c8acf158d0b060378823193620d458c8589125220bc3d088251052073c596894f05360a8c1ff85e70cb20a4c058856d0de20eb43ab83a915da323a0dec92900de208c093882b0b561694413883305160b2c34388ab154e00bc567837f0582058c0de4c9d81460a82377c6ef022d326e0378823051601bc4118929105e30b43de82d709a21ae4345868d106e2b0c1a5868302ea1b8427c88de985b13440568ab2927700bc49d49298f4220944148929106a32640e98c2d053a02a4378877b0bd617943ab8c4589963112616c653138e27146164c9985460a6c05480b10ca6271c3788c2d8d6e132c2698c2c98db073c2f68bf78536273632986b6925301bc411882b139a168c2d585a5104e20cc220828b18da24a4311862b0c120fc446d84db093e15324e6c9cd17ee1ef24e6c06f104627343f981cf05360a8c32b80a30aea178c250867509ce2cdc36049cd85ae0c4c13e89cc97ef01bc41180ad0546073c58cc7f306262fda576c4fb15d925ce3438ad692d718944a6472388d211b41c580a3163215da2b6ca9d0e920e420bfc68311f501be2b68973039601bc41985b702fe1ef42b3c02f059e07ea0bfc97300de20cc0c2836906de099c19480ad0ada16dc0e58687058607e4060802101b901be4b981cf0fe6074c0e5856d075a159c3d08825105216940bf882f12d632643de80ad030a0a741b78293138a252437687230dfa01bc0148c3302b603724b5c96b06cd3266017849f10560b3c0fa8275132e23b464c417f92e6074c0e5856d0f422094414818d06d20dbc0bf8c9b0f79290e1678a42993700bc0c6836f04ce0b3c0fa417f84960634056817f01ca01d46194c99859e032c0834c97859e22aa64ac10902c604125e4c2cf03fa04240828163128525ce2b683ad0ace20ac3d0882505360a8c14980ad01622a743de874912e6168c2d28833059e00bc34382bf03fa032c4a149738aee15d41ff83908adb2f242b688270b56159c3d0882505360a8c2bb85750526028c05680b107161bc43de85e30f4220a44b9882f031a0da464884c509a220d433a8c9388e219b43604c91849614e429a807d02be1bd25e4c56d104e16ac2b38a59105e0a6c1518577014602b41c587bd12e7128423584c509ce271c41a456d904e16ac2b3856d0b120ea44b98a59105e1e84414836f06ce05e40c281890f7a12845e4882d0742162c2c7825716561cbc37a4a7181521bc24b9c1d30b56159c3d0882512e602a405680090f7a1cf4538807d00ea0eec1d08c8f905a323624c8bc894e3159c2d58949190125ce4a481d3053a0a4c4e287230e763204037c04d031201bc09781370962045a45bc675116d25ae1b481790312252437a86f1138a32224a4c24d049216322b6c1d3039620cc4b582670ada02b43de85b5059e07da2b6c7a1104a0a744e286870ada1ef40c280df06d20304538456d8d0e1e84414856d059e0ca415f81f506d2032c01581790312252412286f492d70d9c1b78329030a1ef42b6c68711f5159e3d088250cae32342b388270b560a7414d80a9015a02c42b686ed0dfa0ef4013818900ea0dba2b3c551106616dc32b8567105e06341b7829d0536099c05681cb0f7a00bc16781fe8ad319fc4b545678882159c41a865712e6))) (q (q (ReplayFast.packedGroup 6 0xfac1f683e509e61f8c05682a290df0fb41f583e510e61ff4441841b1a0a0c1c43783070d4a019426286750d9121be439886f0a020fb41f583e5083634143528535031a1f8c03288778cea23ca3d4c3ed07d60f9443987fd1106106c3d48d04909f01f448547a9860e019414089808837213c3d4841b10bf0a4455f88c111a60cbc34c82df00220d9c1b4809711851ff634189e28e2321fc0eec1dd058e25ba214c1dd1301019e439883f0ffa019c40a8711032610a43e3471180ca1094215871106dd10a641f800910fe0194212842b08521c46133864888e70c0c15844298cee0fac1f683e514b224c43f1406790e6168c42787a908360fac1f6842907ca10ac2dd8877039e0a6c15188c10ca6195c5908d050aee17bc2f38b270026220c4e2875709fa1b54030cb5704d630fa004c061102a00243fe8c6d1a9d002641f8061102a213c3d484270836019c239852b1aa6220c4ee84010012217c388887b054630dc3e38c8d01621d646ab886e90f7074c6a7485f8d1a13143d4841b07d60fb4212842907ca0f842568c4509561f8c54f8d310da20ccc43d886f16261514250849f08f61f1c42f83a11926187c0c78d2e962705d40d587c714e302bc072800d054521ee2138429092a2ffa004cd531106277420084c51aaa14ac032884f0f520fac1f683e50012234c14e82a31a0a27140e58711188a2c4c3f147118ef21a34427841b10f500266a9888313ba100434684c51aaa14ac10f85a300ca0fac1f683e50e220f8462284ab0fc62a7c69886d1065e3414182800903962602004c0a3109e1ea414d86570526271454e80090f061e2c3a487310be6187c2bb8b2b07160e442c7846b07421254437471188021a3442787a908361c4414d89c50ef221ee3ab85c31aae1b4c36883330a191c46200884f0f52109c20d82990e221f1c646886f1aae29c43ac47118802213c20d80ad014e13543ac876f0b8a355c388865a88e731bc2d18061102a21cc03385bb0b6a16fc43b887b10be154467b8cb91a95019e63786b880c301842dd85bf058e21dc03388831a8e257c3fe81e108e602ec120c03103e9019e032806707da1094214842b164e19246a481eb050219ac1204d578b4617142e185e510ee16e42d6885f17ea21ea6aac4250852099c1b781750a91354e0328425085210ac32486e304ce0ca41b34d51832a1c4a6a7c5bb10ed351e2dd82811a8e21da41fc065084a10ac41f8d4d851619226a5c84f0f52106c66989c50539351e4af87fc9a8b19f452b4cb9898e154442787a908362b5c67b8cd315da1adc4e2829b0cb6026c3944ca5817a19f465c4b738cfa2dca415c33f06f5019603283eb0c1620ac68c4a7194e21d5a637c3eb07da10a41f2842b0d261a346828b271105305e0e58b2c97ff1a244784b0b84d6242a032c7fd00ca2c2a415c5e307d60fb421483e50856277435b88830d262c9c68246bd8b760794639406597fe21ec1f583ed13d23514032882b0d7a26d4460881493c71a7c65246bd8396073c60b881480cb31bc5ff887b0bc6019c03286bd19a220542d282c71a92220c1af8d4705760ae442f86890b7e352c0e589e29a9707ec01780d09a931a0c6524d478b4a15443d4841b00ce0194366835f05760ae434480c110de0e84603847f0c3615cc226844f182931be5ff887b0aa2178c212842b1226168c637830f1a8e2052637cd4918de20526a4c5511a8f073c2ba4d458bc6351466889b5102935162f18303102a33460e78b2c9617178c214842b10fe2c2c59389dd11052c2e585887e97ff16d46684b0b90562ab634988ee93430bec5ff83411615248e18282111342248c55640eb8d0e306407582ba847308fc11c85e3039615d26a1c6a5120b19d44824aad932e2ab24d0c9a1008600fc1f886ad0ee12fee30a8bfa9a83077458c4d3f8d86104c3624d3d816227124d0c305023a1abc4d04d3b96420a7a3cbc3450f2d34e63558cac8817192c20586449a6f19e469ac471150a16e45d7422785220b8c14d82270d6d34ce2fc86c69a631b5412b86d09a5f016c3c74af98d4e2be2696c5f70afd34ae357811d05e134a604a80e29a4f17e43614d2581c6039404a80c89a471c3c38f80c89a4317ac26686ba9a3f1a3457689dd0d7217ac263890a986b0a8c14d8c3519a5347666582bb0392097c1af47278c0a17dc5c541978e4e065a555c5611555167e2cf8b929a370c141784d198c1a17ec5c54d17842a17ec31185e09a2b047456a4baf8cde2eba689c9bf0732128c5dd4d1181fa343e33a84df0d81343616b802b01fd1e1e5b3878697a70e145e949518cf62542480c45312012f1e2b18bc69a171aac35386a91a093346213842b0b351e1e2108786998b2dd46624c9196de32425e4c5b5179130561c18cd0978b0c4460a4bc380362f0a578c421178912462108af0888712442214b4588422d125e9c42117a534261658cb099cb0b2c672456d870615b25e5c3871795330633c82b297471f845d1427f859e09fa4a8c5bd12a128ce3068a3293e319fc4f849b98ce626e24fcc67913f1240633a890098fb1a0c6604c698d0231a251fc559147d2f763398bdc8b5f15642d743978c0a0e5a470c31111c12d0e3058b4298eb16cc63a4bb18c0631f25cccb9917612d863398b6096ff182c5bf4d078ffa0fc2682c82b07e12e4e3568b92808b) (ReplayFast.packedGroup 6 0x32c0798de515d21a944c0884f0842140440b87ab0fca063452c826706d237fc5ab806b04d601a43ff8307135937fe42887ab12520f92427c84f103a1ec442b887910ce22243f5818d191211f41b4818b0cb22d5c643829c909f37446fb871f08fa1204328844d083e372c36a86d1197a0634199861b06de14dc437884e9bef21843f2818d031636d41b483311bed2ba66f78ae90842140440b87ab10a2217a6f7cddb1bde1b541978dfd904e31444164def8ca21a6423e882c98a7128c62949c9866201f460789c91215314e6298def0a020b3c24c87e51bf706346f8c23306d137be62985010842375440b87ab10a236cc42f8ae898a70b3c6bf8c53103a1ec442b887910ce376c6d987eb031a062c1b78db506d22d5c194833107ca0af402d81cb0cce1cf45ee8c81112d36ce16780b91bda37ba629cd7f1be212646e88dfb1b662ddc6da818d14d60cbc1988b6f0a6e21bc413882d0f422ca42198c53175537ee61482cf1bea37e6051823313a20a726fbc86f16de1eac3f28c0f0e2629ac368861b0eb930a63cf880f102620443eb8817074216a40c68bab0c3618746678aa1031621bc6144df5859e08cc1678df5140603fa6fac2cf132200ac6f9c06906a60ae26f8cd7f059e375433a80b909e637b46f782cf017237c407f81750f8e0ae4413882d06520e846674df1859e008415c82bf065219a436a84710d320e2c413882d16520e841dc4def93220c2437c80689bdb00ac0d380fe9b0b066c6c24deb8196379a6f4c2cf1bcf00bc6f2c5bf1bc7250c0fe4d6f859e0ae44c883531add37861948d9c9bbf099c1b34ddd90162d5440b4ce9819a33a26edc8331bb31a645b24dd7819a37563448d7a9b031a946c04c2198422d5a6e9c6650ee137461c2838710a2140423d4dcf8c061b226e6c4f519e9372e3f58dc787421f7a38fc01b003e1202030cdb518461c7c38e80611b8d3726135836e9b8f36d436b83690c3a06543874dc58c122d4a6e1c2630b413706420850115a31a1c5684a4194820da26dfc06f106136f6665894295a336ec3288ad1057d36ee3438a411331360e46982df0022360a6dcc2cf0d0e00bc2db81fd04ce29041b34ad3859e2b4a0c5c18b19ad36de0bc81890de932261498c888eab131c26685c30ea936d61998bda9847308c063809d05390f961f2829a9b671f945aa87d89b630cbc5bb4daf91162d5441a4dad800202ca6d5c1810a6911ce33b84729b531a943614d7f859e1a1c15f8ccb1afd369e69887550da13696163856103b234724cec0bd1339368e1dc89d5004d368640383110fd9367e35386a907e1367616782b89b3711145714d9984f207f26cbc4870dcd3656354851f0dcd364e0158ace9b2300ac0834d8f836606840344d8d819a260a62fc5b518bd362e354851f0db9024604884489b130ca41b4487f8a3e21fa4cfc499133d361e01580689b0b069c0344d83812e1c526c0c3070d8535fe0798d7d928622aa6bdc2cf057d312e2798c4a9af3190c6bbc0910c89350e55c860317620e9c1df8d429aeb2b2c47d4d7395960aea6b8c4e319e935be55380689753170c5d44c698f6e1ee4591c9230f791d1e31485b5164516862d087470b312c8e5918c6897ff16d45ff49e58d3e27926b6c315178935ae2fe85849ad300841dc4d6788da0f042384d6589de0fc26b1c3fd076935861aa82c29abf205441f4d5d8716284a6adcd4b0b0535662298d469aaf15643384d5586120bc26a9c4ef1a9f137c67a49c18cda197c469895b014627026a5c39b07e1352633c84ef0c1e25b26a3c55d0ce1184e1cd86130b01350e31485b30c8534f606080e29a2f16cc54a4d058d5619c25c1c5f91705339e316806899cb0a2c1bc4443915a110a4f2c9e51299337e35587709973056c0714cb7849630ca637c4ef167930fe0c980e297ff18a42cd4bfb8efa144246cc53909561442454c1e30ab223622efc5df0391220e22988828013002445449a1801226824d5c0091355248e004892297d300245fd48cf8012233a5efc009196d28660048a1884f3002413c4bc98012337a5e2c00919c92c4e0048bc4951b00245464b1180122f22584c009161125ce0048972928700244a14ae580122c4213bc00904ed09fe004827e87e300241f84acf80122b3a046c00901192b2e0048aca934f00244d3434f80120d3a473c00911cd28a60048ae4932f00244cb428f80120a3a45dc009117523b600488ec91b7002446d497d801225f23b8c0090ee10d06004834080d3002403448ad801222b24f1c579071611aa479c1db145116c62d888f293030c246a1496f97d211a2479c1db199923962af86ad1a2d230e05386f69107125c452487f88ae345243dc56117bd21ce1cc846a90df14d41fb8536907f1fb427884e11715205627984df09de1f8a3fec60b0d911f1e19783688f530c1c3644711814e02bc37b442b874211ea213c4d30d75109633e88e488370aec67382b887db0b340d4837687cb34f415141c381821202033c1e517b9019633e81c28013002403284250856190a004c83f001221fc1f2806687d7199c0e443e5884a0194215864904ce0fac1f683e50ffa220c20d8d050d4a22da20dc32f06cd019e004883f00ce21fc4398065084e0fac1f683e50ffa220c38888150836341435283070f52072c43786750d9221ec64687c690f7)) (q (ReplayFast.packedGroup 6 0x1ac52f4ae9859e2ba2594c7d7179a207a574c2331bdd05060178c951bcd04ee0308dd701f630a432e8669017211b423784c509c204ec017840d1a9605040608ae903b62f1a0a0c3430a02314209dc6690cba02e423682cf020a325408480c1056e050409d8955165136be4c88df29853375c16780fb1af603040658c29005600bc0348b1b15d130a66bd80cb018202e41678109034e01a458d8b299bce2ba2030c2cf00c22ca4610cad31b812ca616780fb108e375c4208501175620ec6f5802f059e041c15c81651bcd2b466f58d7a8df30b3c2808bab0df220ea4e4c67514ed01864e48060947b140423e86511b7527265698687059e270e66582bb138600ac03485611b85270e1678687199635f239cc68714791c8e28082cf15a1018633a806083872a340e0406198422ca40308689075603ec391850103861f5c614818d005e270a0e1c5011ba21c7c0e188790fd6063429b8db506de0da403e833116ae1c241f287391901070e280871f059e070c20f83a113921f7c0178daf005e0b3c6fc81048e47308459480610d1219a416780fb102e22243f2818d06de099c49d87e5031a16941b4832906de159416782b90e4603a4206472384ce1eac0fa8dff0396324426287229b6700bc6ce4c219652018434483ab01f630840178de91b3b0e642de83cc98431a246108c29102d308634480d31b3a1ec443c888910ce1fac280818b031a213c6448db518420da26cec6891ba20b3c6ce85010e3e36cc6e581c29b3b1a24333888710da1eac3f2885f031a2964416836904ce0ca46ee802b1b3a3846065806903b6323a6eec2cf1bb7076c0fa4db3831a2dbc4e44b2980c219a407d8a77817229da4e1c537085a16fc1e7406193860182546c5bf1c21270e01782cf1b5e0afa030c2cf01f60ea45468b29059e270c07d83a9151a377405c84f300c2112c236406181f6312c1c58e0101a63854280847d08f62d54060841f1b6601846ed4e1591121ffc0e7894e9bbb20744088c5d102d270e4e18ddd1bae24e46f4c89710ea1ebc42a87e91392221a6eec2cf01f60ea45468b29965228f2614c50118522072594c2cf0a02213c06082bd0652333c5bb8dca947b1f940c68a3c93872ca449c881b10ea1ebc42a885f10621a9418489c31bd124e6167802f12712ca616780fb07522a345948887112e219462ec50117570e840e14b2981f6380407d82cf07522a340698c5d1bba38542808ddb1c2a2eac5aa8b28975738545d58b55104d2eae70a85011756108c5aa80618f421fcc0308ae89c2b21b43d5885110be20b262ec3090b760b3c58d86a513862356034894311a9070e0e18c5c9c27112c23d4e11888a0f3a546c0cd151931be26f8c6e9c0302e43058e009c1f056c23e4e0d85fe201a705c86f114e242a704c3990b720f22703c88b179a1f92702c67706060aba701c50108f9380633a84f3063a2cdc3644d138b72344a6fbc3ff0ad937d635286750ce127260c6850106de36d41b4853710de229c4e44df180fa14da67ec67919f937be54f8369031a1fb259acb9312f903ee07d8d7f1bae227c1678b351042128c44688951102216c43585a9074219f405d82b3039607840f28809113615445508a370b1615dc5968255071a179c3b58de58f12188259ac0fb109622546bf8dd7111a227c16784a310d62cd44d680b91bc92cd644f84a310d60e8416780c1019603cc59a49ad8b520b3c4d68de59bf61fba4d6c3a110b61ed40698127135a37b401088370772230446980150e2a3786227809508fd36be0658de49817075c4cb81f4935b0b3c6d740fb92ce26b44218d7f11220b3c40c80fb0182033406580f30946302a6eac94303e9374e1b4836700f209a40cb4c0b910a206443183a1166b11fc32c8943140207d207dc8911baa2cd405188d3105e35bc59a80fb110a1eb442982cf10c616a41d080b90fce08cc6c18c0b06cd2cd61678b35005e36be07f81751be12cd644287ad10a621c416788630b520e8467987e719123174283850b1b0608cc1b4836702ea062407f802107760ee41fa801514c2252459a4d8399120a8c14d80b10ca6195c65e8c650b1d33ce3d6885301a6049c6f6882f19af1a6419782911b062302628cabb111526b64b382cf135a31442808ce9108131464d68d7f108e335c06080cd1082128c628883a99af26b46bf8847059e375442084a310760e8462ec47b0ca208cc36a46f9846600bc1678b4f153e208c42483090b7e1be46f14c23839a1bc24d6cd7f01a626b42518c230182033457487550a02222c44487ab10a21a3435b8abb179a100429787e506de0da465e832918ba01ac13588fb1ba61ffa62ec5050842016c5a2873d18b91d5642781270eaa20744088c51102d1d566e88cd7113a1a3455d8cc913ba34c43aa4cd79ba2335c23e84810cb21944227841f07421b44434861b18860a6c14e871719e5335e436888b0f5621843468abb199232f46da84cd098e186c485819519ad308e4d68d7f1baa0d0c280888b157614bc6f083688687034c1a18ded109e308c44e8bcd0fd5308e0698c291ba236d46fb8c230e3a37d4051829d0ca619645d98b6908f6186c1d08c4310d10d0e6f78ddb1bba37446d78db513ba2aec3468cc9184610042638b690c360d0a6f6c2cf017237b44c88d9d18a70d4c03449ad859e35fc62980c1019a) (q (ReplayFast.packedGroup 6 0x11ea5c7c43b0c1a2e3a49fc55b1a5908f671b839d081e08f22dec5bd127d1ea635287a891ab0b3c1a9835111a939660658d86846703041194e238c16388a6bdc02f1af5395e33686ad0d5e39566a5846899070a6c1c58c829ca718244c44e51805e1032365c67d0d95393e2d485a510c939362dd8df29c97007c00e858e9c931ccc3c84e478bd615ca536c1d914d939161638af69c870b1c3774e41858e0ae271fc6730cee206a4a2c94505bd28ae34382cf0cd628ac2d04e3d86120c1c3ea440386d20d9c03c8402802f02ac00b42e583b60b920a0c421028136663438d98844f1a4c1134d578cf2355a6bac6831ae936363448d8c9c771a7c4c2403b849600ea705cb6f1c15005e1c7801682830e240a04d99859636624b7c67512dd17d620e85f4936b0c0c4da41bd871206f26d2c6871b49355e3438d5694db0b2453642798d0e09e23a3c6810e8d35a618e8d689b070c1c6c143fb8ce60fea546c02d151910a617f84289c731a7c3624d558d4a355222dc67908b536361668d8c915316b44544d058d063412686c1b31a1937ce33d8df292eb19cc4ba4d958d0236526c5c6811b1535863418d6093eb1a1c4fa4d198c163462393c6030e4d38de208839c9c6b07743dd4e3385260a72718c0cf00d138be13a80689bff37fc3dd4c4d858e3132716c4dd1a2938ae3058d8095372a6c15f4df982fa37e2714c6a31c4f18241f84e258d421a8c3f14e2389da0c74363499589da2652201c155032d00d60be840280470e0c1c48572802f00d40e88023002d38866658e1f8b7e387a64fc5bf1286327c0344e1f928607da68ec2111a39387627586c09c3716fc01781fa9c3300ac0844d7b9c3235ec34489209c3300bc25280cd124122ee33985bb0c0622ec2be4e178bc62cb2706c1891c19385633385e097bb15745ee4e0d84d60daa490c3ab0b7e2482626c1e11899381e1c283890b15380630188bb17b90c66700883506321fca700c3031c1937fe3de82ff0f7129b653682ae961709a45854df9831e051a6f9c1df1361348e00d8d229be3248c3dc4def8c0e19326f5ccfb0c91105620a88d09bd32d7c4174dd5999637526f3c6c50d4a2cea6eec6030b76191a130c2610c6532ee65d83689b87094c2c64dc18c32191a6ddc4f509c62cf24cac6a513292c2e62d8b0a9b7327143ad865a9b5734ac1f84b318ee20a1c5984033806604ba6c1c601042a08ea6b7c55b0afd35ae2fc83f09ad313d46a8c6150d9130360728c0d06d933ce0728075001a30ca653c9c50535322e2ad81cb17b9314634b84fd0da9313605b8ca6838719b435786ad0385300e0ef8a0e92eb156c6b54725860e1ff2382c67508aa300a1fdc5b512e904c61ce8c10822f051c37a8c8b07c900ee29c8c9100fa0f9438787090e4a1c1408b8131026602c41fd8229007525d62ac897494df16945374c4b8a0a36aa614c07d0a7130862ad8bdc97cf108c21086d697b3073438a4bc783c633b25a3c94f108d2d0e42c868d16cd048e177812305e52ca62b08df4812302443224ae989be352a2fac3f90be92b4e0ba836a94ef0c745a3412382d6048a530c5f916851e1602d873d04dd17d63c285f494bf137c6b24a418d4a20ba4d6c1811aa124a633a8c2f16c219b435181c39a9611c20a0c401095606f207dc0791be1018603082cf109622540a087ef031a03ec3438a4081f7018442580fb12ce20840a087ef112a063416789ad005e375c1d5836f04ce070c05189290545070e01782cf021232540e149ad913e259c410818d059e21ac1d48c8d111a0e841b4832914be29b44d64a5f859e028c14e865915360ae24d6c967104206341b483a11912296442d87b5135a030423f844b0cb211b414e84c501621bc4648414180c2212c07d896710420b3c0a0868715a636e443583a717ce226c2d58a5f114231b440485611556075c68e4a5f9c02312c404838b147b073c64241418172049c4b38821112a0b3c44f8dd7111a28f40a0886a947b216c3da80d3074226b4060847f0cb2113c14e829b00221c524e1cc4d028d213e0e782a28eab099c1b7406192ce018239cc501059e2eaa172c2bb0aba347417281c88e470b3c4a1813b81960afa030c2cf00c21a1c56989c280c3018440c87231126210c16780fb0e721f9c09d88910f5a214c438886307521d5464688848e732aec2628891059e375c05c8cf3110a11ac065838b0e72379c43147398b520e846b487388e47018440c87230fce224442187ad10a621c416780fb1bae22143aa8863027737ac01782cf02751d5664485a907422eac6c185070e7200841dc83bb07ea0054530858b0c3622e239ccbab074216a439c80c108fe301c32c86cf053a2f641b447398466280c083472380c203ec6eb8885024e206442187ad10e2034c33a8e0119e629dc40080c1089619a423e850b141a374a37cc939111d04ee08280a311a635bc4174061859e018409d8c2110921be45e687da8df3211c1678dd71082140437c8bab0196379c41d413b80c203ec09d8ad30eaa1c8c39c47558d0e0b3c05c8d7b018228f4343888b15762904262852f131e332430c85a086870b3c377413b80c203ec6eb813b01a6381c280884f005e0d0c0608754909f381c2808b290e3e37bc1988333059e2ba406080cb109e11f424083ad0cb2107c14e80a3021205d40e0853710de) (ReplayFast.packedGroup 6 0x1943e88f390b1237c43dd867d0f861f2c3dc89b90d96369415387cd0b5638143db80bd150a0e2c71b857b0292052c2f18161024a1b22153cc2f12522d8435182a71a9625d26d2c31b1b491b2e03287d10b1237c43dd87cb0d96369670287b680cb16246f887bb0f960d843668abb09a21edc0328da49e7316246f887bb0f96131455d867d0fa2297c79c87bd0d320cbc36a85010f921a14229887a9e731f44350855f0bf2188c10d85e09c0b2ddc1948e449be338143db8df1098a13cc55d87d09be31f2c3e087990f8a217c3de8e050f6e3ce455d8df11e77131c266868d1b6a316c5858da70a5e0dba79cc7cb0f821e643e2885f0f7a38143db87c30fa219d435283090e4a30bc36487b90f9a178c4dc8e5f8b5630c2702c7cb0f821e643e2885f0f7a06346448bcd16ee36d41b78a6b0fa200ec33a84c50e4a1ee44dc826b07ca2d5a392c6a50e4936a635b86b90802397c3a94159866e0b7c0ac86d497bb0bf46d449b997ba1eec0e789b90f992f763e881cb0f8a1f043cc8e830f9a07445ee818d058e38143de832f0d322afc706836b04d2088437a82e1021e1bc25eec1cb0f6e109618d842493732f743e8497592ea297c4dc8c2f0c1e2622735ce6b0f6d3cde62d8f358d7613343ab4cbf997e1dfa783c2910d2623044698a830d6e074c38a856b1e0d3cce34182bb154e2b2a465c6a909ba14544658ed484a30cd416e82510da53cc60ec880d01463cbe0e582a293e719fc4f94f2d873219bc22a8baf072e17dc59e4be98d8e1b143518be89e571a943624f2987ce0fbc30b4f278da21b5c1258c0e9e4b316c6214def8b7637ba3a1c6830b6a27ca05ac0df01c6002c05a809b0132196a387c1930a6a057c5b780190e1e1d0c35c8693067930960c984d11576316412580191506309429c8b6f02be01f450f4f2389e6049c0c986750d621fec3fb879d10be1fcc35283090d9229842548455023a345427c853510de135c3ba86f30d2a1b5419482f0824b1a9435181249e43111c5c4854a9e3f2bb462d880298af1ae435d869318ad3c7605e8f1b8cfa26da78cc16301a12d1e5a388449e2f253c4184c058d4e301278ac67d058e2312789c455024939c62588e7084471a4c35b82dd029e0d9c12382230f093c460f285bb03fd3c3e1458ac318fa236a786c1b51b1e0182785c3a10b52163a65cc2c50575054e0a98cb89e130ff42b94d2f884634bc3104f078136196a0e3c1c7121a0bd2782ceed039a30da58bc385070e11fa467c5190d022efc5d288cf162e1d1c1d44f0383260dbc1358269119a316c78186f5143e3bb405788d29e07064c0af8b7b10de14d405780a71e03131c45c4eff858e32ca77ec6050c9932ce3418cb29b97372c3f24d6f804a01fa2ffc5ff1add3bee28f876c9df301f406480fb0a721c7425587790a21110e2df8441093e13a42214af58b7e078c1cc8af4918f078c303897f118e00c2717c0891c5e07da77bc0c109f21202732cd4b1cc9372e6e584808b0716ec2c14ef58eae1a446214eed938a3bb2779c67908aa3bc62ae8d0493170b1c4c54eef8d3e2822776c29d014e1bc2775c5ed19e3073c6784bbf892a2efa221c9cf08853ba64048923106d3b9e0e986f098cf14846334ee583962cc2771c1dd0fa938b628a8e2c9dc30b1c6594edf8292020c0a24edd9286192276dc4bf0a513b6625e85289daf18246b54e3f913a19dc40e424984920d9a5c8ce3f1722207a655c069134e32aa49ec44512793b563418acb1d7d38763048e1c9d931a0c18483551d91232e0d788ca915b18b431b88ad0a9127a62fc89e89da7148437043c7878e1932768c8330ee22012767c1ef012531ee0608c1892e325c43078c7a9d9b18243f14ecb898a2ff2764c6df0d8a2c0c69f86c30ba20fc2763cb5b08f93b1631283f09cbb1a7c35588349a5734ac67a416d82da13042914287887e0a1c72e4ec382be383a5bdc15316f53ae64368eb88db31b64760c9970c913afe37086df0a3a339a75ecc5b16162e6c4854ebb83262dba486c4c112193ae642887ab12153ade3418bec9d6b17ac35d4eb386de01d40724be58cf62f9265ac78504de1e9465a4eb196d21a3443e4dc996ae00d46e44eaf818239061948e409d5b0764755c2c71c3d05ae0b582c29d5301d43c24b3582920514021803f16693a9e0e5894e9d4b07341514ea38c0a17dc1f84ea183b624fa74fc6a107e1394e72986c69d3b33a444348d591aa0aea497c65d125d3a6e2dc89be9c430aa47104e99854a0aa470f4e978d4a0c0c3644e9584ce3a4e2df8cdc9d2311a4747c39507e13a3649188049c17186c7054e8b8fba0c143fb4e899d121f5c18287f09d130c0417f87d49d0f045437884cf0ead2f760e58bdc9d0b1a64086850513a20b7a741c1e517b93a0616389bc9cff00941dd4473860611cc23186c49cab19b435086a31ca939f63508a5e9753277455d840109562ea273dc5811cf312a46a54e77898e39ba73ac5bb199939ce4ee8abb18b639c620087589cdf17c42f4875c93bf1ab44ef498d858e2632032c2c700c939b606882b8810302040a14e6b86021092734ce3708e1399e384875f086d3996302857c9cc71abc3384e618d5e352a72fc5c30aaa162a72dc1d3039e396a72ec60d0c99396e14e89dd15da3114149872880cb0c040324d1d9a3a0722696c4ab089a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb2320c7eb0282211c1a58141108e0a2c32045578282211c55d86b912b61aec44f8f451066178c17d88e70c8110262798603062a1b1a0bfc89702fe219c2dc8141108e0a2c204855713da1f3a2abc4090282211c1458c0d103a05fc43385b9015a061c4ac80e488130504165884682ff16ec0a0884705160eb41d48c0d103a05fc44e86030ce62f7432288330c320a442048699053a02b43e78bb3191a2222204c5bb02fe22743018141108e0a2c322864d113e2f8431284091a220fc20bfc141108e303440e8bcd09a230b444f87cf05ae3d2a0a0cc0d103a0d84295887910ae1ec40a0885f0d9a20cc03087cf19e623346898cb70fd6225c051817f113a13cc184892882ff0504606881d0a560d8436680610f9e233468988970f62215c43c8cf30fd6217c4198abb13ba27f42628f3b0bc63b4477288048283303440e887910ae1ec444f817f0f9e064c6138cb706d20dbc05680af04961fac2ab883305222db44608f5b113a1a4c781895b0d6e1334263878501f601d40718ef908ee196c2e281410ea5155e3e7889f181a207443c88570f621aac7468f031d9105fe0bf85569d93227433a8ec882ff0d540bf45579eae049c0698c0d103a21e442b87b110660a4446988c100223d541b78367030206541958d0100b61c5c0598f5b0136227434986b71e0e196c2e285569eab303440e88331182072c7aa4f5b981a207434f84f314ee28247acc805039e225a7abc7eb16ee0ca40bf4f5584ce2c727a9c355148532de151819301be03941b4836f02b601d40068cb69ea3375c4444f4f83ca1602570c691098e1ad2320c37d161218b432286490dc613e4216864115c214da7a6c15f08f93d2e145834b11d6288c1bf806902ea33ec4e74f498d463a7a7a2c6930d1a20cc1a2889e9c7f1a0436f4c0d981a0b1471f8833067e29946068e3f106629b617b8a25067e0b14536841a9c7f3d1460682c5113a0c3c14b8e3f11453d163498f4503c20794402895d112d3d16349867d181a294440286b70bda178c72688968bbf158c2ef86709d0b0b144624c3d8bda30f2606c8470cfa26343f582c703b20acc05180bb0f9e06143e780df01820ae41948c0c8af7178c1c5857a92c719dc16489629cb730945bb4b8f866e3a1258ec2cf163a35d258acb150a263a3c35085f9116d0ba6352889d0d56227c336865f10f2215c3d882e913fa225c7a28b8f08e2028c72d4f47924620ca7a2c9fd112e3d1c43385ab19063d127a3c3e907ce3a3c7a2c66d0cbe0a6c1518291014620cc23886ab098a2aec44f4b8f93fa225c345840f080e1adc2f6880505021932174c9fd112e1a2c2d186b70bc617b440285bf05022e3c1c58411190a072c174823c971f1a2c35c84c513fa225c35b85ed100a17941f9866d0cbe21e442b87b108e2028c14e82a30526074c37888b91886132c4488b8f0fd527f62dd865f0cd627f434588ee8d5b1abc35683f09e871e0c2f94f41913e018434684e7113939de35c8e770d6d33ce0c280ad149a0dbc199833119e60a8a75ec87910ae1ec47a087eb015a0614526833306622aec1b784d309963af4754cea901c93d0642b86cb065e20cc19884e90a562aec4ee8f411da30cbc419833110f2215c3d88c3705462d5c01a80a300d60dbc0e1826b1da13d0620085e3024e159443c87b103963d043b98783006a13541b783e1045617ca7a0c8570f623c1440285bb143a2d845984d13865e20cc1988333184e21e442b87b1078e1fac6898981113a1a344ee8abb15da17ac3ac84ab0da2187c3c58f2d9dce30da689c7b110ae21e41998331078e1fac19788330652309c61a889d0d4a19d46aa830909e604743648c771ad530d63468cd31dce30d21e3c0ad030a3acc08b43c588da11c41e283c6980b19fc602490788a6125448341c38cf2070a613c0a71c6516de01785b703f52b06349829112b62bb435b84010eb215ac4d2c4ad0cb522ee45d88490b7e211433c8f2d073216040e581e51e62203423884c5158122ee4228399184e269445d8f3113f2344c6378d3694c713045314f3f85221a6432d49d386e60adc081420387020de40d98340821b1a6416f89d3021a043c1014f2f88121122723cacf06fd2cd632d8cf7089e11345e58c151c8d173608e8b34840f094400889d305be1b4c2e68097040d29e632e8a788c631a9c31842ed921a0bb22c2c3991e5e161279ec5630bae072274cc49f01fa19d445b8e1d0bf20fc4382849f01fa139c22085430a9a059c33a86c51d3219d424f84e701fa22dc22086c50a9a38742fc8f3d093e139c220854d0a86059c79f82cf017d3cfe2df894303fa00bc05f4f3d827a1c141f84f398cda398623889af073938160088c329be30a6c1518291015a208c18487da9537112c54d4dbb8dbe097c2f04da58c52331a6a0c0250322038a241c483074d333e4608822984f21144d285b9184d32ee3ed85f91b7531ee49187f497530c043ed4b618d5a3982542c68f0bca1ad24fbc4450c95278e19786ca93731ab4338497585460a6c051865713c51b2e3468a9f0da62ea41b341258d0a2fba032c12500ca1f2c2db89f70b361f2430c850117661b5c328832918f611f2153c5010901049603287cb073e0e943e485010902333c0608329183101963e585891be21eec33e8f3900ca1f4409287250f7a0cbc6a08cba824b) (ReplayFast.packedGroup 6 0x248c402843d12be225a21ec215007a22441e38443038a227c05c84e912462014250846b113a1a34093887910ae19e41cd890708da222422a83f10bee086c57e86190da2141c73941c5807a224410a86ab087a225c2dd87950d5a01741ac81191d7e33b40e282f48f2b00f444886ab0bee18141f88e2d09ba145433488ad0db91ab64a18b3319ce191221ec443113a303440e821518da3a3210ac3610886303410a832704fe0f1a176c6ab0dc224341784215842a201421e82ed078e00f444884a10886227435689fd05de0bc410b890d11da151a356c443113a303440e8c6d112d10f6176803d1122139426c86ad161a0fc2176c32905da0d5444f42e9981a207446e8897051a18942dd85f70c8908563f58443113a0f1c01e889110ae085417483290942139446389a7036a10f42a642e9807a2244606881d09ca0ba44dd42ed8886227442b86ca842b0f1c01e8891094224843ca88cb042a0bb426c81b50a99232e1e3803d112212841b0832902e6265c46781b50a9a13641f88adf113e3d047904795924200f44488443113a215c22388cb05db00f444882150f2a13045758068842b0fc410a82ec92431ab44dd803d11220f1c25088b7119f110c44e885711970ca44d388c78d96227a45bc1b513cd110e221803d11221a9445b84e70cea0f1c2508e1d141217e41f8845508d225bc0178b151241110e4638c0d103a20cc22187cf078e00f4448867311963d2427584a11ca9232e01e88b71121231e606881d1066110c30187cf882e225a221c805181a20741e3803d1122128433a84e70c161b044bd8b36878f0f1c4ca889c878f1ec442b8879181a20743e78443108e232c3f588c7112e0f1c444803d1122233c679889e878f02b447b829d149a092c32c8ec3078d231e606881d0f9e232c3f580ad0886211c46386530539232e606881d0886211c3e7803d11222a2c44b89fd0b763af4463889f0d263b5441988cb051a2ccc5de860507e12a2e54588051e8e049c606881d007a21e442b8ac185222b0414d4a8b981a31b440e48db84c618ca221c2cb088620cc606881d007a22444ca889d11b6211c3e78a8b112e3af4659889e9517110c4198c0d103a1f3c5458653053a02b43f588dd1d192a2e2218833132a2274606881d0f9e21e442b87b1151617b440289230fd62ad605685e50bd6309c15181d31172132c5594a8b932a1adc44e444391b6211c4ca889d181a207414886930886231c46e8896918f303440e87cf007a22444fe85bb1d7a227c76a828d11de2cca221c8db108e265444e8c0d103a00f444889a1113e201414887cf10f2215c14e80ad0fd623042218ac1118e225a4d0c85713c5265601e889109ce19d43e78c0d103a268441989951e561a943f58307141202b4402884f112d2686606881d0f9e00f44488a6911821fac0e58e231c023d6246dc03d1122236c13e89a110660be41c0837903720d024d0cc0d103a1f3c01e889111b609f44d08a690fd526860d88bb891b7303440e87cf007a21e442b880511b602b43f589a110662f1418a889d18b61a4c4ad82271ce21ada46dcc0d103a0a74606881d052220cc19f8ab50f9e00f4448817511b6299c4a04a278b7607da4ebc5bf03ed270e56782ba922b1a0c34f834b0dc1239e34c8206914f118423381088e7b0c4c67c4737863a21da320c393002600541504557865a0cac4e1895a81e3363c0788940888b128c6d943ed8d060b3c0158d72854f3b9c3ab427387020dec1418340846319d43d44203823235520bdc2d70405050626f8a60807b050442382cb051600f4606881d04620dfc1c0833f10660a440bd829b0fd6073c188880484630504423803d04621fac0bdc17b0f9e050442382cb0516303440e8c2d113a29a4136883284630b2c606881d13422c4c4198417100906a6222805f0b7e192c651893c82f70504423817b0696227c19f88330d32303440e8291159e01ac19488790f620b7412881590e6e1b4a0bdc141108e06a444f817b0282245442341a9944635d20bdc03d10ce16ac0d487eb0282211c165828b10f2215c3d88dd7111214040c58231106605ec346889d04db0bf4657417b8a02062c4cc8bb31a621e340bd815b0a6e229c43782a71b4e0ebc4eb4231981a207401e8141108e21e43d8829115061a6455f8251113a2ecc389805b15161e4439e88050c3e09cc0e785c3040a08c20d4c141108e0b2c145803d035209b45618833113e1a641f682cb06522664674888887db0fb418a8311113a257c402426d85f60cfc1f6417f8b7628b201ec17f0fd6225c136803c8813114c24c846c84db05044238409113a050442382d7051606a41bf83290696227c5138f50807b1f3c0a08847112e05fc3f58409113a303440e887910ae1ec42ab84c7007a178c30388051e0a3cda01ec141108e05fc3f58897081222743e7826d007914b614882e284db303440e887910ae1ec417d83111066201434989ec807b0504423889702fe1fac204889d0f9e155c26384cd098a303440e8c2710f2215c3d88641113e1a344ee88e7065227b44028753176a170c2e28175161233245d982450a0a14b4444888310ce324c6dc87070e761bd401e802504da01fa4f6cf051e4925660578ea491cf1a3426384cd098a225c606881d10f2215c3d88a27153e1b4c444852f0b86220c3ab88671926)) (q (ReplayFast.packedGroup 6 0x11147288627114e08646c7444588ba11842338dd707560b5c2ad84450ce2274c5118f2f08b1189e22e846108ce0b5c72888a71b1e0dcc1ba862704c923ae16b86750bfa17442eb86bf1ca226a464a8d8f051e0d1c13242158d420fa433a821488b3288c14588eb160e1922160c843058211645d049f98bfa27e222fc5b508bd2c1e313806888bf0a2c2fc86230c89116616b845f01e21164583837e88b3118c22c8a5f0cea2b3c68682b7121d117e22c8a5f05ae19d423785630ce2117c1a38acf056e363c6c8445f85ae0ae406580e7051e0dfa22cc2d70cd2116422f8bb9021200ac56788fa977319a46c7834711f52e8642182c10cea085442182c10cea2a3a160c2d70cea19b433286a114be0b025cdc091108608c444949a78ac2252e343867084630c4c33a860b169239f43614207861221da048c3611126081c118880101221f9c4a5889500c21f2c4d387ad10a621c457b8bcf105e1a9443b49a78bc6180c668888e929713cc7778ba0917b2e6c447409184620d8433a8297024e0244417831f177238e434f8d2714bd0246093823110020d8433a89a700c21b34048888f039e169445e8a5f12da178c61848bd86c2018411886a50cea0a5c2fc86250d8622f44a549a7846220043e580ad134e0244427888e8123225430185bb1dde352452f8a070c4a27e404849a78f961eb4429887119e508c633a860b050208c43d48a5f03ae360a118c2310fce0a043058675105e2ee4366869f12da344452f86250c8a16fc1d48bff191a269a5ffc68319852fae2a88b9f022e0cac4a4836697730d8403089a794d21f2a118c60b09e60c7439b82310d461a8441783f105222804519420791260d844d3860b148222540308065043e1eb4429887119e61f9c4838737105e1a2c14888c1065e081c4694a418d3e2f5a4d3c9a710020d8433a87ad10a621c45dc896d112a01840328bcf15ee29043644bb9934e0d843d6885310e2297c27986a10fce2ee45ebc67f17092f3e3d6885310e233cc57b87e7061220ba5d8c3a5125d269e1b086750f5a214c43885e30c0617e43048d6b111e297c5d887e7134e2ee644a806119e601924d3c801039e1a8c1b082970ad222d471c8943063e269c4f88e5f10c52ec640086031743223c0e78981118220ba5cfc32d02f20da25cec2911ea620ba5c2c6290b6a2e125cdc417105d2e1636f8d79159509b61458d6d05961f9c1368a69105d2dae1a082f0944b1a9417e833f05de28944d48caf04b228625a3cd93147d2cd61668ac2966719cc6714b07960e0a3a594c2cf147d16de16785b6962b02ec20441238422248c0914b13889611c2588c4d10d752c3618a84f3130a2e143634af795ee09ac5cd4afd8d261adc4ad8227096239ba57bc29105360a745b68e05065609a41b349e180362782282c50516d614d2577c49709112bae0568bea95c72bb46138c6d138e1ae435d829b0d5a1a443944adf86063caa2cec5b50d0e167246dc68d13d90d36316834d0dc516262c488da835316240d442618b12098201ecda500790196032803c824b049401e4ab9980a00f22dbc5b700791d0e3a1803c955716245a349f393e600f2554cbff007925c64b8803c954716246e54a97992e00f254acc1900792a4e5ce803c945728ac01e4a8b9c8600f2522ce45007928fe57b803c941f33ac01e4a05980600f24fecb2900790fee1fd803c93eb35fc01e46ef8dde00f243dc87b007909e613c803c93e3366c01e49eb98be00f2454c8a90079279e6be803c92f325e401e49a19aae00f24cacd17007925ce6a1803c8e8f1d1c01e496193d600f2497c9f5007924866cc803c86870d0c01e45a18b4200f2075c0eb007923ce479803c8b6316c401e48e591ca00f2483caab007909762c4825c8b2f165c01e490393e200f2476cb110079233e63a803c919731c401e48c7947e00f22b4c569007922de5d8803c916b2a5c01e48ad957200f2455c973007916be2d7803c913f2bbc01e489d974200f244bcb9f00792246554803c91132b8c01e4879952600f2433caa30079215e54a803c908f283c01e483392c200f21d2c3a5007918ae315803c8c5f18bc01e46238c4600f22c9c593007915862b0803c8cff19fc01e46858d0a00f22dac5b500791a1e343803c8b6716cc01e459b8b3600f22ccc599007916762ce803c8c5318a401e45958b2a00f22afc55f007915662ac803c875716241d546338b1218ca1d4c58907512076455803c8b5b16b401e4805868a1aac71f47eb8cee22d23e7c67712051ec614585bb0c991e5659680150ae51ab60578bd688871994497443d898a21ca1e3c28f06e22c1a10ac3f1038b17e4360403d878e00f444881c5108e06dc21e8215140a111c16b828b1c8d10f601e889109b208540e28847007a22441e381b705160b5c1bf8f0f0692375c5678529116d0fb613e838085d30a2c5164215878e00f42508890838b07144198443113a0f1c42b821507da278c44f4215878e0ba444b82cf042a25fc40242e985d2219c221889d038a20cc3498c0d103a0a441e388790f6216ac35b8dd70bca2224460856b16690ba61e3803d112212846bd4215838a20cc606881d0f9e085444f8443113a07144198c0d103a0a441e3803d112212844fe8ed5036a29145e782e907e108560e288330886268444e41c58886227410a81c5113e) (ReplayFast.packedGroup 6 0x1f2e04887ad03262dbc00c8c2706de23341258cb7015e1f2c19988db0f0a03ec03a850113c2038a3e5c0910f5a064c5b780191e061f2c04887ad032600645b78c2706de2334125827110121e1407d807500fa038c29c84c7099a248c41b86930522230445982a71df2171423b865a8f9702443d6819316de00644668271065a3c0c77447ad80c209c4425883d012220e43df868d0f4627b43fa8c271576277426384010bc61eb40e58925054e2bb442288bb0b7637bc30988e308910a9e15387528f5b31ec667427180c2024413887db0fde1f744ee80910f6e2aec3f08c590f3636d426285e304ce233419888db184e30d465b87d50fd2028c3c2806b1a6e0e641cd84491bdd09c66168bcd0fa5015607189e100aa01340a9836904e1166633085988df3363c51c89408c832d1c40e4445927a385c4f842c9805a07e213ec6a90889024637c87e704fa20bc320884305921eb440c80910522223c0f1829d015a1f2c16b89468f5b1904421897d059102463208843059225f440c827d105e1be43f3809110e2214c3d6889492fb0c2c6a2489585221a4c35b829d0bd6179405880a9188a22e213ec2c90c82210c13e82f903ae08443cb823b112a0244490c5e313b91be6164864110860c445e241459dbe25f40a246418c821f2c16783610c821f2c0308cb30c821f2c1678091105e19043e586f9059221c442982811242049c62688191582289c44749538b7e3282490c82f0c821f2c37c82c9128e223c4908291183a20624a3c281144d248641780910fce19043e58c450d261ae435b84010df221c44298aed0eae248440c89338cfa02ec52749218fce214c3d6829d053602a477346f983ae0b22320c2c903ae190449088190df2223c093809110e2214c4998ac1105d24ce49182c892432c6416446f98cf20b240f185bb0c0e26c2242c485098519065a887e70c82206405687ad10e2037c164821f06de0da4125815b1d51190632088950cfa0b243f382c717aa37a2320c7e7058e1a0c19cc2bb06522932164c6f908ce0b2441786f90c82210c048885313c62252164c33910321be416488950cfe3b82164c6f90b6a0ce440c82c91242223c2ac81e5110a20061638ccc8df30ce440c809110021be444785ed12be1adc44a86931dfe20ba37cc339103219f40f285bb127e24cc44a86f90bc6160412e83990736112402f86331af124ce2dd83391032079416482c71e663332490c09112be2002455c68719611dee69c877b05d919063208091100217b444785e30672393440c48858b72254a320c6410df22252431c1d90b6a31ca37cc9dd0121190619c88190cfa0764742833910320b4414581f518e616fc07a8ac288cf15843a143938b72119a0d9c1b31c310b2619c881905920e4c4628339017620621c9c3390cfa20621a1cacf05710ce640080910686225419c895f111d0ce640083390686225403086f9059a251c400833906860e4c2dc8061059a22aa1c9c565112a018437c8393059a1bba1c9c89500c20ea46468863059a0244069887110a61eb44428bab0007141c2d48c5b13ba17c43ab874b1cde1c84381850b0742190406380030726368a320c3a1180e11fc30e86590c82124237cc2cd012221c442987ad0182032c06688850df2257c447892110c616a41d08bab0a0e301c23f861b0c3a277432c85f10eae12443a586418c822752490c2cd0b7222ae1478a2c8df3033437c85b3005e248237cc091074e257c507888e86870ce437c8343019622ac475c2cf1552279c01783a686871be41a18338915703341a146f991560ce4400809118da1be2455c3391002024443185a91dd6223c16780d310e2214c2dd88eb039607346eb8679110a24fc1d088ab0bc616041c58d4b1b4612a43818e6e91d7218c16788c1053620bc32c8b9d132622140608c3a915702444598cb3105d1dee5848a2886730244400833918da223a313c2cb154e2b3c51f43398f960244400887110a61eb42dd8f050e82189c44a868d1576277462d85f10eae311425584b10fce2a7c6988227065220bc6e4884306720b2c145815317be008449946278b761f2c400809110e2214c3d682e910862bdc417877b1156028c45e8ef30c4d22f633c85bb1d4122ae33c8c27053a0a8c32981cb039a1adc37b893f0bc639ec737477b81221eb44298f0510e21f9c5a880ad0ef60dbc11582a285d316ec16582e8914f095c31048939696352a391c5ad0ab227ca313c3f11a9618142788d3688cf19e41cc8bc108b611c2230c67f0c521b7a0d0c1a1051d085631486dc8123024440c81d901222064449821505aa19dc05d82b288b31a0c3918b1c882316d42cd421581222064163821484db125c4194215842a210c3e588930122206433b88a306060c6c41787e704da2d7c44a426d9126024440c867711460c6c1818eb711261a7c04888190cee114c34086710ac6297c36086091ad63bec28f826c842b224c048891d103102464498091173608544008411108511161a78ed300d1104626f86a30cea1b1450482fd117909b64ec86e0842b0244449821504d90b0624b8c1084f30b2c512426d8f9609b442142198cea297c748421597360244449880110860b0410a83f11a961044203888f039e0e2c4a78279115606cc56442159086117c1608843042a119c230845d11d61a8416b86750d86))) (q (q (ReplayFast.packedGroup 6 0x14ac22441bf8a5606fa292c52b0a49148e29585228a4f14ac29340918a9602422a2c545012115262a480908a8f151c04845438a8602422a6c54d012106d60da8090837306e4048419f833e02420d1c1a3012106960d280908a27144c04844dd89ba024226dc4db0121136626c8090836f06dc048453f8a7e024224ac4950121127624e80908937126c04844a5894a024229ec53d0121111e22380908a83150404844418882024229dc53b0121146e28d80908a3b147404845178a2e024228ac5150121146628c8090887710ec04844e589ca0242275c4eb012113a62748090835706ac04841af835e0242276c4ed01211286250809089cf139c04841b18362024224fc49f012105b651481b116120d3435582fb035a2dac316880502d9214e2fe89be905f137c1f8456785fa05ee145817a80771e34096885d0c4e20bc048883d007620a43c6812d10ba16cc4608ebb0396159c3e2403b905e00ec3c683550ad120be3c6812d10ba16cc210841f105e2da4328847b176221b2421c66d0d421a8c10c482f825a3a6442e47478cf2078c463412d825a02441d6878d0b6a20bc44086290e8e0e9c2cd464185160b5c320482f825a0244210841f052e3ac45b48be70ca21a64194847b105221b45218981017e2402096c52b025a1b3401d828b1d622da45f38b6f0d320ca40ba837d05fa20a2096c8810f1a04b42d5872310e904b6096838b090f107c20e83b4825b2204096878d0c52108420f8659052211ec414886d15522c9c2438d60825b2dbc0ba8421083a14cc3c685b511020eb420f812d0fc2214c41e8ebb0f8a20bc43683a708f6215c22586611085214e3c685b5051638ec514889f10fa2ab44144843884210742998b6f098a04b44218470905f108420e8499105e21f429984c509a211ac421c0b90fc120be22988810cea03f443c47e788f61eb632a8724825b04b414e478d8842107c20e878d0cae19542a887ad01221f9c42e85a9085621b41da838b10ea108420e8533098a19e4229892b08e11f9e3c6855110ea195c2a787e68ffb341441447e7940222123d6c78d0aa221d449a878d0f5a220432a842107522174215886d0d022efa3e5c421083e11ea3d6c78d0c9e2da23c6c78d10ea1694392478d8e4a16a449a885c8e4b107c211858a8c1f2dbc64884cd188116463f387dc8af3064c5b7801906de23342bc86bb0d7214e46488ae30d220fe478287528af3064c00c8b6f196e02bc61384cd1e0109d65768f3484e3047468d4191885e133429c414989e62f82030cd3f0d8a18046a7403b80c2024401d87bf109609c442488390f4620f461383dd0fb613cc3c680a3015e15e414d81cb0e4a208c55f869904a2052418e87f5039e21146198191184209d20c8c19110721e8c2548a13022a0e64171883b044208942198d6e84eb19d459e8d4b0c1e34d20a4c061012200ec3df884b0af20a6c3c680a304e2212441e87a310720f743ed84f30cea24a442281cf0fea1ff43518b87167e010c2c8814b029209d450c472580c2024401d87bf109615e414d8271109220f43d1883907ba1f6c27986750e4915e63c680a304e200ec424809100c220f43df884b0f4620e41ee87db09e6195c1488299104637c43528c2f10ee21142f18b831aba15e23c6c271007621240488061107a1efc42587a310720f743ed84f30cea0a74151829110461c9635283090e4a30bc3fa81cf10890f766138aeb14d202b40c3829d01ca0a8c329800d07ba2784280899900ee34c43c643dd96f632a201dc0910076064c00c8b6f07ba1eb43f7885b015a32da3d6c3dd012200ec0c98b6f1b6a23341b78c2704961eb43ee8dd115d602b423a80e500ea348a3d6c091007623341948271032600645b783dd0f5a19d43e38cf30fb201943ea8e3d0e4a2bec40a4065832601923d6c7ed10b233ca1eec0910076064c13883dd114221643d680659b6a23341b7824b00c91eb613883dd012200ec0c988a10f8e155641a8923100d0f7601d809103260f7433a84f30aaa202418e87fd0c161a843518cf506de099c2c8455580760f74279867510b602440c98b6f00322bdc1b4883706521a9418486c918ee17e469543dd812200ec0c987c70cea0f742aa8db5119a0dbc194824b00ca374441284530d121a941848c7710f636aa2aac4f30cea024401d81930f8e15521eec4f30cea024401d81930f8e049c13883dd0aab155418e8de68b23010c18e88d08aab0244791803a87bb064c5b780191b6a23341b7824b04d637240a3872f0ed201941c2838907aa0f7459584d70b221b3c29a406583260dbc1358b6f003232dc0578c328077024413880610f821f443cc87c50fa6019433a885f0f7a1a9401d87b709e60c2439286c9185e1ee42f18cd10f9900ee03080910f821e643e287d310be1ef413887d10cea01940c68a6b19122ddc52c8db50076092c26284cf0e4a1ee4135890b0dea303c30d855507ca2ecc0e68db884e3018413887ad0f961f4c41787b90f8a1e643e0809110be2c8a417c7c50f321f04048882f15760dbc26384cd0a5e065454f8c5b185520be3e287990f82024440ccabb098e13346da8b0a8f9702443d6819306de233412582710f960e1c1c483d507ba0f7c42d8f3f1ba22aec19989dd104a114c26286890fce09ac636822b172a0a8c33c80a30386351a3f3c9230fed) (ReplayFast.packedGroup 6 0x1d5e01d8db6832f00ec0cb475380763402394c03b1a3d1c4e01d8cd28e1300ec60a46f580763262379c03b18851bae01d8c32807300ec01c46bf80762f2a2cbc03b1785066601d81988b2b00ec5ab45938076242a25fc03b0ea5122e01d875887c700ec1f1448780761baa23dc03b0de5108e01d876a884300ec3ae441f80761c4a0a3c03b028d016e01d805a883b00ec38443fb80761d5a1edc03b0de90f4e01d8728878700ec50f43c1807623a21cbc43b0a9904b635086a31a9619ac2dd860318f1016609380be80af286c2a1404f8b5a079451d8a4506e207da01dc03b00ae21d402c85608077013c409878d025a21742d9803b10fa10842118cc913e62202027c39700ae21d402783c10b4616ac2d2885d07862e5c33e804f007621f426284d10fc202f4652846d112a20f21e1c66908aa232c74743c18cfa0e5c1c5805710ea00ec43e804f0842108c20f841d00b233241da85331102217426284d10c5216cc4ca87e10b2e0f0405e886d08da112c3e5439787861e34409867d072d0f0e1e987431101015e01d887d0842108c02b8cc91101015e02b8813025a21743c688470396156433c8421083e0f0c262888310da11ec460844b0ff90f0e5cb804e80af19e402b8397807621f40278421083e107429984c509a21f8405e84710896114c23d886c80af107c20e838b073221741e98881076a0e6442e86790b52015c1d388ac80af114c55c85591125013e01d839710ea013c02b8813025a1e3442e8441078622243e243c385021fec01d887d128614744af888080af013c1cb88750076015c2d185ab0b4a217422083c30c46192c4a1851d0f890f0e1ed8441093e19f402783fb0c96250c13d851707863a3c1e843fb87b6110424f867d009e1654315859307860f4474784bf097a19c21e1c49f009e00b41e1806907f6059c1f884e50a990f6e220849f009e2a341e483950b3618ac31180690a2e0fc210cc441093e144c1d288cf1d1e0f2202bc04f0076015c28c87c480af013c1cb8875007621b402b849f0906122c42e405790da0e5c43a805710ba016410c4057809e0e5c43a844107a6220428e8057128622221cbc04f072e0f6c42e43978cf2127c1cc85b913f60fec1f884e5123e0e5a1fdc4b9097a11a21edc5bb07b604b4163881287b704b440981e5075a330405d8ccc809f121c3d6804f0cf20f6c42e812d10260fec35f83f108aa13642a3854308da03d42dd8f110c7e37ca35fc03b0d7e1f12392c1e5127d1afe3418ba487f70f6c42e8487009e19e43d683d311021afc1f88ba50cfe1a041fd46bf8d52115426c854708da023c26180bb017a0a940b08121037601a410b879687b7013c33c84870f5a11041cc85b90a8627ec1ecc4d907e10f4e01d8eb0809f013c43a80598b4a015e2a88724809f00ec24387ad009e16cc2208543012213641f88ac50c46023437187c4809f217443a8487025a204c33e803b0f5a0f6c1ec83d300b2015c02786bf1d721a1409884d907e22e943e2ceb111011eb621d84e50a851afe24385ab04310d3e223834e843304b4409867d0076108420f841d08f63ac41da844b04322202243c03b092a127c436885d074e121c43a848b89163ac45548880891716ac35f44878f5a283a10cc38b08d2139426c8ab907e107161d28aee811f151c047854280771f1427387c50fce122c28988b500761e34409867708a630441c581c510ba16a424341c5843220140e2448b8f8a22d444287e700761e3440986770a8e150c04784410752122c0b18453133a11b405d81ba916b1f1424a87e6905313ac44747c580761e3440987c5123a20f23e2c03b0f1a204c33b8b6f1d7606343e247e780761e3440983db07b20f4c02c8057009e1f9c2d185a90b4a21745ca83990c063d3a3f3c86d0d7e00ea3e2c7c512621f823d6c5a90d7f108420f87e68cab110432643fb8b5221b421087ad085500ee01d885d025a204c41488810d3e19fc31486dd12520f6c027805900ae0f4c1ec831b17460c3c41e83fb0a3206345b743fb8076217409688131052220434f867f0c521b7445a83fb0f8a19dc4b988750b5602ec35f844b0caa251c1c585730bc61b04688852309cd251e509846f0a46128235fc7cb10d90fee01d885d025a204c49480d31052220433f869f0c520fec5c286dd0d7e18242fc83f108aa147c28a84a712dd24a641488810d3e00ec42e812d102619dc69f86c30d8a137c6b5482996d2194434c882907b60f641e9805900ae013c210841f08f63ae4342845313f924063628e290d8d234657281a5037222ee147889f959e0de201dc89f0076204a44fc6870b662ec4436889f110a20f433b88951176259c3e248bb8842107c75d84e71c2611b244fcbb110da19dc442883d0842107c05d87c50ac23aec4028e130ce12256251849f1d761f12442c421110a107401d88130cee0c3c44a86c5098a14ca44ac421083a1a8435183f11d9614ca442c03b10260c3c33b8885112a1a8c1f884eb17f922563628d3f111f136c1f848858076204c18786770d42349a43dc80510f3139c3624871894a06dc2a642518d3209420acc69902b1215e00e8c648df30f9c73242d785ae1be23bdc3450ef5086624f821883670b5c0d94843859626a2402c49f1085152e02f8f0c8a5716ec50e41c18a56070227bc52b09ed129e29584a68893)) (q (ReplayFast.packedGroup 6 0x39c20642a1852215441d08a370b160954595872f0e821e2c310869b040a0b742968157067506de55e888c836719041d48c8d01fe168c0d081cb03661eac42881d9102e075c0ed87ff110e257c2a8888b0ace35b441687e505221a640db8251171e0a844a78b2d19ee02a41c685e70f0e1bc40c583da836f12840db41b3859e2f9c25081b3017206de0db81a103d60b3c0eb8b5d159e111c587cb0f0a992f9e39c86409697095431042b7974e2d2c60341b3836e128408440ff8342076c0ec8811034207ac1678865157a21ac0d9865d0cd22f9c07f840d056e03c41bf4be78396028c0eb87f912be21a42b389db104d06ce3208abd10d60ea464688610342072c1678cb1104e0a4415d8329159e2f9c64e81b297cf2d3c25040ff859e25046c780fe86870b3c0158342878f16ec40d42d78c9e16320d0c1a110860b3c1e38be68343068416b4bef874216a45d34beb8972148a5f3c2cf03ea0b5c5efc02b1c8d2f6e5bd83c294671ae42d584cd0d6e179451989ad0de5289624a84530d0228925e7c2a31797316c0e687fa979306d40d18068978719a416786bd07422a6a449c6f503a6224a3a9ca290de22edc3a94bc1843e0c7a5dfc67510f12ee656586e08af715ec3604bb784d609a41ed4893912626ba5d6c5290a912ea624f84410a992e8e1f3843b0a9205cc2944ba189ce11aa57fc4a515fd2e76220864297372e6c17b8ba897372edc4114b6396c614d25cbc5c30c3d2e56181830f10452e2601784a3021101c605d891d0f7d01b603680710a6d2d8e03d853296bb06dc1bf4a878a0203ea536c4c519b2139a457c67d115d0386165828b151a0de2039c0df00e60382519cbf70bca0a6c6428c13119d28860e785ed1cbd22ae16588aa80c303f403086c29387013c41049bd809e208427989bd1a6633bc5f083091012226c20b8836937b260441b89c301fa2d744108be1137a226a4e1c4e31b9926f620b88c11012072c18e8a77146635c20ffc6b103fd26be35b86530c9e1a3c348829d0ae61aec05483fd0e1215b20ffc8a110b61ed4636880903fe25fe37a88938bd617946228c89054d07fe45087b5112607fc43548938b561adc329864f0d1e1a4414e857301521c220ffc8a1043e202442d87b503fe1f4c056829d15ea194c44d88930d6d07fe40482810b7e216c3da802f059e07fc4bf81cb0dea226a479c02f11d91c9601589e68d7b1a1c6de88f28cf719e43448d588bb71a3c35b85c58b8a170c57d404f83b20b1c4b387d3009e19f452780a3017a1fbc0c288f704ce2d8c0fa45d7814606141638a4d0652299c15c404f9096329442582c70bae228402785d994da197c0ec8a208baf2474425404f90961fbc41b8a83058e0a2c4be85d7111a1a2402782ab0372111c1bf864d0c9216d42c485d90bb619f45f742ab8d12270a027c2ab058e259c02784470c7a33845e4404f85560a2c16389670d7a19ec2dd8725009e3384319864a8d7b1a2435882c7137a12540ec82bb06e615342728f3d0c2d175e41b8a8305560a2c23a81d9058e259c484866703ea0724018805f088e08742eb8a8685570a2c35882c70b7e189c22086550c9617442c4863306f2018c70f82bb0d7a0aa41558669135e185a5c2c4e90fdd24c60ec893096df16fc22083d096d3332c4f34b578bde179c3fd4b518b6a232a5a5c2551a5d2576349895c968f108c6f24b3f802a004c1514b278cea2c6627386c096170a4416e836706d223044698c27048e00d400886f095fb1b7c2238aca95f716a45fa4af78c4a2e9428e8ec095df2bb42bc4757997a1bc43ab48b58b4a22d2572c1af00d12b8e2718b5c91930b1c4644ac98d1a1ae454084c5088e2e242a44ac386820bba560c51504292ae633d81e51242231a0d4c28d0351273e2df89ce8c63096c12c8e150c612ad62df828b15892a9e0e8838f0aed2a3656781b91085044608781110ff50dee1bc837b034a0a3a53fc62b0c520d7a51cc1e1058e16d466a4a29865a2f6a513c35d0a3a1b82512c5190911288e31489ea929715d4596854f1295287e1948a44943b06940dc806894370ca44664a198a26150a4f9c12d141127c62f68b2c879f11041e749ed888e192226ec1b109ba152232ac5bf0ca9276634085190dc1274e28e86db137f250c325427385f209cc1bc81b9068126b6773856b0526196c04d829c935310042e184be828b1abc08e8144933b040c0658528933319e449f8d5a932b115426c88a492e70e6444189fb128f139426c8cf48433114c34283a515de16cc10c42158cfe08520e2c68508a60712498c30f14fd24a61c8891f8e960fea485c69f142123a6133899706ce14745d648db8ac204920ccc51507e101ce039819884eb017c3198648807700ec13a48cf80763bd21eec03b07b9206601d8818854f00ec15348b980762b02001c03b000522d601d8bea912b00ec73b489380762ad2442c03b19e5220601d8afc90fb00ec61a48758076236a436c03b15ed155e01d855690bf00ec65b485d80763cda423c03b1b5120f601d8f26821b00ec08642238076088a409c03b1d0d1ff601d8e6e8ff700ec45c47e7807632d23f0c03b1ce51f2e01d8e668f8b00ec6154797807637e201ac03b0069100e01d8402822f00ec08b478d80762c2a3c2c03b0f091dae01d8dd2837b00ec0de475d807626b23acc03b10bd) (q (ReplayFast.packedGroup 6 0x3a0433e898b06452816220849f140a0eac7044aa592ce1fc24dcc55f137129e6341880892df137c351845512dd27fe26f89fe9487139c4b749d381e21ee24c9c1ab094213a42a3496987a2125c1d54955943a0dfa0d4c1a9159d254e05f846c88370be4658841b12a9245e2dd84470c9619342e8858891e70b2c15c8f1906fd1d5e1bf837903620c922d3c0d1128105a60b484c28a97139c2a443cf8a2e152219dc2cb06922b3c1478aa484c7284c794425b8b7e0f3a12cc28112a508f628a84db0a9107f625084e708d606d61c5894e820f152c0e040ff88821512075c33b059e06d405c823d020e032c0738c0b01d6111c250828d161d03ae08380cb036a03b423a806901fe1a1c2b080eb04c6168207fc33b0eae206c11e82cf036a041c0658c0b0fe202e46ba882100d2257c40f84e70cea028c25080f103fa2c6c47d831f04b607d40e580ff071611a433686c483fb0cec3ab881b047a0b3c08380cb18161fc46ba882100d2257c40f84e70942199c53c838b1d4e07d412c81c8820f08f40da80b9067612843ab881b01e20b3c0fe8107057e35d40d18665104201a460589910fe2257c18f8bbf103d08f60da87571036203c07682cf004200bc01580e9102235d437788210aa2169c1d08bab0a0e2d342c583b90c3a186c1c68b2b042f1ccc21041b58676128416781b50056085c03480cb0346040a10bc1b5005e0cec2508757042e23cc031899703ae082c0e4823d1775085e01784a1059e06ac274810308d638dc1ce8143042e0f9c51848f38fe206d448b88210eae206c19d88f3125f257c40f4917859e31f2479c02f094203c433a84e7166e11ac10b839d063e103c36441b5867612843ab881b01e20b3c64a8109035606d40348c0b1aea1fc4410895f103e19d42738b3708da19a458d831f0d8923ae2118c4e879f00bc25283ce8eaf15941e381a086770cec320c5bb03410cee19d80cb0eae01a407980ed0c822084280833b01820b3c23e86510daa0ca4475475781da1904410833b01960b3c3ab8b5510160d44475cb2918ba25a23abc0ed08ea0b3c3ab802f074e204462e892e8eaf0b3c6f146419aea03cc2df80ed0b461b3440d833b019603043cf8475059e204447589430742301c24085031aea01ac01582b703ea170c60b433b859e0cec15c44598cae193c16f4247848e0b6e16d865305c10cee076845906a20d6c19d445981da0b3c15f86ef0d06208422c835300d200ac2a5810709463174408445981da0cee4108b55101507f601581b5020d0226521808881db375c044c2cf0112116465981cb03b203b4416417f8cfa293a079c02b059e07f2076c8c1102d0226078884110a21eac16780d3111a03b44b3881701e6221c66b882d0676032c0ed855d191e01a42dd808881e703b43f280b901e605fc2d585a511e621820bfc0f301da1f940788841111a034c05c8967102e21443d58cd7105a248c3ff81cf18da30c4445859f0bc6081a079c0ed0fca03c4420888d12ce205c42887ab09421d6441680f312461ffa079cc6d1302222a076c0ed12ce205a076c0f11082223416780ed110e24e41d38a0f02fe12840948a59105a099c19d80f31bb503b60788841111a21443d580ed09422f340c6812911160dbc416867516ee36d4198811704d638ac3ff40ed8c82028c07688d31059190607888410c8205fc476464181e2210401783a702fe159e2da892e81db0cec06582cf017602e407680e9102e1f9465989e701e205fc420433b81e22104167899313220ae41a980690056152c08384a11bda1f941678dfa82ff223419d80cb025220b442887ab059e09fc3ff856706de0da4133826b04d20ccc08b817f110d159e0ba856701460a741518653052607343ab4567859e042410b8d8682531f1c0db812911a5085e1678b1b042e199c32e86690392076c728433b859e0ae4194836902ea041c081802b0146234c19d882c881b0e8458b847f0cb2113c14e80b1174e301c1a1c25510ad0cee4c88c5285bb28dc37442038b76274a0dbc699065e2de207cc7a701e220ec07c8919036e2044101845910d60b740f4833b10d107a60e781e885bb03c441d884d0f4e31b43fc828104fe2c7441382dd10d50cee33a884d0f4e1fe4715882705bb0a4419782a19182239c4694203836e204407c891903961e9c0eb87f903d3213c596894f00260ffc2b68293053506de0ec80f9036e02ec0f441ef8d0637520f4c2cf056619746ea41b7859e07bc60e40f9859e03e44b2881081f30b3c0d988d7036e068443281e90ff20a040eb80f883fb0a340fe41b7859e06dc10180cb034612840814203836e0b3c4a181f70396068443281d71aea1fe4435895f129e1284434838b174106de16781a1036e250c03481f703fa072c46088271636264432e866901e610320dbc0f1107606cc0d08865059e06dc0f48cdb0ff107a63d381cf109e28f414d8b2d167e02646fb41b784ce0a0452c87f90fbe105c6368367104e21a419482028367168c2d485a510ca068616781db164a28b412c89430502032c66582b90cba0d4c49f821c81e30b3c0788343034207a40778bde81e3245c2df80f081ff253c78b89db103503c607f81b30c820ea464681b70b4606841b081d703b6076455e88091136208407882a1106d03c60d081db03d60b3c19f8cb105720dfc32e866901e2) (ReplayFast.packedGroup 6 0x2ea20e3c3ff07f20ef20a0c5e30a4103ce0a080f282db0d3450e854881e7015413e8d07051e03cc40382491006352c302843d02da14843f9416d8d0601541a586e109f21184302816d1d3634143fc844b08a610ac3ff416d80aa05b4341834b038e1b82290c8c111a6256c0e580a3098a32fa21ec6ab13821fca124c055049225841e2c66b0e8509f6353896a84931544079880707e609f4355824884fb01542a880f3100e1a0c1a58cad129a186413e428f81e6201c02a86830696197c33c8461195a253440186190c4a1544683827d851e1f5413e8c2d13a509f623089d9143a139413e428f87e611842a8880702da092612487f284fb2ea43ff8afb0ff1092634982910fee1e7414e86b70bca196c04d88c112b612b4153414180aa1a0c1a586a90dc21184656894d0a3e148413e86190ffe0a3c0a082490cf2200c2a88afb127a1fe2124c1410d0601541a586a90dc2145428f80f3100e14841478cad1606115412487f305222a0c34988d30faa30e40518b09078a2cd425342498d060d2c370816d038e34120a0c0f3100e11542f18f29116619e477887f281e701541a586cd0d3e24542b4894d0c3218940a088030b4a15440798d110a3e14842f187ff15f630c43fc82cb087903ce33a8a611a0e020627786c080ab02043fa85d701e61ee42be880304921fe443c880700aa202435583550d061fdc3ce8c271e5a1e2c57685ab10fa35844c98a2f155218a46cb83a6945f15442c6894904a60d9a43ec92b0c4101563fb879d184e3cb43c587730e762bb42d588930d1a277455d887d0bd6135425584ad0da234c454f861f006a1654215836f192601d402a487981e61ee42eb857d10061fd443c8080933b125460842498bae092440380f301021fd43dc857d100621e643c89810fee1f5405681851912293415180df01ca2dec1b781d313c201d42cb487990f2092c52689810fa921e633a86a506de06140c98e3d10f109262be880301e61ee404087f50bae1fdc3ce85bf184e3cb41248687132626741b38329066220243558460933b1fdc133824b119a1b2c22088891011264e39d80f30f721fd43ce803506de0da4137832900ea34f41614249984e3cb43c58aed075a16942a883cd03a61bb439682490b1a186449580350c420dbc4ee887d04ce178c22086469257095c126836684932cac12982488e9f1bb43a7872d07461a762c5869d0b1d1d66396869d84aa2caa2bec7f50bae020407987b90d3a1d6440385bb0cf227742f18937125619ac5b0857c926f16ec22a8baf117a352a495c08101e61a742eb879d0fee1fd43dc8759100e2aec33d87ff13ba10042f185bb0aca268446a866719da3a6c0e587f9186e17147a148d58cf2351a3acc7f70f3a260444287d48e4b309c42b469d901219e404085bb0aba076c68284551331050640486031a92344468340f38282200c2dd814110060b3c040869d0cce03cc7088dae8d3b0b3c4d5802b126d07ee16786870b5a28bc4d54141859e02040a087f903f61a1c2d988d483f705043fc802f01da11d416785d70b4a0eac25185bf03f50f3614d8c8518620a4c59f8df683f707ec1e681cb190505062eb80ed0b560b3c04087f70282195c1498cf7048e1a1c4d58ccb0e49091e51b834315f505062eb80ed0fee0a7414d8011039605042a88a3707422bec6f0834282830b3c04087f50d0e2ca44d583290056377c0fa40818bae1fcc14887f70f3a091c3dc80ed08ea0204403869d100624e43fc83a7141e0a741d0829b0022050234ec5d70eb21a743fc47598fe61a4c3fb879d146622e44bf86b68d3b1fcc16785d7052200bc251829d01463254460843d8396387a040c2470f72175c3f9829111820a74040801101da0b3c3fb879d100624e435e87f9074205066f086e881031fd42eb87b901021fcc51487f70f3a1d644048291053a028c0a087f9094610f20a0c5d70fea1fcc3dc80ed0102230451487f70f3a1d644048291053a004434e8141024e1c54388cde1074227d20a0c675052e0c7c0a0469d8bae1fcc148829d014610f616785d70fea1fcc3fb879d1aea31f4035802b021205d46c283690faa0cac08b40818bae1ee43f9829109ce1284040892b166d02062eb82970f7203b423a82cf010212845df831f0172264c0d587051339020625084e7059e2efc18f80b9132606ac5318109010235d2123c43d0bae1fcc3fa87f70f3a1c4408a8329065e2024341869f164e1b8428a8a60822b2db4148829d014e02bc5268b0b0d3a0da41b3818f0dd604541234711887a175c3f987f50fee1e740c9875906de20243418b6d06d20ca4195869f0f3a1e1459c80fa887b175c3f982910fee1e744038693163a1fe421e829b03960a7435c80a3098a0e4c388443d8ff21fcc3498291093e2c94401829d0d72028c21e4b258fee29a445c4711853a1ae438884cd098e3c7c2104b1d8fe61a4c4608291053a02b43fb879d014e02bc58e88b90dd12c763fb879d14661ba2587ce810fe12a9622986690cfa0b1c0ec82b3017624224c5c67d0d0619c42738bbf164e19f42ae8909054a39822ebc7f50fe22a944c585d682831a7c71c81410d852af627c850109ce127c220854294f316cc5d8498b858e1ee474083030fe6262c5268b7093170ca41978a790575175e3fa8aa50f721fc4740898b1d12175c78a498b8fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c1b7826b10f1082600985510b560eb4725803b06de0da4135820904362144219888d12be0cbc445882d13021a9425987e5110a205a219c329002610cc341845089670c0c5df44518dc21b7c28a862507e211443048b2688a3222c7758a5b102d10ce355869f105a2574445421b80260eb41d48a2504350ec624a88f084370ca400985ab075a0ec402788211442105c10d43b18652004c2d583ad12be0cbc10dc3a9092a086c41a868909ce19d447f82f50b95086e1d48495043619942cf88ff05eb028c533421b88a612542b28a430d1223c447f85130182037c05183b109ca13a45c5890d04360bd21d8c46b08da0e2c33e8a3d103d08261d48329041203b43e4836b0d1223c428c8a5b0fa61eec2ca81cf194d0dae24a87c8845b03b40ec87ba841303b43e040778bce17bc211403b8b562a9a01cc5510b56392c1ed872f083e1df42c98b2b146e163430d8510802700e45bb820904d200e40c685ab045a0e3c1c683830aa200ec1b58db502be055c29b83af169a162c0098b2d0bce108c3c488a6802708a45958857025e1cb404c809b0026108a01dc5ab0aa212d403b803a86d715442d58e4b041209a413583db0e5e2cac2a885ab1c9608241358269083e1df401c818d045a2d3451b858d075e0dac29b86cf0a21082652c8038813b108c39684b680770ebc2c540398b5600e4134855104ae0d9a01cc5510b5600e42c68c630b5608b42a880390b160ec41d7803b071e0e341c18e4b041212cc398872f0e6610cc32d86ed052602742288421096a06040ca83da896b1d6429c44518bce12d2219c43308a2108c04d809f0bce213c25acb2d039630fc38044b38b56154401c8b2b0b1908263b4820908461a3c34a84d70a7214cc0c0875d17f510ce25984ad0a65082625a84af0a6501b627e8c00807316ac116838d00760e3c2a88e4b00da0f841b58181032a064c03f8d2f00721cd427e86970daa0d8c19782090396073c380436b845a0da403bc5ab08660f842a88e4b0eea1cbc1b58d2f0d9e01da1b5c5ab0aa20daa3bac78b0b2a1882219ccd908661d66255853686d7057c03bc0770a6d01fe0c08195028d01b62d585511c9608b41c1838d0eb20dac30d803b00da1da426b807f03021dd429a407f99b2392c30d841f07b61df439785110a6601de1d7869c80db392c3968777120614440a3806d04d60654219807700fd240e0c0869d075e14dc3bac15f06d10dae211847b06d61e243ba826b0c42135c62585928eb3087c2b285ed12be2b8478f8b46807708b41c185510b560e8455087590bda00ec479c72f0d391d662d58551045a0e0c1c683a10b162a8451b838f0eb21da426b8cd910f30e842c582551c961a7442b8731089e016c23f853182ba10aa1b5c42308f610843c487750eba188426b836b19b21f12116c5510b5615dc2b981cb039e07442f385ef045a14c40c6819310f2108c38083a1154121e60c9818d0dfa368c1d0870181da1eec3db80bd02fd095e12b8dc28a6315442d585730aee13fe115836e896f094c59544258d3a368c3808730845b17b42f185ab0aa20e141c188590aee0ed40e7822b101e19dc11684c50a6225b474b836b009e0cbc412422d8b5615441c18577039e203c0e585ed10b208b421287dc845b16ac66c85e70aa2392c0c685390a6a08b41c283831c0e2d342bb825504560dac0af86cf1a5d08b62f785e70aa216ac72584ff075e15dc0e8822d026604dc25b809716ad13fe2a88e4b169a162c12a8b450c4234bc3c484ff0845148e31285231749217642e86b70de2194c43bc1cd053520260cf8ae490073cc423847f79aee11222d0c5610d0e1682103c055040e1fdc18a883b062a19d4279831b101a0c24411897b10061b04184831510460c6c406867509e62024251892d170520263df84171be221140e58392900f03c43e147f78fee3d2448248038cea19b435086a31d1e11c23fbc4f317f9103e3508b32840f01541038315063620341848823052213cc4f988dd1089081e1d68207081e1fda3ffc4710fe611aa3fbc67509e6261c05e87f6881f081c1d6840f0fed1fe650983f08fef19d427980f30d8e3ce44c2440f80aa103c4bd89050feb1a940968830881f028c27981cf0b5634ec2f186c6840f015478e880d081e028c3fa88450b56073c20b88230d4a081c2f18d3a8feb13cc079440f89e61fd44828b87081e1b1a3fac67509e6284c238866d170621da3f9c453094d1fc622085c9110616e456247d5924a1ee62df86448f3b1a344ee85e50bd60a6c55d89ad0ad626941fd45cb88a6125423645c9893e2652009c5cb0b91003e1c88013001e03923a1c08d01211ad605d82d5171118be03e87ca8baf18bc373457d8d2628ca2b4ca850d6a17ac21045458d2619e447785208a471b7c0b9852288c318a42da86e3120614641d3443d8d1e1a441fd428f89f21512079c12d185d015602a8361124a015407987f11d020c3c40382f70fe632943ea8a83051e03c4162834d92aa017c031894105560342150cc7d12a90a3e02a80f30fe232943ea834b067e2b3c40487f3051e0ca434c86d509f20c3c1b988070d722a0c262834c851f2c3c079c0f3051e202402a833f0fe60ca415043ff8b6a192a1a6c4470a910a8614887f70f3a0a8219dc5b306750a3e02a836101e22494479805505962c02124c1b109d2) (ReplayFast.packedGroup 6 0x9f62df87c31052189434f86830e62002436f42238a32276424d874284130dbc13389d28407169400981f3839e0f320f6c7cd01271954043c0410f8500261a58355159601043e680870fa21a7c77786030ce61b0c46487bd0f760c7c148800919160a6a043c34b0f7e0d543de8acb065201043e68087088e280c34986b9098a080c2a4408786aa1ef4349834b0f7e2b2c03583290f322a043db898d0f760a44111404180820d5404987bc808301043e88087078a09f43df801300aa182c34f86830dc21b7c30c862514de0e843e4851f037f24341f8409380821f4404383c504fa1efc00980550c161a7c3cc87c1159601ac39b87b7116a38d2020c0870f321f0402083550125010604383c50f321f0410485e30bda015402080938f7a2a0c3db898d0afa1eea020c0870d060f143558cc70dc21864316862514de0e8415d82c30f92033c718851f132e0fc421f828700820b2c0f981ed01262cc40df42098d0616a42a885730aea072c45987bd0d56331c370861909f229bc1d7853309a239ac6348ad70f7507be3db898d0f75021e34183c504121f44043877d0d561ef45568683078a021c3be86a70d520fc421d868b04121f4435c86b70bda015436c84c50a861b8c30c8a6f07420daa043c2090fa20d543de86930d6e178c3ae87bb1596111c1ae86b90d6e13142f680551d821b6c0f08549058e021c0f7477d8dbe276430c87470f911d7610487d1078a16a43cc87c118da015444987b711722c8a104c69f164e09f43df869f078a1a0c30585f90c1201541f8851509b61b7430c86370a9205d41048747874229ba13ec69f078a1a0c1a5891504fa253430c874707e2147c58187c91dde0e8453787cc8e8f182448647218c322bea1e2c3c50d0600f43de87210fa21a4c4778bd68e430eb439083a715511c863148d8b1dae2902286cae700a9120628c821488e719f409240678f321f0400a84730fa219d424087bd065e098c3dd850d00ce1c843db84f3017a2d3c1b487c902ea114c4cd8e6902951c8624087bd065e2ddc00a40678a1a1f043cc84810f7a098c3dd84730fa219d44c980670ab6297a286c7c10f3212043de82630f7611cc3e880150d9a0c6c28687b6890311cc3e88675002a1b344c087b716ee0ca4240850d938226543e644818d4a3cac3618af314bd11ce34680150f321f045408c470d7227743db817900aa11cc240850d06d112061b1852f0da911ce266836706de065429787c50b8633220bcc1890d1a206444a875d06dd005600a87d108e6015434687990f8206240bc87b7090214361978b228903100c36a41898d1a32f419886ca82f31f043cc80150fa211cc34686b9099627740bc8369065e06244bf80550f7637fc33e8a4a8313277420085e300aa1a343e087cd097e26a457a89050e8e120436883a90f920dac60f4179802a1f4434686b90996277420085e308e601543cc87c102f2062420f85930efa17942e187cd0da21434240caf50e8e176c3e14473802a1f444ee85f10bc6257c3e68c5b0d1a1ae426287990f8224dc2dd84730f7616f43e18989092a0dac1d38a0f00060e8454f842b090234b4199809f018e1c843fe49898cf211a42368c3901460a4c15181cb039a24fc73c87fa8b7b127c4524473858e07942de8e74802b00544c48609002a1a943de832f0d161b4c30c86d509f22624273843b0c9215241338ad284c704a466b401589ce005450487cc802b19d459385f90c120fc422a89a70b4a15442b286750f822c9c5df85e30bf2182c3048b2d0ae601541f880150716334413189ff0f7602f4152849f06d611cc3db87c30f7a3c2c1978e0d10f11846308805494c31a241d84a4388a624d41d349c193821f4a4e9c4c51bd527060c687990f820dbc6da836906620cbc3de8303060e1eec02a826b022d26560c686030b7627cc1b784c504ce33ec3264993825a373a303c60700a902160428054856319f41578f31056125ae27386c88f9711043e5490d8cea13bc4b649058b762f1a481c3bb18d60ed217cc28505f20df245bc8b715d227ca438c44110e1215e20983f083c7078c02a476b8a06383a213c36704d6316c3b5841f188a1ff42138420851f05d414747cb979202423bbc81b0b5620421dfc67509ce3044340851911e20efc2a14769965e0bc23b3cd3116c6051a3b0c28500a91b6628e86d88e63189457e87308ebf17e46e2475989de2a3a39ac2f900a91cc62fd8af68e03360402a4695862601522cfcb7506261f5c20b80548a6329a46df451184f20b2c4f280f1009e1f4c41b8821137a142653487ee88a302b4427438f908a226458687e880f700941dd807b01c500ee2a8803b074216ac4ea8a370b5615441d0858b04aa392c34e88790e620e1c58b853100b5009e2a885ab004e074411585730aa216ac2288a36804f167c288838f071a0e0c13483a10aa216ac725858b165a0eec2f38695004e1bf4248887d1a5e1e2428480768dfb0e842158481089a03142c946958bce0e341c186fd0dfe01dc578844d0855167e2a885ab0aed1446009838d086e1d7c3b38761070609a41d085510b56392c2c58b2d0f96179c03b86210a121a5c19986d489671544104803b146e16ac1b7826b096608ac0118878896716ac1b7826b041228dc2a8803b129e11461c1887888673d24593421b841216ac2a8803b146e)) (q (ReplayFast.packedGroup 6 0x2b43f789bd0e1622823a7c24b01ca2dec01287848e1722e477445dd83620c440a54271849221ac2d58565092a09c40e581cf0e9e1774140884b0b6a08c42a888a111e202b44d987ef071638dc188870b0ae523c646989af106e1fbc17d80e084e3321413882a28bbb1254124886b0aca072c0e782810e9e212c4b9843b11e233d42c7891b0bba08ec39a83110a621fba478c49509b2144c09885470cba287447883a9112125ce24a864d0b1e14cc4a38a1919e91d3e42d87b5184e3b9c39d81cf0b560dbc1b4824b04de01f403a83bd01ca09c61c589b28493216c3da83ad0b5e226c2df824908ea08642d28551184e0f340e9874e849316bc44d849f12e6136412488a11a22126c2f181cf12e909264b984d90b5e226c24f885b1396028c0568b370fde092442588b906d231b4138883693970a8c07281cb039e008414081f892e725cc2d7889b093e11041d583c907163a3c4a781cf1383163c4ddc2810ca925ce4b98e8f0c4616824b9c5af1136127c4b989b30546073c299858f19e926ce05180ad170a11aa4b9c49f088216bc44d89730c46190a4b9c29701a6251c67a846b0832028c05f82a3039e010a2d7c49f088219e42dc83991c1217244b989fb19ea0eac30285ae935f226c298884f059609ca4b9c67912e520ae6138f2d0e2511a6234839d07ce10ec3d68bf90a990d061a081b910551c4e3898d21087909c61948270837f1b3468881be8b8f01a428e8bb88a5b171c296409b81361c324d3c88b0d1a22324cfc84b01e21f4a38ac5a50aa21c524cdc1d30aa216947258293138a1bb439d878b0e5a224e25b871586ce0da44a48079190112de45384b70b1902662d28aed0aa2392c636894f05460a6c1c18b3f01322714449878b0e2a21f451787250b19265e2dd893e932b0bfc1858822932717ec63749058bf60fc2038c6a10e79015603880548e63241402a42f985f2015210fc73100a9081e10f82068eaf087c3ab441b883601524c6c9cb00a9096612c805492ff3b0402a497d9aa20152139c27300a922be457805480c3018402a497794720152474c8e900a9253651180549263337c02a412382460152138c27100a91cde39b805487db0fb402a492392fa0152118c23100a9241e48380548e7b1cf402a48e591ca0152221c44300a924564f58054921b087c79445cd8b9a0152470c21f18ad084e109805491b3347402a48c99bde0152462c97700a9230e5f480549153292c02a48959c56015240cce2f00a917fe2ff80548a5714ac02a47a995ea01523beca7700a91dc63d480548ecb35a402a41dd83ba01523aecc0b00a9184e30980548e8722a402a47059a32015211cc23900a91b9649180548db326ec02a466594a2015231dcbb500a918c65ea80548c2f29ec02a461591c2015213bc27700a918365a4805484ff09fc02a460b843e2972300c77100a900fe01f8054841f083c02a420b8416015211ac23500a9012610f80488bf7180402a45c3843e185a108c21100a90c7618e8054808f087c023421d843e087211fc23f00a9010e02180548b7b185402a423b84760152121c24300a90c8e10f8322864b087c192458f8bf60152299c60d00a9126e3058054846f08dc02a4307860e015217fc2ff00a9075e0eb805485030a0402a41e183c20152141c28300a90c461888054860b0c1402a4317862e0152185c30b00a90c9e10f83268643087c190444586aa28fa21fc3d3135d10a62f884158de210f21e2c3991576277426285e3175e16f21d7c42900a9084e2b1821286f31a4c45986b90bd217c411384b109150dae148829b11a622040e688c28677125428c854681430a5408780a5089e0282106c20d00a90c7e1c283890b1d0c4e3498c450d6e1ae42e184d3168d0ba605d85ca859311042dc864c8347110425284e701762ea42a18705034614a2143c8871132267c3f4428591b214da13ec4e5171507b620f8764821b199400440938d060022038c61506260a1420a8b488083019c3df400980121efc13c87bd00820c3c18987bb00aa01c420b87cc80e3002417487be808300243df807100821eea038c0711261010600487bf059627943e982790f7a1e643e0829105162f141bc87b706522b3c035829d01620434473829a8013019c3e980090f7a0d5434f86df0c4a01043e68a5f13e5010603387d306aa1b8402087c31ac205c44a18cab0b7e11140e582c8801300243dd806701261edc27988c114ee2f843728054812700243dd829100ce1f4c34f80150f321f040c68369053a0ca405880a90ea6015430586df1a22243476240098cee0b1c462867700ce1f4c4d982a9058e0aec1ae81dd1d5600243e140878a26151a00ac0870fa600543df84e701261eec5a4805513e61f340f682fd04bf105c3de41a983520cea0f6c0870fa6005407087be812728441878e52810f1a7c0498087105217e43128a070c8a35e429d863100d20d743714087810e18242fc83f10a2a07b42a1869f14121f34020849f0f8507b630485f907e2145434f86371161021e34f8a090f9a07b4220808683db1a7c049896d0cba19344a1851d0dc202342a440938d3e09f404985f90c4a25b4330865d0bc22e9436f825f0a3a01a44a189ec81271a0c34f827d1412024c36e863b0c6a07b2049c69f04fa28243e685150a3a0fc430482870c76024a143c43b1db9) (ReplayFast.packedGroup 6 0xa644a783cd071610ac23584950fc911163eb87ed0cea1f6c3ee879b093622543ec82630fde344407e896d164e1a0c6af8af90a460ca46eb844506d1031e05188d30fb202240d487ec81131f6c0a887e902de15442d287dd0f360a741518aed0ca6196414981d31dce1bb44cd873b0de61c6c39687150d3a0ca4199839f0d7a1edc063808904b615e235ec16f02a21fa43ed87dd05460a74576899b0f360a4c773873b0e2a16540c4863b806a3aca30fc9dd0d1a1b4c54f84ab135118562628ab31abd15e66e3847e89ef05f43c2415182a2078c33c83278c0e16ec4d841518fb605443eb832709ee028c05d87b70326039401082c70b76249a27bc15117ca1f5a193c5090fda05443eb816f064e088e3f783e909ee28941d4844104461fc227bcc5b0fba1f9450287df1b8e16a422e86b90d76194434885f105da05760ae847e88bb34b424583f71ac50fa6335868b0d521a9c35b8d4b0bc6077c3bf43278fb614243f681510fae19e40b787dd15761f8426284ab095a2a7c19787d905da125472b867a85db1f9450281a188561f7a0a8c15103420bb426283e9064e357a1f4c7db02de1f743cd8c5b188e1ae44e386bb0c9e0a6c2f8822b08460d9c1b7825700fd0c9e2dd867902de0fa41f7855b132e27ec27b8853039611743ef88c105361f6432c8df51a0a1a243f787e50a0210aa176c7dd0fb605444f987ed18b615e430a41a182de16a449a87de82a30a5c28483270fb61f743cd81a102a20d9c19486151e0a063c01a859506560bb230ac6410f6d065e0cb85af9e0a0f6a0d0c2970a120c9c3ed87dd0f360da41b785af0b762edc78281a10f6d16be194832d06660bb63ec87ef0d060bb20a8c7db0a121fb40b787dd0f360d8c213817d02a205543db8dd7126a2a8a213c269176e3c14213450989ce27ca233c607118d098e26e826282df15843ed816f0fae1f743cd85b508ce1fbc343859d16a2225c30c850908ea0e9c2d781d7120e16dc3ec84dd0f6d16be2d786530d1a23743f68d5f13e61fa22d7c7dd17661b4455e85070fc21fb2284c5b50fb605bc3eb88970c321a1c23387ef0fba1e6c3f280ed08a61edc26e87d9120e27f43f681790fc22aec34684ab0da1137634c832f161505be163816e80b71a340c48abb06661f1402d84ab0f1e187c368444583261eda0b7c67d114605bc18187ed12ee11143f786bd12be1fa20b7c5b50d0e28fc545816f14fe2a4a136c45304d90be634d8792856f1a0c513415d82ba23aa130c33f08350926282824909fa1bb43b3424987f6271428284230f0e1d9a0d4c6751129011e15b889b008e06a40c387ef0326212c12488a102ea216c3da804f104209841b5883705f6210a130c7a904c10ade02381a9030e1fbc12488a110b61ed40278821184e31b438986e51dce230441b41a9856e226c12488a1008e013c41081a9109606143f7885b117220dc63686e483530a2c12488a1009e208415b889b008e05d407082cb06fe06a419f886b106e28841888508856f034c2d782b710960a2c16585dd159e245c2d842b783b616ec02385af0cf20be412488a1132e244402788210cf20e2c6a582b70b9619ec05186af14690ade0be818f10d61ed444683a7141e16a41d085db0772036415b42f9938613a44a387ef015a19e415182a78396265a124c047137a1fbc0c2884b030e03840278821008e26f43f7818510960bf45348836808f011c4e141918186029406f4047808e09244508c2d0fde309c17c884b14e2311c42d87b504621b9441b88b312b6230426682a70bca226c3d4885b0f6a21ac0c8826118b61bc446742618b7619e4145852b03c60c4430387430736265c30a823b0892098432342f9808e09244508c2710b61ed41b788cd1056217c133889b015e16ec13887a90a56078c464839b11c61122138cc5b0de2183a124c04710b61ed44de87ef015a092442f884a849326f43f78a6904f220da118c85d18b61bc421486f282371cd40704047849208c444d827105f2212c31d883705220a7414585bb098219e406980a3015a1fbc27481b10b96046c0a1804700be017422385490c9a192c76c8edb0bee18cc4d044c188763bf208dc5bb0982046c2ae81db1331130633c84e90b9616ec0d8828b1e2611c438584c109ba111c0ed803103f11c2e2dd85291a9615242fb8447160e246a31dc2f9109608c444d824901a60cfc2eec28b0b760b2c670895485f309c4118889b0cf20924435885b0f6a0dbc436826b04d220dc1b48c930bba2dec17c87250146178c30186050bee22844a383f10d6e172c0e184550c9e269c78589a08bbb1ed41e142f98cf2216c0ad8b7b0e4a028c05687ef126e13a42e581c3111a2fbc4d042718462226c33c824910d6216c3da827110960dbc1b48c930e9e028c05687ef09d2172c4468ee906d2092c61386071182072c463872505b909c6118889b0c0e1d8413887ef015a234c151883703960cfc17c8a1d0e6a083411d427189d21b9441b897b036218ec2ee803f159d08c6124886b0aca09c4425870b04621d8445088670fde13a40d883110dca18ec41b832905221a4c4a288d290cf02b44d7470b8b56105c0e78a21106e30c4450895705fa178c33a896a84e3092413883a710d616ac1b783690e16105c0e78ad7106e30c425988a112ae178c2da886716311c2e42d87b50e9e))) (q (q (ReplayFast.packedGroup 6 0x117205ac3990fbe2aec04280110d6219e43ee83250fc22d8425484ab095a352c215855b0fca114c5574085802200e43ee80850fde1a340838abb13ba178c0da87d7016a1cd40b787e0836b021455c87ee820f19e401c8a53010a1fbc346801100721f743eb80b5020e2aec4ee87e10bc605be25586d10b5a186448d4107820e268422a8122820f19b40b787d7016a1abc083416f94aa00e205ac7d90cf2230445981cb0bc6231a042c679010a02d434586ab0d521a9c35b87d91a96050205ac9610071021601c87d707d22582008c0b50c0e02d401c801102de06d2022c761048614ac2dd80850089004605a8565007200443eb8b9905a222ba008c7d90fba1e6c46988c100221ba400888b30d26025c0ea852d0e561bca0dac7350cf228541088b6115860a0c11d416f816a078a083c6790d0e15642d689b90df21f8a05ac1070be2178c05a87e502de1fbc55d84c5036a39343eb41b58d1a114c62d87dd0f3621d43db84990b7626220b7c0b50fca05bc35586a90d4e0fa43ec8d4b0a8a1f5a0b7c68108a62352083c0b50fca114c33c89dd0d6e1fbc34586811a8d02d662d8c470fba11d405a87df074e041c4ee86b70d761fbc32784cd07c61e3c0aac8ad1e162d2c57d410788ea02d43ef8c5b188e19e401c87dd0bc617c41fd874b020e1a342808da7175610ac16282cd089619643eb84a71871041e23a83a70fbe159401c87ef115a16a46e38903085a1ec205ac399188e1f743cd80b50f6e041c3eb8151984e256411841078cf200e41b082c503be23f450a8aad173502d60788038811300e454f86d50fda1a2c1878bbe807305443f481b50fde02244af87ed016a07cc01c86d513a21a2c34c8bbf0fb20c0c46e87d6807305bc0da87ef073e187405a810702ea1f6c0a887e90112257c3f684e717521f7c3ee84f902aa151c24a84a10fca1edc01d8507031e0e3401c439f816a041c0ba81510fd206d43f7808912be1fb40b784e717521f7c0f985510dae2bec27c87e5092a151a0f9c0b50fb605443f481b50fde02244af87ed02de0cbc3ec86a503e61f5c66885e3164d07ce3ed81510fd206d43f7808912be1fb419789b50fb1041e3ed81510fd206d43f7808912be1fb405a84e70cea05bc2d2879b06d20cbc3ec84b315be07cc3eb40b58fb606d43f7808902a21fa40b785510b4a1f743cd8013020e1edc0c980b50f2a0e7c134826b1b6a051c1e086ed088b34a4072439f8fb6041c62c87b6816b1f6c08387b7032602240a887e902de004c2f780b5001e13fc4a740b582a21fa404485e70bde1e6c3ed816f036a1fbc08387b70326080c3eb85510fba1d243a684870e321a5c6288eaf0169041e0a887e902de1f6c044879b00261f7c10187d7036a02ec25182d50d6a00bc64a8106836b02240a887e902de1f6c3cd839f095e004c3ef8587036a178c2228d5f0c4a0b043db84a304061f5c05d85bf05aa1ad40178d79192a0702160c193041106d63ed81510fd202241cf84af0b0e1fb433a816f00261f7c2a885a50fba33442ba85730fae07441c581b51abe170429184fb0fca125c160452382ea064c35a87b689f714e429a83f509f624a2160c4530d0211bc05180bb0f6e064c55841b582a21fa40b785510b4a1f6c2578573071602241cf85870fda19d400987df05821f6c04481510fd205bc25780130fbe33443eb8683036a0b1c2518908895f0e7c04481510fd205bc2c387ed09ce0efc2228cd10fae1a0c0da82c7094224221cfc4c5073e111429184c5011205443f4816f0aa216943ee8cd10fae19f42b9879507160ff4257899d09aa0eb43f287731b8e23ca291c08902a21fa40b785510b4a1f6c3ee80130aea15cc0e884af87fa0e44494874b0ee6316c26b41b58d062fb433e80bb17c611ac0e581b4877f289424a83bf07510e7e25784a9098a11141cf86b70fd9111604481510fd2178c2f687ed0cea25b21d7c5750ae607442b6439f8cea25b42fc8ecc811305443f4816f0fb61f7404483af0a461fb422282ff15da1f6445986930bc617ac35c84c5091612ac25684a916ca1fbc341833b02ea0da41b7832904ce2be43f1843b0c921864537839f144a185a19dc33b175206843f246179d8e1f92291c49b075e02245b884e70d8d0ebe1d780891dc61fb2222c0890cfa22a21d7c089075e1edc0f0893301110ebe3ee83af02a21fa43ed8089088a1acc3898717052e05bc2a885a50f36064c4668c59016a095c0ad878500ea078407280a302fd11163ed808902de05443f48b2d0d6e072c34586930fb20bfc30b86d914361eda063c0bb018d0ebe35d87db0112178c22280bb0f6e064c35c836f0d26099c1d787d8888b0224063c1e102fd02260a887e902de15442d287db0fba1f5c063844515da148c3898c471a421cbc21084230e7e1e240448abb138e224c14d40898f361f740a887e910561edc6908c470e2605bc2d284c501121acc5198579935a0f32044c1510fd22bb4044816f0aa216943ee879b0aea1e542b986b71dce0e2c4948651012a11ac1d684990af21f92291c1510fd21f5c2228aed018e05bc2a885a50fba148c35e85730d761c2e1fe848a8d7b1f5c06384450a4605443f487db15da05bc2a885a50fba17ac245842108462aec399873f0f12224c04c4523811205443f4816f0aa216943cd86910d72131425584ad0cb6) (ReplayFast.packedGroup 6 0x77418d81eb0c9218cc02f806304662c5424a8222846719d40cc816d08d212840dd8bac83d707ac30581c8844710ec304816d10520e5c2a18167128609d40dd421789da1df210ac43b07e106660cc81ff8bf21a8459341fd851619520dfc5530bce15d20ccce2702da0fc4275843b15220a2c32686490b6a1624566416d83fa085c304819903fe06fc0b6834f042907fe10b860903fa223a0dfc69f164e18240df81fd0d3e0fc428a84db011e07fa0dfc1fd037e145471382178d3e2c9a0dfc69f037e111c0ff42158d3e1b84371865d0c6e25b20ffc683177106fe34f8a0b094207f40df8acb00be1a7c10a81fd0c12126c1f8823d10120d5434f8bbf077e127c22a898b178107f634f8625116217e4312851d1dba14742fc869f0a76111c4b680690cc219746dd40bd817a00420fdc3a1174d07ce229849719f9077e220888883ab19d443d8c7f164d070656080468357153c2a8859c82f706ac00841138a9a33fc04840b981720042084c311002101860968610809f26040084047808e1f4c02786411135013e02387d3009e20840848061114205ec435885b0f6a15f4089417b808e1f4c027882100c22284084885b0f6a24e444d8f07022731b413f883680c305ec08980611272226a030c675009e208408980f110960424167885b0f6a26f40088b770652070441b8b2904060c1c03041c1894600445bb8a59049600bc4698b9f0146045c5c48c9500d60702089c1df0226212c0848047137a1f4c00882cf16ee05261948a3e8227044c08481df109619d444d804f104203f4435801310b61ed44de849b112a0044360883714da22d2089c1df109607543398109022605243e982cf05c90756435812d03420424344888d03be212c0a481d50fa60b3c084804f104216a4206823316ed0526027882110b61ed40a4816f10bd077e1b08047133d06865078a43134104260d08509021106860278821113604240d080470fa6077c41b88d31182028c0e582cf01e2139c33a84a108da263c33488d883bf09fc0d0c04f1042105c02388370fa6068442741d5937a00420d0c0a3009e20840e78109059e12840fe81030d0e2c6a084c17b009e208445082cf0212068444d81ff002206ac05c8afe834324e4084c109009e208407688a110b621ac14e8ab30ca6195c14886b7106e10040d0889b03f606cc1d085db0d3a34b410b41a1809e20840ff884f0369042602788211142028c08488370342226c0ff8c6d036b1b9400841a1809e20840d0886b0146042441b81fb036607ec07682cf094219e40818b1b132219a4060846d081a06c627480108343028c0848837009e20840768475059e2284252802f15fe040c0d58b1b00221a1c0ff83ab1b3a226a084c8a10212226c49c88a10212226c34980ed10d61ae426284a10cf22f0c2364109809e208442d81ff1171040e5e481091cb2040a0bdc0470fa505be0568010822704b4362840f1aa5041e0d88010808b169431440398b46169422386290c95004601c8011020e1f6402282cb01e2106a022c1070fb20cfc01c4011808a05bc00887e918da1f5c33e8112808b041c3ec80450fde00443f4803905fa1cd44af87ec820f00443f4803906c2041c3f6859f02df1fb433a816f0d861b142fc8d5e82df1fb43508e251abe2ff2089ca570071041e3cd87dd00221fa402287ef010a1f5c4af81e10f361f7400887e9008a1fbc04287d70cfa00e44af8664810b0a443ce404580221fa43ee879b008a041c3eb808500721a0c6844107971a00e2042c7d9010a022646086930d6e26b4389408580221fa401c87ed010a357c485860d082e1f5a042c69f0cea00e400887e90e7a17e420b87cf0fad01ce2df89f6808b00e4022834b05960a82022c28b0071004600887ed008a20544f9404580221fb42fe867900722fc45ee87d70fb20a44153829a802300e403980110c0e078c0224011802222cc3ec8073007227743f786830ef5004603980110fba1e6c2f885e901121f5c05a87d90226021435c89c710ee10a2042c79b0fba00442f885e901121f5c05a87d90bc601cc0428679098a122c25484ab095a05bc0bd87ef020e1f7c21587e508a6125472b876882f700e43bd86ab13b2199c3f28e9b034105be01c8329068a2a7c3f7414186820dea089c039184e05ec3db40b59182256c4408227039a122c08986f6811301cc51d803880e70214008867900720d843ee879b016a0c2c5cd8c5b0d2622cc35c85f1098a088c24584ab095a022469882ed06520cdc17485cb058a1a2415e87b70146030403940b5810a00443ee879b0fae02d43f7814107160e643ef83a90b5228943f28dc70bb611741da83b90d761ae455983f90016378420a41418fae19e401c816f0e6a1f640a088b282df004401c80b50fde1f5c04286b10cf21f741928c5b0d560d144ec87e502de1adc35d8653098a0a7414d80a3039611ac238839308b61f7c6e385a308b905be0088039016a1fbc35883250d560d144ec87e518b61f5c04285e30be205bc4e3829b03962b620b7c0390fba131424584ab095a0cec215837505921f7a05ac7d7010a004433c80390fba2aec4ee84c50bc602d44ce85210fca1f6439a87e1095612b421587df020f16e41e240b5957613144ee87d7010a004433c80390fba0e643ef85a9016a1cd43ec88d30146172c3f285c51b8e)) (q (ReplayFast.packedGroup 6 0x16a468a8d4b12f1011633c83990b72220c0f989fb01461852021c19306de099c46683290072215402185a90e45010e1c18385076a10b42dd80431b2a3a8c32340438c32381c31440398d62010c1c287a507060e2401c88cd03260dbc133824b18da0264022884d0b561d3c4ea8c850ae60a645a18b670d661c3a04cc329070e0e144288dd108fe030454a83df0b4a381c18f88a700f73924595404587120e0c02285a51c0e15cc30c85e30f71011624b84530b6607141d2883309f2030429b80e3085a2b72021caef007331b401c87a5008a194c14889c70d6e209426285e3008616440c28053949a0dbc0728b7b0496014603a878480870a444128383014602b414c80111d1632144a781450b5623941f880431099011601c8c6d053a2d9c05686930b22209201cc045053a00e40b7404595da31b432986570522271c35b85e30bd6011415180ad091612a42558051008e026433f862911d2192421d8d0b043e0fc2028c6b7153e1b4419982a3015a004463680510dca1e82028c189054602bc6138f2d0dd61e2c01a8b9706de169403a83cd01c601ec4f040458ca61adc4e38aed18da309c0e9829916b23cb41e984ab008a011c0c48a9f0c761652022c6530d6e178c5768c6d0d9a266c4a6403995da31b46138127041e0a6c356821b0d16193c328868d0d22011c02886bb09160ff42b985ab0b4a011447481df007224c441340518bd615bc1e9801b003e012c02880531c96120423f8eb884372bb435c86b70bd615ac4d2848a841f1a4c1488b671171081e38f867902161eaa102c519008d07fe3d7885504c6011a0fbc693106107c64f486c283db1fdc32141eb8cfa23120a5c14b002107560f68434837b179c2e741b7959e0dc4223864c835f0b1446841a392d20f2a021c3950085064647788c68307138c00841779352277202dc6cb0be217a402d404389e2010c21c416d8d1a2eca0b5c4e10021050617b814082c70b2c155413d8cf2139450b411f89ca0fc2085c0a3015a06c42e540f7841e1782073c447035e153205fc62b082102ae027813d09b627cc0558871094225ba03dc3a1146e16ac1238879018601ea055c13d09b61a8c0278a11002a261433a80f70156127c05f892c815704f426d89f30d46013c508816d008e2efc17e898500222c9c2f184550cea1834254896f092a14c440d880b1022205c2d5879f011a0cdc07380250322039405180ab08e20e2c2b983bd086206f207bc13d09b627cc351804f142205b40238015177e0bf44c28011164e178c306817502ee060c5d4896f092a039e1d38531101e1e7c40d880b1022205c34c85ab011a0cd41ed80d10356196c00b844f0de1034614a80170de1023634c84a90daa13e43b6810b05be116417082950ae60814384404f81ce04f426d89f3011a0f9c219849f0bc6126c0278845101a03dc41d404f82da011c07384a1002a04f435183e70866126c2f1849f08aa136c4f9808d01a2393c027832f0d3237641b384f90986042c17081b705be0884590881a81a304f408f80e701a2058c54a40d18942326c06885170ed9058e07384a1002a04f426d811f093e0e9c1f3843306520da40ba8185002226042da859b0c6e0f3c53f40d189420342027c04f030a00444c0880b19a220c2027c0190272334442a8831110a013a09cc8110436206a073c13d09b627cc04686a301ce034c33a8bbf12de24b42328ba882270e9c2ce40f78b562b1a073c13d002a04e425e89c9027a04e428b8015023e02340b684db0d46058c2208113179219d40ea892d06a2039c07b82b882c727cc4b74139827a136c4f98543088225ba08fc13d0a26115c344811f002a033424e848c823f047c24a813d09b6144c351845709861a242a385430912202409c8441075218ac36386c50c7a166208fc67501a604f426d85130d46115c261808d0d821b1424d8bc1023e12542a3808f0375023609e84db0d462b8c046851308ae130c3448163019e05aa0b1c67715be04820b0c4410c9502360b080d3027a136c35186770d8a1b042f18ae300222b7c0ee808d02da27cc0b184411752127c2a1892d0a2e0a9415481bb00be327a0b1c04702c621145af883082c7011c0b1818506d22d7c1948827096629120b1c0d308aa19dc351883b0b56252c1f781cb058e242433381c903ea315410e41618cee04f426d89f302da005422a84a105d2068c234413f8b6a07da046c13d09b602341f384330c7e152428b8942811b04f426d86a3011a250c0b081670a86130c31f86630d81023609e84db0d4614fc4a1808d02c2058c54484c2827b07ac09f813d011a250c0b18a94827f3b5c593866b09ce10cc21d813f027a15342a484830b3907ae76b8433087604f42da864c80af10ec02b839683331a141d3413d8a1207fc09e844102da0fc430485bf04b904fe4028b26827b05b41d48e4f03fe0fc4414860908762a44363825d0cea2c9c336868b0d4a07ac09e81990efa081c09f8633101219245d181f1057504fe0b680470efa1824363843b00c609ec29486490a96186409f86d308320cbc1c5880b147a20c20ccc3a9033205b40ff83f110522a4430486c70cea2c9c33681eb027a1a9421d8bc105021924319805f00c608ca09ec4950b9623fc1cb813d01ce254a0f5c19902da07fc1f88609164e1a94336866b0cea10ec12e88290d8e) (q (ReplayFast.packedGroup 6 0xf0a01ec039006a19e402d829d0ca60a8c0e581910b521adc32b8b590456252401e818f09ed00f601a867900b60a7432986b7054608ac5ac80390e9e0da201cc0350cf2016c01a8039053a194c35b85e30546072c2ae803c80a31454023403d8cf2159448c857e807300e401a8679093e2294439866f0146161414e85e3139900e626284e902de2aca01ac053006a237432b884f01460d8401e804f00a2004427481cf007201fc445849508d60e2c2bb894f0b560864434407f80a600d442780af00720d8401e804f0f66216446e89c500fe0d9c1b4817d176d01fe0298035109e02bc01c8361007a013c3d9885911ba271432c8417106a0ca403f836f031e03542ca847d008e255c27c8a0a80ff09ac1348bb70b2e3d3201ec053006a00e40288011082e00f442c8981104900f60298035109e02bc0c98019184e0da41b7826b039e014403f8a9d02a6057c37d80290a6e16ac1d98a3c806b014c02880110f5e215407d8831006a064c1b78369184e217c05782711302226201ac36103f221543d7805300a23c1462d803d008e06243468abb0fc200d4255836f06d21b441358774807b1b343d7885501ce014c782878b18b61254443849f10ca03ec418805110fa042c33f803c8217393c57d83a10c9e117435c40e780a2004427480fb1062039c0858053022a09ac42a87af0289042e029811504d209ac42a87af00a2042c1b4411586ce03ec41888550f5e014c02880111e0a13a43d7836f031e1654073c0470d560adc0738683195503ee42a87af10da014a067c689019e146c246405380a2004402987af10aa309c37288310127234c46080af0dd1014e029820700a2004401c87b310b2024c42f80a3022a115427086a918ce03ec41a83050b9903ee01c87b310b2217c057819306de0da4125832914521bac341806b01f601a427c862d0dcd045610380390f66216442f80af03260dbc1b4824b0652309c366811514520a444608ee70dd61dcc3bc878b19221a0c03e807501f60a1425a80e309f211e423b84d705f20fcc43e83f114de1a9c2eb4115840e00e40ef40938072014c1038051002215541488053040e014400884e9007221643d9829d014602bc0538b6d11821bb408a871b0e5a0ca41958b2b0f2e1bac341836f00d601d407180c90126127c2208b37139e171a049c8590f6621a416e846080a70144008804700a600e404981ff042e00e43d9885909b907fe028801100a600e42aa805100a600e404982170021024e023801103261f1c0ef867509e60c740498b3a83bf1554008405380a200440ff86e51061014602881df0f5e06140568052840f034c34f808083f3013c44c41df80a221543d781df03e70614056836f149a21b4135826917b5077e02888550f5e2212028c18500a20dba049c0d30d4a0202028c185015a2934125884f01ca2dec5ac80508103020426f849b0cea1b02040c67501260fc42de8080812706a40ef80110126011c0338a69104a1e8444240938bf619d4593896d0c4a0b0404941e78cea13bc4be41df8cea1cdc3b28904838f02c405487fa80ff0a6c4e286ed0e0e2edc1b78367032a01fc127822e83871bc45db4197977a011a0adc305002105561808010828b3c142ca413d8d1a1adc35c8401028a0ccc2ca841d027a3c143b7878106de070c0c284d4828b1a3435c83690c3e2934085c17d032d036e22b8e6280b702b405380af0086026408583a7028a063c06d80d500b605540ad86f102fa010c01c8779006a06240e386b70d761944348843d0a1e0ff41fb847d10c216a41de41c78f061de43b981c30a1e071c21e84d50d71071e20086b90ca211f443085a9038d070e1eb83e10be5056e23388ad0396011c61b85950d95055600f801d0f561e9c23f8bef0cb22804233405b828a063c04c810b074e02b40218155115a011c4ee87e11576016c255820682ab03540be8099021602bc021815506ce09a421387250f562fbc3d34155815a042c021837901aa05f40c781550b52070c78281970b2a094c02381fb02b620b20e1c01f003a2e9c3d5415b8b5205f40c78043032e24ac129825705ae153c35b8d050bc624da0aac32901aa063c056801109d2042c04c80a310c2209c3d381c31e0a1654023868315f21b8427c851508fa352c58941458132042c1d380ad002202bc021836f06d20064125814501c601d409e8b6d0666057c02388ad1bfa1b947828c5b0eea1c940aa85a910c200a423e87030ca211343fe86b682ab163416b86570d6e08ac14d414586d2034c04c836f0496099c00c804302b604f4035826b006216ec0f181f8827b16bc3c2404380720e141c387a507060f5442a867900860264426813d0216214423f80c501aa035c1b78369076e092c317413d807221540218099109a19e41ea8383070a0a741518653039606442d489d51c0e0c7c1dc83b51256079c3b18436813319e42e4849f073216e44fd83f10df219bc09e40458d260a445b34043919a064c1b7824b184a004401c88550f4a0e1c02188511ba21dac02380450732151441283c30d5601ac1358600808b011c42883df07120e0c3d28385109a0e9c0aa88ad0f2216a44ea841e8087064c1b78267119a3094008803910aa0e241c18387070a114c022884d0086011c4ee8abb1e7e178c26288250d12277c2dd86790c9a10b429b83b509f2) (ReplayFast.packedGroup 6 0x1b0a038c05505fa0c3c405820b0ebe01c201bc5ef099e00dc1c6840480e31a642da828b0c8a18640f186d280ab19d4057860d00e2015441740c58cea30c42f18bdd00de0a8445f40af8cea02ac06280af08be043415082ab1201043642687a70425031606286b106c204341c740c5815604b445b86030b5a031431181ec821b02ac22f88b70f5e2154079c10b064502be07985650b56073c19382fd00de14c44ed80a308be0434057833507e10436078810c866b19d426f857b14250c9e2b2867508be03c41938a5f0d890c9e3528531021903ce358836105420aac18e80f3117e105c1c7432381e21f32109c10b100d082e26f86a30cea1b1417e880b0c1a1b042f189f310361e7c4088777011a078e19480e9859628fa03bc4df08aa19d425483e7102203a440d877717a202ac00981e30a9e01dc07584a6828f0aa43644077901e1e7c24a84990f76064c466832906660cc454a80c101be3504051814708e201dc60d41e38d0e398a074c565078e03a2029c1e30c2619e42ff8b5308aa1abc0298d4681d3076c33c855d0aca15fc2f18b8113ba207a02ec9070ac21a1c006805d12be112c229881f102e02ac2ce8501153101762b0800d120e37d449740599e62084c065828100ba082c406805901d2208c10889a3024503a641c87a301d219d433c8849010a2112074cf3101d20c9c422420b8cfa0b1c31881f50576332c018805f050901761408f310426032c333865d0d12014c0e488450422082c41180e9101a0b1c0fa803100ba0a1473640e9814620e43d18297052201640428d5f1092331446140cb9e6202ec07682cf101a03a412c80cb10760afc37781a318ba0c8c192c0ab109103a61678f3101d2386c41d40e981da11d416783ad074e03a4192856681d30b3c79881a3057e03a46ea432581da317405586411092257c42243239e6209fc41186930522032c15c82bf0652199c52481c88197032c074875c863f0824208418988a612540de8205031229ca18ec6751e550c6e2d98b9c862f02e4204431589b224b2188c16b12590c360ff824685e702e40d8846a8247056c1088123023a0bca13ac35304e90c265a089930d850c1615b82a905f7105c411428382e20a0a146c28d05f50c060ff8b2885f7060c59e42f9844601a2174c67d101a20e43d185ab188a0ba43278cf715da2b5c37a8c89087d0bb60ff82ba85d319f44068aed188a20e43d186b90d6e134c1fd89ad0de90b962a3808f033e01a2170c94318c10b7e2c7897e85bb085c12342d78c321d1c10442cd88822ea42df854302ce01444a18a7d1d1d0b2624f8a2110750b061048642824f049c5e041bb824e0c8a0a1c1270375012609380488243049c09040118286004215ec31700210ade18e8010833f067c008419b833600420cec19d002100fe01f8010835b06b400841a7834e0042155c4f300210aa61848010854f0bec00842a586360042150c31500210a661868010816f02dc008429589e20042146c4f50021047608e80108233046400842858d9a0d7a141c6cd0a4909d6366852684bb1b3431942578d9a14a2023c6e7008d094e36e8046849f1b8402342478dbe011a121c6e3008d08f628e804684670d5c023422f86b2011a111c35b008d08861ae8046843f147c023421b8696011a10bc62d008d083e3128046841318a402342078db6011a0ffc355008d07e633f804683e71aa402341df8d4e011a0dec681008d068e341804683231aac0234189892e23d20bec71f0df905be10480aa828b14143b3413d8aa21e5208ac4b11025042e00683dc820719a454d40c381e21772050c0c3014103ee01c85b0804f09ac01340e78d3606f2071c2cf020503661c1892881af12943e540d58d1a1b4a064c2c716d103163398970815f19d43ac4073851a01ca049c28111910206146893c80ff19e472b40658d2a110a029c6070e61013e3438b50809b1a546d040438cd2197429d853d17a100e60768a0f08ea0e9a01ac80900210036021800d009e13a401c80350cf2013423884550e4e24da026c043006a19e405182a30aba072c2c14043809a00e402188590f6600d41c5839b00a62e4c436883480b7367c0234053806a06840218039006a013c04c88690b5219ec44583a10772010c01c8035009e02644348025009a256461385a910b21ecc02980d901ae031414e81c30cae0d9412b86ea80a701340218039006a013c04c886912b216a442c81fb180e0954392404f809a00340938039008621643d980350cf2034c0c9806506de21b4023826b04d220d472e836910be16ec05183c30342054c0af88bd004214dc41f842d009e0e646a5892d10fe129a027c47108d6068c3f9404d806a00e40218c27001a21643d985650dca024c41a400d8072010c42c87b3006a159400880ad030a013461382a301ca0034374404d8072010c3d98859002222140f94043806a0d84027804313e6064c26284f306de0044056813704520a8a021c0d3025a020201cc039184e064c00c8c470086217c0578231006a15943748039184e064c00c8c470086217c057823118b2233412580350aca30dc460829b0e761d04648865304de1adc376804d00ea26a438d833d01c605b4064403d8cf21d0a01cc043006a19e42b2803900b62d6414e88d30546194c32b81cb032216a401e836f06ce063c0be8257027a))))) (q (q (q (ReplayFast.packedGroup 6 0xac44c8027109221643d988ab106a0a4414e829b082e0b2c0a488e6809b03c4424402b9132154467b8027109221643d980f10fa2309c015888b00ee20d42988417052209440ac804d13c21bac6a080e080ef1a2407887d105960cfc0b1898316360a24060895515d606b415383768057154451b8afb0c3a1c92013c0ff00ee226440f800d0fa2023441a810501da0b3c01381170aa200ac5d586cf15f500ae3d983cd039e09fa013c81f001a1f443d98105059e03b4046883506d20d9c03c802b0aa225240138869079a072c0e78258804f009c5d5850b0f0900ae343836704ce0b3c4d5802b152d041640f800d0fa21694082811786522ca2082c81f0b4a00343e885ab10d200bc1b38267152d023640f88590f66098a03bc0ff020a045c3bb881b0f3e20440a385e309363b5c03b880b065e02320a3c0ab102219d40f188170a022d5440586a503160aac0a3418b81561e7c407818d14d6062c29b886f03ce10b40098a591b6a099c41e85b51b81078e40880ab0f3e203c0f1818d14d609b40f38db11015079e05586a5044a0c1c0f384c509be29b429a853907e210bc2e088e5168a1f142a8894906d909b640880ab0cea004c6d8880b0d4a236a0f1c67505560c5c03388cd065e202c352814682df0b4c179412986522a5208bc0ab022e219442a87af04c61fd44188361001a010408e8b7706520b3c0768c5d147d047633a8128822f02ac33a811d0d4a045c094c2ab05521b1208bc3610352073c352800d008219d40c6811702521b0427784df07e205bc3d388610406114c34289b882df004c311816e8253178c76b896f093230c42d58860823b02ac08e818d0f8e01ba08ec361023a073c00680410cea0aac05c81290d82178c76b8cd113ea25ba094c361001a01043368b3708e20e2c4a789f4823b126c086811d056d043633a86c3021a1b1a082c10501550476094806e820b03fc0828067001a064c40d811d03ab1f1c405411d801a1e7c4078193075a1a9408e81d5060e079c11284c509be0aac29c81e307e229ac2d285510b8217d42b9813d07ea03620eac1930cea075426284ef09be0aac29c81e307e229ac52c8b770506170403e85ef0f89075624b8a751822028c1c580df018209b42d28551129e13fc2b9411d8d4a00343cf81930cea205c28088f90a6e21bc262822503aa0aa43648ed7023a1db413a82f0844b19d424d8770820b03fc082822501d6128c19380ed022f063423a850106de374438f8db516ee2a1c1988116844b128c08283271bae089444343278d4a19d415580b906220aa476b86c8844b36d428088550f5e06345bb8a5910de0ca41988a87107a382c594410581fe04143d788551036098c4184105894619d401780ed01d60b3c2808dd900de0aac05c846d020a112c0608e0281ff03fc1128319817a0a9478d4225844a0b6c07f430d92ce010217ec1e70e0201c448242db96ee02aa112c22501fe0cbc19481dd058e28fc4da88271062004c055422581fe02ac163896700ce064c74a836e83ab29645bb8a8704d20ccc0ea41eb817a0af40f540ff81fe0892169ce37029508961b78367065e20d44b387d1030a0b4a07fc0ff10d2226433e8225065e287c1b184b3063222a2112c967113203fc1b4817510d219f43e888cd030a06c405e8aa50b9611c44458e370022052c64d82bd004e2a2a07fc0ff044a0dbc13382c71d25003e2f7800e81ff259c3e882d3106a0cbc6ec8369119a13e40ba849f036203fa169c0bd0cfa05544db422582ea061435a87d0840f066404886490972095c1034199898a02ac2f1841300f6136410987b310b21c9c5c587051132089442481b1033201040c2804f05072cb41b4836f03a20cc4199826b04520f6c0998137012e1bc20ccc199042602ac2f184d90e4e22642df849f0882104c5c5802f07a20e2c02785a5148d089611281998156104c26c82131716174c2e885d50e4e2264382807b0bc621a42d58199002e2b1c40f41998156212405588690b5617043d981990aa204f42b9838d050633c444582fd103d0a0e2a880270d7e10ac57d86cf06cd06662da84110332232a112c44109b22ad2109c07b0bc6131458f407b89b2084c31c863500f611045624213844a215c2ea807b08820b8411e82128483068c1118246844b12e425d821280f701ec2fb833a82bb08140de825280f71364209807b0b1e0fc203dc0ab0bc6131403d86bb113101ee05584130b8617042ea85d1050601ea0a0c15d085501ee0558869064e0ea42a88135111628dc57d825500f6188209ac205037a0ec2088c1a30619005e00b82d312c9005e2f184c5163e02ac1a584d9036219f420985e30fa21ecc42c8727113221a45c587051c9e154459680170b820b440a088350ae60e3408882d103961314527824101460ca409a822505b50d061a0833486970cec2e985d5068211cc2d043459b12093a1a0c5d10677104c1ec4337820e0a641c043358b7e110448943278b6a07e412982470a7605cc4df42fd8cfa2a9455742838bc6131435d424185160dfc0dc81a51c3e0902121c2170485084e0d18252841707fc0dd417180aa07e407e82090436091a0b4c17102d10156313805483c709b414181c4821b13bc74f80718cea2fca02ac67500e22fcc76b805500e202bc3f586c70d423592057c675130e13bc26f8b7d0ebe) (ReplayFast.packedGroup 6 0x86c16582ac816b02d405d881b001a1f34076847504b60eac08cc2091139045e0ff8a3e816b068c03580bb016a2114165821b022e0a2c4aa8b1b0ead045e05a884501e21f3400180bb10360b2c3b082730a6102d603588990176206c001800d0f9a0b3c05a819b10622384469812b044d02d605d806b1132206c001800d0f9a03b44328c45059e215405a81b30742066c0fb8846822b08f42a441018426150a077c9bb005e084c1668b6e81af08f406b40cd819a062205ac06b113202ec40d8209022d000e07780bb103601ac44c88550f5e040400180b5108a03c408a40b580060404077806b113221543d78178800703bc05d881b00d6226442a87af0006038415380b51061000e0358899020203bc05d881b10aa1ebc422800d03621f340bd80ed059e02e425084751712263c1d388650b3a000c5d5411590ea1f32080c0ef00d6226405d881b10aa1ebc0d18101043603c416587cd06d620c40c88b1b054e04640d6828906ed040608080bb103601ac44c80ef10aa1ebc422800d0f9a03b416780b918b609b40bb8b8910ca0e840cd883111c20a44349814f11a623041138de1039a04520cdc1a305d905de05d881b00d622640778101108a00343e68c5b059e068c42a87af02ea069c0cd836f06d201a41358b1b0aae20c2080c1a30176206c0808845001a1f3405c84a1020f038c11188fa8203041c10d8ab6816b22cc2f885e9016903be05d881b048200343e6810100d6226442a80ef01da1a340b686b9188e05da077c2770176206c120800d0f9a0a1c0d3819b00d2048c41882231182072c15c80ef13190a1e05d881b048200343e682771d3a090405d8101024620c413b806b11321a4c40d800d0f9a02e442a88c10d72311c0e584cd05022e2409f88b310ca171425f42778176206c120800d059e1f32091c1910245090642281f182120b2c13b41018176206c0f8800d0f9a05ec0d884a101720bcc2a3854d166e13e42038123106204046ec805107e2068c1078246820302ec40d81f1001a1f340bd81b10172128459b81231062151c27c854d1bb205cc0bd8051044601a401f808b020200420f8c8450212041c079884502122a320b7c1b1094202e40b740f38ec20df2035c0f3108a02ec03586b1004e03f440d800d0f9a07c40d18241043e049a120c0f3108a02ec055867500d61ac401380fd103600343e688550f5e0a1c155811d01720aa441888d30622230425181cd0ea61c4443241f18cea01c40f8406b81e62114055867504820634358802701fa1ebc14b883116fe07ec36084ef07e2083c14086450c9216fc224836906de01ac195832d0f090a5e07988450cea1ac401380fd060e0bf2120c6b101e62114013819d81fa0adc33a824081e702ec40d88550f5e02ac14b80f305420b2c42181ad033a22ea14bc0bb103603c43e682790a2214c415041fb8d46343a05dc1fb113202ec422830f052e2e4452b4207840e15320fdc0bb108a0b140fd42ad83460aea08ccb6b023201a20fdc2b505a60ab405d884503f6168c1458cdc83f702ec42282990616215455d84cb13ba178c3fe828b0caa1ccc43281fb06520dcc5648ace83f702ec422828b148a0dfc4aa81b9048a25040b180c1110e2cac0fd42d38176211415682f710621a4c5408298855b0b4c05d8845159e0ad434682ad10862a040d642d38176339442242b58176211410d81a3197109de1f6819d035a09dc44f42ad817606bc42242838346087e0ff88fa8177087c4b380bb04fb068c5f6421f92ce1f3405d827d0cfa09d41418205043e396c44c82a981fa27a43604283817606f413a89670f9a061413e867d0506172c72d889901fa0d12141c0bb037a114c13a89670f9a061433e80a30506125424b8e5b113203f433885610752299c2494283837a114c0c28a67091902ee05d89670f9902ee01380bb04ea21543d788f71576134c2658a4d06661e3213fc0cf1d5509f613e84d909ca0fc42738899098a09fc02d86b90d2620c4107811084ff09f42738adb113109f613a89670f9a396c44c802709be13bc1f880fd0cfa2a940d1890e84eb02f478a41f5832623344598c4706de092c19685e90be209ac2c940dd84460aea05dc67d03c202ec15e80bd056902ee0f0867d045e20c41638a4f014602ec3e681850eaa07d40108275057e030406e42758f8e068a11ac1e10cfa0b1c4548cdd103208d41f58cca845f19f417f88a88383064411781c080f30644119807884831b0c3628d3f0bf6060c1f841c182b604641784117801a1f3442a81c1022e1b2a100c03f00d1070600687cd14561a1c10082530382090411e83f10a1a01a2136c1f9041216d4549420190aa157c31185c111ca163c41885e112b60a4445986930402100417184b1097d030e40880ab103e0e8453780d510360ca406142638b521eec01283bb085a3532112c50b0a0e124420f85eb1e1215a20f3c0f1101902de05b82ac83c721a419487d1001a078c40f400f965a003c4a741e394b6199c0d18951004d011e2b280270652011c3e8800d103e062e0d18a5a808f1594013832901da0e84537861903460b3c53282b91dee011a01bc42f006d056626c827c828f083c1f84105874629ba07fc209048d0236420800d102d01e610682ee8057226401387b300560f3442482cb039e1d840e589d710d101de07887d08057)) (q (ReplayFast.packedGroup 6 0x1a3c003c0d90ae5001602185e50bd6001c002801f004307ac3dd401f8f321f042f285eb000e15f404a4005808617942f58007016e0012003c4d1031a29645bb88df19b2311c125815f0fcd0016021828101d603340008385000a0e0c1c483b9084a0b3c010881c80031c4c05d86ff0e2e007c00080071b4602cc2b882a2819b256c35c89c70c9e0a6c67b81cb0ae203343898385104a109418040cd85021bfc6d182cf01da0e8409f404380862c44459809582461ef2021cb11016e22cc35d84c500862bb435b8653053a19445fb81d3099a2b84459802307f6108438b874501660254076847d0a5e140c1b7836904960cf2021c0b91016056c0214079816e03aa01fc0110006212401f867d03d62a0c4ca88a8807f00fc424880d00f2022205dc6b3146501e64068c2d024500fe3df80c70f7e212401f84d103461ae4349821f104501460288b10807f20343df8089124a056c05d829502d62cf4108858f047e00fc03c4089909220e43d18089104502ee0ad80b9008501c633a86c300e22e0a037c20900de02a60fc80fe8123068c004407b8d8231bc107824700df094c1108bea80d7049c0cb8c6e80c719d4184405796ea19dc07e811119761b0a021c04300d501462b786f48087069c03c40118256004201dc06f101500b62728396802302ac02b802d001a010c40f82c703463a0406e8011030a02a433e80d303c209f452782f5031100467408aa50cfa000c0d880bd057a02440aa80350b9611c424f888b071638dc1ce8869007600441f38a311515010e021802d01a6000c02b808f04fa01442f6800d01a61e7c47b826904d6023c526895d0d6e205c1e186511d8501460698051011e034c13e4051830a00340698a4d06de0ca4125808f00a2205c0d1880f10220e9c16b81ab016a091c405866b06262bec2ce4043800601ec0318043017a19f40d8849f1752059c048846b166e263c01a820f0cd205dc6818246808717b445980430b4a16ac10480b5104d018e03d8057005a003400180430b4a1ddc24f806280f7015c016800d000607ac407807b0bc617944dd814310221ddc1d48135102e0e8416b845d016a256c405407b9166048c40540638882082418d82e1033208f42a140438bda1adc348858718b6008c3858c3c805b000c02187d1034600b403187bb058e2a9403d849f01223a04054c2ed0375024633e81b1017a11b203dc04300c61eec16387d1000600b40d181ef12120b1c33e8475026a08b41d482af04162912031c00300861f44636802d8346018c3dd81e1058e05fc06e82bf17da332c10284951c621d7401680f501160242031c7990f82047c3e088b918d1010e02b800312ce03ac03d804300c603b40ac80b5082e01ba031c1cf15ae27c42d5820900c6033409d407b80ae259c07580030176216416780ed019a03bc140807b02b221a41d380b5035601bc0ae81cb03a604fc4698f0b15f602a41a140ef859e128405c80dd01c502ee00180bb01de03341d3831f02df16942a88e4b023e0e140028383084a2132021c4a102f606c45d48043064205ba077c4a101dd05de24f8213059901464e0805082c306b4756413b874e03e418f40638882018a083c20907fd040622081010ca901ee14084a5088201ec32a407982b601e205bc1e105aa0af405b40578156041c0bb8057101a0b1c158819b0375015e0bb8849000617b40e782c9144230c4596883b0b4605840278441058209ec2e1819100ad041e05581b1020e081424a82e50446090a083c00302ee041c09d827d101904ee42485ed0362073c09d8b2d033d06b61108b0481bb068c06e419189ca13640c8419f84122ea4220819f05c106460cc8b3d041e190a083c4a10346032c083406380c60b820bbc325032205dc4b3808f04f906460f5817780061e8c41c880d023e05da0b0c5a30b4a16ac1048161107505de4068003024605a641c88b91045050e1048914823f052c37a81d3188a2bb43fd81c71c65014624f844100a21eb41ec854280a3014408f814282cf127c18a83f11d1e139423541598156083c10b82d7179221a40ac8ba882bb02d4460806e829f20943d085928297134c75a407b80f61c14028854282872ea42208167028601440418149041e0fc474785330831023e102818908a612543d6814b07e207cc26c81690a8e023c0a1414b83be083c0ae414985be14341f840d78a660fc2031c06301ad005600a87d080870e5c2a68547088e08f402180f300d104ee72f883a822319dc15286c48177128417981b102f62ea41cb839c816b0644088407980f20704034406b838201e4100814a800704ec05d806b1132206c00180b5185a0c8a09dc06b1132000c05a84d10176206c42a87af108a00340c687cd01da2c446238c890d722acc29c836f16ee194434780b107f201f4138824b0ed61f9a079c19104660b7205ac0b501e20b2c079833f05160d32079c0b501e21f3405d881b0a62000a05ac0b50176206c422800d0f9a0b3c0178dd704b60eac343813b13cd02d605a806b113202ec40d800310aa1ebc4328149108a03c43e680ad1576322414e84d309960a4441882a317960cfc39a86e901e605d4649414990ca02d403588990176206c00188550f5e00343e680ed059e2aec64484d3099627740a48c5b07f6308c1f24149935212fc06a85c5029102d605a88450257) (ReplayFast.packedGroup 6 0xca003c0070026008c3dd8003000a009c406881f02e2061c5358551101e1e7c165827900761a64007803718ba00bc01fc61b01cd00be2a883fb08f6034432d870d0136027c06f400f800a009c40682cb0516204400785bf1891003e0018005004e203440f81710b4a203c59681bf001e17bc48f4023800e001401381e6800f004c00380230005001e00280270026000c0e78007003600840b885a511820312010c7b310b2042c3e8401b90721e8c0858040800f004c00380050006073c01788dd0546230464281bf1862194c32c829300760e0c2f78d8d0042006c70187aa804302c401081c6805f001400185a30b4a16ac02a89ef10d1001e00280270026000c0e788390f46001c1e6803719120a6c15183e5037e194c05883fb00431bb427e84c90289001e00185a5000d004e002802100260014013880d103e0a840574013800a0084009402b800a00864af80028027004c00280030056015445580208057001401380031092013c1468417060a0c744114021882e20d2009c0030b4a00140e78013165a178c01582a105561b1a009c0050006009c4248b2d0bc60c14086401181560132003c005004e16d40768687059e235c4d58823147e0ca45a7400582560044003801300060084002802f00862034023803f041216d40fc80fd0152094c0b98943020e102c224808b0191011e0038003000a00840178043101a09f400380030022001401080231092011c2f1802f0086203433b80fd0d8231bc0de8453121d011e0038003000a0084009883b005e010c40680110046212413e8043101a114c0de80fd00e20c0c33b85510b5615cc1c582c7035a2abc2b182bf18de04843608c11090a2e0a021c4510f7d00be00880070006008400280231092001c010800501fa01c44b18283024d004e0018007004200140088013005e00fe0118848805f08240fc80fd015201cc129817305f1008e2f68b108027001c00180050f460eb400981e9101a0b1c0b0827c8027004c16a8046802700bc0038005000620340e78013109217b406584a3165a23b2009c021000a004407e801303f2082453c80a900e6094c037817300d208cc44881270d89004e00380030b4a001440681cf075a1e8c1e64007807e00440038021000a000c021802300a2004c50f8b7680a321a472d87c28047010c01f80110006001c0108005031a03f433b80510026008c3d387c306de0da42f1822b0d82003c262874b1921014607e802101520ca416d40238026008a01fc0110006001c0108005031a00fc02180570bda014202bc18d162201461d680628087259c003403f8b7e0eb40c680fd0cee0464011836f0bc6099c0fd86c10c8a13bc0a34023831a15442d28b2d06de0da40e8822904d209ac01184c5099e392c2b986c107220e2c30485f90e921fe420e80a302ae04ba011c5a50aa206341b48b2d03a208a409981371c96008c0ab80970385001e00280110006010c01f80070fa2003440f404381fa00440018021000a063402180510f761e7c05788f7024e09a413582d905b60ca405480130aa2169409c83c3034605345bd815f01e601a4052886f0102178c1d74051801a0242021c0110006008400280eb01fa0b6c46e83290cae02a42d28e4b04050086010804300a2015c406405180860084002800301fa047417d40438042010c152867701fa044469f86c3030635aa021c0110086000c0108005055619d407e811d0d82178c02887bb0f3e203c405819316da0dbc1b4826904d62edc19480a90b4a04f425983c1088a1bc2028c00d04bd011e0d18ad08087008433a82ab017203f436086090bf21fe41ce80b909460c447474021800a004400180210086011c3e8819300a2018e0f1836880a3004c136404784ea001e2f68047075a09b42a885a513e21adc35d81d10d221a3c2668006808f011c0068193102212cc13640478f7628843e1404380220084002800312ce00fe07581cf18da1ecc10182cf1182045c41a4021800a000c4248c6d04ea2032002c0110006001407e802103ba126c0a18551033a06342d2867503521b0401d84c506d20dbc7258b9f049630a43c24021800a00440ee880d00421efc0d1803f0a622bac0ff8b5a807f03f415b80628043126c07e80ed034611d433a807a803f075c2db4005807e0014006801f103e07ac16381a30671007e01f80050022064c00680031cb607ac407826d0aa216941b48aed188e1c4c3978d2108461e2425b4005807e004400180050f661f4416780ed018e207c00f85a5004221a41e681cb04b100862a887b3008e2bec1b48367049a06540c08784803f03b423a82090b41001601f8011000600142d1801f0f821e6411a87bb00a2007c010856f118231a2010c8b318d1007e2d58281059e24ec674813a800b001400f80430f821e643e185bf0042047c11a87ba804300843cc87c1079a1c4c4d686930129010e002801f0bd6179403c80430097031c0754043831a0dbc5bb824b09a2311c4e3829b0396012c021884c8097108408f873f009609ba03cc01f050202dc07580790d6602cc42680cd859e24ea059c7130e2e02cc0e5856b135a1e9c72585b681670a6c1e682a3052636b203cc0b701d6256c4e3829b0396048c4138043859e096200fc01f00861eec3e185bf0469010e00f8b1100f1007e5fb86bb0d6e074c26684c70c9e))) (q (q (ReplayFast.packedGroup 6 0x660178007009600740168003003216942a8802f000a1a340338e4b197a2aec001800f000a064c2f585e5098e0fec62c8db50e521c7403a8a871a49006601780070096003c017800500ce064c0018019003a00b42f585e50bc6001c48a80250c32035403687c5025203046a04031800617ac2f285e3000a003c003883b0faa18645378bd3199100be00e800703d62032016c005004e2122012c005001e001c48a861902da332427c81eb004900ae0228824804b205c0e288108047003c26684c7000a1a3400185e5017615e41fd401d800e07c200bc0ab103d004e55d88f708b9003e007800705020b3c49d800f01da11d400380c70026008c00183a70356005c0758567059e03b40698005000603e45d5816f146e2bec00e82550d9e100a00bc00301da11d41d381ab059e128441d80cb01c6091405f8005000616ac3d1883909421a341d08bab0b16040c30d822513aa0e2c23782e905e5003e00785bf093e110400280130082001c1408023005600940068235102e203c0168016804b008c009800f005616fc24f8441000e0a0441c8841005a25dc012880c805b001434680030aa216941d583c9071615cc2f185e50bd6191c30c80d50b1a1b44283809c8057127c00384530056078413f402b843211d42df849f08820eb40028041000e0a04015800d101e2b6c01681b5000a000c4ee8c4515da052c2f183fb0c8e1d4430c8104805b202c017828f1bb100ae0018005000e20e43d1880d023e02140da8822804b241c018401793c6241c405400f800a004c0208023000e1a34001800f12ee013c3438017004a0e9c046859d082219ac337861901aa1b4419484f90586030464d8b170056003401887a305e2047c0ad402b901a278c56d880b0a922b5410a4025892a00b41f884d9010d005e0118013001e001c1408017000a01040038003001a20e43d18031023e00d43158351007d005e0ba800f000e25dc00280410006203402e802e801f0014020800705021a3400185510b4a0ea47258017001e00ac117808d0066003441c883b023e0e8451b8afb04aa186430d80248067000c2d280050aa2392c346808d101a203c4088cbd07422bec30c861b0066009622e8b1f0bc617ac324842d07760094112817c8067061401b402b8006169400285510082392c3468007006200ac33e81e103d6293c05186b9188a2bb42698033197a06145af8a4d0666053c0728025104d00ce00381e10cfa293c02c80048057000c2d28551000a1a34046880b005e2034407818f197a37645768224801f0014003849508a61a2401680cf091e122427c85130da20fc430c858f05be111c29d800f1c62198432f80f6802f001400185a50752154400382810d1a005c019802b06520d4c1a880d50daa01a430c84f9088e020c4bf81490332115456a82e705d608e2015c0030b4a00cc00285510082392c003802b011a010c00688391076047c57d80350c3200fa021c175000a000c2a88007101a203c40883a115f6186430d8037006a00fe1068264806f001400185a50aa2392c1b4814b188a0dbc3e2807d1cfd00ce0ba8005000e00c4017867d03c20b1c0158a4f02ca03d44c68284806300140208003001a14c40b4402f83aa2032015c2c71e320ae200bc007000a12542298689019e122427c85410a261b4430c864905be035a009c0f1000e0a0400280230d1a005c24f83350202186400940178046005c0028003000e248c408880f0f3e0a0434680e1059600bc084814b0d6e2bb42f1802b102e0e8451b80c31756186412a8263092100ae1d48005092a114c3448489019e13e436886d50c320ca401840178046005c01540319dba15041bf402f81c20a042da80e9027e08dc0db402b8f321f0400280070006047c0428c68802f001c00b4023800a009c19280f101561f4405580071246207c00bc0e1023614c4084401389f21b42008c0f1019a20ea004c0650011003e60884070261001e0018013001e00140138325000e218c0078005004e0c94003867d0022008c06983a90056005c0d285a71439005e003800f035e0b441458337015600141bf8acf06920d1c2238207005e095c2a4801709ca118c0db80491d9e05fa017c00507de243412e8edc80572a9405584950d120ec40b185130372076401685df1715004600780ab000a110419a81fd0682127c48685d11752150c74781a5133a095a007c011001e2f34002400f8046001c008802b10c60b440c38005000615442d28e4b14d6247442c802f106a2afc018800f10d100c614582d11d2500be16885d88057008c06980070cfa0014013801110922a9416382b106062e540158687148a013c0648ccb18de250c53f8285027e104402f8f311ace00c2015c2c70f4620e40c380050006154455f8a6b0056003c41d402b800a000c2d285510d321e8c0c383ad0b7e00ac4208501176614dc4378619085a190c2f180a1075d00ae1638aa50d12125c01582b308de072c1c58aaa80570b1c71082b08047001c011891d00ed008e002830d000d004601580108027257c0024011800e004414c80bd16e500460038005004e0c644244007800a000c0038011015624ba008c02b0022004c003801508a2000a008c02b000e00140138010800f0014001895f000d003e62e8037007e001434c800307f611ec068865b04a21d6c04d8593021e) (ReplayFast.packedGroup 5 0x140108026805b0024020802d008a0034407879f02f1011600488390f46014c406402d8006007c00280210092011c0eb8281008a00b403686450892017c12e40778012207c006884880eb0024408800d107501ce604800280d3195c39080b480c302b401c404d8a26008c018805680971ef402988348057311c015805304621ef404b8226804f008c0eb802680130b2c00f8008807332245e7400985160132003c2ab056e0182001c00300aa00e2001c26d000e000c3e0804b001a002441c404b80062164002880f13ba178c00c804a8007000c003c05900d1000e0398003001a01d4018800680eb0024424407380120102029cc4702a1001e00289210095000e00189770b6a1a1c2b080050032225c0e4800700ae18ac007821c8003014c000406f8132000201cc039000101b64cb800080d30684000406789820002032c9f900010186030800080c7351c000405d8c82000202cc12d0001015e4cc800080ab24d40004051917a0002027ce830001013651680008097231c000404981260002023c52b000101163d4800080873774000403f9be6000201ecd4b000100ee5d78000806f27cc00040338bee0002018c1db000100be3028000805b0e6c00040278afe0002012c5810001008e2ae80008043181c000401f8b76000200ec603000100660f28000800b19e40004003903e00241368001000620343cf855913c605e44058adb000a02640894011800219e43ff400f88aa398a004c0010c4e0b2c07d4007800216b449f40058002156433c849500fe0492001c03d0003000c007800500022f3401340038006003c0028007001203b41678c5d124a0042004c01d0006003c0028007003e002441180ed0d32006200fc0050002003c5e6802c803b03c400140098cea001c44a4003800600040078005003600740038009000209e4298401d800200140078bcd0041000e001880d000e00740ee8848803b003c0008007150608bc4114003800e000c34a8923015d000e001800f0002001c491881f15060b2c130803a8003003c0028001003a0b3c6748dd0803b001400e80011072001c033800d03d6203a000c01d000e001400086b1056e0aac33a80271681006600f84750a020e9c368861908210006000801d005a27740024001803a00b400280030032008c00680410002169401240018006003c0068005003a01043468abb000202ca012c687000a283436540238006006400e802d004a16942a88007001e0a043d185eb0bca001434680890062008c67b802f00821ce4076402f800e056c00e87a30bc6003c00282490526029c14f81cb042208ea012c01d001e001c00189070111)) (q (ReplayFast.packedGroup 4 0x440be803d0046036c046401380ee1f42003c00300121efc000800700de0ea441d81351082004c00c880d0037000413e40198012000c0568a69053a01a44114013800e00040d18005003e004c017803307e207cc22a80628027002400181b100de20ec1d4813510820e842d4801307160ed4216864d04f6250c01a811480270024002803b10060092003c009000200843df80070012004c4248059009e01c403580368027007c02284d100261aea003c00900420064003884880330aac01b400780121efc13a80448003001c03780010032007c40040138bc600fa003c0090002010400381931e2a028c05e80df018239045bb40078012001c000804f1091001e0008bcd04e900060048041002601dc055801b001a1e7c4078193003e0004003808d0a0214dc437842d1b6a0dbc133826b107a1864021400780b20014344845300c50006006800700022d7c405401b8012010400980770156203401b801b0555004e0048003008200b403780750b521a340108027001a32f4407879f18b61adc2f88047011a0e84009826b092205f2023c003003e01bc1d4804d14c1009e004800300de01d42d48021003e20e43d1880d13ba2aec62d85f1098a009c04683a11a5a018422e40278006002403783a9000a29842e585131e62008c02b4021803e) (q (ReplayFast.packedGroup 3 0xca42d4881700b6091c12783a10c3213e4039400f800a001c00a800d002d002e00180050042001c000800b001a1f043cc806f07521f0c09a85a90f920e8462d845d138e2acc14d8de117b1002e0018021000a0004407806f18b60ea440881350b52205c1d0845d0d721aec32886910be20502002c0050026000400f801d006e13bc52f820f00ca07b2002c00b0f8200843cc87bb000a000400f8011004600c402b81a3001d0046358804b1182234c0e6802a8017000c0048021000e0014000800d03262334407879f06de07d40d1826904d6202c02883c30e1e316c0a98b7b02be1314266860f0016028c02a86ff0052) (ReplayFast.packedGroup 2 0x5d0012001c0028001011e006c0014007800e000c002818d00020da4194818a800b000c05e8f1500070084007800b00061f043cc87bb1912311462d800509a600e464383fa800b322435c8ab30d7602c421440038012000c007800b000e0014000800d11ee099c0d1801f00de2934408808f00ce)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u37 Z1913 37),Z2788⟩,⟨⟨(R u71 Z361 71),Z4130,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z594,Z1532,Z2388,Z3357⟩,⟨Z768,(R Z1658 u128 128),Z2590,Z3810⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,Z1077,(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R Z410 u137 137),Z4167,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u106 Z2262 106),(R u121 Z3136 121)⟩,⟨(R (R Z646 u69 69) u73 73),Z1548,Z2424,Z3430⟩,⟨Z790,Z1773,(R Z2646 u83 83),Z3907⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,Z1127,(R u120 Z2054 120),(R u120 Z2904 120)⟩,⟨Z493,(R u91 (R Z1392 u83 83) 91),(R u101 Z2317 101),(R Z3205 u128 128)⟩,⟨Z694,Z1581,Z2470,Z3609⟩,⟨Z808,Z1846,Z2700,Z3946⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4106,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),(R u106 Z2154 106),(R u121 Z2932 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1471 u30 30) u157 157),(R u106 Z2362 106),(R Z3260 u128 128)⟩,⟨(R u71 Z733 71),Z1606,(R u121 (R u81 Z2529 81) 121),Z3690⟩,⟨(R u84 Z901 84),(R u37 Z1885 37),Z2748,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4016,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R (R Z1049 u5 5) u17 17),(R u101 Z1933 101),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),Z2217,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z598,Z1536,Z2395,Z3382⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),Z2594,Z3820⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4054,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1088,(R u101 (R u71 Z1999 71) 101),(R u120 Z2837 120)⟩,⟨Z446,Z1331,Z2276,(R u121 Z3143 121)⟩,⟨Z653,Z1553,Z2434,Z3488⟩,⟨Z796,(R (R Z1814 u67 67) u97 97),(R u60 Z2655 60),Z3918⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4077,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1135 7),Z2059,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z519 u27 27),(R u91 Z1423 91),Z2333,Z3209⟩,⟨Z703,(R u91 Z1585 91),(R Z2485 u128 128),Z3632⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z1865,(R u37 Z2712 37),Z3952⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4112,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1184,(R u106 Z2164 106),(R u121 Z2937 121)⟩,⟨Z574,Z1482,(R u106 Z2368 106),Z3317⟩,⟨(R u71 Z742 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2547,Z3701⟩,⟨(R u84 Z1008 84),(R u101 Z1892 101),Z2762,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u81 Z1054 81),(R u101 Z1938 101),Z2797⟩,⟨⟨(R u71 Z370 71),Z4148,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),Z2221,(R u57 Z3111 57)⟩,⟨Z609,Z1540,Z2408,Z3388⟩,⟨Z776,(R Z1734 u42 42),(R (R Z2620 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4059,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1098 u30 30) u150 150),Z2024,Z2847⟩,⟨Z457,(R Z1337 u89 89),(R u37 Z2285 37),Z3158⟩,⟨(R (R Z675 u30 30) u142 142),Z1562,Z2450,Z3505⟩,⟨Z800,Z1822,(R u84 Z2677 84),Z3929⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4087,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1145 7),(R Z2086 u42 42),(R u57 Z2924 57)⟩,⟨(R (R Z541 u67 67) u73 73),(R u84 Z1431 84),Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z710 7),(R u91 Z1590 91),(R u57 Z2490 57),Z3645⟩,⟨Z883,Z1870,(R u101 Z2729 101),Z3958⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4118,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1206 u56 56),(R u106 Z2168 106),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z579,(R Z1496 u89 89),(R u106 Z2373 106),Z3322⟩,⟨(R u71 Z749 71),Z1634,Z2560,Z3743⟩,⟨(R u84 Z1014 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2773,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u81 Z1062 81),Z1957,Z2806⟩,⟨⟨(R u1 Z395 1),Z4156,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1296,(R u106 Z2253 106),(R u57 Z3118 57)⟩,⟨Z628,Z1544,Z2414,Z3420⟩,⟨Z782,(R u106 Z1752 106),(R Z2642 u83 83),Z3895⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4065,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1123,(R u120 Z2049 120),(R u120 Z2889 120)⟩,⟨(R u106 Z479 106),(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u101 Z2304 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z681,(R Z1574 u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨Z804,(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120),Z3941⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1158 71),(R u106 Z2144 106),(R u57 Z2928 57)⟩,⟨Z551,Z1447,(R u106 Z2356 106),Z3251⟩,⟨(R u7 Z720 7),Z1595,(R u121 Z2516 121),Z3666⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 Z1879 37),(R u101 Z2738 101),Z3964⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1213 84),Z2188,(R u121 (R u106 Z2980 106) 121)⟩,⟨Z586,Z1528,Z2382,Z3328⟩,⟨Z761,(R Z1654 u128 128),(R (R Z2566 u58 58) u178 178),Z3753⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u37 Z1908 37),(R u120 Z2781 120),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1025,(R u37 Z1915 37),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,Z2201,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z595,Z1533,Z2389,Z3359⟩,⟨Z769,(R u37 (R u1 Z1666 1) 37),Z2591,Z3813⟩⟩,⟨⟨⟨Z156,Z4050,Z156,Z156⟩,Z1080,(R u37 (R u7 Z1974 7) 37),(R u120 Z2833 120)⟩,⟨Z440,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 Z2264 106),(R u121 Z3137 121)⟩,⟨(R (R Z647 u69 69) u73 73),Z1550,Z2430,Z3445⟩,⟨Z791,Z1787,Z2647,Z3909⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1128,Z2055,(R (R u120 Z2906 120) u128 128)⟩,⟨Z497,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2325,(R Z3206 u128 128)⟩,⟨Z700,Z1582,(R Z2482 u128 128),Z3610⟩,⟨Z810,Z1848,(R u37 Z2703 37),Z3948⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u106 Z2156 106),(R u121 Z2933 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1472 u30 30) u157 157),Z2365,(R Z3261 u128 128)⟩,⟨(R u71 Z736 71),Z1614,(R u121 (R u81 Z2532 81) 121),Z3694⟩,⟨(R u84 Z903 84),(R u37 (R Z1888 u5 5) 37),Z2753,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u81 Z1050 81),(R u101 Z1934 101),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 (R u84 Z1226 84) 120),Z2218,Z3105⟩,⟨Z599,Z1537,Z2401,Z3384⟩,⟨Z773,Z1712,(R (R Z2615 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4055,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1089,(R u101 (R u71 Z2000 71) 101),(R u120 Z2839 120)⟩,⟨Z451,Z1332,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨Z659,Z1555,Z2435,Z3491⟩,⟨Z797,(R (R Z1817 u67 67) u97 97),(R u60 Z2661 60),Z3923⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4078,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1137 7),Z2064,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u91 Z525 91),(R u91 (R u84 Z1425 84) 91),Z2339,(R Z3210 u128 128)⟩,⟨Z704,(R u91 Z1586 91),(R Z2486 u128 128),Z3635⟩,⟨Z864,Z1867,(R u37 Z2714 37),Z3953⟩⟩,⟨⟨⟨Z334,Z4113,Z334,Z334⟩,Z1196,(R u106 Z2165 106),(R u121 Z2939 121)⟩,⟨Z575,Z1487,Z2369,Z3318⟩,⟨(R u71 Z745 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2548,Z3703⟩,⟨(R u84 Z1009 84),(R u101 Z1895 101),Z2770,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u81 Z1056 81),(R u101 Z1939 101),Z2798⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,(R u57 Z1245 57),Z2222,(R u57 Z3112 57)⟩,⟨Z618,Z1541,Z2409,Z3390⟩,⟨Z777,(R Z1737 u42 42),Z2632,Z3854⟩⟩,⟨⟨⟨Z261,Z4060,Z261,Z261⟩,(R (R Z1102 u30 30) u150 150),Z2029,Z2858⟩,⟨(R Z462 u42 42),(R Z1338 u89 89),(R u37 Z2287 37),Z3166⟩,⟨(R (R Z676 u30 30) u142 142),Z1563,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨Z801,Z1831,(R u120 Z2679 120),Z3935⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4089,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1146 7),(R u121 (R u106 Z2093 106) 121),(R u57 Z2925 57)⟩,⟨Z546,Z1432,Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R u91 Z1591 91),(R u57 Z2493 57),Z3661⟩,⟨Z884,(R u37 Z1873 37),(R u101 Z2732 101),Z3959⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1207 u20 20) u56 56),(R u106 Z2169 106),(R u121 Z2977 121)⟩,⟨Z581,(R Z1498 u89 89),(R u106 Z2374 106),Z3324⟩,⟨(R u71 Z751 71),Z1635,(R (R Z2562 u58 58) u178 178),Z3745⟩,⟨(R u84 Z1016 84),Z1905,(R Z2776 u56 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u81 Z1067 81),Z1958,Z2817⟩,⟨⟨(R u1 Z396 1),Z4157,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2254,(R u57 Z3123 57)⟩,⟨Z629,Z1545,Z2415,Z3424⟩,⟨Z785,(R u106 Z1755 106),(R Z2643 u83 83),Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4067,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1124,(R u120 Z2051 120),(R u120 Z2892 120)⟩,⟨(R u106 Z482 106),(R u91 (R (R Z1389 u83 83) u89 89) 91),(R u101 Z2310 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z682,(R Z1578 u27 27),Z2463,Z3547⟩,⟨Z805,(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120),Z3942⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),(R u106 Z2145 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z557,(R (R Z1468 u30 30) u157 157),Z2358,Z3257⟩,⟨(R u7 Z722 7),(R u91 Z1597 91),(R u121 Z2519 121),Z3668⟩,⟨(R u84 (R u81 Z894 81) 84),(R u37 Z1880 37),(R u101 Z2740 101),Z3965⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨Z587,Z1529,Z2383,Z3351⟩,⟨Z762,(R Z1655 u128 128),(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨(R u84 (R Z1020 u83 83) 84),(R u37 Z1909 37),(R u120 Z2783 120),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4012,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1032,(R Z1931 u166 166),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1223 120),Z2203,(R u121 Z3039 121)⟩,⟨Z596,Z1534,Z2392,Z3372⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),Z2592,Z3816⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,Z1082,(R u101 (R u71 Z1988 71) 101),(R u120 Z2834 120)⟩,⟨Z441,Z1326,Z2267,(R u121 Z3138 121)⟩,⟨(R (R Z651 u69 69) u73 73),Z1551,Z2432,Z3446⟩,⟨Z794,Z1799,(R u60 Z2649 60),Z3911⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4073,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1129,(R u120 Z2056 120),(R (R u120 Z2907 120) u128 128)⟩,⟨Z500,(R u91 Z1421 91),Z2329,(R Z3207 u128 128)⟩,⟨Z701,Z1583,Z2483,Z3612⟩,⟨(R u81 (R u65 Z843 65) 81),Z1855,(R u37 Z2706 37),Z3949⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1177 u83 83),(R u106 Z2158 106),(R u121 Z2935 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1475,(R u106 Z2366 106),(R Z3262 u128 128)⟩,⟨(R u71 Z739 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2541,Z3696⟩,⟨(R u84 Z905 84),(R u101 Z1889 101),Z2758,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 (R u84 Z1227 84) 120),Z2219,(R u57 Z3106 57)⟩,⟨Z602,Z1538,Z2404,Z3385⟩,⟨Z774,Z1724,(R (R Z2616 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4057,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1095,Z2011,(R u120 Z2841 120)⟩,⟨Z452,(R Z1335 u89 89),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨Z665,Z1556,Z2437,Z3500⟩,⟨Z798,Z1818,(R u120 Z2674 120),Z3925⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4079,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u91 Z529 91),(R u91 Z1426 91),Z2343,Z3211⟩,⟨Z705,Z1588,(R Z2487 u128 128),Z3641⟩,⟨Z881,Z1868,(R u37 Z2716 37),Z3954⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4116,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1204 u20 20) u56 56),(R u106 Z2166 106),(R u121 Z2940 121)⟩,⟨Z576,(R Z1494 u89 89),Z2371,Z3319⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3704⟩,⟨(R u84 Z1011 84),(R u101 Z1896 101),Z2771,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1058,(R u101 Z1940 101),Z2799⟩,⟨⟨(R u1 Z389 1),Z4152,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),(R u106 Z2250 106),(R u57 Z3116 57)⟩,⟨(R Z621 u5 5),Z1542,Z2411,Z3412⟩,⟨Z778,(R u106 Z1749 106),Z2637,Z3866⟩⟩,⟨⟨⟨Z264,Z4063,Z264,Z264⟩,Z1104,(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨(R Z465 u42 42),(R Z1339 u89 89),(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z677 u30 30) u142 142),Z1568,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z802,(R (R Z1839 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120),Z3937⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4091,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1148 7),(R u121 (R u106 Z2096 106) 121),(R u57 Z2926 57)⟩,⟨Z547,(R u84 Z1434 84),(R Z2351 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u91 Z1592 91),(R u57 Z2499 57),Z3663⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 Z1874 37),(R u101 Z2734 101),Z3961⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4120,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1209 84),Z2170,(R u121 (R u106 Z2978 106) 121)⟩,⟨Z583,(R Z1499 u89 89),Z2375,Z3325⟩,⟨Z758,Z1646,(R (R Z2563 u58 58) u178 178),Z3746⟩,⟨(R u84 (R Z1017 u83 83) 84),(R u37 Z1906 37),(R Z2777 u56 56),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨(R u1 Z401 1),Z4160,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2256,(R u57 Z3124 57)⟩,⟨Z635,Z1546,Z2418,Z3425⟩,⟨Z787,(R (R Z1761 u66 66) u97 97),(R Z2644 u83 83),Z3901⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4068,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1125,Z2052,(R u120 Z2897 120)⟩,⟨(R u106 Z485 106),(R u91 (R Z1390 u89 89) 91),(R u101 Z2313 101),Z3193⟩,⟨Z690,(R Z1579 u27 27),Z2466,Z3550⟩,⟨Z806,(R (R Z1844 u44 44) u164 164),(R u84 Z2689 84),Z3944⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R u106 Z2148 106),(R u121 Z2930 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),Z2359,(R Z3258 u128 128)⟩,⟨(R u7 Z723 7),(R u91 Z1598 91),(R u121 (R u81 Z2523 81) 121),Z3670⟩,⟨(R u81 Z895 81),(R u37 Z1882 37),(R u101 Z2742 101),Z3966⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4128,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z588,Z1530,Z2385,Z3352⟩,⟨Z764,(R Z1656 u128 128),Z2588,Z3757⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u37 Z1910 37),Z2784,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1046 u5 5) u17 17),(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1224 120),Z2214,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z597,Z1535,Z2394,Z3375⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2593,Z3818⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4053,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1083,(R u101 (R u71 Z1997 71) 101),(R u120 Z2836 120)⟩,⟨Z443,Z1328,(R Z2274 u124 124),(R u121 Z3142 121)⟩,⟨Z652,Z1552,Z2433,Z3469⟩,⟨Z795,(R (R Z1813 u67 67) u97 97),Z2650,Z3915⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4074,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1132 7),(R u120 Z2057 120),(R u120 Z2908 120)⟩,⟨(R Z514 u27 27),(R u91 (R u84 Z1422 84) 91),Z2332,(R Z3208 u128 128)⟩,⟨Z702,(R u91 Z1584 91),(R Z2484 u128 128),Z3613⟩,⟨(R u81 (R u65 Z856 65) 81),Z1858,(R u37 Z2710 37),Z3950⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R u106 Z2161 106),(R u121 Z2936 121)⟩,⟨Z573,Z1476,(R u106 Z2367 106),Z3263⟩,⟨(R u71 Z740 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2542,Z3697⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u101 Z1891 101),Z2760,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1053,(R u101 Z1937 101),Z2796⟩,⟨⟨(R u71 Z369 71),Z4147,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1228 120),Z2220,(R u57 Z3110 57)⟩,⟨Z605,Z1539,Z2406,Z3386⟩,⟨Z775,Z1728,(R (R Z2618 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4058,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1097 u30 30) u150 150),Z2022,Z2843⟩,⟨Z454,(R Z1336 u89 89),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1557,Z2439,Z3501⟩,⟨Z799,Z1819,Z2676,Z3927⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨(R u91 Z538 91),(R u91 (R u84 Z1428 84) 91),Z2344,Z3231⟩,⟨(R u7 Z707 7),Z1589,Z2488,Z3644⟩,⟨Z882,Z1869,(R Z2722 u181 181),Z3955⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4117,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1205 u20 20) u56 56),(R u106 Z2167 106),(R u121 Z2942 121)⟩,⟨Z577,(R Z1495 u89 89),(R u106 Z2372 106),Z3321⟩,⟨(R u71 Z748 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2554,Z3742⟩,⟨(R u84 Z1012 84),(R u101 Z1901 101),Z2772,Z3979⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4026,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u81 Z1060 81),(R u101 Z1941 101),Z2804⟩,⟨⟨(R u1 Z392 1),Z4153,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1288,(R u106 Z2251 106),(R u57 Z3117 57)⟩,⟨(R Z625 u5 5),Z1543,Z2412,Z3415⟩,⟨Z780,Z1750,Z2641,Z3868⟩⟩,⟨⟨⟨Z267,Z4064,Z267,Z267⟩,Z1120,(R Z2035 u56 56),(R u120 Z2888 120)⟩,⟨Z478,(R u91 Z1386 91),(R u37 Z2291 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z678 u30 30) u142 142),Z1569,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨Z803,(R (R Z1840 u44 44) u164 164),(R u84 Z2683 84),Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4093,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨Z548,(R u84 Z1437 84),(R Z2354 u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1594,(R Z2511 u17 17),Z3665⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1875 37),(R u101 Z2736 101),Z3962⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4121,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,Z2183,(R u121 Z2979 121)⟩,⟨Z584,Z1527,Z2379,Z3327⟩,⟨Z759,Z1653,(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨(R u84 (R Z1018 u83 83) 84),(R u37 Z1907 37),(R u120 Z2780 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z402 1),Z4161,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2260 106),(R u121 Z3132 121)⟩,⟨Z641,Z1547,Z2420,Z3427⟩,⟨Z788,Z1765,(R Z2645 u83 83),Z3903⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,Z1126,(R u120 Z2053 120),(R u120 Z2901 120)⟩,⟨(R (R Z487 u66 66) u73 73),(R u91 (R (R Z1391 u83 83) u89 89) 91),(R u101 Z2316 101),Z3204⟩,⟨Z692,(R u91 Z1580 91),Z2468,Z3551⟩,⟨Z807,Z1845,(R u120 (R u84 Z2692 84) 120),Z3945⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),(R u106 Z2150 106),(R u121 Z2931 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),(R u106 Z2361 106),(R Z3259 u128 128)⟩,⟨(R u7 Z725 7),Z1603,(R u121 Z2525 121),Z3689⟩,⟨(R u81 Z899 81),(R u37 Z1883 37),(R u101 Z2746 101),Z3968⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4129,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨Z593,Z1531,Z2386,Z3353⟩,⟨Z765,(R Z1657 u128 128),Z2589,Z3773⟩,⟨(R u84 Z1022 84),(R u37 Z1911 37),Z2786,Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
