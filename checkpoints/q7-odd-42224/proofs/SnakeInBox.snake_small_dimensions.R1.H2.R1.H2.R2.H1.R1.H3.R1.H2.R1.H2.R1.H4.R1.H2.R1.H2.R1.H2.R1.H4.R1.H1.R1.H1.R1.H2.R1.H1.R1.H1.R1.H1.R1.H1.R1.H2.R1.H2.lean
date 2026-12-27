import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s810027 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1477237857751449668) (lf 3408169) (lf 9518817198302440767492)) (node (lf 117108257235077) (lf 136903762043033) (lf 3383707) (lf 117108257235077)) (node (lf 1351717) (lf 128108608413863) (lf 15033876576) (lf 1351717)) (node (lf 20669964308) (lf 9445818464106941382832) (lf 20669964308) (lf 20669964308))) (node (node (lf 581639) (lf 14832738501) (lf 3473729) (lf 581639)) (node (lf 10330320810210796666888) (lf 53332555767885) (lf 2031751) (lf 10330320810210796666888)) (node (lf 1026913085091496068) (lf 136905372803303) (lf 16644522042) (lf 1026913085091496068)) (node (lf 855785096552431766) (lf 16980599019) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1302673) (lf 62128917192721) (lf 3539285) (lf 1302673)) (node (lf 2214813717) (lf 123710025162911) (lf 16644243480) (lf 2214813717)) (node (lf 8560118009301034123400) (lf 62129722662989) (lf 16107823216) (lf 8560118009301034123400)) (node (lf 9224227824150620029098) (lf 1153060609606910172) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 10403111059) (lf 990910679573217428) (lf 3441009) (lf 10403111059)) (node (lf 6509830161) (lf 15369789603) (lf 138549740404776) (lf 6509830161)) (node (lf 925745) (lf 7584210991) (lf 16913186940) (lf 925745)) (node (lf 1728707) (lf 3350935) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335431) (lf 1477237857751433224) (lf 3391789) (lf 1335431)) (node (lf 1237015) (lf 136904298930329) (lf 11274616839) (lf 1237015)) (node (lf 6778331173) (lf 1071984270166999206) (lf 2031798) (lf 6778331173)) (node (lf 103916265447589) (lf 1859763) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 1630343) (lf 778319) (lf 3227975) (lf 1630343)) (node (lf 1261025489527668744) (lf 8389369941) (lf 12215058456) (lf 1261025489527668744)) (node (lf 127005875314855) (lf 132506789388457) (lf 14228676692) (lf 127005875314855)) (node (lf 101717107875993) (lf 16846119099) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1433735) (lf 14295916691) (lf 3473761) (lf 1433735)) (node (lf 14966595743) (lf 1585320401457348688) (lf 102265856147496) (lf 14966595743)) (node (lf 1351106279309082636) (lf 8389501005) (lf 14363033684) (lf 1351106279309082636)) (node (lf 16912982202) (lf 1153060608667254972) (lf 16912982202) (lf 16912982202))) (node (node (lf 1220629) (lf 119311441649815) (lf 3539313) (lf 1220629)) (node (lf 6509830161) (lf 59930162274341) (lf 116560312827956) (lf 6509830161)) (node (lf 132503030800529) (lf 62129856913457) (lf 16644833376) (lf 132503030800529)) (node (lf 6778626117) (lf 3514795) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 873787397950718084) (lf 1925325) (lf 3473717) (lf 873787397950718084)) (node (lf 118208171548823) (lf 6376104027) (lf 1597575) (lf 118208171548823)) (node (lf 6778298373) (lf 1908841) (lf 12482895930) (lf 6778298373)) (node (lf 846777897163571348) (lf 141303956185273) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 2751602697) (lf 1827023) (lf 3490121) (lf 2751602697)) (node (lf 7969822190145161576596) (lf 123709890928845) (lf 10201194520) (lf 7969822190145161576596)) (node (lf 10920688686960707141640) (lf 16040960235) (lf 2031683) (lf 10920688686960707141640)) (node (lf 136901614280857) (lf 25502392428) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 82209907429036952849055752) (lf 51132995510293) (lf 3375461) (lf 82209907429036952849055752)) (node (lf 14966579351) (lf 141302345490653) (lf 13892911144) (lf 14966579351)) (node (lf 12819226795) (lf 139104396091621) (lf 131955623329876) (lf 12819226795)) (node (lf 2621488) (lf 141304224751841) (lf 2621488) (lf 2621488))) (node (node (lf 3556974613) (lf 972895731106496662) (lf 3375485) (lf 3556974613)) (node (lf 123156108132496) (lf 1603340847750348836) (lf 15436513332) (lf 123156108132496)) (node (lf 12550840499) (lf 13577312605488242360368) (lf 16644866148) (lf 12550840499)) (node (lf 954875284410613892) (lf 3260687) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 11074183301) (lf 1925315) (lf 3350935) (lf 11074183301)) (node (lf 6715326495144419672198) (lf 9224371956933029675162) (lf 15301927012) (lf 6715326495144419672198)) (node (lf 99517145063557) (lf 7584161833) (lf 123157785346106) (lf 99517145063557)) (node (lf 101717107859607) (lf 140754200363192) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 684626317392527492) (lf 62128917192781) (lf 3391829) (lf 684626317392527492)) (node (lf 3959676955) (lf 1826911) (lf 123155503644696) (lf 3959676955)) (node (lf 128104447402121) (lf 62129722712165) (lf 1753295) (lf 128104447402121)) (node (lf 21072666666) (lf 141304224768221) (lf 21072666666) (lf 21072666666))) (node (node (lf 11879587985) (lf 1531274456545656852) (lf 3506533) (lf 11879587985)) (node (lf 2214846489) (lf 9445746397716005191840) (lf 125355600674856) (lf 2214846489)) (node (lf 1450033) (lf 1080994218402152652) (lf 15302574180) (lf 1450033)) (node (lf 21475229728) (lf 141303889133792) (lf 21475229728) (lf 21475229728))) (node (node (lf 99516071190675) (lf 136903762043093) (lf 3473789) (lf 99516071190675)) (node (lf 11476967587) (lf 1062977070778040516) (lf 12483739706) (lf 11476967587)) (node (lf 12282388643) (lf 141303419347121) (lf 16913318012) (lf 12282388643)) (node (lf 963883583311200390) (lf 3408153) (lf 963883583311200390) (lf 963883583311200390))))) (node (node (node (node (lf 1204357) (lf 1477224662940811272) (lf 3424553) (lf 1204357)) (node (lf 117110136316053) (lf 136904298930389) (lf 3539327) (lf 117110136316053)) (node (lf 2751766563) (lf 131407143526599) (lf 15302312036) (lf 2751766563)) (node (lf 169328347742228) (lf 9445818463007429755056) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 1122439) (lf 15906480325) (lf 3506497) (lf 1122439)) (node (lf 1261025489527685140) (lf 68725987057749) (lf 16912539772) (lf 1261025489527685140)) (node (lf 1368103) (lf 132506789404841) (lf 138550948364346) (lf 1368103)) (node (lf 101717107974313) (lf 16980599003) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1433745) (lf 132506252353741) (lf 3375457) (lf 1433745)) (node (lf 6241394715) (lf 1008928926708908190) (lf 138548666662936) (lf 6241394715)) (node (lf 8560118009301034107016) (lf 7584194661) (lf 2031695) (lf 8560118009301034107016)) (node (lf 9224218816401005428890) (lf 1153060609606910140) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 14161207443) (lf 972894631594852500) (lf 3457393) (lf 14161207443)) (node (lf 794657) (lf 15772475619) (lf 12215287860) (lf 794657)) (node (lf 7583703081) (lf 132507192058031) (lf 125359358771296) (lf 7583703081)) (node (lf 1859779) (lf 3416479) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1335443) (lf 12175328519692063703106) (lf 3375413) (lf 1335443)) (node (lf 1252017190627065862) (lf 1008925627905638552) (lf 11275395112) (lf 1252017190627065862)) (node (lf 29139809902597) (lf 1044962122311188646) (lf 16912924796) (lf 29139809902597)) (node (lf 103916265447573) (lf 1728691) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1122313) (lf 909391) (lf 3342663) (lf 1122313)) (node (lf 119307280507017) (lf 123709890978005) (lf 102264782405656) (lf 119307280507017)) (node (lf 127005875298467) (lf 136904835899561) (lf 15302418532) (lf 127005875298467)) (node (lf 136901614297257) (lf 1135045110511911098) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1695919) (lf 14698602707) (lf 3490145) (lf 1695919)) (node (lf 10671579287) (lf 12986944728738600452128) (lf 11274838056) (lf 10671579287)) (node (lf 3288719403) (lf 132507057873125) (lf 123159530176596) (lf 3288719403)) (node (lf 105015911309487) (lf 909407) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 1677893651) (lf 122609976533143) (lf 3252619) (lf 1677893651)) (node (lf 123705863954585) (lf 1603340847951945796) (lf 14362771508) (lf 123705863954585)) (node (lf 97318457376912) (lf 13577312605488510992464) (lf 138553498501216) (lf 97318457376912)) (node (lf 6778691653) (lf 3547567) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 10000343173) (lf 1794255) (lf 3506485) (lf 10000343173)) (node (lf 118209782161559) (lf 6241869851) (lf 1695879) (lf 118209782161559)) (node (lf 99517145063587) (lf 7584161893) (lf 13893058618) (lf 99517145063587)) (node (lf 828761849185206420) (lf 141303956054201) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 2751668233) (lf 1958095) (lf 3195211) (lf 2751668233)) (node (lf 7969822186296669536392) (lf 139103322218709) (lf 13892780056) (lf 7969822186296669536392)) (node (lf 10920940892388331929608) (lf 15906726059) (lf 2031811) (lf 10920940892388331929608)) (node (lf 136901614182553) (lf 25502392412) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 10805715081) (lf 186923151433796) (lf 3391845) (lf 10805715081)) (node (lf 14966841503) (lf 141302345490593) (lf 116559507521576) (lf 14966841503)) (node (lf 12819226791) (lf 132507057823949) (lf 16644735060) (lf 12819226791)) (node (lf 2621472) (lf 141304224686305) (lf 2621472) (lf 2621472))) (node (node (lf 5704458261) (lf 999917878962077846) (lf 3391869) (lf 5704458261)) (node (lf 1335331) (lf 13134568226422339960868) (lf 131953475846196) (lf 1335331)) (node (lf 12148170915) (lf 13577312604388730732592) (lf 138553766936676) (lf 12148170915)) (node (lf 1026932878448541828) (lf 3326223) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 13221666949) (lf 1053962173398220994) (lf 3375425) (lf 13221666949)) (node (lf 7895918115861830975622) (lf 1810525) (lf 1884295) (lf 7895918115861830975622)) (node (lf 125906229469349) (lf 132506789404901) (lf 125356808634426) (lf 125906229469349)) (node (lf 855785096552530086) (lf 140754200232120) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 756683911430455428) (lf 7584096337) (lf 3424597) (lf 756683911430455428)) (node (lf 3959644179) (lf 6510338139) (lf 125354526933016) (lf 3959644179)) (node (lf 6789194545579406164104) (lf 7584194667) (lf 15034081376) (lf 6789194545579406164104)) (node (lf 21072666650) (lf 141304224653533) (lf 21072666650) (lf 21072666650))) (node (node (lf 1543675923) (lf 119311307530437) (lf 3539301) (lf 1543675923)) (node (lf 6509830175) (lf 9445746396616225063072) (lf 15436415016) (lf 6509830175)) (node (lf 7583703087) (lf 1135037413930598604) (lf 1884374) (lf 7583703087)) (node (lf 581699) (lf 3227907) (lf 581699) (lf 581699))) (node (node (lf 117108257235091) (lf 119311441764505) (lf 3506557) (lf 117108257235091)) (node (lf 12013838499) (lf 1062977070778040484) (lf 1695926) (lf 12013838499)) (node (lf 12282388627) (lf 9445818464107210014928) (lf 16644964464) (lf 12282388627)) (node (lf 1035941177349128326) (lf 3424537) (lf 1035941177349128326) (lf 1035941177349128326))))) (node (node (node (node (lf 1597573) (lf 1477237857080344584) (lf 3457321) (lf 1597573)) (node (lf 117110136283269) (lf 123709622493337) (lf 10200743943) (lf 117110136283269)) (node (lf 29139809902627) (lf 131407143297191) (lf 1884342) (lf 29139809902627)) (node (lf 169328347742228) (lf 2056419) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 1237127) (lf 15906611405) (lf 3522881) (lf 1237127)) (node (lf 1261021641035644936) (lf 6510321749) (lf 92369177608216) (lf 1261021641035644936)) (node (lf 100616656707747) (lf 136904835915945) (lf 1695939) (lf 100616656707747)) (node (lf 101717107974297) (lf 16980598971) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1695889) (lf 14430150867) (lf 3408225) (lf 1695889)) (node (lf 6241296397) (lf 1004422578034032798) (lf 98967321215016) (lf 6241296397)) (node (lf 3959808043) (lf 8389533805) (lf 2031823) (lf 3959808043)) (node (lf 139100906021045) (lf 1153060609606779068) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013756563) (lf 990910679573102740) (lf 3482023) (lf 12013756563)) (node (lf 2214797329) (lf 15504007331) (lf 102266661453876) (lf 2214797329)) (node (lf 7583703057) (lf 1080995317913600174) (lf 15436873824) (lf 7583703057)) (node (lf 1613893) (lf 3449251) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597587) (lf 1695949) (lf 3391797) (lf 1597587)) (node (lf 100615582834835) (lf 1117015867454554264) (lf 12482723847) (lf 100615582834835)) (node (lf 55528894308389) (lf 1071984270166769830) (lf 12482797626) (lf 55528894308389)) (node (lf 103915996881045) (lf 137454121795762) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 22541666164741) (lf 1712335) (lf 3424585) (lf 22541666164741)) (node (lf 6789122479188201341064) (lf 139103322218715) (lf 10201096216) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 136905372803241) (lf 1884355) (lf 127005875364007)) (node (lf 136901614297241) (lf 2072701) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 927837191354318982) (lf 14430134419) (lf 3514795) (lf 927837191354318982)) (node (lf 12819095707) (lf 1585320401457250336) (lf 13087604776) (lf 12819095707)) (node (lf 12819243183) (lf 139104396091627) (lf 125358553464916) (lf 12819243183)) (node (lf 105015844126878) (lf 25636487262) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 46732801122323) (lf 999917878962176198) (lf 3449251) (lf 46732801122323)) (node (lf 123705863905425) (lf 1603340847951945764) (lf 123157382692916) (lf 123705863905425)) (node (lf 131953275027600) (lf 13577312605488510992432) (lf 15436906596) (lf 131953275027600)) (node (lf 125908377247941) (lf 3211535) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074084997) (lf 1925327) (lf 3522869) (lf 11074084997)) (node (lf 118209782145171) (lf 14967087323) (lf 14227767303) (lf 118209782145171)) (node (lf 125905424130211) (lf 62129454227497) (lf 116560715481146) (lf 125905424130211)) (node (lf 846776247694688404) (lf 136904835801273) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 92918464454789) (lf 1712209) (lf 3244363) (lf 92918464454789)) (node (lf 7969822190145161576584) (lf 139103322218701) (lf 116558433779736) (lf 7969822190145161576584)) (node (lf 10920940892388331913224) (lf 16846282987) (lf 16913031292) (lf 10920940892388331913224)) (node (lf 833265998702641304) (lf 208915598770268) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 11879456905) (lf 186923151433748) (lf 3424613) (lf 11879456905)) (node (lf 1318945) (lf 9445746397716005191888) (lf 14362673192) (lf 1318945)) (node (lf 16040452263) (lf 139104396091597) (lf 138552693194836) (lf 16040452263)) (node (lf 21475229728) (lf 141303956250849) (lf 21475229728) (lf 21475229728))) (node (node (lf 46732801155093) (lf 999917328870719638) (lf 3416479) (lf 46732801155093)) (node (lf 2886000675) (lf 130307766132933) (lf 16644472884) (lf 2886000675)) (node (lf 12148170899) (lf 141303419363565) (lf 16108011632) (lf 12148170899)) (node (lf 1630279) (lf 3490065) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221798021) (lf 1679437) (lf 3408193) (lf 13221798021)) (node (lf 1253401) (lf 53332555817045) (lf 16107233392) (lf 1253401)) (node (lf 125905424130181) (lf 136904835916005) (lf 15436562490) (lf 125905424130181)) (node (lf 855785096552530070) (lf 136904768684216) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 139277) (lf 6510223377) (lf 3473749) (lf 139277)) (node (lf 6107389979) (lf 6510338079) (lf 15436283928) (lf 6107389979)) (node (lf 8560118009301034123428) (lf 8389501035) (lf 15302516836) (lf 8560118009301034123428)) (node (lf 105016045559979) (lf 141304224653501) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 10134659219) (lf 119311307415701) (lf 3285391) (lf 10134659219)) (node (lf 270361) (lf 15504023779) (lf 131952670539816) (lf 270361)) (node (lf 401449) (lf 1957999) (lf 16107880560) (lf 401449)) (node (lf 1614019) (lf 3252619) (lf 1614019) (lf 1614019))) (node (node (lf 117110136283283) (lf 136904298930391) (lf 3539325) (lf 117110136283283)) (node (lf 15235063971) (lf 1044961022799544484) (lf 14228570196) (lf 15235063971)) (node (lf 1482805) (lf 8892402629997261095088) (lf 138554572243056) (lf 1482805)) (node (lf 7047094341) (lf 3490073) (lf 7047094341) (lf 7047094341))))) (node (node (node (node (lf 1204359) (lf 1477237857751449608) (lf 3522857) (lf 1204359)) (node (lf 954846693886673028) (lf 136903762026649) (lf 10201653272) (lf 954846693886673028)) (node (lf 3557105701) (lf 1071984270166999238) (lf 16107618416) (lf 3557105701)) (node (lf 103915996995733) (lf 2056403) (lf 103915996995733) (lf 103915996995733))) (node (node (lf 1368199) (lf 647239) (lf 3547567) (lf 1368199)) (node (lf 1261025489527685128) (lf 8389402717) (lf 98966247473176) (lf 1261025489527685128)) (node (lf 100617059377319) (lf 136905372803301) (lf 14227767363) (lf 100617059377319)) (node (lf 136901614297269) (lf 16846250171) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1302663) (lf 14698586323) (lf 3440993) (lf 1302663)) (node (lf 12819112095) (lf 1843297) (lf 12215189544) (lf 12819112095)) (node (lf 58827831894059) (lf 8389501029) (lf 16913129596) (lf 58827831894059)) (node (lf 12685099188) (lf 1139548160517701820) (lf 12685099188) (lf 12685099188))) (node (node (lf 7748434236364146507923) (lf 119311441748167) (lf 3506545) (lf 7748434236364146507923)) (node (lf 6509830169) (lf 1876069) (lf 13893009460) (lf 6509830169)) (node (lf 132503030849705) (lf 1974385) (lf 131956428636256) (lf 132503030849705)) (node (lf 5704884293) (lf 3482023) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 1597603) (lf 1794253) (lf 3424565) (lf 1597603)) (node (lf 118207768879251) (lf 1794139) (lf 12483354682) (lf 118207768879251)) (node (lf 6778429477) (lf 1071983720075411622) (lf 13087752250) (lf 6778429477)) (node (lf 846777897163571364) (lf 141303956185305) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1677860873) (lf 1695943) (lf 3457353) (lf 1677860873)) (node (lf 7969714099905612644488) (lf 139103053766869) (lf 13087473688) (lf 7969714099905612644488)) (node (lf 1384489) (lf 1080992019110461608) (lf 16107724912) (lf 1384489)) (node (lf 136901614280873) (lf 208915598770268) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 3288473609) (lf 1744981) (lf 3539297) (lf 3288473609)) (node (lf 12819095703) (lf 1585320401323032608) (lf 11274936360) (lf 12819095703)) (node (lf 16040468655) (lf 139104127639781) (lf 15436775508) (lf 16040468655)) (node (lf 21475229728) (lf 141304224751857) (lf 21475229728) (lf 21475229728))) (node (node (lf 1677893637) (lf 999917878962176150) (lf 3219847) (lf 1677893637)) (node (lf 88521290481808) (lf 1603338648727093284) (lf 125356405981236) (lf 88521290481808)) (node (lf 12282405043) (lf 13577312605488510795824) (lf 131956697071716) (lf 12282405043)) (node (lf 125908377182341) (lf 3244303) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221568645) (lf 1794243) (lf 3359035) (lf 13221568645)) (node (lf 118209782210711) (lf 16846151899) (lf 14228185172) (lf 118209782210711)) (node (lf 125906229436579) (lf 7047258153) (lf 14362820666) (lf 125906229436579)) (node (lf 846777897163456660) (lf 140754200363224) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 92919001325701) (lf 7583965261) (lf 3342667) (lf 92919001325701)) (node (lf 7969822190145161560200) (lf 139103053717709) (lf 14362542104) (lf 7969822190145161560200)) (node (lf 101716705222823) (lf 1941613) (lf 14228774996) (lf 101716705222823)) (node (lf 1116994424628641944) (lf 141304224768237) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 14026940553) (lf 186922681532436) (lf 3457381) (lf 14026940553)) (node (lf 270367) (lf 8302034753247350751392) (lf 123156577386536) (lf 270367)) (node (lf 16040583343) (lf 139104127590605) (lf 15034138720) (lf 16040583343)) (node (lf 21475229728) (lf 141304157569248) (lf 21475229728) (lf 21475229728))) (node (node (lf 5704687637) (lf 123709622509781) (lf 3441021) (lf 5704687637)) (node (lf 11208532131) (lf 128108474179749) (lf 138550545711156) (lf 11208532131)) (node (lf 12550856883) (lf 141303419363505) (lf 2031846) (lf 12550856883)) (node (lf 1468216364241534982) (lf 3277079) (lf 1468216364241534982) (lf 1468216364241534982)))) (node (node (node (lf 188423) (lf 14027432133) (lf 3440961) (lf 188423)) (node (lf 10330320810210796666888) (lf 8389369947) (lf 2031623) (lf 10330320810210796666888)) (node (lf 125906229436549) (lf 128108608659625) (lf 131953878499386) (lf 125906229436549)) (node (lf 828762948696850582) (lf 1153058409375531192) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 9961593105864873607174) (lf 7583965201) (lf 3490133) (lf 9961593105864873607174)) (node (lf 119857371898002) (lf 123710025195735) (lf 131951596797976) (lf 119857371898002)) (node (lf 8560118005452542083208) (lf 68727060930661) (lf 1884367) (lf 8560118005452542083208)) (node (lf 138001528627387) (lf 141304224522429) (lf 138001528627387) (lf 138001528627387))) (node (node (lf 10403094675) (lf 990910679573217476) (lf 3408241) (lf 10403094675)) (node (lf 6509830169) (lf 15772459235) (lf 16644374568) (lf 6509830169)) (node (lf 7583703081) (lf 7584211051) (lf 2031830) (lf 7583703081)) (node (lf 1630403) (lf 3326211) (lf 1630403) (lf 1630403))) (node (node (lf 99516071190661) (lf 123709622509721) (lf 3359103) (lf 99516071190661)) (node (lf 8338730055520019054755) (lf 1062975421309026468) (lf 1753270) (lf 8338730055520019054755)) (node (lf 20669964324) (lf 9445818464107209818288) (lf 16913465468) (lf 20669964324)) (node (lf 5436383241) (lf 3522841) (lf 5436383241) (lf 5436383241))))))
set_option maxRecDepth 524288 in
private def p810027 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcdc1ae836c88bf12a433584b7094e069c1cc845f097e0c8425e445f82be069c1cc8311073609f425c823b08be12ec2e784bc88bf0d0c084837308be18aa335c3cf097e058c1e884b90cd308ec15280e30b97172c0ea461f863a0b741e7816f034e187c1858307071a04ac0968365049a0784198811f05f5199e16e83df07de0dcc1b8833706ba0be418381e50c9707d410044a3800a128a1f0c00507c1182e15d82bd0bb5161e0198319026914d6006842e8a67161420e81d08a5f12bc296c41d0b0a169a295c03302c60c6431a4529879e0c841cc45258412094612882ce899b04042c344af82ba0742251c00f001a143a24ec0330c310f86007800d0899089e11383e10041126606e81d9083e0fec24bc0730c49124e18e82dd05fa0bec11181f0892301cc06e81d3083e0fec312423d879e01461908396807b00f411e8050890f042409a446f870e0982236c2df071911ae26c833f09b9004624e801088cb128c2324463890e118a226c4a1089910ce24b85288863126c219442f893210c220cc48b085d07de1d181f68437124c10d41df8052077a0fcc22f03f107ee11781fa83b7124c20c4021844e076c010421b8922086a007c00f04350016002821a801b003410d40118a5e0042232c5350021118e2578010889b14cc00844338a5a0042218c52b002110be2668010883314940084217842e00420efc1df002107860f0801083bb077400841e383c60042000c419000110a62358428884f11bc2194407884e101a216c46d08590146226805087eb113421843ef88ca118a1efc465085d01461fa8050807f0fbc01f400187be00022d6c1a30b5903b600280ec8bef07742fb458983c616220fbc2470c95008601081f68117007c04544818462182a0f8c1dd03e100ee011803a8073008c01c4099804a0262161c231058507ce0ee81f286cb08cc1b242c584620b120fcc1df03f107ee0ef81fa80c3009403043f187e200fa22ec2a908b9105e24084168bcf01642f34665812a0672331c4770765198604b819c8c8f191c1d9465f894a043425d465d821a15ba175c1eb05d5117603b860281230244160827287e311741f8465b846608bc1864659804e00a41864657846608b41c04655868e0d142b7465385ba0c1a301c181081f103c30183b28ca309c4139824b0585193e13e826e8b5306042d482548b830cb42e04437854e0eca105c437041519360868315026916c60d385b0839f073c053464b855e0a622f2c19f033a054c2f2464983260e2c13146478bf60952322c27d0735190e1d886418b760dca2f5c1250135115e175840d8bd6115a1ffc33f07610fee23683fa87d70fac1ff43ed87da00fa202c40d01510f9e1f384048c7f04a40cd440388da100a31ec31b05f518ee03986268b97172c1674639879e164a31bc13507bb075c1ee84028c6b08ec073820903ae18ce1ee842c8c6302540cf4435886a082a317c4530801187e1d0838507320c1c18583cf0c3d18b604982708c5707ac18982f284b307ac12c462981260672313c0df0c4b00cc0544623835a1886144839a8c3f05541b2461d80ea095a30dc12503350bfe0f682fe87fb11341fe4589870a0b7c2c483c0839f073c304c3dd07f503b6304811d027e0bec17e8223002e07c2075c0eb01d9186618c823b040d185e049819e8c2b0c4408782f28c270ec42ce81d08bf306f40e445f78bee0f0c11085f88c23039c2e683b08c1f0acc14182648c1b01d40c2460b819201640264609823a07bc17e460781aa074a302c3350719059e0b3804c8483059412083728c0711b423b45f787920f141a683550bed1806177858f8b1e05fa2ffc4f5021a15c22fec155029e05022fdc477087711b421d44338866082a2fcc3a10bef0e8c10d45f585460b3a2f9c2dd05f117c61a882fa81df0b5416d80c901dd17be1118221078110e6094813e87c70f8c21c45ed868e0ec22f5c46508f117a60928179033d060e0c1858f05dd179e0a685e5818e013223ac37305e6117e22f845388ea114a2f1c113031d170e15285c2881311d420445c3859e170c21c45e18b0a10722e0c3cf073d14a6294801088ab11b422a450f8a1e123c00843e387c617022efc31d072d177613c839a8bb700fc10583ed08de10ca04dc19b033e033c04d45d9884a07622ebc1e504c5175619383968ba70a0c2e8c2b304c1173e18e83988b9b16740ec45cb8846112e226844a8b930e3c17b82628b8f06c42e2c287073911ce23985c388ea11122e0c41d03b116fe12282708b7b03740e945bb8b36117a2dcc17500fa06422dbc41f03a516d60b081d48b67038c0ea447f890211fa2d8c16f0339032e16e831f061101860658061013116be06e81d88b5b05bc094819b06160c34171815706c910561f584148b570914136440d881a11d41fc45a987d2104a215c07b049209821f9c2a9076503b6076804c87c310ac01f83e107e5169e083817e8b4b039c0e9443f87ca11da1f4c3e9087d164e19685928b47039c2cf45a18b3a074a2cfc1d30766167620e859b88ea11ca2ccc1ad0b2f0a1c1cd4595834e0e622c9c1af07311646196839887bb11b420f43db80020f741ed458f882216362328456884b0fac212458b88ea10e22c4c2ad056a086a2c3c06903290f961f2840e8b0b11d42064583864604a40a0458183d6094a10cc2190021) (ReplayFast.packedGroup 6 0x76235dc4f9034e139426486b9095610742c2810700e2061235cc60f0a3e147411e86b78502145a35ac01d03e11ace352851c8d63168c23446a5864a0e62307c60f09921a94357c3250a391a9630784c905fe0e6234cc23b06320dc2307c4f90632058c08785190c1e12ac0d685970cd214522ecc5d9089d19e608780e30a31183e087851901ce183c0b181d908420d0c28d861d0c2b08ec333851c8c1f058c087851904760dcc23484250c1e174c255460f821e14640b181ad0b2e19e428a45d381ce075a289c3a10785128e13c839685ef145414384aa821f0f4408782f70a2a0a0c1cb42f7821e0f441cb8399051212ac27c81ab0b2a132427282f70a3611be18b81eb0d310bde1e8810f0a6a147424781f905ee0d441a7839585ba0552087c3d1021e1a920e3c3d10d55043e30e81c70a2a146c17b8337072a116c20a86b5021e05fa1cac1eb06220bcc30a810909ca06bc26441c7838e0bfe0d584f8838f0f4415982f7072a0bfc1e2846f095606c40e3446f89920f4415982f7072a0bfc1e2851b06220cdc28981c70316174c307810902ba091c0f2822305e6128c22d834d080e161c28f42ff8a260e1c1d183a104be088c25142f787a20bfc17b851505060acc1e0846f0736062c0e342f785ee146c35786b10d661ad627281a709f11ace188851d064a13240f58699095606b427c469980ea1a62358c3d10d491abe1e886b08d4b191428b42ff8a260f0c1e483a307420ad425142f787a2144c352858905ee145435784c906560bec08d81c685ef0f44289858905060acc1e0838705fe097c17b83968d5f0f44357851f064e1ac629a85168d5f126425583d105121ab62ef851c8d570a0c1cd409f8112027a33cc2a50476038c33c46a987a214d217fc51307460e841ab82ff09451a9e0b981a30bd51a6e11d869a8bef0d441e185f7070a0be2310c1b10c411a9628986a507460e841ab84a3056a0f22352c3c507860ab41ab4679859e19e41b946a382de069c0c883bf07351a761ef84488c93058c2c345c1835e17021abc513069e0d5c2514175832619240ba81730d391a8616e830a8d3f09e428b45f1865217c234ec1ef03b91a6e0ea8373092f0fbc210416984f216aa0b3c16902cd0ff61fe84e1064a15e21fec3fd0d2a15f4211868687fb0ff424b4699821a060a34bc2590ad51a4612f868d84c21a2e00d81f280df0ac412182da805b00b403780a88d1305bc0d2819e8b9b05e40bd81dc8b7717341da436d876216ec1b6448b8916187e28d861d863a14722d1c42503a1122e188848a88f3168c1a3858d08f20ec221fc33f021a0ec421f817e8b6b05bc0d380a701520224034819f0996048c08081308b530a8c1d98477087616022d1c3470cf914d613e83968a670d14267c15f0c85132e0d3816f0325122e19f848983d6115c1d843f98546168a1f1c15d0c210cf619e83b0800b151c0078005001a1192008c3e306a20d5c2a0800f000a003400843e38ade14f41aa800f000a14d216cc0e303a506de0ca819702de06da133c1e103c60e32072c4250b7903661fc84e109be131c26480d9098a069c07284dd079e0e6419084da81cb132406c84c509a6129413380d9098a069c1cd83990d1a134c25280e700e61224072426787a2135c07381a700e61224133839d01cb0b6407284d885b30c7426d426787a2135c07383d109ae135424480e509b2099c26d4293884a16d2133c38f02de1344245861f05ba099c1c683b705f2079412b816107c5039611d81eb0626095c220843d0b1610941ef844503aa0804166816502b60af411340d989a6129403a818108260fa429980d909ba03941cb832709b207ac30e40e58d1a129434584d281b301d429984cb0912133c34584d70d120b6415c80750302161420e841307d2102c23f84170c7607441e681bb01b203940ad85a906be0a4c1f6825703ce109a346c4d70d1309f426a453387a21a2426b43f987f2142c2aa84c30afe14cc2be868d09ee069c34883990d2b0c842bc469187aa19ec2b5468d80ea060420983fd01ba1892345c0750d1114ce285853302be069c261868b03a114ce261855509ee01d429943f987f21a32299c1630a651a3626084910aa51a0e2a283c9078a0d341aa83a307c1125e06e84968b5f0e841a783c687f30fe425a84fd0d0613a434684e9096a16bc2a886910a9a12bc349c10d0bc317840bf469186a21a3e0e383c88b5f13a40b185a70b0a10742d7468d87a20f3c2a585510a5b058c073852d03b11a0e25a81a70d1a0e6418886830aa20c9c1f3854c8d0712d4341868d834e0f441e7854b0aa2039c0b181d70d17107c1fd840300660c64052463b8c760602344c18101ce18ee2f081d2812f025c13845338a6606021f3c03302ba04241f3425980e60a9412c863a88bf163417743f98922117a12cc3f90b160962343c1630b5d1a160b181d08d07058c340c1a707320c4433fc1d1083e0fec2018033014919f608482ec814b05bc09a81330202048c0c9819f00d20224052449982c6126233dc0e703a6107c1fd863a812f025c161826c8cf3112c233467780e60a9412a467585ba0c7417d4673834e0e72338c1a702de063a297c16300660c641f3c13507ce10842574155860e0c2c0aa836488bf14bc22f447582be0d0c11d84748cdf07ac177466d80020a74150820a8cd7)) (q (ReplayFast.packedGroup 6 0xc941ce4355848a09dc1598690869b15141aa834d07c10e3e08384c686df024c13d85be853f0a7c1d94369835210e21abc31b0be50cee13c839c85ef091413c8260859b087c0f8429d884a1a12147c24504f205a42df80db01a2098414a82c2830b0f5429a415f86560e72010c02109f1043e140839a80eb0c741ce4021821e01d427280210b2a0c8428e40218a3e0614264815f09560084080852e804301d42728671004207220afc0210a460d14010852300ea139408781a707360a2428c85970a2a08ec151818509921654188815f0539061603a84e5034e043c359407580ea13240d582f680eb043c03a85150b3212ac0c2851f051e058c28c828300660b34356851a830b01d428a869f021e01d428a859909560cec28c80e700660e5c193851b021a01c40c2433b821e01d428a8599095600cc1418397064e146c08682ff80e203740c2c40503090b36086864d080216140bf428f85ee06ac26481ad0956058c07381d9083e100c210803304761934166828f0a350bde03a8515021e177428b42cd81ce0c44010852303b2108430e83ef0a360cfc1b942c183560a861958398853b19041da429383561a9203ac29300ea1adc2554299864e0e6203ac0210a460a6403a86028527043c149839685330084154852285270a4c0d684ab03561324237851b064e147c010848b0a450a4e087839a84b7096c2e6838c85230d841af85da814f074c30480a684db004c00c813e84730c94186420382ae0732087c0210a46043c28f820309560f5428c8517047209e41fc8514847309b4087851f07aa08e2136c10f0a3e080c25583d50a32039c0d581a7099213940198071015209461fd841f0b49043e087851683cf0cfc1898642821f080c255825103ce146413e839d03561324343825103ce146413e839d03561324101810f0955079e0f3851b04a2080c25580e704da0e740d584c902c60764210828f86321852136c0e70042148c13c851504760a8c2fa84450b360d141da41e784a20084291820309560cfc0f3851901ce09b413c851504760a8c2fa8473076909b60108523067e0e740d584c902c618420f3c0210a46094413e839d0ce606ac0f342518522080c255816303a2043e20f810f080604043244203835a09441ea82890a3e080c1ce42518d6e06b411cc39d06220084291851d06420c74192851f0a36132419f8519047600842678522844f0c841ce42038a2e024c101827104e60e2c160819d033e054c0e642038042148c24781fb06020c7419286890a36079e264843f09c90596265810105da10341da410f883a166c010852307620cdc19f851b0cea1472074c5a10761008601084f881b709c413680d100ba0262010c10f05fe0f3c28f80210a3206ac0d381ad0992139429684aa80cb107c0e8403184e609c4328838b01a61982017c6750d6a0be2010c2ff079e147c087851900ca00bc0188021057a036c074815b84760b32074c443089e11fc21283cd06d2075a018c2ff0062043c1e7851f0a3208e428b828104f212ac28a80e705420b3c149844e805f019417f8031071e043c1e7851f0a320a3c15d823b005e11142c5851704f21454189829d0a36147412982dd06ae079417c402f859a0b24073829d05ed008603282ff0062043c1e7851f0a3208ec1898319099200841af833b02c2145c14084ab01ce075c24b836e8043147428d8519047612342868511086a109c21480e90a2e0a0413c802109561454073802f0c160d840ad85a3083a10842c283ef06de0cdc33a810102361834272402f81ce08ec0b2802f03ae107c21183fb085a112c0548251040503ee134830a81d3123428880fb07da03a40b285d9059903ee1b0815b09060f32032c2ff00620e3c08783cf0a3e146403280e304760b342278447084a10b407d835d0a3a089c0f384c902c60762113c48f06120c3416e81f50a3607e4100827903d614520f3c12909f103ee16685250891019617f8031071e043c1e7851f0a32123428685110572145c140827909561454073823b08d2079c11381e503d6146c28e82dd05f20bf419b835707760edc1b5824b0532119c1c6803300ca03ec264811d0a1d089e087851905fe0f3c28f80310a2e09e428a82810956039c1c78469044d14961f7860e844f1444286848d03ce08ec15e85250842168c1138201085a1184307c16106e1168e0ad81d68a4b0f7c1f7820106e2056c11341e784760af41b0835f044e182c15081e7059e1a7410044698476039c0b2802f0a3a075c31a842103d6199c28d446788d2118423383eb085a112c29280a880630e7401882918d5e1322103c24504bd00c61ce861f05fe0f3c28f816309f2043c1ce83110a32123428685110b46081c1b0835f047619e40eb841f0842108c21683ef08960dcc16782cd06820a4415e80310c16089c0f48200840f058c1888519079a0ae428b823b0d3211a42308425085a174c0eb84ab01aa024c13980b503ea00ac10345a382c6120e2d18482806310d40188429004218622c9c2e30719005e0408263002e02ca17fc60f0a3e1ae425582ff021e1aec272851901ce164c1cc84c906220c9c019815d0a361af608486368d771ae425582ff021e1464073860f0a3e0e642c88311064e132428d8033021a1af217fc2ff0d751af60ae86368d77043c28c84c90d7212ac07386bb02ba) (q (ReplayFast.packedGroup 6 0x49e09481ab02da07f41928177024e028407d418384be060c130440f881e05fa244c279048a0bdc12f818380d207940c1445b83ea16fa0ccc5bf03320c2a09fc2dd063a01d419d845b027e009c18540fb81f6067a232c4650add121e18a82ec89070d0c18a867c88f706040348260823b01c40c083e50239105623e84150b4d11d61f2829b0cc511ce193818488df0c8429a44698c5e1922233c57f0ad609f42b0443987aa10e2232c46f0aa1111e130801b0b990ebe0ae83818bc207621bcc177033d0d6e2bb832d0ae900462a2853f002213ea194c32503661712173c1ab0739083610681d684670a24118c3d10735004600884d102520c9432d401180221512117c1630bb2056a0a1c08303620a1c2e381750b92045c08f813784920782022c31508f100460088163026e151c29f8143008904de09b81430a7d04de09b83d10a7600440b1853d062a08b61a1823b0d620dca09bc4fb026e139c0088163045a1a04259422d802218842cc853b0cd214da10ac23b0b95084e0f5833f04a617ec1d7420d892e0dc209bc53f028604dc29e41db82c617840e84143863a050a09bc0110097058c34981d0808b111c29e401183b614f42a280110a8208b41198045065a0df41bd8159079e111c2a340458a8a00442a0804b008a08b4119853f064204da0edc5410a8a0c9c0a1853e82d70a041ce413782d60df2074c1c5032100462a280e9066e15041098215026e14f40088005064e04bc025804502d605742338656826f03a42a08137064214fa09bc2e7042a08341ad83cf025e012c022847281d313440748544823b107c2de40e988d2150419680e90a8e0f3c32b81370b2103a61968337045a08cc08e81b3026e12cc1c083d501d1050e11782330ca5047610a820d075a0d6c196833706520ec41bc83d508fa14ec212811d028608c427d812503b600dc2d284b2846313ec117823108c90476117823101ee04740ed84fb08cb101429c432986521192234c4690a8111ce0b5865688d314fc191865a88cf0f5429d80e3054e16ea232c65702b2184a074c53b01ce03a222dc33b0155113e20081270099112613e80aa86d718ac189845508c208ec1b5444783a216742f6444585120b5a1b2c14f06c9110e0d686168867137432e84f2885f15c42bd833f0afd0fde279816309890fc611d81e68757129c279858709890d4e1b3834b062613621a5c319062e15ba148c33f05e5089614080aa815f06bc352408f878608941e2407b80f6092413d808f04c209bc14a82c30082032401d80ae843307ac148408b87e20fdc045418d834e0a241ce83110c420f540c6808300fe01e40b7807506950546200819b01fe05440e6421784ce086410b83aa86970d2c2328433085e1954244434b82560b940cd85f901fd00161a9834b0009110618b8486813309142d580db01a207cc001809888731a541cb44358882116c12b84cd05dd10a606982c2852304241484009801210a20fec32503f90a860d782a084d309141344291863211d2115c22b052108a6114860a8853002c35340e1825e036201ec0e100790f860a085e483fb06ac0fe436d80120db21abc1ab07d9001e0d58006866b0b7431e433186a20d5a17cc54507c107ee01481fa8043008429042b180fe04640c942ab80d2175a0cac1210329096e15582b1001d08462a982450abd07e60bd844c82ab0c7c350409b8282026a017c2dd060e05541088331005d04fe16e828b03f20c1c0aa833506620be40f7825a8073015401c813e824f05dc09381cb03350db6005836c884f03340e64405849a025413a41fd83fa0e72200c19f019e066a1dac0e70d350e16089811903c10dde2cd829b076907ce1318261044207ca0a0c025004e067a09ec13d002a05021b6c1790bd50da60bc861a860704a40cf403582520c2401a819a85e305cc2f142cf867e0db20a3c26104be01f40ee403f886a051c01f426984ee1742128c1790256067a101c0b1002602d20b3c2a30765059615380e30b3d037e0bc81de80ab04f402a813e806b067c015c0cf0405001e0948325006a001c015819b03420e2401281f9061500ae192802b0252055c050830b015700a40fc40a18d4a04a41928303059e05941bb8140805704a419282390cb207e2003c0350252001c01581f9047100ae094817b0336067c04680cf0112001c01a80ab064a1a9432d806307aa059c2c1802b014212e4276813d02020bfa050c4eb096e037c03882510141018e0bd819b02ae067c03182cf0c0a0d9201ac129006a05b60bd8630806b0c941ce81fd0d4a04a401a81410bfa0ddc09482cf061609a40cf81a102ee080c020816c859f0b8c1b241fd82520c9411c830904d20e240cf4035864a0e74352812902ca09a40cf81a1071205e418481df02ae005401a813d06ee05b20b2c02302520c9432d823906160e141c482e5033e066c13380cf02ae00d402640ab864a0e74094865b02de067c0cd8025019e0594055826904720c2c0ab838505ca16b4026826702ce00d42c140ab825205bc0cf8025064a0e7404d80ab03f20da4185811902260e141334165825205bc0cd819f019e009404a81f90472080c192812902de067c012865b0d4a023404a805d0996064408d8101038a07e42d683d50ac215642ab84b7068e039c15385ed02ca11dc23d845508960bc40fe82ce87db) (ReplayFast.packedGroup 6 0x137c03d857a80ef05f403b85710bfe05fc208858d01be157c18b818280ef0474260855f04fe15dc25082dd00f601dc2bd83d306a20cc418d8335003a07c415a824307060b6c16a837b029e120203dc10703b501de159800f040e0e841d1800c80db012c26f856900da15fc1538107081d01b602585690abe137c08e84c102fa01b403b804b0abe137c08e84c102fa0f64040827b0aa601ec2b885ff09f501ee2af857706a20b74198831b00f60bec185801d025607c42268447041e10a42024081823a13042af80930aee137c0be803100f615c42ff858f010101ee08e84c10abe024c2bb835105ba0cc418d82fb020200740bf81f907ca067c20f812b060a0744226815900f60b341be4077809615a42af84df023a13040be807700db01b406085710bfe05fc208858d01c20c5c17781e503d6154c108826300d2038c31d40c18aee0d4416e831b05f6040407183ae80db137c2bd81630ad2157c08e84c1093e14c42a180c104f6154c11d806c818315ec0b18569093e14c42a1823b0182154c036c39307de1a641e5835f0d0a10742118585089605fc0c082c902160414036866c818308ec08e84c10abe024c2bb8245091609bc01082b90d0a106c20e8423082e161422581bb08f6060414d80c10595043e0b18685083a10842c283ef02fe113c1b940778096157c2bb84df023a13040be83d900ee15c42ff817f0822163404080e184f6037e2a983170cdd02062af831705de07940f585530422081c13183b9055e0adc04082f903f2164a03bc55f0aee0474260835106620c6c19a81e5020205fc20983e901be09ec03b40df83ca157c2bb819900ef154c03b82568097012c070810f053a0a2406f839a85a3110c180862c81bf012c08780e1053a0f54144831501be15e40fd836f08ba153a06fc0e10096043c14e828907aa0c5400b807501260b4406f84dd09a6136423581eb0626115c1ff40df8096043c070829d05120f5418a809300ea0b4400b834b0702043421f817f01be15421c0c04b021e038414e828900ea0f5418a809305a2005c22e854c802f024c00b833a85a30f5427085730a1e0d2c086824509120b4432743158ab615742b084d500ea10fc2ac429d823a129425e84c3096e09f403a84bb087e12fc0b5c3d506420e7a070c10f009604740d684a5097a130c25b827d02d6177c25d865f062e05fc1e080e082d704740d683d5097e10fc25d813f83b6040433a833707620a7423e410f809604741e8810f0c8a08c414484b6821f012c08e81ad097a12dc3548311063a12ec32f818302fe038625a80df882207ac22f404b81be012c070813f02d6043c2ad416b8b32173c087856109aa155c2ac854905460434207413f823a129425e84c30b9e04fc25d843f097d038602580df023a06b425284b9097a130c25b80e1064205ac32f840f0546128c25a416b823a12dc2ef838104f20cd425a81010546103a070c1ad02d5012e06f80e107320e6c18a82810ab60c842e7804a862b037c0708399023a12f4190816a81c3037c08e81ad094a12f425b816b047a09e425a80e10976197c27d40e1823a12dc11e8279075a0d441988335020200740bf81f107ca17bc110841f074a181c070416b823a129425f8391023a0edc25e40df823a0c5427c831501be0f5c190813f02d61052287c5550ae6043427dc1eb062e180220ac3210b8a158426a85570a920a8c20a840f021a156220ac32100ea0b741438225060e15241ba82a3066a0404207413f8642047425284b9098612dc19d841481bf0c5408e83cf027e037c25e855b05020cbc1ce40df827e0f3c18a84fb0a1e0a04049839d00620c0422181a106f20e2c06f826f01a6073402180f10405143e1e7813f0a1d012e26a855d00961562287c4d50aae15742ac850d82c607be08681ee89f7047425284bf0723197c0ed4017848a0dbc00b830101be110a09fc3cf062a047427c8075063a04fc1c883b7863a047425284bf076e0e4a27cc4bd0ab60a04273c09303f600c21c8c225005d04fe03a8287027d0c5608e81ad097a12e4252831509860f5c1c88415896a0a8c20781010cbe0e0433a4391823a06b425b84b9094a0e4425d831707810e4608e81ad097a12941c0833502020a9c2074381866e10541d84315823a06b425e84a507220f3c25f8381096a0e4c2c683b70976197c18a866e876f12fc0b184b9063208ec333439388421a121c0c11d035a12941e784bf02c612dc25e84b907220e4c0cc865f03df038c1c04199848a0b740cc81ef01be0e341d083a3076e0eee00685f283df123c0f783bb0be5111e0fc86650899086e1c48129061604f406f41558252037c0aa417b849a0e3206fc17b01bd07b60f285f283070acc12282770305003e159824504ee0e342238206801b07bc0f6821b001a003c0ee44e585c20e32138c12b013507e60bc81f880530094014827088eb009401381a0889f040422743c1821a05fc23a84888133091404c827085eb0bd41e0444f866e0bea008c011089d096e008825a8063004401844d1802217da006c0110019003e008800e899f00442f343e180220f82266c0110b1103ae00880ea899300442d6404d80220132259c3e508ee17b224bc2dd03da0e341d383a905f1123e12f801b04c1122e0bb83a5071a0b74171848b091b0abc15b82f88917097c13085ef0d15)))) (q (q (ReplayFast.packedGroup 6 0x70e14082d08023050400841c187a6085a0d9c1a10381037e0bc80de802f0a0400b417385ba05ca024c1a50091024613f8090800b0d44002413b82c204ea07fc1a501fd017602e81d080c7027419581ab00c606542ad40ed87a20a8201cc32b035e046c01c8229036603b20cac27d073902fe19683d50b2a13c41ea829280c706ac031408f87fe130a02fc2150435000e1e883a5038a0f141e1808f055a000a005c1a70461000e1ac833302e2070c05f80030016017c0ca406584ca019424c850684cb1264279406586960f440d38645034e00cc2ae816300c908e611c85de820f00cc08382fe84c70b1c2338438849b0f5431140a5814a107a125c1a1094e0a240d6816a849315f40b1824f034e06341a5867e80cb0194052c3fb08060292121c6750cd60c220a5c24f034e06342b7834b029508e6224802e82770d1430940878d0e01762ce83f2802705bc0cd819f08020174082808b039a021c0a680130275086e0c98069043508a6136803884370cfc0f583b108ee10ec12b418d805e112403a412189ba1364235835303d606341d8810108ee132c21d806904ad026e08d809a802b04b409580eb0242005405b42178d060ad415682f9069a144a10ac3130202063204dc3d30135052e0f5814a84270e741cd83d5065d0826144807481ff05bc13f80930332094407f41f382de0a241ce8047046215e40f98560840307ac18b814b8bda0d1c084814a83e7110c0cc82d1025601fa0f8c5590aba06360f583f3081a0a4209fc671031a132a03fc07f00f2078204dc351099a17c2031c129064a0d5c13e8449047204fc031821b013507061928357089213220d0c3d50642165208cc3d70b29022e0b881a080cf05bc0a08193023e045c10b809502da093403385b0803f007c0454113849a025413740bb82de064c08c8113020a111c04a824d02da019e0338153084d00d616e80bb006903f619580fc837b0374154859e83670e240c94173863e0bf20aac33b02e61772064c0c9058503460aa824502d216fc0af80d10586083c15781a98d1a081a0c0c1b3050204dc1ce8173865a0f5a0aac0c1073903f616f834f05f503a60b08214817f070405f81c2803b09140148083036204dc17b8263077e065c2dc8191003a05cc0ee40cd819a002c07440f981c60a940aa40cd874a05c40e280e9031e03f407c838d0382070c12580bf819a02fa0a8c3cf0ba904de0d8839a824b13c411e84f281670f3c05940ff80f201fc20c40f7822e047c22640e982e20e940c080e881670c9c268403782e203a2012c1f3003a098a011c16f0352008c0248024804700dc01180830326044c08d813703e5009604180b303260ac40128113070a0774131404f824a0da41708151037a03fa024c079011a02ca023c025004e011c024847506f20732021c1f1073500ee0d6816f0282020c35180e903260994130801d0492078407b8401033607340278043007602da0fcc16307e107c611383d683bf06940b78093033200c4128807900fe077a0f7c1a502de024c0cc825102b1076e1ae83cc834307140c74199812602cc029c0b100a60f82087c5e103a5031e196810e809f031c02781cc830b157c143854883070f1c1e2835107b101060208192830301e403f826682ff05742d940ad86620d440f8801d0669010602080c7015a005401d415980f201fc226415582c608520a7c2a90425052e20682f2827f0c2c18682e306c901b60d48129044a0c940364139843213ba017c31d005d043e1e7839882170c5c23c41058226046422640f1834e19cc1cd832107ad03860d1812902de0b94089815080330bc40c88019031d037e005827081a70c841e785948187012c27540bb871204a4070815480330064226403f837606e405d80bd01720f6c01f407781860ffa027c04301e1012e02585090a0a13fc08e84a90502013c0d983ec809f141402784ff098e01dc188831d0642140c283810d087e142c0c184fb09f901de2638505009e13fc35481850a16141c21f813f0a05013e263804f0a020c7419085030a1a141a027c501098e047425484ff05020e5c02785010a0e058c03b81ef0a0501de283850105ba0c6411d810e809f0f3c28582a7071e103a025c11d009601dc298849f094213040d485770abe04a4049819f06f206841c4838b03f2008401b80df04f6154c0708571020a0c44191857b009e09fc2b4404f83d608ec02781010276053426781cd015a034c034827504ae07d421e83df0401013e11d81eb009e0bbc1ae8459061e0fd43254105806e06a409481a1033e086c13684cf0159038618f80ec81bf00dc10180b3099e006409d408185020d5a03bc0770102037c05ac28906ae024c0d582e7073607ec316827307160b4c22181390169037e003855a818707ac22b40778356047403b80810502024c01882e701830c940fd4081823a01ee00384bc809f08ec18981eb06d60bbc1a0833908a2116422a841708fe0fd423081b9079a08241b8814b009e08a203bc1ab0ab60c9409484b706ae0894036c30b061a0e240cf819b011a055c050404b82fa012c26f806d00ee15fc03d85710bfe12cc0bf407b8096137c03680770afe01ec083840f02fe0f9423b83b1066e107c20584170aee0c6c16e82fb0be600740fc808108ba154a040c55f0aee091424b802103a6030c0dd407b8096) (q (ReplayFast.packedGroup 6 0x9600a8023050e002c1d6802500861412012c0150046020c1d68287008200940a9849b0aea05d40b1811f022e07442188345083a0ddc2154025808204ec085856e804705f4018800b09f900560be8031096a130400a84a500920fb425e4015802a130c25e8529097e058c0248075073a08c425d8311045a12e200ac3ad002a12f40248042802b0a0c25e816b00ea12fc02284ba801705f40188015009a002c2a984df00a6008a005c04d002a05f4018802500ae0a1c01184e1001600ea012c16f028205f4018804d002a0eb402b80830b320a1c2e381930286008c188810109b2009423583b108ee1154176405789a601b42a7404d802a130403d84a4809309e425b401582fa00c402680150091014e13d855e802b0134097817d006200541198053050e00ea029c54f0a920a040ef401582fa00c400a804d0aaa15e400b8560809b05f40188015096a1304261800b097212f429484bf02c612dc13c833b00ea0c4411684ba80170a0c005401582fa00c41d68053002a0094024c5530aee157c13d81ee804b0934031802501e1005602983ad02fa00c400a83d70092154c2bb855f04f6077a024c39b004b0a040c2401580a60eb40b7817d00620054012855301060a140248192804b05bc0a0862302a6050c2a7401580a605f401880150af601142b8401582de0a2402e8083033215640b78289010606640c9819102820eb4097805f004a091c00a81c9033610040e5804d058a03ac05b8057088a0a6c1d9847708aa120c2ae405f851204bc109405d875a15442a6854f067e0ec409f847702021154243405382fa00c425a84c1097a014c190833b096d014e1d684bf00a612e41eb85cf03f212ea029c163075a05bc1418075063212ec16781e7011e0d741af8361046a08dc11f847108fa105c21280530326009412284b680a712c4256848502de021403e84630256094417280df061e0914135838d03aa035406b82d70bb6096c1d384ab017a06ea024c0f7011a014c024404187aa1aaa018c03109ea13042af84a10aee142404981ef04fe05bc0d2803704a21a240ce856902b204b402085710b5215fc0668090808301040c98191039a06fc0674031802200c402e84a709e6138c27881ad0a51017603c805d008e017c29480628063004403b84a709e6138c06184f1035a00c203bc07700f306c40d384a880ef004402e804700be018c190824b0ce6165403b82250502155c2b085a90546059c2ac847705ba10ec183825306ea07b203bc4c309720a8c0b3864708fa11dc03484250876132c2c084bb023605fc2524063897a156c140813707aa139a02fc16f097e15742ba80930502094403f867280bb12a4284850509fe141c018c281044d00460188011009613d4271800709e100c60188011009612642624055834618fa01bc1a30605004601b850900aa0044018850509fe131c19286a901ba018c280403780620174008805509be068c04e824f0abe15dc0948013006e02ea02ec055002200c40d3805d01ba017c00384d700c708ec2e1867680bf03742b282a501d101761e880ff07321354192855a80ab124401840118096004427a84e309e2015400384c480ab00440258031010e13da008c3670022141427f850900aa131c19280af035e06541eb405580620044043850a80230d9c0b7805f0afe157c2bb805d09be04a40d1816d03361004082801101c207342268157029a032c09e8571085e0c4403b4011834604a40088055063e053c2b8405d80be01742bf405f86ce093c0d3807900be05e427081210b9e06341eb405f80f2069c0b78367006215e426d805f0ada0b0403183d680f301e40188367010e0ff4124811880f300c404385788063012c07c8079006213d427184f1018602040d6828101fe01d409c84ec806301e407c80310a0a13fc2848281036208c41f680750a02131c10c8502806303e4018855f0aee07bc13f81610cd215a2018c0f9034a00c403cc0f9009601e42af84f50aee142404981a50d1204a426f80e302f501e607c804b00f213dc040805d82c6017203cc0f906ce06c403c850b0a0a054c0a7850280f303e405a80f903620d9c0b180b100f103e625484bd09820604254804b094e13040d384b7022a03fc07c84b8822b012c25384a90982069c2618115097900c60b082330366024c140803103be07ea0d9c6690aad060600384a481ff09f4118406d80da0d5a040c04b09ea138c26284f10102030a05ac0b5000e135407f828101e102d62ad84db016a06020bdc163025e0d9c0b780790abe15dc31480930d1209440968159012301040e640798122054c1a5807882a7173c10483d680f305bc03c409182de156c31484430502054c09b81cd07ae07ec04840e3816215fc2af857703de09fc2b4823b063214ca058c319016101fe0cc807f038502c60b8816306ce05ec03cc0790ac20a040f9804280f3011c1f9847d084a075406a80e30366024c14082510162080c1ce807903c2070a0d9c24f0156155c017813f020207c20bdc1710af2156c15483f3050211dc0cc843b00d209520bcc1b307ae02ba08ac007094a0c640b18367049e0fcc23e8477084a11540ea80e30972063425d833f05d5033e16e817b01ed013e08a804e814306ac050401182ee004200bc1ad002d013e0bc804e8083033c0204035863e00d2068c27901a1) (ReplayFast.packedGroup 6 0x14021800a809b012c27440438086012c277825909d900ee0028003000200ec0054043806615342a580e7008d00ee01983cf0076039c02d804e807715940698500800b00040018367009209f4002801d80960492002c04d0007002c0248003000a017c00e8042800b0d2c002827901ba0914019803b0ace0b64053841f0112116c03f403b8066037404e816303ae107c1fd8403007601b42da81f5051d00ee0b180dd03ae00ec2b14005869600142488550803b03740b181d70846112c00e806d02b607d402b401d803a13b2021c34b00ba0016019801102c6153424a85270a96174c073823b0a56108431b822f041a07a417483ef057a0aec120822a80070124000800b07a209f40018005008609141aa82b304be088c347404380c6041c032400584fa03fc1e881a7000a091413483550566097c0c5822307910016029834b0a9a010c2a840038006001202ec46509e50126000800b0092135402e80c2802f0e1c1d083a3002d017602e8327079e165427f402f805e153a024c0490015018e08e84e880bf13cc2b3843301ce043a024c4d500660374024405b834e1654188815d00b5017601980dd00ba075c20f83fb080616d427f405d82c6157202dc0a503ad013e023850280931564023c15d07ba1102020c07503f60a3a016c04b09c613a40d58011018e13ca00ec35302c600cc06e81d90c6e107c08683fb0ac601c431340058096131402f84ee800300142848005004a00142bf801d0002002c08d81a302de063c0c9804f037a154c042807d0899000600284df00160374002857f095e107c20183fb083a166c204815d0066150c24f8531005a029c054805b000100d61d3846c80030ec41d9833d053e0d24062820b0002040c09880f5029100c62dc8018803b00142bf80630ae100160208031000a007428581ab006a15e200ec5610a160cac17381270af10016018801d0082002c2708047000a142c2b580e703a6107c1fd862700d2017402584f6800b1384285856b02ee15e418e82dd0cf6155413c8245072e0e341eb83a7075200141dd40478062158200ec0310082011c2aa8283003a0cac173850a803b00c42708031008e15541418041001600742be816303a201ec2bc40478022098c2be40318082002c024803100ce011c27f8155035e04742714047813a06ac0aa804706da020c08e84ea81070cac173811b09960974042807d03c60bf2033c03100920104005808300ce13fc122850101ce169420f83fb098e189c03482610536167a033c067005207ec078811d02ca13b2014c245005216fc0b48097012a0a5414b8207091e07742e684e4810700c4024800b04f2019e06e81d3083a166c21b85568063002c08e804905060104018832b05ce138c14181af02bd00c602480410016019c26385050062141c040c16303a201ee20f842108060fbc03cc16305ba0c74019831900f21922033c04905060104005809d003a019c26284f307ee00cc18c81d109e2107c210831d05ba100c1f783ab00f304cc08081230485019e02081a700ea136c33983110016069c0ae867e80af0ae40b440498092015c005405d834e019a02bc1bd00ad0126020800b0096012402e847309fd017627e80538022141a024c05307aa0c9c239804880a706f427481a7031a153a024c5950185010602580490016027402084f700f209e402e805303f601ec27081af07d901ee005809d009201e402084f700ba014c0fa8279048a15cc18b807b0ad6039c2db807f80660fec21686270556081203dc3170016098c03d857c80bb09e402e82630afa01fc27083570af101fe33983110ae601ee019816301ba1af203cc5610083012403184ef0ab209e402084d9035e0fb42b64041809215640058503006609e40b781a700ba19cc02083110ade03743438163083e18dc1fd8403020204cc265812300d2027c0cf4077891e051a036c163093a18cc2e94063801617b4072847c80bf0c5c1f3405d84f2014407881fa80630a0c018405384f20262028c279048a05a404b820f052a06a2024c04b0016012402884e909ee0fe4276405180a60124005809d035e0144145805d0a9e13f402f817880bb06bc008805d0af2142c2be805f864204a40fe816f00bd017602e8011035e05bc1fc85670aca0cb409481fd00bf03ec0b683630141015e0b2854a80a7012400580570aaa153426980530a95015e00580570ae61a5c270405780ae002a02ec3f90a01015e02b84d90b52135a02bc20107f2158a029c34707c501260248053009a02fc27140538092005413e805109d200442794051835e0e741f6854f00220d6a024c00b00920f5402680c308de13c2026c3d5009a141423784fe809b0f540d381a10c8a156a024c049009a00442b7810909b901362a6810909a50126024855109e613742ba8507029615f2024c0110aaa1534269833f08d2121a00ac54900221572005c00b002a009602584f4802f003412f4015804a002c00a804b002d01160ae8134802f030c278801709c500c61ea8050804b012c005803109d1005600580148047091413486a90182036a00ec3d50ba9005602584a68017002c03c84c1034a1422005c00b0a1200540058023003a141419484c6803b005401182870016009427f801d0a15010e0b184af00770d0c084841d083e1084229840307de0bcc09a81ff06e5))) (q (ReplayFast.packedGroup 5 0x7c0a281b8801f000c00081c5000e002c04e85530026124426f400d8a12068c05d8069010a01f4051844d011217a2004c001000e000c250800b013a00240e0857b0022154c10882b304ee01dc12f80150b5e005c170800d001e0afc0fb806104dd00560018007000200240e0857b002208442a982770566097c1aa8223078e0e94010800b0b7a10841f7841d08a6106c20b821d0ae20c4c0f284a100ee03cc2a1849f0a620052009c5770a1204a40d18013017500260018001000e1284004801b0aa60844159827704d201dc00b818709c9006e00480030002002c00884910af6026c26f40098006000400384a1001602742b885bd083611fc00482b3048a09dc1aa807704be087410f81e50446006c2bd83d300de03bc16a80590572076c1bf401b81e6000c00081c50042002c2de842107de1074229841b082e150c24f8531062600561a1816106e60bcc11f8111007d002600585bd083a162c00185710aa607ac0398256800f000c2af400582de068c0184003801602740008003000a002400a80d10356001c02584e2802b09e41e886450356008a004c0c3000f00140018001035e001c068800100060014005809d0156005419582a10072046c1e7802701fa00241ca85048013002404140158002000c31c855d0002000c002800b000e13fc0558015064a132200ac56d06260d0c0b083b50ac9001e0d781c6800b000c000802d000600040d7800501da0a8408d8015079e022c00e854f02e619d424983bd0036065a002c0030002002c0028639000d0076008805302de15d40fe8055005600da003c0070a9a152c2a88313009d001e0088053000e15d200ac0030002002c04e828b0b820052002c003035e00041e88645015e156a001c005007601240018001000a00742698051009a131a00ec0430075001600180490002002c04e800504f200bc0288041005207ec040801c808309e40da804080a309e41e886a90566081c00b82f4805f01240018001000a09e40a8800b013a00bc026828f03f614042d2841f0842100c1f780790a0d013613c81a7005201d40fd402f84f20f4407f82690566062c00b83c4800b002c0028491009900160018001000a0c9c1e7835101660a642ca81890cea1412002c00b000201240018005092215442a5806d03ea00ba002c3d108e608e4248854e8007000c01d8003001600040248005013a010c269827900a20f3c11e85dd03f6069c04c405189ba0d4c26b84d9009f0d0c0b083b48087004426e84db01a6131a002c0050077012c262400581fe069c263400380920004005809d00060f3c002803b008609e42ee823d036a07ec02840438076) (q (ReplayFast.packedGroup 3 0xc005809d002615dc28481710252068c0b680188013000c00680090ad2002c00385430002137c0078011002e00540104017848a0e940b88183006a1232008c0030016137c01980090ad2039c0238570801f000c00680090002001c1d6800b013a154c14680110af615dc284816f001e15c41a88331015a0cd4107822101ee033c08983a501920362007c16f09be00cc2b480e7013a0c5c0f5843507d6101c3128069036e0404022400d8016000c004856901ce00040038543038a008400782d9083e0fec00a800d09bd005616c841b082e005c20f83fb0846039c019815d0c4a00f40e7806b0029005e05c81ba802b) (ReplayFast.packedGroup 0 0x60094001800d001200040028508800300240068001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok810027 : (runProg 5 (evenMask 217) (s810027,get4 s810027 0) p810027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h58 h59 h63 h64 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s810027 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u36 Z1839 36) u44 44),Z3509,(R (R u1 Z18 1) u5 5)⟩,⟨Z481,Z2259,Z3881,Z481⟩,⟨Z864,Z2630,(R Z4043 u27 27),Z864⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2910,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1936 101),Z3617,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z568 u44 44),Z2340,(R Z3934 u60 60),(R Z568 u44 44)⟩,⟨(R Z913 u86 86),Z2678,(R Z4062 u60 60),(R Z913 u86 86)⟩,⟨(R Z1392 u123 123),(R u121 Z3136 121),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z2031,Z3715,(R u71 Z320 71)⟩,⟨(R u14 Z653 14),Z2415,(R Z3957 u60 60),(R u14 Z653 14)⟩,⟨Z1021,Z2765,Z4125,Z1021⟩,⟨Z1495,(R Z3205 u122 122),Z1495,Z1495⟩⟩,⟨⟨(R u65 Z424 65),(R Z2166 u122 122),Z3828,(R u65 Z424 65)⟩,⟨(R u14 Z773 14),(R u121 Z2523 121),Z3997,(R u14 Z773 14)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R u63 Z2815 63),(R Z4145 u43 43),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3328,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u36 Z1844 36) u44 44),Z3528,(R u65 Z26 65)⟩,⟨Z493,Z2268,Z3899,Z493⟩,⟨(R u22 Z877 22),(R Z2642 u123 123),(R (R Z4047 u27 27) u60 60),(R u22 Z877 22)⟩,⟨Z1325,(R u121 Z2943 121),Z1325,Z1325⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u7 Z1973 7) 37),Z3645,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z572 u28 28) u44 44),(R u14 Z2348 14),(R Z3943 u27 27),(R (R Z572 u28 28) u44 44)⟩,⟨Z952,Z2686,Z4086,Z952⟩,⟨Z1428,(R u121 Z3150 121),Z1428,Z1428⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2100 121),Z3761,(R u71 Z328 71)⟩,⟨(R u71 Z740 71),(R (R Z2456 u44 44) u64 64),Z3983,(R u71 Z740 71)⟩,⟨(R (R u22 Z1097 22) u30 30),(R u22 Z2773 22),(R Z4132 u43 43),(R (R u22 Z1097 22) u30 30)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z3210 u122 122),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩⟩,⟨⟨Z440,Z2205,Z3832,Z440⟩,⟨(R u32 Z778 32),Z2560,Z4025,(R u32 Z778 32)⟩,⟨Z1227,Z2866,(R Z4150 u60 60),Z1227⟩,⟨(R u36 Z1724 36),Z3337,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1892 101),Z3568,(R (R u65 Z34 65) u69 69)⟩,⟨Z526,(R u37 Z2278 37),Z3914,Z526⟩,⟨(R u22 Z883 22),Z2647,Z4054,(R u22 Z883 22)⟩,⟨(R Z1337 u122 122),Z3096,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 (R u71 Z1999 71) 101),Z3658,(R u36 Z160 36)⟩,⟨Z595,Z2366,Z3949,Z595⟩,⟨(R Z991 u28 28),(R u101 Z2729 101),(R Z4097 u60 60),(R Z991 u28 28)⟩,⟨Z1436,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z1436,Z1436⟩⟩,⟨⟨Z360,Z2135,Z3775,Z360⟩,⟨(R u71 Z749 71),Z2464,Z3989,(R u71 Z749 71)⟩,⟨(R u71 Z1169 71),Z2790,Z4136,(R u71 Z1169 71)⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z3302,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u14 Z452 14),(R Z2220 u123 123),Z3873,(R u14 Z452 14)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z2566 u49 49) u58 58),(R Z4029 u51 51),(R (R Z808 u78 78) u96 96)⟩,⟨(R u121 Z1268 121),(R Z2884 u64 64),(R Z4155 u60 60),(R u121 Z1268 121)⟩,⟨(R Z1760 u100 100),Z3386,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1899 101),Z3613,(R u65 Z69 65)⟩,⟨Z540,Z2325,Z3928,Z540⟩,⟨Z904,(R u36 Z2666 36),Z4058,Z904⟩,⟨Z1375,(R (R Z3100 u122 122) u123 123),Z1375,Z1375⟩⟩,⟨⟨(R Z189 u100 100),Z2025,Z3708,(R Z189 u100 100)⟩,⟨(R u14 Z602 14),Z2382,Z3953,(R u14 Z602 14)⟩,⟨Z1006,Z2754,(R Z4117 u43 43),Z1006⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61),Z3187,(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61),(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2143 u44 44) u58 58),Z3782,(R u71 Z368 71)⟩,⟨(R u32 Z764 32),Z2484,Z3993,(R u32 Z764 32)⟩,⟨Z1182,(R Z2802 u86 86),(R Z4141 u43 43),Z1182⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z3315 u96 96) u127 127),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z469,Z2252,Z3877,Z469⟩,⟨(R u65 Z843 65),(R Z2588 u122 122),(R Z4034 u27 27),(R u65 Z843 65)⟩,⟨(R u121 Z1276 121),Z2900,(R Z4160 u51 51),(R u121 Z1276 121)⟩,⟨(R Z1813 u100 100),Z3433,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u36 Z1840 36) u44 44),Z3510,(R u65 Z21 65)⟩,⟨Z482,Z2261,Z3886,Z482⟩,⟨(R u22 Z865 22),Z2632,(R Z4044 u27 27),(R u22 Z865 22)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2911,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1937 101),Z3618,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z569 u28 28) u44 44),Z2341,Z3936,(R (R Z569 u28 28) u44 44)⟩,⟨Z917,Z2680,Z4063,Z917⟩,⟨Z1422,(R u121 Z3137 121),Z1422,Z1422⟩⟩,⟨⟨(R u71 Z321 71),Z2051,Z3758,(R u71 Z321 71)⟩,⟨(R u14 Z656 14),(R Z2432 u127 127),Z3958,(R u14 Z656 14)⟩,⟨Z1022,(R u22 Z2766 22),(R Z4126 u60 60),Z1022⟩,⟨Z1498,(R Z3206 u122 122),Z1498,Z1498⟩⟩,⟨⟨(R u65 Z428 65),(R Z2167 u122 122),Z3829,(R u65 Z428 65)⟩,⟨(R u32 (R u14 Z774 14) 32),(R u121 Z2525 121),(R Z4017 u27 27),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1200 32),Z2839,Z4147,(R u32 Z1200 32)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3331,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R Z1888 u5 5) 37),Z3563,(R u65 Z31 65)⟩,⟨(R (R Z519 u27 27) u43 43),(R Z2271 u100 100),Z3900,(R (R Z519 u27 27) u43 43)⟩,⟨Z878,(R Z2644 u123 123),(R Z4048 u27 27),Z878⟩,⟨Z1326,(R u121 Z2944 121),Z1326,Z1326⟩⟩,⟨⟨Z141,(R u37 (R u7 Z1974 7) 37),Z3651,Z141⟩,⟨Z581,Z2356,Z3944,Z581⟩,⟨Z958,Z2688,Z4092,Z958⟩,⟨Z1429,(R Z3155 u127 127),Z1429,Z1429⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2102 121),Z3762,(R u71 Z332 71)⟩,⟨(R u71 Z742 71),(R Z2459 u64 64),Z3985,(R u71 Z742 71)⟩,⟨(R u7 Z1132 7),Z2780,Z4133,(R u7 Z1132 7)⟩,⟨Z1590,(R u63 (R u59 Z3228 59) 63),Z1590,Z1590⟩⟩,⟨⟨(R u14 Z441 14),Z2214,Z3854,(R u14 Z441 14)⟩,⟨Z791,(R (R Z2562 u49 49) u58 58),(R Z4026 u43 43),Z791⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z2880 u64 64),Z4151,(R (R Z1229 u86 86) u96 96)⟩,⟨(R u36 Z1726 36),Z3339,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1895 101),Z3569,(R u65 Z63 65)⟩,⟨Z529,(R u37 Z2285 37),Z3920,Z529⟩,⟨Z892,(R u36 Z2659 36),Z4055,Z892⟩,⟨(R Z1338 u122 122),Z3097,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 (R u71 Z2000 71) 101),Z3663,(R u36 Z161 36)⟩,⟨Z596,Z2367,Z3950,Z596⟩,⟨(R Z995 u28 28),(R u101 Z2736 101),(R Z4098 u60 60),(R Z995 u28 28)⟩,⟨Z1440,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z1440,Z1440⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3776,(R u71 Z365 71)⟩,⟨(R u71 Z751 71),Z2471,Z3990,(R u71 Z751 71)⟩,⟨(R u71 Z1172 71),Z2791,(R Z4137 u60 60),(R u71 Z1172 71)⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z3304,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z2221 u123 123),Z3874,(R u14 Z453 14)⟩,⟨Z811,(R Z2567 u58 58),Z4030,Z811⟩,⟨(R u121 Z1270 121),(R Z2885 u64 64),Z4156,(R u121 Z1270 121)⟩,⟨(R Z1761 u100 100),Z3390,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R Z1904 u69 69) 101),Z3614,(R u65 Z70 65)⟩,⟨Z541,Z2329,(R Z3930 u51 51),Z541⟩,⟨Z905,Z2674,Z4059,Z905⟩,⟨(R Z1389 u123 123),(R (R Z3101 u122 122) u123 123),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R Z190 u100 100),(R u36 Z2028 36),Z3710,(R Z190 u100 100)⟩,⟨(R u14 Z605 14),(R u63 Z2385 63),Z3954,(R u14 Z605 14)⟩,⟨Z1017,(R u22 Z2757 22),Z4119,Z1017⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61),Z3198,(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61),(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z2145,Z3783,(R u1 Z389 1)⟩,⟨(R u32 Z768 32),Z2487,(R Z3994 u51 51),(R u32 Z768 32)⟩,⟨(R u32 Z1191 32),(R Z2804 u86 86),(R (R Z4142 u43 43) u51 51),(R u32 Z1191 32)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3321,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z470,Z2253,Z3878,Z470⟩,⟨(R u65 Z845 65),(R Z2589 u122 122),(R Z4040 u27 27),(R u65 Z845 65)⟩,⟨(R u121 Z1277 121),Z2906,(R Z4162 u60 60),(R u121 Z1277 121)⟩,⟨(R Z1814 u100 100),Z3434,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u36 Z1842 36) u44 44),Z3512,(R u65 Z23 65)⟩,⟨Z486,Z2262,Z3895,Z486⟩,⟨Z866,Z2639,(R (R Z4045 u27 27) u51 51),Z866⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2939 121),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1939 101),Z3619,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z570 u28 28) u44 44),(R u14 Z2342 14),Z3940,(R (R Z570 u28 28) u44 44)⟩,⟨Z945,Z2682,Z4084,Z945⟩,⟨Z1423,(R u121 Z3138 121),Z1423,Z1423⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2093 121),Z3759,(R u71 Z322 71)⟩,⟨(R u14 Z670 14),(R Z2434 u127 127),Z3981,(R u14 Z670 14)⟩,⟨(R u22 Z1025 22),(R u22 Z2768 22),(R Z4127 u60 60),(R u22 Z1025 22)⟩,⟨Z1533,(R Z3207 u122 122),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z430 65),(R Z2169 u122 122),Z3830,(R u65 Z430 65)⟩,⟨(R u32 Z775 32),(R u121 Z2529 121),Z4018,(R u32 Z775 32)⟩,⟨(R u32 Z1202 32),(R Z2856 u127 127),(R Z4148 u51 51),(R u32 Z1202 32)⟩,⟨Z1712,Z3333,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1889 101),Z3564,(R u65 Z32 65)⟩,⟨Z522,(R Z2275 u100 100),Z3907,Z522⟩,⟨Z879,(R Z2645 u123 123),Z4051,Z879⟩,⟨Z1331,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1331,Z1331⟩⟩,⟨⟨Z155,(R u101 (R u71 Z1988 71) 101),Z3654,Z155⟩,⟨Z593,Z2358,Z3946,Z593⟩,⟨Z961,Z2691,(R Z4094 u51 51),Z961⟩,⟨Z1430,Z3158,Z1430,Z1430⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z2106 121),Z3763,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z745 71),(R (R Z2460 u44 44) u64 64),Z3986,(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),Z2781,Z4134,(R u71 Z1163 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩⟩,⟨⟨Z450,(R Z2217 u123 123),Z3861,Z450⟩,⟨Z802,(R (R Z2563 u49 49) u58 58),Z4027,Z802⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z2881 u64 64),(R Z4153 u51 51),(R (R Z1232 u86 86) u96 96)⟩,⟨Z1755,Z3384,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1896 101),Z3570,(R u65 Z64 65)⟩,⟨Z535,(R u101 Z2304 101),Z3921,Z535⟩,⟨Z894,Z2660,Z4056,Z894⟩,⟨(R Z1339 u122 122),Z3098,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z179,Z2011,Z3665,Z179⟩,⟨Z597,Z2369,Z3951,Z597⟩,⟨(R Z996 u28 28),(R u101 Z2740 101),Z4100,(R Z996 u28 28)⟩,⟨(R Z1441 u96 96),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3778,(R u71 Z366 71)⟩,⟨Z758,Z2482,(R Z3991 u43 43),Z758⟩,⟨(R u71 Z1174 71),Z2793,Z4138,(R u71 Z1174 71)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z3307,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨Z456,(R Z2222 u123 123),Z3875,Z456⟩,⟨(R u1 Z823 1),Z2579,(R Z4031 u60 60),(R u1 Z823 1)⟩,⟨(R u121 Z1271 121),Z2887,(R Z4158 u51 51),(R u121 Z1271 121)⟩,⟨Z1765,Z3397,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1905,Z3615,(R u65 Z71 65)⟩,⟨Z546,Z2330,Z3932,Z546⟩,⟨Z906,Z2675,(R Z4060 u51 51),Z906⟩,⟨(R Z1390 u123 123),(R (R Z3102 u122 122) u123 123),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u36 Z2029 36),Z3712,(R u22 (R u14 Z261 14) 22)⟩,⟨(R u14 Z609 14),(R u63 Z2392 63),(R Z3955 u51 51),(R u14 Z609 14)⟩,⟨Z1018,(R u22 Z2762 22),Z4121,Z1018⟩,⟨Z1475,Z3199,Z1475,Z1475⟩⟩,⟨⟨(R u65 Z415 65),Z2158,Z3823,(R u65 Z415 65)⟩,⟨(R u32 (R u14 Z770 14) 32),(R u121 Z2516 121),Z3995,(R u32 (R u14 Z770 14) 32)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2806,(R Z4143 u43 43),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3322,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z476,Z2255,Z3879,Z476⟩,⟨(R u65 Z847 65),(R Z2591 u122 122),(R Z4041 u27 27),(R u65 Z847 65)⟩,⟨Z1288,Z2908,Z4163,Z1288⟩,⟨(R u36 Z1830 36),Z3437,(R u36 Z1830 36),(R u36 Z1830 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u36 Z1843 36) u44 44),Z3515,(R u65 Z25 65)⟩,⟨(R Z488 u78 78),Z2265,Z3896,(R Z488 u78 78)⟩,⟨(R u22 Z875 22),(R Z2641 u123 123),(R Z4046 u27 27),(R u22 Z875 22)⟩,⟨Z1320,(R u121 Z2940 121),Z1320,Z1320⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u7 Z1971 7) 37),Z3620,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z571 u28 28) u44 44),(R u14 Z2345 14),Z3942,(R (R Z571 u28 28) u44 44)⟩,⟨Z948,Z2684,Z4085,Z948⟩,⟨Z1424,(R u121 Z3149 121),Z1424,Z1424⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2096 121),Z3760,(R u71 Z327 71)⟩,⟨(R u71 Z739 71),Z2435,(R Z3982 u27 27),(R u71 Z739 71)⟩,⟨Z1038,(R u22 Z2771 22),Z4129,Z1038⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z3209 u122 122),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩⟩,⟨⟨Z436,Z2198,Z3831,Z436⟩,⟨(R u32 Z777 32),Z2541,Z4024,(R u32 Z777 32)⟩,⟨Z1215,Z2859,Z4149,Z1215⟩,⟨(R u36 Z1723 36),Z3335,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1891 101),Z3566,(R u65 Z33 65)⟩,⟨Z523,Z2276,Z3908,Z523⟩,⟨(R u22 Z882 22),(R Z2646 u123 123),Z4052,(R u22 Z882 22)⟩,⟨(R Z1336 u122 122),Z3095,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 (R u71 Z1997 71) 101),Z3656,(R u36 Z159 36)⟩,⟨Z594,Z2361,Z3947,Z594⟩,⟨Z970,(R Z2696 u100 100),Z4096,Z970⟩,⟨Z1435,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1435,Z1435⟩⟩,⟨⟨(R u7 Z340 7),Z2117,Z3764,(R u7 Z340 7)⟩,⟨(R u71 Z748 71),(R (R Z2461 u44 44) u64 64),Z3988,(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),Z2784,(R Z4135 u51 51),(R u71 Z1165 71)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z3301,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩⟩,⟨⟨(R u14 Z451 14),(R Z2219 u123 123),Z3868,(R u14 Z451 14)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z2565 u49 49) u58 58),Z4028,(R (R Z805 u78 78) u96 96)⟩,⟨(R u121 Z1265 121),(R Z2883 u64 64),Z4154,(R u121 Z1265 121)⟩,⟨Z1758,Z3385,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1898 101),Z3589,(R u65 Z65 65)⟩,⟨Z538,(R u101 Z2316 101),Z3922,Z538⟩,⟨Z899,(R u36 Z2663 36),(R Z4057 u43 43),Z899⟩,⟨(R Z1340 u122 122),(R (R Z3099 u122 122) u123 123),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z181,(R u36 Z2023 36),Z3670,Z181⟩,⟨Z598,Z2372,(R Z3952 u43 43),Z598⟩,⟨Z1001,Z2753,Z4115,Z1001⟩,⟨(R Z1445 u96 96),Z3186,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3780,(R u71 Z367 71)⟩,⟨(R u32 (R u14 Z761 14) 32),Z2483,Z3992,(R u32 (R u14 Z761 14) 32)⟩,⟨(R u71 Z1175 71),Z2796,(R Z4140 u43 43),(R u71 Z1175 71)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z3314 u96 96) u127 127),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z2250,Z3876,(R u14 Z459 14)⟩,⟨(R u65 Z840 65),Z2583,Z4032,(R u65 Z840 65)⟩,⟨(R u121 Z1274 121),Z2894,(R (R Z4159 u51 51) u60 60),(R u121 Z1274 121)⟩,⟨(R (R Z1791 u43 43) u51 51),Z3427,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1932 101),Z3616,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z567 u28 28),(R u14 Z2339 14),(R Z3933 u60 60),(R Z567 u28 28)⟩,⟨Z910,Z2677,Z4061,Z910⟩,⟨(R Z1391 u123 123),(R Z3104 u122 122),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u36 Z2030 36),Z3713,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z647 u69 69) u78 78),Z2409,Z3956,(R (R Z647 u69 69) u78 78)⟩,⟨Z1020,Z2764,(R Z4123 u51 51),Z1020⟩,⟨Z1477,Z3200,Z1477,Z1477⟩⟩,⟨⟨(R u65 Z418 65),(R Z2164 u122 122),Z3827,(R u65 Z418 65)⟩,⟨(R u14 Z771 14),(R u121 Z2519 121),(R Z3996 u60 60),(R u14 Z771 14)⟩,⟨(R u22 Z1195 22),(R u63 Z2808 63),(R (R Z4144 u43 43) u60 60),(R u22 Z1195 22)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3327,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z480,Z2256,Z3880,Z480⟩,⟨Z859,(R Z2592 u122 122),(R (R Z4042 u27 27) u43 43),Z859⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2909,(R Z4165 u60 60),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u36 Z1831 36),Z3439,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p810027 ok810027)
