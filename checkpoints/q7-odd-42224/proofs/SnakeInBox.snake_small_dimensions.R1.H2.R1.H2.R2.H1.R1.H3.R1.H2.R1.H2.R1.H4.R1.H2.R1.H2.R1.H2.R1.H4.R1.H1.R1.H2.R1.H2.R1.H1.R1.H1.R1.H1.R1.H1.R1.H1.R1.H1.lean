import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1570341 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3227925) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969221) (lf 9371810785588483047582) (lf 6913024035)) (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 128107132035269) (lf 16846282987)) (node (node (lf 18143619751945) (lf 3359091) (lf 18143619751945) (lf 18143619751945)) (lf 8855234388183685070992) (lf 745555) (lf 1657386792662171728)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 53332555767885) (lf 2072701))) (node (node (node (lf 11074117765) (lf 3195173) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 869299194305118368) (lf 1603340847750348836)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 103915460059301) (lf 6241787981) (lf 68726792429645)) (node (node (lf 119309428007061) (lf 3539325) (lf 119309428007061) (lf 119309428007061)) (lf 34638307680295) (lf 119311307530437) (lf 974931)) (node (node (lf 53328528777233) (lf 116561655005256) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187741) (lf 139103322218709) (lf 69826975096895))) (node (node (node (lf 9740205152083120300036) (lf 3326251) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1035923583082487970) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 46730922074117) (lf 3408225) (lf 46730922074117) (lf 46730922074117)) (lf 4228243495) (lf 15906480269) (lf 130307497500845)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (lf 7010591510958326464662) (lf 1540295950055555094) (lf 8523800679)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 3195197) (lf 24740957921293) (lf 24740957921293)) (lf 101716168335497) (lf 1638599) (lf 132506789388457)) (node (node (lf 2080579607) (lf 3506535) (lf 2080579607) (lf 2080579607)) (lf 106114751783085) (lf 114912724066449) (lf 13503584176538450182190)) (node (node (lf 103914386186389) (lf 138550008840236) (lf 103914386186389) (lf 103914386186389)) (lf 12953526441) (lf 14832853203) (lf 8389615707)) (node (lf 3422871587) (lf 106115691405471) (lf 123710025212121) (lf 3227913)))) (node (node (node (node (lf 10872832132) (lf 3473689) (lf 10872832132) (lf 10872832132)) (lf 125905424130211) (lf 1441187619047702584) (lf 15772475619)) (node (node (lf 5435957257) (lf 3162443) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 84626873552489231146975240) (lf 3506547) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691405347) (lf 14698569875) (lf 132507192107241)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 53332555702301) (lf 1711436586065690684))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 103915728511141) (lf 5167947789) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855654) (lf 121510599237781) (lf 1007667)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 139103322218653) (lf 14093884496544902398014))) (node (node (node (lf 92919001325701) (lf 3359023) (lf 92919001325701) (lf 92919001325701)) (lf 31338833174565) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (lf 11879702699) (lf 62127843418185) (lf 1957999)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 119311307448473) (lf 7986798647)) (node (node (lf 106113677861009) (lf 131956831289446) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956079) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 44535120453701) (lf 16175145161)) (node (node (lf 100615582834835) (lf 3441003) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 8117414157133615939724) (lf 1638472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 16846151899) (lf 8523833403)) (node (lf 11476967587) (lf 140200686117047) (lf 123709622460577) (lf 3244301)))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (lf 125905424130181) (lf 1441187618913452064) (lf 1876069)) (node (node (lf 10805715081) (lf 3293515) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 8560262142083443753096) (lf 68726792478821)) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11289668611578869858322) (lf 46734814781461) (lf 132507057856689)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 33539064438813) (lf 105180088500219139439820828) (lf 139105067180221))) (node (node (node (lf 22541666164741) (lf 3408169) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 46734143692805) (lf 1892455)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 14027432133) (lf 139104396091621)) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (lf 93696104730988573316399126) (lf 990909030104334484) (lf 13651140118577370775602)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 139100905906333) (lf 139103053652125) (lf 140204578824415))) (node (node (node (lf 110512261177481) (lf 3408183) (lf 110512261177481) (lf 110512261177481)) (lf 1333088032240467976) (lf 1026937276964864197) (lf 128108608659657)) (node (node (lf 954848893111279762) (lf 3424613) (lf 954848893111279762) (lf 954848893111279762)) (lf 11745452199) (lf 53331750363153) (lf 69826572574823)) (node (node (lf 18143888187405) (lf 125355600674856) (lf 18143888187405) (lf 18143888187405)) (lf 35737953558553) (lf 15101272217) (lf 1900728)) (node (node (lf 8264866511433774596240) (lf 139654083887216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705591) (lf 139652943790238) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 1477220814650114056) (lf 8855486620552901755048)) (node (node (lf 100066162573463) (lf 3342703) (lf 100066162573463) (lf 100066162573463)) (lf 106114751766673) (lf 1080987069898653896) (lf 1080995317913796782)) (node (node (lf 2214846487) (lf 1884262) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 9224371956933029675162) (lf 16980599019)) (node (lf 15235080355) (lf 105015911309471) (lf 1013431976714698912) (lf 3244303)))) (node (node (node (node (lf 4630814725) (lf 3359011) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 106115557171377) (lf 1603340847750594628)) (node (node (lf 14027071633) (lf 3211601) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 1925339) (lf 62129722662989)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 12550824099) (lf 1531270608053633044) (lf 1085498367650955440)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 139103053766869) (lf 1139548160517701820))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427555) (lf 11953868503918762827780) (lf 13208400242012120989734)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 15906480325) (lf 139104396091565)) (node (node (lf 50029859659795) (lf 131951596797976) (lf 50029859659795) (lf 50029859659795)) (lf 105015777091735) (lf 1540295950055653446) (lf 1859795)) (node (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 6510338139) (lf 140204511576254))) (node (node (node (lf 900812294115631236) (lf 3522871) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716168335525) (lf 1026937276964839556) (lf 15638257865)) (node (node (lf 17044108140563) (lf 3359079) (lf 17044108140563) (lf 17044108140563)) (lf 16040452263) (lf 12396716465226405969936) (lf 69826438324271)) (node (node (lf 85837127663781805736280084) (lf 139649252048936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953526455) (lf 6376104027) (lf 15571026104)) (node (lf 8265006124671490523280) (lf 69823216672799) (lf 1585320401457348640) (lf 3514795))) (node (node (node (lf 1302673) (lf 3211591) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 119310502125765) (lf 109412288176133265261609002)) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 1728595) (lf 1974385)) (node (node (lf 6375596059) (lf 102266795671606) (lf 6375596059) (lf 6375596059)) (lf 102816351084699) (lf 53332555816989) (lf 17114816731)) (node (lf 55528088969251) (lf 140200551833775) (lf 6913040483) (lf 3457297))))) (node (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (lf 10773096719422698307588) (lf 1581121) (lf 15504023779)) (node (node (lf 1140957193) (lf 3457353) (lf 1140957193) (lf 1140957193)) (lf 102816082665643) (lf 128106595131529) (lf 16040943787)) (node (node (lf 31338296188949) (lf 3391859) (lf 31338296188949) (lf 31338296188949)) (lf 8855301943827497287824) (lf 679955) (lf 1657386792662171728)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 68725987057749) (lf 68727732019261))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 869299194305052832) (lf 128108474425541)) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 95119232770189) (lf 7315529805) (lf 68726792429613)) (node (node (lf 101715631349897) (lf 3359103) (lf 101715631349897) (lf 101715631349897)) (lf 34638307680279) (lf 121510330785989) (lf 974899)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 123709890928797) (lf 69826438225983))) (node (node (node (lf 84122371432581) (lf 3391789) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531660455) (lf 112713432342661) (lf 1071984270166999238)) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7449468967) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530086) (lf 123709622493385) (lf 1040503)) (node (node (lf 106113677893777) (lf 131956697071716) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211759) (lf 8523604059) (lf 3195139))) (node (node (node (lf 24740957888517) (lf 3277119) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 15436677319) (lf 15638241481)) (node (node (lf 3691192343) (lf 3539303) (lf 3691192343) (lf 3691192343)) (lf 132503030849709) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 121506572230805) (lf 1490998) (lf 121506572230805) (lf 121506572230805)) (lf 12953526425) (lf 16846135515) (lf 8389615675)) (node (lf 6644097059) (lf 140200686117051) (lf 123710025212113) (lf 3326217)))) (node (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 11806208975238779568160) (lf 15504007331)) (node (node (lf 5436088337) (lf 3195211) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 10330320810210796666888) (lf 3539315) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405331) (lf 119860996235410) (lf 132507192107217)) (node (node (lf 14966579355) (lf 139650191573046) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 68725987057693) (lf 1711436586065559612))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144912193109418018) (lf 46734412161093) (lf 1044961022799544484)) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (lf 130304007577765) (lf 7315628109) (lf 139104127639781)) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730989123407855638) (lf 990910679573217476) (lf 811091)) (node (node (lf 53330676293649) (lf 139651399532616) (lf 53330676293649) (lf 53330676293649)) (lf 106115557073053) (lf 139103053717709) (lf 14093884496544365527102))) (node (node (node (lf 110511187370117) (lf 3195187) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 117111747289221) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 3539297) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 981886983952621714) (lf 109962437656616) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 14564368537) (lf 974903)) (node (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 69823350956063) (lf 140202833862815) (lf 3285391))) (node (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 40136939708425) (lf 16175145129)) (node (node (lf 100615985504407) (lf 3211631) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 8117414155484147122316) (lf 1736788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94905178124558541550665770) (lf 14967070875) (lf 8255266875)) (node (lf 15235063971) (lf 140200686117039) (lf 1013431976714764496) (lf 3326221)))) (node (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 106115691421881) (lf 59930162520101)) (node (node (lf 11879456905) (lf 3342667) (lf 11879456905) (lf 11879456905)) (lf 11068532865973856059428) (lf 181426532859980) (lf 59930565189677)) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550856883) (lf 51132995510293) (lf 1085498367919587536)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 123709890978005) (lf 139105000063196))) (node (node (node (lf 40133852209157) (lf 3424553) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 55530236715013) (lf 13208400242012121219142)) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6936768500368374268044) (lf 14832771277) (lf 132507057823949)) (node (node (lf 32437673631771) (lf 94568200896536) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091763) (lf 990910679573102740) (lf 2056419)) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (lf 864795044787617948) (lf 9298167940976811344076) (lf 140203773386943))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (lf 10920724715757726105608) (lf 954875284611965060) (lf 128108608659625)) (node (node (lf 954846693886673028) (lf 3457381) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226795) (lf 62127843385361) (lf 62129856897071)) (node (node (lf 33537319477269) (lf 126455112319016) (lf 33537319477269) (lf 33537319477269)) (lf 31339772715033) (lf 14564270233) (lf 1769656)) (node (node (lf 8265006124671624773784) (lf 139654889193596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216705583) (lf 1843297) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 1477224663142154248) (lf 1925227)) (node (node (lf 100066162565266) (lf 3375473) (lf 100066162565266) (lf 100066162565266)) (lf 132504104607917) (lf 1008921229187940496) (lf 1144046262788374702)) (node (node (lf 4228128799) (lf 1966192) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 1810525) (lf 16980599003)) (node (lf 8338730055520019054755) (lf 140200551866551) (lf 1013431976446263456) (lf 3260687)))) (node (node (node (node (lf 10000343173) (lf 3391779) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 106115288670369) (lf 1603340847750594596)) (node (node (lf 14027202705) (lf 3342673) (lf 14027202705) (lf 14027202705)) (lf 103915728511147) (lf 15705260236) (lf 62129722662957)) (node (node (lf 119307280507017) (lf 3441021) (lf 119307280507017) (lf 119307280507017)) (lf 12550824083) (lf 12544200348022960848916) (lf 1085497268139327664)) (node (node (lf 18143888220177) (lf 131954281152576) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311901) (lf 121510733455517) (lf 139104060407996))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 11953940561512800755716) (lf 128108608643239)) (node (node (lf 46731190509587) (lf 3277151) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 13758931085) (lf 132507057627309)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 1540282755110715414) (lf 1859763)) (node (node (lf 123708011454623) (lf 131956428636256) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 69825498701915) (lf 140203706269886))) (node (node (node (lf 900812294652502148) (lf 3359035) (lf 900812294652502148) (lf 900812294652502148)) (lf 128104447402149) (lf 1630279) (lf 15638257833)) (node (node (lf 30238247673875) (lf 3408231) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 12396716473473078755344) (lf 69826438291503)) (node (node (lf 85837127663781805736230924) (lf 1409068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107875993) (lf 6376087579) (lf 2056315)) (node (lf 1335331) (lf 96114251522628260181950494) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 1433745) (lf 3227975) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 119311039013063) (lf 16040960235)) (node (node (lf 31337759301653) (lf 3482023) (lf 31337759301653) (lf 31337759301653)) (lf 132503030800529) (lf 696403) (lf 62129856946257)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (lf 138001260044443) (lf 68725718605909) (lf 17114816699)) (node (lf 55528357404707) (lf 140200551833759) (lf 7181475939) (lf 3490065))))) (node (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (lf 10773348923200854310916) (lf 35738356260897) (lf 15772459235)) (node (node (lf 5435957261) (lf 3490121) (lf 5435957261) (lf 5435957261)) (lf 102815948431523) (lf 128107132035209) (lf 15772442795)) (node (node (lf 31337759285257) (lf 3424627) (lf 31337759285257) (lf 31337759285257)) (lf 1466419) (lf 14698586323) (lf 202317723713616)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 53332555767837) (lf 68726792364093))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 869299194036617376) (lf 130307766132901)) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739125925) (lf 6241755205) (lf 59930162339885)) (node (node (lf 119309428072601) (lf 3383707) (lf 119309428072601) (lf 119309428072601)) (lf 34638307581975) (lf 117112149942421) (lf 1007715)) (node (node (lf 35736342700049) (lf 125357748158536) (lf 35736342700049) (lf 35736342700049)) (lf 103916399599773) (lf 139103322218701) (lf 14093884496544902529118))) (node (node (node (lf 92918464454789) (lf 3457325) (lf 92918464454789) (lf 92918464454789)) (lf 1035927981531652258) (lf 125908377215173) (lf 1071984270166999206)) (node (node (lf 86321931657363) (lf 3473761) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 120407060603027) (lf 138548935098396) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530070) (lf 15101272277) (lf 8523800631)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211743) (lf 8523603999) (lf 3227907))) (node (node (node (lf 9887797112474236461060) (lf 3350935) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101716168319113) (lf 1884359) (lf 15638241449)) (node (node (lf 3691175955) (lf 3359083) (lf 3691175955) (lf 3691175955)) (lf 106114751783081) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 6936696433977169445004) (lf 1523770) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12416524441) (lf 14832853147) (lf 8523833451)) (node (lf 87650737709102135901454371) (lf 106115691372719) (lf 123710025179297) (lf 3178765)))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 1441187619047702560) (lf 15772442787)) (node (node (lf 10035389081661512712200) (lf 3244363) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1053944579064430763) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 10330428900450345598996) (lf 3252619) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959840803) (lf 1744981) (lf 132507192074449)) (node (node (lf 12819095703) (lf 105565599039546) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 68725718556749) (lf 14020088513050138345532))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 130304812916909) (lf 7315496973) (lf 130307900350637)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104703966975552176150) (lf 990910679573217428) (lf 811059)) (node (node (lf 87046200935750735069642768) (lf 123159530176596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472877) (lf 121510330736797) (lf 14093884494345342271550))) (node (node (node (lf 92919001391241) (lf 3277107) (lf 92919001391241) (lf 92919001391241)) (lf 10920724715757726105608) (lf 125907840311429) (lf 132506789404901)) (node (node (lf 117108525670533) (lf 3375461) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 53331750395921) (lf 69826572574827)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 15101272265) (lf 15638143161)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148527) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 95118293082253) (lf 3473729) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 44535120437257) (lf 132506789159081)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 97318390276241) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 8117414157133615890572) (lf 1835104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665754) (lf 14698569883) (lf 8255135803)) (node (lf 11476983971) (lf 140200686117023) (lf 8302034753247350751392) (lf 3162383)))) (node (node (node (node (lf 2483200005) (lf 3522845) (lf 2483200005) (lf 2483200005)) (lf 774711505958748292) (lf 106115691389105) (lf 55531981545509)) (node (node (lf 14026940553) (lf 3391821) (lf 14026940553) (lf 14026940553)) (lf 11068532865973856059404) (lf 1794253) (lf 68726792478765)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 12282388643) (lf 1531274456545771588) (lf 1085498367919587504)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 139103322218715) (lf 139105000063164))) (node (node (node (lf 40134925950981) (lf 3457321) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 55531042086981) (lf 13208400242012121219110)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 15906513101) (lf 132507057823917)) (node (node (lf 32437539397651) (lf 1245208) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957927) (lf 6376022087) (lf 2056403)) (node (node (lf 123705863954589) (lf 139652204838996) (lf 123705863954589) (lf 123705863954589)) (lf 1135012671898730668) (lf 8265136760400524181660) (lf 140204511707358))) (node (node (node (lf 756688309946753156) (lf 3473719) (lf 756688309946753156) (lf 756688309946753156)) (lf 1333096278779019272) (lf 1026932878649892996) (lf 16175145191)) (node (node (lf 954848893111279748) (lf 3506533) (lf 954848893111279748) (lf 954848893111279748)) (lf 16040452267) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 51131384569877) (lf 131952670539816) (lf 51131384569877) (lf 51131384569877)) (lf 35737953443865) (lf 1008925627771322520) (lf 15571026104)) (node (lf 8265006124671624773776) (lf 69823216705567) (lf 53332690051153) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 1477224663142137864) (lf 7315742763)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 1080978823225868432) (lf 1144046262788341934)) (node (node (lf 6375612447) (lf 2064508) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 53332555817045) (lf 16980598971)) (node (lf 1351717) (lf 140200551866543) (lf 1013430876934635680) (lf 3293455)))) (node (node (node (node (lf 11074084997) (lf 3424547) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 7121298999747529801888) (lf 1603336999258325028)) (node (node (lf 7674638256168252833928) (lf 3375445) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 1679437) (lf 68727060930637)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 1531274456545656852) (lf 1007735)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 11658900734477227884572) (lf 139103053766813) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 11953940565911115702276) (lf 131407277777063)) (node (node (lf 15944596496389) (lf 3318163) (lf 15944596496389) (lf 15944596496389)) (lf 4228243499) (lf 15906611405) (lf 139104127590605)) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841255) (lf 1540295950055653398) (lf 1728691)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244527) (lf 8523620447) (lf 1148555359906676926))) (node (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (lf 101716705222823) (lf 6912811079) (lf 16175145189)) (node (node (lf 1677910035) (lf 3424615) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 123709085556937) (lf 13503521126143666995246)) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (lf 12416639145) (lf 104576584825608357357961242) (lf 8523849851)) (node (lf 2617548835) (lf 106115691405495) (lf 1585320401457250336) (lf 3383707))) (node (node (node (lf 1433759) (lf 3375433) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 128107132035271) (lf 15906726059)) (node (node (lf 31338296188951) (lf 3506545) (lf 31338296188951) (lf 31338296188951)) (lf 132504104607889) (lf 6107603027) (lf 1657386792662171728)) (node (node (lf 6375596055) (lf 109963377180726) (lf 6375596055) (lf 6375596055)) (lf 7010609527555859234970) (lf 51133398294557) (lf 16846250171)) (node (lf 24741763391493) (lf 7084410014100092207262) (lf 6778806307) (lf 3358995))))) (node (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 11806208975238779568160) (lf 15369789603)) (node (node (lf 2214731785) (lf 3539273) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 8560262142083443769540) (lf 9224444023324234498218)) (node (node (lf 31338296188937) (lf 3473779) (lf 31338296188937) (lf 31338296188937)) (lf 3959873587) (lf 14295916691) (lf 202317723697232)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 68725987057741) (lf 1711436586065690716))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 869298094524989600) (lf 1062977070778040516)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 130303739125901) (lf 7315497029) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93694038668630720082395158) (lf 121510599237829) (lf 1007699)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021037) (lf 123709890863261) (lf 14093884496544902529086))) (node (node (node (lf 110510650499205) (lf 3522861) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 125907571875973) (lf 1044962122311188646)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 11142328850567594852390) (lf 53331750395977) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 1376296) (lf 120409073885339) (lf 120409073885339)) (lf 828762948696850582) (lf 14564368585) (lf 974951)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 12913288357932669026334) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 3375425) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716705222793) (lf 1646665) (lf 128108474212521)) (node (node (lf 3691241495) (lf 3391851) (lf 3691241495) (lf 3691241495)) (lf 132503030849705) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 8117414157133615939732) (lf 1572928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 14967070931) (lf 8523833435)) (node (lf 11208532131) (lf 106115691372703) (lf 123709890961569) (lf 3195149)))) (node (node (node (node (lf 1409392645) (lf 3244315) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 1441187619047669792) (lf 1053968771944571042)) (node (node (lf 10805715085) (lf 3260747) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 8560262142083443769480) (lf 62129722712109)) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959840787) (lf 51132995624981) (lf 132507192074417)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 22541129293829) (lf 3375401) (lf 22541129293829) (lf 22541129293829)) (lf 100616656707747) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (lf 130304812884133) (lf 100344827939109294114897932) (lf 139104127639725)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93696104730989123407757334) (lf 972894631594852500) (lf 679987)) (node (node (lf 87046201075363972919820304) (lf 125358553464916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472861) (lf 139103053717661) (lf 115457101795695841518534718))) (node (node (node (lf 110511187435657) (lf 3359031) (lf 110511187435657) (lf 110511187435657)) (lf 1333096278779019300) (lf 125908377182341) (lf 15638257893)) (node (node (lf 702645114753925252) (lf 3391845) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040468655) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 18143888236565) (lf 123156577386536) (lf 18143888236565) (lf 18143888236565)) (lf 35737953558569) (lf 123709622395033) (lf 1900760)) (node (node (lf 123708011454609) (lf 138554572243056) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148511) (lf 123160269373598) (lf 3326211))) (node (node (node (lf 112710479126669) (lf 3506497) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 1477224663142154308) (lf 15638012073)) (node (node (lf 86871620378770) (lf 3309935) (lf 86871620378770) (lf 86871620378770)) (lf 132503030833321) (lf 132506252353681) (lf 1144046262788374758)) (node (node (lf 1302559) (lf 1867876) (lf 1302559) (lf 1302559)) (lf 94905178124558541550600218) (lf 16846119067) (lf 17114833147)) (node (lf 12013854883) (lf 105015911309487) (lf 1013431976714764448) (lf 3211535)))) (node (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102818) (lf 106115691389089) (lf 59930162274341)) (node (node (lf 11879587985) (lf 3178833) (lf 11879587985) (lf 11879587985)) (lf 11068532865973856010252) (lf 1925325) (lf 68727060930661)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 12282388627) (lf 1531274456545771540) (lf 1085498367919390896)) (node (node (lf 53328528793625) (lf 125357211287616) (lf 53328528793625) (lf 53328528793625)) (lf 35738221912093) (lf 123709890977949) (lf 139104999932092))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 55531042021381) (lf 13208400238163494748198)) (node (node (lf 15944596496403) (lf 3440987) (lf 15944596496403) (lf 15944596496403)) (lf 8707709974640019669132) (lf 14832738501) (lf 139104396091597)) (node (node (lf 50031738724379) (lf 105563317338136) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 6375923735) (lf 2056371)) (node (node (lf 106113677910169) (lf 125359358771296) (lf 106113677910169) (lf 106113677910169)) (lf 1135012671898615964) (lf 1826911) (lf 140204511707326))) (node (node (node (lf 900803498022609028) (lf 3506487) (lf 900803498022609028) (lf 900803498022609028)) (lf 1333096278779002888) (lf 1026937276696404100) (lf 132506789404873)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 12396644407632368042000) (lf 69826438324327)) (node (node (lf 85837127537679366701088780) (lf 138549740404776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115288719529) (lf 1794139) (lf 15571026104)) (node (lf 8265006124671624741008) (lf 69823216672815) (lf 1585320401457348688) (lf 3482023))) (node (node (node (lf 148437157003280) (lf 3227973) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 114912455614661) (lf 7449960491)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 106114751733905) (lf 1080987069898653840) (lf 1144045712696983726)) (node (node (lf 4228112411) (lf 2080894) (lf 4228112411) (lf 4228112411)) (lf 138001528610971) (lf 68725987057755) (lf 17114816747)) (node (lf 24741763391523) (lf 140200551866527) (lf 1859683) (lf 3326223)))) (node (node (node (node (lf 13221568645) (lf 3522851) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 869299194305118384) (lf 13134568224772871192612)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (lf 130304007577771) (lf 5436448837) (lf 68727060930605)) (node (node (lf 101715094446217) (lf 3506557) (lf 101715094446217) (lf 101715094446217)) (lf 34638441930791) (lf 121510599237843) (lf 974947)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 123709890928845) (lf 69827243663455))) (node (node (node (lf 9740205143287027277828) (lf 3309867) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 819750800968704162) (lf 117111747322053) (lf 131407143526567)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 14832738445) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 1277980) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 1540295949250248726) (lf 137454121795762)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 6510338079) (lf 3162371))) (node (node (node (lf 15944059559941) (lf 3522875) (lf 15944059559941) (lf 15944059559941)) (lf 128104984289447) (lf 179227241021511) (lf 132506789388489)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 132505178579145) (lf 13503584177088541573166)) (node (node (lf 121506840682651) (lf 102266124582956) (lf 121506840682651) (lf 121506840682651)) (lf 12416639129) (lf 14967087323) (lf 8389615723)) (node (lf 3422855203) (lf 106115691405487) (lf 1585320401323032608) (lf 3178761))) (node (node (node (lf 11678236816) (lf 3408201) (lf 11678236816) (lf 11678236816)) (lf 10994736874783114616866) (lf 119310502125705) (lf 16040943843)) (node (node (lf 31337759301641) (lf 3539313) (lf 31337759301641) (lf 31337759301641)) (lf 8855301943827497320616) (lf 5704933395) (lf 202317723713644)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 68725718605853) (lf 16846119099)) (node (lf 55528357437477) (lf 9371810785588751483038) (lf 7181492323) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p1570341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c3108257049e09d413c808300261cac39685f900ca1f943e087bf104a2224000822b0926036c09d80a48faf1f5c41a4ba980ee225c48887ec85930b241464ba7846e0d0a5d2ca0b04ad2e8e4878832974319343144b79817e2de25cfc0d707720d125ceca670bbd2e6e10d87d9901609543ec88369417282c4194b99941622025cbc4cf0bbd2e56558851897270e345c9488d911a124a5c9c19d08152e461aa803d04ae044c5c7c83511f6202251dca3b113d2e3654f8830971717e430c4b898ede25da5c3c42f0c412e160d4810c970716145bd4b818bf21a6c30d4b7f8c3a1cac28c4b7d885e2a625bdc42f0a392de60cf8b7496ef198c3a74b75807a044a5b9c35f16e315443a94b6f875a1e6a5b6c2d90de52dae336871a96d307f412b48b987161022447c8b90f97124c3e5888e96cf01d415c4b6584420f341944b639192202a4fec7330c0a27f43c94b619416201a51bc1b9146d2d7e267847296bb1d24112832896b71a7c5acc76307761e245abca2108112d5630d87250f112d4e112824e96a308941294b4f93ca1e5425b8ae6969b19743a84b4b835229ac3c44b3f8b322cfa5a4c5a10a8a14ca5a3c53911e622a649288a884330c4c1ee8380842f085c0028218968b02a42b281488583022c1278257058201dc3f687c1102e225c0d6803d09ad1fce03b83db0fe623b44314b43830a2d0604b807e96771cd459d4b3f8a0a14c259ec603088a19443154b3b8a561dc43b98b398892126a59bc211089e18aa371c6e30c12190a59ac3c708112cce507891485cf0b9c03f4b318c0a189a597c7330f6d2b0e3b78ac2965b0bf4174807e965713b403f4b29887622244888874964f1f044448492964b1b44591c5bd0f552c862fc861a963f13543834b1d8eba1e22572c67b0de60b6c16a837e93cb1e6c3cb86a70d6e2b920ecc745078e1b444f241d383a601e40ec4b1b810e103a3d6c4fb0a791eae3d6871d0f552c663b4836a962f1c8c39487a8962b0b64167826e9627246c450c90f11412c463a283d106552c3e34482b4961b1ca43c54b0b95fe01fc584c14107e20e0257fc28315fd2c1e36886fc960b050c5454b0395421c1a580c88b09252bfe1f7837e95fb172c3dc498f8716263a57dc3f507ee01fa57cc28507091f463e8889287c30f7c1f04af78b7a1ea257ac2df00fd2bce1d4879695e30fcc1a2434184660fbc1a04aef86ca19bc56a4aed8a92032c0944aeb8cd21d3a574c7390a59137626e85f495cf1dc4572c77309352b8e2d783af0f2d153e274854f0be92b8652a891495bf108456ec3eb07da01fa56dc26f03ce09c253fc5830bbd236653f88d895b30f741a24ad7846601fa56ac5530ead2b4e18d831900112b463018626902724644094acf8d6218a2566c2ef0d721c6a565c3fb06892b2625c84b70f252b1e2a88758958b1dbc3c94ac38dce1eda560c77b070d2afe3ae86a30f11285650a8636957b1d8c3c54abb8e4e1e2a422c297108a1e2255cc8fb12392ade222862a845b081c16f822d04d92ad61178315068d2ace1f487b687c30f8403f4ab191a623ec4514aaf84662ab61f28348955708bc18a83409553232448f4aa7859a2a960c1807e902b1f6c40a4845923a23ec4224aa38e0e1884550c8f5153f24644674a9d8d721e5254dc7d511852a6627d8518952f24644214a958bbe2986530889e944b28944674a938d7e1e52548c6630ea9199e107866704d920ee489883a951f28944094a8d89d2123a545c5070165234648788d0947b28f42044a898c9e1d3a543c7a5150b295445f4a83941e20ba540c18b029129fe49288f294fb0f443d4484f909e24944014a7b8da61b2c53cc07709261fbc489888a94ef0d0c1a3818d01dd148639c85210c5529d62d1852c94e719743a74a718b5e1e5a537c76f0f2929b6327875094d728842084a698bb2299e43788c79192231a532c54b0ea9298e2ec8917922e298648c88c094bf287c47a4a5d94aa23ca51ec7a7124728f449148dd921e237242cc7db10b1296e332862894b316140d185d894af233452ac9251245294e1aa840e94a323744878928949f236431a4a4d8b7a1762525c19d082129264948853921e214a523c53d148b24a4521c90f11592906282873e947f1a243ca4a3d924a219a51dc919100928e62c7878a946f072c03f490192021cc251ac07700821fb448887de946715cc3c34a3180da0ae23fbc0770fa21fda517c06d00fd28b62c585d894571974514c6b50c5122963ec88a4851f0ae415a81e9051d288e0d48a22944f28842054a25923221a2511c40b0f1628864348a1f9232245a50ec35f1437152c3a94a1989de17c250bc5090e7d28564668a13924a2362508c867141f24944274a0d8cd61d42505c90f10d5018e0ad815900c604d40998a09800201dc3e189130fdd281e00087c78f8e1f12502c8fb11a521c63ed8870940716642d5849a94030fa41f983b293ff246444f49fd8b2a27ee2d2849a93f301e403d83fc93ef000424987c5121a22324fac5a10f2527ce137827103ce09124f8c4ef05f61c624f7c3a506ea0ad24f6c77713d71de424d49e9838a06d403f49e78756071c21149e5844a0d3c31a872d0651278e3a589e181c614fa4efc59d13bb16c424d49db81ce16fc1e289d98a7a1cbc19545798af216e42ec49d7888a14aa4eac3511269) (ReplayFast.packedGroup 6 0x2eea643cb770e9e19643348973190625c44b78c8583fe2f5a641c69b12dd320642b88b10a7d31fe05f8c7d81c631f4401810f007a25a263ec0e3060e283c4548bad162221941dc8b890b6e31ee3dc897697a3133c4038bd098f32e8c47b4c77843a07dc1294b8183fe2e021a8c34f06a224c263ac64f0c0618ac31484b908a531ce32a874e98e301e41804c6d83fe095a631c74506513126183822104ea0ca438e836a96171bac3214b01830e02b40794af5874a01b41594ac18e6a14b2545c4ef0e3524961d28a3092331bac304868692270bb457a422f8626081c1178347068603ac1f7807f009a0bb41344911850a316424d490f8636312424d490d89d60272485c77f0ae12426302873e920f0c4c1f98ac0920b240c62982b5097614c2481c4bd097214c247dc14107e20df247cc31307e623b63bd837e91d3011404e42e1873e0b8417888de91cf0c6c54548e592a21a5c4aa48df87c201fc0a0837c91930c641c248bd8e6a14ba45bc2b50d52126a041c1ff01050b060b982c0916b0e9458548658e96318a3e7c8650f9d20b6432882c8fd721943f547e390ca1f8a249c8bd092501de45e8076800322f400047c991da1f22414c90d10512006486880090f7243443d47ff92261ffa439c91316011f0e48987c290c3244c43047e792261f9a3f6c9110fd9079643981e4814b21cc052483990e620e2423c873108d212648788488ff7243c3fd4881921e220240fc919103d206e48c881a895f246425747f992321fe242ec91910b91fc646487f091632324458488591922212046c8fb0119225647d88f8912323ec46f488391f6220a40ec925103920664928818858f249416347fd924a1ff23fac9250fe91cc64838730909b2424398484b92161cc2424c9050e61207e48187308cf323a433c481d91ca19e240dc8e70cf1157645b855c903322d42ae44af912a12ba249c89109250c4642683108fff212c18842c790920b1a0f2c81f03c91ff640c81e48ff720740f247f990360792052c7ff01491fd63fe80a4811b1fe404647f18ff6023203bc7f500ed1fb63f680768f9b1fc403b40018f9a00023e4c7c900011f3e3e7800080c70e440314c2b98da30aa585c3131615276e3a589da96b70e645ad4c6f86260d12636c2f318592bfe1898afe86830c4c1a04b11860e2c42635c3611419301616a8c04968b058c5a24c698da2319e2fc863498cb0fa42124c6389f6038c29e47bd8d921ef23e1c7c300013186217847098bf047c04e485f90e6217a3e8c4930fa220b242dc92510b52a9e04b8aa698bb0bb403f4901924a2402171c2f505c601fa62dc28506fd31663be837e901f10a428a47c7827a00043e3880e9117124c36e888b122623aa62bc3750565210613f84930fa2210262ac7370f71158e2b1855f0f71314e25e84bf0569314634087b904661cdc1a14c4f976e1e2a626c313074a3122625c31318931df4143837e988f12cc25e871698831df433d87b698570e846208c2a988b17142e18a789887144428a4c418ef60f8c1d082e9165a05041be8381063230143db4817902e01da61fc5d708d214e261ec6c90c95205e3f68911102d30ee4f7816498731bac3db4c378d921c1261ac2250da218e2619c75d0f152086489882096532ca42494b2f964e21d21c1c6e7165e2fca1bec3830e6e0df22b2c5630aca0e02618c06d02c930be35d8716985b0e7c615c3e3084530a632b86e70e31293e4928a4e984f2b7403f82e10845144639585110c39309627d851698471b2438c4c2188b6305260fc7190e3612f460ec67b0935306e36487a6983312dc2598486982f0f9c1f2807e982b10a424346818f761ee439b8681068608dc3784c1387f20fec03f4c118f161c9c28a4c0f85ee01fa606c4fb0a7d302e351869f138530262678706980f180c5f94c058d060a2a601c2110c513006103828505652ffe14281f297fb14042dc853897f71d743d44bf980da06f40b647bf92221efc0004877921a21da5fbc0e3021d227e48c8429113e14525fac0d70a7d1f8648687e097e71b9c3214bf18c161cfa199c73706661eda5f7c46f0a722fb6454887c97d7038c0cf853d15371764456ca9b11592abe35b879286af0d5c557411d8122006c08e805497d31d2c4c54be7942620ba5f2c66b0ead2f8e3b18be18b161e2a449c89309252f7e1268bdd84360d2a5edc11117b32d842084bd78bf22d4c5c6861a8eb30d843ac4bd58b5e14b2130c34504c20d2a2a1c5a30a8614ca5e9c4d108e52a961a3834505ae2a925e8c8c30bbd2f3e27d842f0a322ac430c4bcd8aa619bc029848c979717fc30089f69793160c28b4bc786a22f161dd83071787101c508ca1117592f063348bbf8a9a1d5a5dec7270a2d1f1603b87f10fda243448887c5102e000405b81ae9777037c06d8a0896b30e3c5ac4bb984360d1a5c5c42f17152ede5898516976b086c12a4bb38f122ec652f8706975f08bc53b4bad81c61d2c1954bab88ba18da55cc2f105c201fa554c8890c31234e0cf85de919f1e1c444cab911a5202e554880a901b1a5c3c44807921e201a3edc7db10191fbe3f780769087117441ac5f90c6520ce1b18a1a904b0d9450d47dd885211c20c5c18b02951f56435885316b91f4e32c874e8f8301d415b40838d36219c434886b0fba1f4c3ea87fd1086233c4198293052e)) (q (ReplayFast.packedGroup 6 0x1a61e483cb0f99018e031893500d225944b18973172a259c6558359169a256c3a8896f03fe19a432a896912e200f42178c838bf2187446a888508ba11c25cac97313ca0e241aa84fb172a19a432e865512d225bc4b8803d085e1d1c22e847110fa221c43f88a910e227fc29f851901ee10425cac35512e627941c4874f172a25bc641895b03fe331c233854d12da06a4208886710d221bc52a8a97153e231c67e897717121e4c34486a70d6e0a4c24d82790aae33343738cdd964225c2666c7b50f6e16dc60985d90bba02042c084d9164e225a663c4fb06aa25a42aa803d085e174c12b8831106e1f5c4ff8a9f110a21b428c85150c3a11d420880b9018212842fe808b09b61f3c44d4c8386aa27941c486b907621e4c49f8b89033a02fc1e0840b10ce21ac52a880719fa2dd44b6854d12d12e564f283890d621e4c399875b0ee21dcc5c4862709361d0c1e084b10e261b2451e42ff88e21874041ca9f10fd01a6031893500d2258c4b38cab06b2256c3a98751198e0ebc49f80bf09f6020c2a68969007a0bfc4b8864f19062e544b742ff89f61d1c22e82ff199a1bfc3828689098a1e4c2f8875b19ba2e22666c6c90da225dc5c48ab2810713ec4b685550cb2198c4b88c8312de17e40414cc786b21d443a9895b0df21e6c3cb842708421a243ad876f0ee62e24166830107720f9c23f809b12de07fc2e885f112da15546608659124e25c454f8b20972b07fc2178b95170d0bfe22e874711e623dc45488810a723334239408383fe33ac558861a80d3259449a835512c633dc1c484fb198e219c434886b10da29544ff8ba3112a01a44b680830a9a25a4230803d04ae09540ee82ff12ee2e243c986890dfe1b243da85c908fe25bc21781ff0a32256c05f8c99876224fa23fc6bd0d56126a17fc21b0ed20f04668874312e21e9c3d486c905861b342db85c30c9208ac2f8864f104e13144b788730d321c1a041c5f50bde13142db87070d121e4c3ad8b8907821d0c3d44069998e21bc463886d112a21a454f89ff152e219c52a88a909f6327c4b48cfb19fa25dc5c487930d12020c33180690ea1020e0d4886f118e21b444a8869153e27fc54b838906aa25bc675893f0dfe1c1c1d886c90996256c3da81ff0b6e0a4c31085d904ee144c04140698d1206a41c484030d7e1af435583b30936155c03489710e8e1bfc3838b1f0d921b4c36584cb0f6a224c2db87f701c21eb2034c95b0df2180c64c85b70b9a159c2ee873f098a0c5c19a83150666191c00486ed08fe0bfc03f80690139326630186f90f6a1ee436482db066e304c38182ff0c8e131423c847f0c5602740fa8c9899fb1da41e08cc099f70e241aa874f16ee19644b7897119d633442fc893f17120ec43c9895b0d1233e2663c38906aa102420883b9078206a40ce8977171225b449f87b70f261ee41d886c90cf61a242e4895b093612d435e85f512de15340ff8969198e1bfa67cc1ff0c3533de1aa879b0f2e1a243ad8b89078232343a1895b1172219c4368a55112a33043d4896d0b6e17c4262870699eb029c0774943835206744a14cf386aa06a464f840e99e313ec5c2853d19df22a44014aa195421bfa664ccc90e0933b646388fc99d702fc2c2851699d30b5c1204ce78ed23302672c6030c9e18a2671c7691979327e43788c710d622044038355193d33860d4896c99bf111c3134b6d8c862db43234cdd8b6e336e3d28cd9948a14e2551c69b099e2a8a66bc5750b02224a66ac68919a71b2437f4cd18ed20f04667c409124632f2666c5b7199713142f84cc991fa231c2ef4cc795422e1a662c6cd10e5330e3018883112a1c1c38286890d92189c321842908b611ba660c74315ed32fe32c8756997b1d0436887a680c7018c4ba4cbb8f9a21ec22f4cb98e9232d265bc88111ed32d61128cb38bf218da658c42f16fd018e0318964995f19643224cad8b76170453c4c9d806e069c0894351807a095a031c35100c624d2643c03104a50186030829698ff13fc28b406386a632ac63f83d117121e5c4b383af12d6018c4ad4c7f99560d4c4b3896b12b632745c48797075e018e49f8063190e31fa64ec95b12d60d4c1838769195a25b464e897313ca0ebc49f80630bea13a463f4c9d86a62eb44ad874510aa214c44a89290f5216dc2f785f100c613141d78c9c995b1da41a98307175a1d14429892915ed327664e879a9957259c653c3ad19190d461a88974992f1a6c5c3435186a2329c64b4ca9899e00d42188474994f0ec46464ca5899629e2651c001107e09fa1a8c965126a0eec183835112b6284445c4ca18caa1d4264fc1a9007a133c5ba84750a26177a64ec6890e0d326e5c682569933017414b4bd194aa1e9a5bcc19f0b0a2f445bc4c9786a224d44b2893f191f0eec1838a11172532363cb8c898f361dc43b98c7d8d86126a63dc03d16bd2fae1108c8880c725946478beb12ca0c1c1a98945017e31f42a689bd0b0a067c3a580e3021a200c4028c8d141e204c1e6806306592fae4b2830706a624fc63e854d01c613ec3a580bf12da16140cf8beb021a16dc2de88031712283c5d683b918f531f64ba80bf06a631f264acbad10ca0ee4649c5b70f7131261e68c48992306a45e34c8f872224fa646c30710062014507885b10260ca4624806382b608740308062991709d45044c89843a) (ReplayFast.packedGroup 6 0x38c5d6872f0a79394e32e86270962394638d8713059e1bda727cd4b10ce22a452a8e4d8a7a1c9c6604e4b88b61502724c72f0e422faa723c02908a538b62fc8e2c9c8b196c3a84e439c621c12720c7b50f6e16dc1dc85dd1c7f299c2074e3d8b6e1ed271dc4cf0e0938e634d86fe9c6f151c3e94a3b94762e1271acc8d12bd38ce4ff851694a706a45294e3191b218ca717c3eb0de138b645588af153e220c448861d08e2092c31b4e2b8c66238446e88b1125214e4709c7271b7903562ce85b11c250346068800301a938a60e182f7084d38967128e278f2e1e6c3b9847e9c4b16742d8847f09361dc43ca4e2389f6145c29c8e2193fe22aa70fc59d09353876071803d021d386e353849a9c332ac428a4e17833a145c70aca3b021927ee3cd87730ee227ea709c771093538462a287529c1f361437f4e0d86aa06a401e84cf02262024403889510d6230c382840f0f461772677c53d19de0432705c54d0e9d38263b7873e9c0f067c0864ddb88ba376a5a7c6b10f2a2d3c39986269c0b22c44704e038f2e1e542ca847e9c0316843cb4b8f84ae2e3c0884dff910623126fec35506a1370e6e187b49bf7282c12a4df98c06191a5d2cba508212b3e3308ace9bef25e43b189889beb0f140cc840a9be70e3c4b24df18e0e361644a886c976f02fc2c78bb71b0926366b8898c9bdf0b5c16c87b685f70b4417d4c5b8632316a6f6c31b02860e026d3cbad1b4e219217dc1ed05150b9e17d82e688c71d3c32a866908c52f3e1ac875295b310bc2fc874708ba2f3c54c889d1146284c44186330df611ba0bbc31315b1019e0ac815b02ee019c3f387ee9bd7224442a4de9804e115245ec8bd096e2b026f3c031017a044a6c7c7290f4d1a4e3498d8e9bcb140428189f685130a240f94de3862a0c5c0044de181c203745044ddf83fe1a6c5eb4ddd86120c2c3e14ddb8e92376c396872b16ba369c29c4ddb8e9208941a7863711c6238442c88b116ba1cbc29c4c2f85ea139c6174dd9888a18ac39c852e9baf1e1c3af87611125375654d88649ba729ac3c74dd18f4a373e52e86fc9b9b2c746e5ca5f0dfd2fb65f684729b93201c4614dc7912a1c1a6e2c45d0e8e11c42398429098a189c38985f71b871b243194dc185e60eac2114dbf9b761a8c502891d0f1136f63a185bd0f49364e3c48a5f0df9347e34b8d928a23160c3c5891b11a2228448a842f16f636cc6d685150d421a44397872109fe14444498d1f04021f3a6ddc6a319f136e632386431b6f0b6411f4db58a3228ec0874db3885e186439585149b6313a42a685f49b5f0d5405f819d16e936b627e857b1b221e2a6d5c5b70a7136a634f8bb29b4f22c442b4da594ba1c12543ca870bad367e2c18787122a246c48f88a91142231c6cf89769b4724fc1d5895a9b43220c4514a7f89aa069c53f4a7b8e0e1bfc26a84cb14f5367e2c184fb0e8616f45e4853d01ee17626cec3d1060e339c5248bac9b37220448d4d9386aa364a6ccc2f1084d365e1ac83e9084136564b4865912e1288e2c18a22879f0c1c1e88b5d1492338a1e6c3cf079a1f326c9c763071e2d2a6c8c91b11421452518c2f11461363e2fd8cf89b1b0c342fe881e9b1713142fa4d89861e13fc40f4d878586093a6c2c763072a28e26c1c6151201354e2fd861896cb0c1c5b240df860e037c6a94d818e5618da6bfc6e50eee1ed26bec21b068535ee44685fd140d35e61e484089aef20ec3f74d758c1608ec3224d73953e27fc21b820116fd35c61c789669adf0c1c5ae4d6d87a21e9a1b8c3d106e135ae27e85148db31b643d34d69834a10426b3c19701be0442447c03d08e1164644785909acb0fa41a24d2b8b1a1a743c3443b9a5610ea69fc5fd1a7d2da60188b689ac707dc10e824e97d70ca45f5832a9ac306943e64d5f998e04426aec6070011356e018820104ad356612b81dd04a919de33b827e9a7334e43224d57806e08ac12a4cc7998e09526aac293052a07f40324d53879e0caa345c6990d16185c44987cf09fe354605c851897532ea426b4d4f8dfe1b243434d4d8b6e1ea26a5c1a9081535263588792833700dc0cd81129a8f25cc358896e9a8b1b0c357849a9a870ee43db4d4187b20f5c3f74d3f83f2186a5eec3b917b934f601b81a5022534ee0ee822a9a73086c0fa824e998b1c1c66284d50fdd34de1c68d358346102a699c24f001a0952367c7c3140e1fbc367888c9a630f0445c4d2f8aea1762696c4a1093e1472695c0310032095a694c4cb0b02175a691c517094a14622bec4fd026e15f469188189a4f06541df840a9a4b0ef42044d2389fa156428b4d2189fa15d42dd88189a0f1da40be8d0682e705cc0ba87a8835f205c0d74d1f83f217f42888900998b1c1c37f84cb198934763b483d30daa1e9a68dc4370f85018e03189469a331b243224d17925622443194c3d843630f268ac6890f25344e1e08ce280c7018c4ba4c9f86aa06a464f84109993133c6644d118a9a32fa687c54d16ed3436414822a9a171b443a087a49a131b3434586fe9a0f0f543d44d05918e20da328c4410ca2189a147c071051d340e03e80790605340652e86fe99ff1dc4355879880c7018c4b54b9387822e4a67dc5b70a7933de14b829300ca09e459387e4999b0d64213842107ce2ae2663c21b01ae0d2a655c3590ea12e564338a550f55))) (q (q (ReplayFast.packedGroup 6 0x245e0cf858b0bbe245c3c74f97815a241a7cac23307f20d0a7c9ce050a7d2ebe18a8bae9f232cdc0668f8f8e7214c26c0cd810a7d236646c86fe9f1b1a243134f8b92e23db44b741878726256a056c0ad030d3da67b489729f1315344b64f878e821b4434b8f7d0dfe0ee447983431426086c6334f85924e0c1440f4a5f8d2e160c37f8a5f0f0d3e0e40f89271b793e063a083c90db61e9a7bfc4b509ed28c60d1858514613df63ae86971dd53dee2c185bd0eba246c46189290f0e175c37d8dbc82071d0c2de81029c431a5c6e64e13817e163c627410389f6384c08180fd1c422f227bcc399157d384e2c185d9117e230445489ff0f5a03ec612445989721162523c4fb0e8e16f470986d10436291a709c6d10e86319c70988dd01ae24a41a283b91649388671087ac883b107416e81b29eef22fc45487ac9eeb1ee42db8f089ee70c1c4b24f7187d61ba43db4f6f98260d0a7b6c697164128c651885d89ec31a5c3ae8f609ed727fc6124f5f862e3d7a7b4c96b12da25bc34b8d9e9ec31e1c3a08f609ebf305c7af4f6793aa259a7afcf5f00fd3d96337834d0ea13d8e38d871905b219ec37b41d183a210927b0c6d1122a284c6334e138b7a1b4463388e111ba22c44948e130a793d7e076834493ab27544b14f5d83520d545ba4187830e03ba2a4c0cb0a9214ca7adc5c90ef21ee2599c307071e2d74599878a80b301640964f598256006c0964f578da237327aac01f08b13d4e2c78c249ea3162c5314b7f93fe2a7c5bf4f4f94c2175a7a6c3130c06193c3238b6d0c8608ec3be867b0d061cfc6728627070e02c47a5c02900113d263ae87430d2e340436686d50f123a6448a84c909a6295462287a89c57196c3aa4d4d88ba1d0c2de8e2b0e4a1cac66d417f82fe2d022b8c4f90e4e35342b84f478efe126a7a2c2d305ae07ca7a1c6bf14dd3c46788832c9e832ef43c34f3f8ebe1a443c44f3d8a321cac30c4f3b899e175a6bdc5fb1af53b762bf8edc9e731ca43c447bf8f7e21d421c4f378dda0fac3db4f358c9a2b42799c5b10d6e1e620d9c1c303653cc61778b66836706cc03f4b2b98523cbc5954e2f8abe158c71787b4980f19346034f2f8dce1ed40c887b69e5b022404385dc9e57360429c4f299bca2402793cb5d044a1cb431a46958ebe1a543c44f25835210425a1c2f705ca0be41b08add08422d0c3dc87bb0eee39143784f238d1a32b2790c01d00ad3c7e0e384269577287c4ff858315762f2278ec6d714f13c6e3ed81109e33248c6a54f1788ba15023e2c7c5017a06ba78ac1a702221c1c44a88089413088410e8a089b9337240884f138a8a1d3a788c24b021d3c3e214802d09193c363a480e308ba3c3429f872f0e560cb46f586369e1b1d2445988af10b22244196872d0c6d3c2e32a8efe9c930d4c7244f0983523c12783c5f70c313c162c185d8983f15342748487091e007c02a8091012636c42f9855f183d3c0e0d48cc102223c063ed892e9dff1b9c1c18bf30c92182c16b823e9dfb1cbc29f4efb8f522a142ec4ef98d2207e44fb4ef78e92038c22e8c0c9a0334043d34ef584aa2a0c1974ef3821e3bc605c80c10f8532de3838cb708e93bbe35486bb09353bb641c82549dd732f43688d009dd3032c2994ee7943e20c2772ca5519793b8e4548c0c81071864041846e9d971d845fe8ecb0f153b860fa826a9dbf19943aa4edd8ec21e2a76dc7071d722ecc47f85770b0e1d7c4388ed49db3236c76bc9ff0a293b5620484111bea0f0c0d58a789da7193c3aa4ed183561042767c65d0ead3a4e3688e929d9b1e1c765ca1f115522b645685d69d9316fc2dc8a789d8f22444514dc38b6e370a762c35d14193b0e2a38aea9d83168c2f74ebf87d22cb43878ab30f762b2e39b818f1595315639b87770ef20d141a185cf01de1eec003863d048219ac37841858302061462a4e7f838606cc60b8e7e9d7b0d7475dc6650ea13ae65d8878e9d6f0d747224eb5816a04ba759c5010b861d0c368845d19b53ac61e483cb14f13abe36987049d5b038429e4eab8cde3a9a754c68d0ebe1e22753c5470ea93a9636a86cd14f1298e531878a9d4729545fd4ea188162d840884e9f899e2c1a74ec0c71d3703340044a2d833e28b2719c65b0c9136866d08474946338cc46042eb8cca0bac1078271146218bc00f80569d331a5c5d94e978ae614aa74ac03b09a63a4465b87049d2732f452886389d2311742394e8f918e30fc28a4e8d8f0e245c2eb48ad915a14e241ac7410da220d2421c7430da2210a6bec3b91afa0952745cbfb148a1502705c6691c153a26214861898ab31541a24e8787321022742c31504760d2a741ce050a813a061ac8d9707d206cc73fcab9083d39f63cc87330c5139ee26785dc94bb1eac52e8e3a9cf332f439286329cef21ac46188f71252103c3d58cc1033206ac36a86cd0ece29e46628ca50956175a726c85710a622c44948e4c9ceb299c2ee4a4786860d1c1dc80d7148e1eaa739c603092e1aac738cce51c8f391c31347e58fda1f940324e6f90ce103a736c40f1b0a1c0a6d2c3c90daa36943d54e6b8b0210ac6948a6194c214525dcc3051771397e3b28e5e9cd313ec29c4e6788de18cc732ca1310f9398e06b812c9cc334fc13e4e5f8ece29e272ec5391cb71cac3194e598c121cfa72bc5990a59329626a8ca49cab) (ReplayFast.packedGroup 6 0x1d42147c8d5118e39ea07ec0fd051e0f945a147918b7a3a3230ac58312d50f9e6d0851487cb193c58a428f86aa259c59f834d16860a3c4b283dd0eba133c4b786971d321c1c1c488fd0842231c0c983018b7a39ea147c75d099e29bc4b88a6d12de1a5c6e38e9907720e240c38395084239fc49f40fd86aa259c5a18247099e2cfc37c834d12ea29bc4b88a6d12de03f439b875b0ee22b9c3ba828f0686086c11e83e50d861e4420f8421012e0c021f2c03d1c7a24fc0cf89f312d616ac5b785bd12b617740ff88cb10720942147c3b907ca0f9c60b8dc70d121a6c4ad83ad15720a3a07ec34d06aa2cfc5a1896712ea29bc4b88a6d12de00f407a80fd0d921b345d5861507720f744b287691b8f133c38388f30c772954660461594da25bc5d584cf08ce32dc2168615085e25aa30aca6d12de2eac38388ff107223cc3a984610e8616f410c89650ed218ec39d8305062a0c5c32580090436002c128861503f23ca25d5c6890d362eaa31dc343068a18ec06b873f09f2147c29e8793115e1a246e3421987460c4c10c80ad068903f65a184cf1c7623cc47e88a914aa231c3a185bd1b7a177439380fd0a7938f61d785b10f352ec61d787970f2a2ebe2ce847e97571e541d6895a96872cfc1a68b4312d2251c1aa89671706151c4b5874309f632ac3318d9512de1b442fc8a47060a0c4c4b287691f052e0e1a6875296873d944b44b3f952a3d944b4834d0ea22a5432d8b1594de25c2172c41f08420b940d94a9592c60d4c4a34a6f8da235324f9c19f0b0a2a5437bc0bf170519fe30582310c8919e60038bae8bd3287c3c745e789a21772294c3a5028605aa17bc5f9175504160828ec51ecd09ae216843313ed042e2fc842f1dee042c30e425f885e18720e9c5bd19821c9c29c418d868e06341a141058cd6007c7b2834d05f21d5c7228ec5020a074c38a8719096a13cc03d826a83a7097c38d82f700f60b640e942f78dee125c279826b812a27ca12fc67b0e161bdc7b1807b03a72c54790826a820f1d743d2410585f20414135826f003a015c03d89f109de1bdc33d871a820b0be47b185e909de109416b8245000a015c56d401f803e0d345068972803f0d3475d896f020a3d9c00f8105069a1d4c0e985450d2e391449a8f6512d225c44b685f90e8e11742678bb114de1b240838d7112ca07763bd83f30f6d041e2fc874712da133c34b845d14de1b243c4875b0e4e1ed40838daa83a73d944b48935003e25ac34b834d1c8a074c4b84105803e0d343a98e45126a3d947d08697020a15144b5897112d2074e5c5874715b2117446680fb1dc504167d08969020a25b20e8c6cb04f219e2082c697069a04140e8893f0712133c34b83a112ca1d8c5d8878883a30d3434b8105168624fc213841f07d606ca082cf9f07120e544b283e31686107a00fc34d1d7625bc0828975003e3d9a07fc42f099e36845bd401f8ede0d343a98e45126a3d944b489710bf21d1c22e81d10b6e097c00f896d0aaa133c29487930d12041c2a0853901fe21f443f808314262a7c21684330c6618dc59086cb03ba3792083c96d099e16dc45788a9110622fc74881071cf507467b28935069a1be44b48e4512e211743a385f90ede1d4c3dc87b507f2304c36486f10c66125c33f867b11b623843c9879513fe221445881d10e7e0c5418b8009008a03fc606896b0a8a16bc2788a0103a60bb4035809c81ff03fc07d8e9115b2133c4b582ad8a8a25b20e8c57309f2147c29f896b01f6145a00fcf65126a0d3437c89691c8a25c422e87470bf21dbc3a98ebb0b6e097c4b684cf003e086c31b88e1110a22c474880ff0a81007e3b781d1003d097e2db845d0e8e15142f0896b0f2613ec344853902162e2a00fc555003e173a0e8c3fb1f45007e24a84990b322cfc3cb879308aa1b1c156820d003e09a2085c8b111a904161a686f9126a3d9412f81d107d60fb44ba834d1c8a3aec2f3876f069a1d4c1d783ad05ee25b44b1896912e224fc26785f90e92042c07d810508ba3a4443e88a9142638f2085c95b0d3625b40cf89710e9217e43b786f91f4a2e2c4b5845d0216238431986c90f6a173c24a84990b321b1c3c9410b81c6117434d8749099e1be45b188851162042c23789e30a8200cc21685b716421ed40fd86f10ce637927d2c7490bf223344548a1308ba038c71ec63318ab1504340c6c91c790bde2a2896b12d225c449f80bf15b107461a686f904be1d4c7b282f705ca107c21289750ede0ebc3dc85e503a10bde3ce82f7171225d217bc6f9069a39143dc87b70d921bc433d82f712e90d5e3a4845d01c63a0c31942f7869a39143a985e70f260eb42f0896d12d225c44b1895b099e17e43a4845d0d3629ba12fc3e906ae1a043a8825f0ea60bdc1abc07d06ae3e54607c31701dd0bde1f486810bca172c6078c6483a301ec03e82e503a1097e62a82f704be01fc7d1c18f069131561f48751084a061462a83e9084a06143408e4515661bc424c85ce9f430d3475d896e9f3f133c48b4e319d6e25c2537ce310df9179e3b78e450ea628345a18a6f0f2e109c20f84bd0bce060c7cf8e2f09353e7e24c867b0b9e1ed27cdc7b50322173a5d8c69717613e462c18f9b171530464ff8a1f1821239e0a188e6889f2cdc2278f910c0a3e762d6859b09353e6e444878e9f3314bc29684b708a9)) (q (ReplayFast.packedGroup 6 0x1c1c47f88710fb6251c0e189371c3a25ea0e1c1c3081d35ce142800515f20e940b488c90b5a126a356c6ad20051896344828500ae0b84553822d074a05b40b2857303120b8c4b6897312d2133c38388fd118e177c4b381c3835224d202bc22d07720c64142800515f20e9402b81c300b60ad415988b70d1218940f381eb0ce2252c24d85ad097235cc25a807b00f202740d9900715ea0fcc7b384610c961b240c9894712e625a44b684cf0dfa23fc3ed8e6d126e25ec0718fd2a00f0c6439a877b1ffa14c4200874d19ea0d1a6b9c3e115f62bd41bb81690306075a57acae50561252e33d82b188c2192a116c285000a2be41d2831900ea01b424d83e115f61834464877d031222d42008f4505b60ac434341c3850a001457c83a50632081c6008af500ea126c30688c91e8a252a02bc285000a2be41d281c3040e300457a807500ae126c11688c91297062403f41c387724014142800515f20e9402d894b11f223ec1ee83ef00fe01b457a82b5116e07d40f3820b03d61d3c3a8834d08c2191c6b981c3096a02740c99007137a26a44e989cf14de272a0e1c28515ea082c0fa806d000a2be41d2849b09e2232404e819302be05740e19007933e25c44b689c792e6103c433886914aa2a7c5928f6d138d267e4ca899b1322267c53789989297001402d828515f20e943a88367082e0f8403682b5116e252c04e5005800a2be41d287750b5e35143cc4e8b850a0e9418c800711f629dc1f781e715ea01fa4a5c4b509e122de15a86bb116d24c64a7894b12ae25244a989310b7a11740718e8aa0071b0424d4d73929e252c6b989529ffb001457c831908923ff424d860d0efa1cfa7ccc973197a25c2517c96d12ea1d744b786210c762332303c2cd05c210020b1c52b02c614ba224c285000a2be41d2831920063e6410586071e8a4014224849b0d5a232415b8189145d4016303820b0a5618b42d686ad09353e668018285000a2be41d28f99200a14ac2d681631192126a802c285074a0c640028455097212dc25d87c1056a07ac553816906ee1cfa801c285000a2be41d28c5b12220df43ba88bd0b5a01d40a080cb0a5610a425c84490f820ad40fa820705c62ae44b38975128e24d44b99003106237f44b45003953e25bc800c6970c413ffe4bb893512e625a470689469ffb10fc2d6852a8473079c0f6823915ea237a7fdc55308c13fe63b78ff78f2a12f43cb4ff58e3a1e227f9c03b17a535ce4aa8a6f12b1318e1e88c6295f30e940a3877f15a62be24ebc54713ad32b60608d7298ff02e463f46fb8df61b542ef85d7034e32b2476c3e311d93fc61ef837c95431b445504fef8b522e243cb4aa3885e2a8a7f6c07505693fae3bd8f709fd31c6425a8714908b1a8c0ff88449fcf01cc15c4fe58f520b143d24fe3834e00dc08848ef80ee23ba7f0c42708420bf456e4fdf8e661ee27a0c9ff143e3d02464c77d11913f7614182b29fb71dfc0a3838098b319f462c4f338f2a3ccc2ce8e1a9fb3352c751cea310cd3f5e3508a789fab15dc53c4fd3807a04427e8c58b03463f3e2de8efa9f9b163c27d8c4e933b3ee466848178c92190c399860b15663cdc11f41ad902e06b20e1c1c317f207144ce893b137a294c4358547174637f44d44fcb83fe31b434d8fc9971a2e1a7e3c3b907761ee43bd89649f8b2c5c5ae4bff8632182c1038bfe9f873e742964fc1844a00f47764d19843634627dfc88508dd3ef62a8836517c9242e0a3890a9e2b1ce43134f11971216643c94e53806e3c4270bc0bf1c2d0bae1d582ea96671d0c5994e2f8d66394a6edc34f1bb52a8e0ff8aa2987f1de471742898c1a0a2243dc5830eba1e2c48a8a551b7a22a427d87430b7a14e448d88a10a2a247c4638c3f19820b143d6817b0bb2175c04587cd10f6117c24f87ed112e1b4426c4e778b7a39da788c4d51e29393e1a98f1097d70d4c5f542eb86c20baa599c5bd1c9d1c861a78b328ae31c842b841d38e86074a717c4991c5d39fe1d58e7e93b31d2c4ec4e558e963952793c7491e4d15f63b6857c99b71d0c66d4e5b8e8e396a740c3ab1d013ace3b38eb2845f0d6c11748df8742237a488c31912212f8e1ca8be2830b0fec0c24f318d763cc260fc669183d36b63b08dac9ad30d546b44d3d86aa34f27d2c3531f493eee07a8f669743180c5d0498d9be62632144c319051134863b38d208ca3180c3284fb9871e25d279ac6b11e6924663bb8918961718245854f478efa3d1a486c06d12193ede0f682409f6b2eb442c884a9c2f163c70b4fb38bf213ec22e842f0c6e3b1e76385189f6320e41274faf9dae21fa7d6c28707091d6633287589f571abc3ca4e0781c6381a7d4c4cf08dd2cce3b183bb16653e9e5b0810c9f4b089478649a58b3e126a2f4c69f0bd10a965378968853329bc4d2414990d6103a035c3551495000e0358003005200741508299054a0e0404e84c302be05227d1c45d1cb53e8604587029cb722a45098e5b0a7d3e0e11b8df89ec710bc28c4f2987ba0c4c1a14f218ae6175a771cdcf0f553a3606380089bf3194c6fc4e718d561e523c8c4cf0eba1a5c3c84dc78eba1a5c2c385771d4a37426d0c69f138908661ee877504312d0e301864316da125c33d8e70967f3af44b743e58d122e2a07ecb3f168603f41f28946962b39144b843e594de38c207ec34d01fa) (ReplayFast.packedGroup 6 0x23e44b9869712d625dc3ae852507720b34181809b0dc2196432286c90e863402370c96b0d2e00144b488cf170e126c468877d11ee353a292c28511f218c410381f50632312c1a18525069a0d7c6ba86591b2a3f2449d44dd850a08b41d282b512a213744b94607850a08b41d282b5000a2be424d89111232181a26ec4810d2e0a1411683a5056a0b844cd863100ae001457c894b03d607d418c896312b21e743bd891906fe126c1dc8aa715f6127404d84dd0e521c7439287610ebe186c43988cd11a223ac50788f706521bfc11086e089bb25ac46786590c8a1b2452f896d0b4e153426e48cf92d61a5c22b896909862e1c2b988ce92b30a1411683a5056a0b844cd820712a2340c3188057000a2be40f581f50902181c4bb8c5b12221d743be852512b219124cdc967069e258a4acc697093a259c4b5897712c636541e38745170e340446688d711a22954438883912362fec20782570f0e05d42ac80871d49254614282e1040e07ac1d2865505c6191c47d87510e9e3fec1b3493d86b23ca2240c00515f212046a28974921b12f40b4490589f627822a4c72d0e3e0ca2240c48112e9149616786f289030e9423ec7750f2911266868068845b001457c83a500ea08b4488423184622ffa20bc9131801097615a82b30d1207d430d415f82be25da117c77514e1057e3ae8eea80af0c64142800515f20e9480280570a8e3ff439c873506fe0e141dc822d0312252c117825d03ea149415a86891c6e11240af815d0a6610a43a9874f082e11f424085d10bd628bc4bb447d95f60fcc0de8366889311f4016828506320e9402b85471ffa1cd41bf822d04ba07d439c822f0772112457d83e307e624f4027894712ce3d9c4864449800a2be418c900500ae151c7fe8735050a0e941bf8289070a0624116894b0e7208bc12e81f50a4a0ad4224847d0a920ee42e88939120a253c4a8895712aa25644a9897b14ae3db2482c0570a8e2e0c02b8547000a2be418c90051ffa1cd414283a506fe0a241c28189045a252c39c822f04ba07d429282b5089211f42a485d1127200b434483b9120a0f740fa897712ea25cc3ae899b12f632f44dc499b925e249c41c8a9f12e2094c7b68225130524e62d185ec8a9302542a44905877224144b3890d84ae2e8c4358e1c920b287449b447d874a015c2a38ffd06320a1439a837f045a11241c281890a4a0ad4344825d03ce07d439c822f000a2be44a583b90512401429184c5096a126c33d847d0c961524486890511f20f7450e8e8b069a24e44de89cb13a524e64e889bb1336272449c81a9138d274638388f312da25dc4e7ca5512f524161dc8b0115da24141f189731ece259c4b687071b0a070a482c977120a26f44e5c9cf139616f43688ee2920b25b43ae8cc1125622544b88b0712e5152634483e11efe22d42d185491ece24da23ec47d0c8a1192292c547154e0b3403f809301361124291c49109121964232425d874a015c2a38ffd0e720c64142873506fe08b4117838503120acc7a281f3154e0b8403f809301360974753865908ca1224224c5250a4605b212ec33716022bb41b3422f850a0c647558207180209740f94057850a0e9418c80570a8a112439c873506fe0e141168189045e081c60082ed1e8a01fa117c3a5000a2be4142831900ae1514224873506fe08b44a582890e72168c49e8905045d252e10586ad056d24f62d1854507ea0fcc3a989e902da032c1f18366920b0c64142837f070a06242e88905154e0b342f6809b00fd24161428319056a0acc0f38af4845f19c4789405786320a140028af9074a015c065854b08921ce439a837f070a08b40c48289045e0ce415a82b30d121ab40fa81e7143a2c044828afb17f206f42d6812b09360d344a5893792de258c4a38bd712e124162a58af50ce21d3a19cc189154e0b3403f8093025204bc19c8b00845f08b414283a5180208bc1768afb0c0d0a2618c8285074a0dfc1c28189045a001457c890480af0a140028af9074a015c488837d00ea0504144890585c622da144c3a5000a2be402b891118b60c64142837d015a1cd40a08289120a01d43bd875b12ce24dc4b68977127a26ae1e38962927b070c31d8866926f0d14742834b06ba079c15b8689120602d44b6897112e624dc37f87070da2133c4d5493791fe1f6c152893c920b0d341a28f6685132ae4482815d0845015e142805705c2259c1d2822d050a0a2415b81eb03ce07d402b8aa71ae6062417182cd00fe0bb41bb82e10772401418c800515f224dc1f98f6713a238760e1896c93a321ac5d1893b926a25a41a88946926f0ee4003840112da29dc1a681c31ffe219c43680b514aa22540b685ad09361a1c36486250e0a133c4d4897b135518964e8897b139d0a2602b822d154e35cc0c482e3059a01fc1768377050a0b841dc90050632001457c83a505561ab431288f9127619c43a8899f066e24dc0f98289016a1ce44cac903093524ee18c860b04762bd249bc96d1276070c49b89729277219c4358a55100e24f44bd895713523d7449d493d935625647ae893c92f71d74660493792ee03f449a46258d12015c1168aa71ae6062417182cd00fe0bb414282e10772189405a893712f625b249bc937132925ee7b381c310d621b4403889512f630244b4497b92aa24e47ae89a6926f25cc7b38969099e)))) (q (q (q (ReplayFast.packedGroup 6 0x25ba1bbc96f12e60b764b889770d2e0ad65508b20822b0e94142822d02be081c47d82ab04860ee462d875b092e23e4377848100ae001457c894b06320acc62981e706860d2c16e811502da27a414282b303ea0ad4344897306ee18544b643778f0e246c4688f8a822b0014003811501a50aae17186bb0569090e1d2822d050a081c47c8481000a2be44a5824285131a5c4b74243855625ca08fc3dd023d081e0af849709020e940028af9050a08b44a58319040e0b8447682b505661a2435d81f50dde047c1dc8243130e14944c1424392de25cc4b889770da22c843a4875d17a2233208fc285074a08b417082b303ce057c15a84b518a6015c0028007083a0b7446f81b3013a05b408f80d2840f057c1d28285045a0a241218377154e0f7c1038417056e050448643df8512251a1bbcc01128d090e14483a5050a08b41be814104850a2614283a507be0ddc144837d02820b8c4b9437787be057c1d28285045a0ddc15a428987be057c1d28285045a0a2415b83778d7625ca144caa707720f7c0af83a5045a07d44cd897305121d6c3bd837702d2169c4b6897112c625dc3a08b53105e295457b448982ca050417143df89020e940028af9050a08b44a5860707be25c44b78963091225dc1e38f7c89130e940028af9050a08b44a5860712e20c6424083df12de258c3a4822500ae25ac2fc815f03ea0adc25a84bd08b21a2412386f90566340c003877b06fe0e141dc8aa715f605b404980b501a613c44b685830b6625a42a9848908b618dc7a088da8c0f266c1d2800515f20a14116894b0de612020afc481074a001457c8285045a252c24d89110c1a23243be814102be0adc15a868703ea0b8417182cd0dc2181c37a88f9133625cc379c96f12e2258c34b8bd68c0f057c14283a5000a2be424d88c9028208e430346e1850a0e940028af9093623240a0822d0487105c4a3415f845a0a140af824307bf0e940fa82b305c2259a121c15f12ce090c0028af90d120e94116828512220ee4240894b063223b402783de8c83160c7b04525930a262c7b6875d1dca23321efc96f19ba233452a897112ee1d7465e4243800a2be424d86a912e5057e0028af909361aa44b9800515f2126c1d2822d050a23240a0841702be251a0b8ca0f064d057e240800515f2126c1d2822d050a23240a0841712220ee4306894b063205c40af81f31e8a090c47c82ab92e225bc7be897682bf0e941168285000a2be424d88c90282105c4a581710902100c3448911077207d44b8815f11f2266c49b4171800a2be424d86a9074a24441dc808782e20c6414283a50ef60dfc57d822d09ba001457c84810c160aac04382b303e60e141fb80570436026c04980971296001422c863112d614942d989691b2a0f7c24585cf0c821ed22d9c96b0d2e16cc4b684cf0e0e23d44ff8a9f1b6516ce1a784f102da12f424d867b0f6a178419c874b126a00f40718ef489e300140038b4509e1149600280070ae6160c0b6896d09e3034c2a885f4865f080421b9000864f0cbc3918326855708e44b1417189ba013c118860b045a0a141d2831902e2021c0bec2b303e60b2c1814171800a0e9457c8285045a015c24084dd0472013c18c807b00f2100462d89110eb612740b88087056505c6040860b055607cc10d89630d2e0d3c0b8885110aa283c4298a1f112a219c49487870dfe103c4bb8d090e8a1b543d481730ab229e20b8c96b02e21d144bb4171869e1a5c194832f12ee0d3c68086d502e23a943f787f70af637746eb8ee71a6505c60b8817d1d46103a26ec3a5000a2be4142822d129625ba248c22d050a0e9415b81e709b90f7e2a686590921021e0f3804f010d08e61d2828511f608e417183190c1608ec0f9804f0462001457c822d129625bc4b98087128d08e61d2800515f20a14116894b116e015c14283a5056a0c64305823b03e607d44b7852512e5013e118894706320a1411683a5000a2be44a5805704620b8445b804f07be0ad411c88ed0c16001c78f89e706c60f84069816d02ca15cc1bb8ae5195e016c04e873f098a13e44b7896b126a25a401e842f07cd013e1d28285063223b4240804f0eba25da027c005050a0e9411682e115f222dc4b983df00ae00140038285074a08b41708af909021e042d9816d01a60ad402784b50846109c62f83e0809f0f7c02b8005000e0a141d2822d05c22be424087810b6605b406988b7056a1a2411c860b0936244433d83e1009e027465784f0809f00b4027864b08b625b4370887f16be25a2370ca1f0c2a1e1a2d9cc530b650f7e1d2800515f20a14170822d116e252c02b831911da12040e381bf03660f7c62d875b1ed224d20f5c36301a5021e116805703ea07ac10383a5000a2be4142894b09ba0aac45b852508b2021c32c86450cf6126c62984b50ea20d9c2a985230246047c0b64087845a015c24081f503d60e940028af9050a137415588b70a4a1a2418c80870ef6001c2858bf0810f266c4b3896b12c625dc4b4875d0e8a0f1c5c38d01119a235c46886d50d9a2954438883912362fec20782570f0e34ac0ba8559010e29e2292c689050a0e9447c88fb0a4a25ac4b48b8711a223dc158c6ff0d920ac2292c0070cb2191433d86f305b61d44742835f01dd137602b83a5000a2be4142822d1296081c0f581f509020ad4170895109ba) (ReplayFast.packedGroup 6 0x1dd41038945136506c62a5855303ea08444b7896912d624fc27d81198b0a3862026c0090712152c2a9804d005609c43328451096e12e415c894b1eed013612d875080433ba44b8900306b62ad4804900306b62ad41a08aab12ca01342a98ee9024e064c08c81b1060a1cdc56b83ff200e0cf416686650cd609a40be80090bf207d41e08769041a00842de8cfd1df624bc493857310be2a7c1b6813102d62be41da417d82fa270a555c35b0012310c024900d05be0834119826886830d6c026834115560fc403f500b809a402a5c6ca5517193d463ae8f50971b22a450985390e4e1cac3d48b8d0c6d403602480c9009a049c805c1b100fd2aae1ad804d15562b5c0d8812720130124004404d809a06f40934e1d8362387256bcad70691401e189833d07fe0b34137479f8e4a1e7c31a4e198bf210bc70c861ca00b11740d18585153639a2801d00312d9277654e86b90ee21dcc4ee879aa0073ba44bb8971128e0d7c2a9854b12d20a944b585bd09f611744b98539169a3ffe4b5896f1ffb10bc7164ce98626244467483449f6f1d742de8c3314c63b2c48f81990356231c53c84c70bad37a63ba8de885a30c4c1bf834305a23eda7c6cf2d04ad07b60f68f8c9863050c618807e83db0d2c0f6837e9fcf256c7e9c397127d3f462ce81669f1b0d2c1bf82d104813e2e2de8f5183460e6c7a84f7f876226b20d0c1a10bcd39a62de8e689eef25d41cc895a988725941c5895a96f710bc54f89ff18862dea530c1990bb127166f98974928b16f427d887b128a26a44e281a30b0a10bc53085d89edb1d747e84ce78b7a339c52287ac9ed322243104ee99dd20d6c7224ee986be154c7fd854b1dd225b44b3897712d624fc2de84fb034616142ec88bf119622a452a88710f5a33f406b896506260d141dc897b1dae0e242064f1f8eba3f32774c54b1ff6154c1af8ee9071225b44bb894712d225ac43d8975076232844ad897316862a8c4b74f159e2a1e9a774c9771dd225b278ac88b1af2282c6c34ee98a963fec2a9835f12ce25a44b585bd09f63b5c43d85831be63964189897b077210141a285d901ae3dda76bc96b12d2251c4ba8ca112e62d0c267896f085e2a8c7a7895b0ae63232747c42f1dad396627d8927125a27fc4588e8e9687193c5a14119823239626b9c0c51ae534de0148214924734dc4918cfc9dcb21c42044ea7847a0fbc1a54e59837a2a923d0c1a90e3a160c51187a114c5353e3b88e588c17182c6a749b58e8626d253bc00714ed3a8e3a189769d17032402181bd025139fe05a8c4e98731ddc61c4e75805a02d40934e4d839206dc03f49bf8e8626fa714c87f08dd38760de807e9bf70a1c48c4de9874e1e526ebc76f0f6d35d62d78ee881371c4c04d87148fa31f441154d73819200223dec7bd0e05353e11d864683ab01ec0ea4d158b6e1eea686ca670821340e6e5878899ff1d043a2898497d31d0c5f44bdd88122f741264ced8caa1d5a4e6c7431399192e37586090c9533760a3849a999b0fcc189834a98f3059c0b58181011e075a637c3a9070131a62ce879698bf1ddc62f46bd8b4a1af2631c5ab0d7b1af45624c5f8dd62aca225c5ad08952bc61898af098a720ac1154a77847629da32bc6e70cae1c4a600c7db17ff035c0884bf98ef60c4c39f49c18b0627025f8c6e900fd2f8673f8ccc94e31c2455949ad971229c24a0c9ad0b522502589c573162527363a389cc97af180c107862a97a3035c5c6c21b07720d225afc0ad07012d160f3823e96271a245624b078ede1ed2581c3370c8d1fa668687e896031b9c3224af99a2a186a518c74714612bde2d089ca95db15cc2994abf8b9e1ee2550cc7904a9297e29386270c0a126a52bc1a91cea102a518c74b130928be1c186e7066e1922514c4451e2a275a50ac20f0c0628a24f3c71d17c12786360844c889703342258532889b084c226862e8acb159424d49d39896126a4e8c52b004e14b24e5c52b0a5a2b246f449c9940a18624e3c60319fe2db24e0c60d179126f604a809b04dd15a62b4873e936f19a43ab498b8e3e1a6c67c495988523e324a8cb8d0c39252e3ba8798926f176425085dc92230c4c1a3490d8cb60d9453248238b7a39322d9c35d0ea9080e2d9840e80030004411820291db1a7c6e648eb88ba14e2467c69d0f1d2326039816a8e47282419646f5894229e2379c69f0f111bbe1cd806a8dc30894634468789f616f45184615885e1a5c28a860d96261e1a303c70719da39ea2d9cd850e09149634c889289e3035c2a044dd843637ea248c3991b7d120677887ee883b06ac3fb4417844a0c9a1efc20d1fcd0dde1838c62855717e422e8a1517150986016811101ae098214ccb35050b288458e42438616036c196415f86c2057a11cc5a90f2d08be1d4822e84632e2c4b4422d899e2c0a103c2a512d905f64e08299136d057e1d08e2907c20b9208fc54d08c1021e1cc8e8714422afa027c0930462251c0498239009e057c1d284dd09221aec4b1897312ce021c1dc83c718b61dec4bb41159336251a049c481074a0a1410388f9045a057c47d82ab000a2be44a58377050a0e940028af9045a252c10388f911f6105c0af82ab022a015c24b86ef023e090c1dc8c5b0e660c6400381f5056e05f422c84bd096a024c04b816d01a60d7c63781170eaa148c33842dd85ba)) (q (ReplayFast.packedGroup 6 0x68c5078a5510be231c58b8cc10f562324194832b0eca1d9c36a821d01ca039c65285db0b123a944468a0700be00ba0c4c9630eea18946ba85af0752258439c873d0a0a26643cc897308fe2b9425c81d90d8e25c462c867d070a062420082d7195e2bd263ac4b90d8d258631282330a0a3512478cc75127d1b760d1839b0815133665286dd111623c426687f692bf25841c7895e98430c2c50441998332259a32cc659195e191c364845b19b21eaa60ac42f1f5e11ba5cacea51cbe1e9a0ccc199128d2e363d587a90ece3a920ccc1991d0625ac1a783c71b6d29763688b95081d1e7e3cf8a5d0e522d720ccc93f12d616f40cc4a6f9eee256c5c6878a94bb1b4465e879f14a23c9a0ccc1991d060f1c0d08a5d14de25d42c18bfb124e24b44ff88b1118e25c44b9865509f62b6c2eb85151cd213146104a6f869e0f1c318885f08ca227445f897512e6160c27d8adb0bae145433484c5182929761e381a103b225d44b8875d0b062fec4938a1f15120a243c349dd951225c20ccc19912d527664e4895b13ba25ca06ac0d513c9265e4b889690c9e330a0ccc5bd03311e7e429892910aa2244112879f19790e764948f9883333a0c1a783c703420e744b283070ed21ea4497885916ba0664464c97110c331cc4b94199869e0f1c3b487a9125e21641838b5d16ca24b4458888510e2103c0cc81ab1cd2265c6548cba873b1e04741834f078e0684010836907521dd44cc897303b225c427d8a8912de39dc5d18853148623444ed89d91cd2039452e845f10f2218468d895b073a013c5378409001221bc46388c89a3707fc34d8d631a36188252ec34f078e289c267842f14ba39ac0d58f4f0aea3a9270fc461133d07661e386d10f5624bc495885911220762537c7750752031418d81431bda0e14143828314de05940b380751c3d337618d81431f5a126a464c77507523b1c2b9879911921b0c3578cdc9d8f01cc06483a90bb2064c0b685b10b3a126c3578de89d0700844b14e65844a319a72cc22506ed02366c78328805f00bc046491184022442464c0c9119136ee04485de8343152c0d04bd5844a0bda513ce3f1cf506860d0896c935f07fc64b8a25135d26c632e8b4e935f0e5c20441a18342259a4d0ce050c6d25162ff86348343251c4a28021034111a63ae8f8a83a70e6c51341a193363fec2a9893f13562f540d18db7134216f46ed89b1133e26bc63a886710d221bc50788a914aa2a7c46389db1982074c58b81a10bba265c3928469040218726dbcc7510de231c697c5bd14b131d60d1840e97ab068c4bf85850b7a38fc2ec4af990e2103a20ec1990839289e5138c32928b152c4a24455804611524a2c94512d92ad63c28514928b008408a8947004225144b3855312c62ad457c4b8d924221c47434af992d62b6e1e38969138625d24cfc64f133d2ad64b18ffb0aa625ac1e38ab507520ec44b28cfd125e21c445c895a956b1e041e385bd09f625a46ed8ed712e12aae6508b42954b1d746958ea494df060c2004a3f8ae636ca4a2c94512d9277e0a38fd083cf191c32181e71b6d25161a680210aa63fec3a68967128a251a4d9c3a913333ccc3cb494592d626644d5899f12d218c44d98389138625bc4a2897513930ec44ad49b3938625bc4d98974938716f42c18e5912f526ce4d987330ee22db44ef89e4936710bc27d85bd0f2e1e542b986891cb2145466089a791461c944e4499f8c0636e4323800503ce31d24ccc9ab12c616f44b88ddb12d1265e194832b01ca28224c9c6c912f3086c3244945885e07fc551840910ce21a452a8a9f16f61a4c30e85810aea1c9478a4911886e187242fca0f14aa3f12398c3c7078225e232fc93f1ea225d2312c0cb17a90d06336834089e301344b844b797ce18e2228c8a909e22e321ffc2f708ba3a0a1adc3a712b508ce0658232868313b4247402180420cfe1af8752867b15b4285426f99fa2592134c38d12c9098e2fc8dba84b7111432f8486846716bc1d88ac10f3107b618981ec840f16ec6974021804225da0bece6508e10086010896c824f23cc37f411b89f610bc7638842822f22443984021a0060d6c7748021022e2ad44b389710a96154c6b981d48043152c2a9900306b63ba401080d701d203ac08d8127133226444cf89930b7a117433582e70f5a2b6c1378271115e002410d8211112232cc4cb41279dd2049c1038970824f3ba44b88021023603ac07480d70a96154c801835b1dd216f409389a114de11744d985410cd60b9c4578adb04de09c444880090436084417b89ae824f16f406b855306b61eb44578a43112224a467e89650626049c1a1821b0ea21994335817d0bf2291c31b845d134d049e075835b01ae16f43d68a43125233f44b288ab153e046c2a983b9067e2c94093826f05ce25ca093ccc10e4a1d6c332866b02fa18944d3842f0c320ea451f402192ce400c774802112e2049c103c54b0aa607564b4896b127e16f4802412786b60c5c1a382332016049c1318750809b0a944b94021a0060d6c55a8ee9001201244b8802120060d6c093804d03aa0d1418289650ed2152c75d896f0bf233f4493881f09f625aa0eac18303aa0ffa0d8c38d127d0136801835b024e008455a8ee9062624441a28aa5154e023c02680090a96154c0d8802b04e219943358451092a125c285860f0e7e) (ReplayFast.packedGroup 6 0x251a5cec9750b0600845ce83b9078e0f044b1896506262f341ae8ebd068625bc10d823712e23d847628972979b25d449a894717be0f044b283c712c60c4c1dc89750b0622fc46588c1115220e44ff8bcc97bf16f47844bcd8b7a13ec612853d01f2035c5ef4b9d80422e725dec1a91f9d2e7649a81a912ea160c3ae8fce95c32b843c34b8d9f4e103a57cc4cf13e5162657c84cd90de231c0d4858909992c6e0d48c9d0293201c0a44af990d621bc40388c71b76044a57ac4d5173a103a579c27b10352bb63b48efb0b7613dc20045898b82162477d88c115b727fc5de44cd8bbe081c433886910d629544ff8807022614745de8d2d09992a3e6ee8bea91370e5c2088a8f02b11b663cb87751c69133623684010999136658d8110899b136444c889710e61fb43b286d884e7226c010896d04e6251c26683890fc60ee41e383c112c625941ae8313075228341a2893f12e6035c05f80fd10272e145b08f248fc70e244a381a915b624fc3f1897301fa34bc533840a8fc7161405f81a90df20414205886910d621bc40989ff100e231c0ad87e30a392b6e1c4894707522b6c4b980fd0d0e3c9256dc1a9020a1a1c20544cd84e6251c01084cd07720f1c1e0896312ca0d741898a598eea2d7c1a244cd92da226c153897301fa06a471f896d113609cc1538a590aea15cc4b980fd03522b6c4b48ae512de133413787ab95f224ba266c96d12e603f40d4894b0d1222e443388691152295454f8b210b7a13ec29e8cc10bba1eac07087650daa1332572c9470cde25b44b980fd03522aac2078867115229543d586d112e2277c4e34adb92da226c153897303520c02555c5bd12d9298671889628d7f083c35f4a5992e603f40d48e3f0352293245cc1a9081d0a9e06a82a68fc7004c3f14273913625b413988b9054d274e1aa8bd891730d541d489c912ca0f0445c868790ce29541374273913625b413982a7854e24fa342c9d312d90a9e05f868684e7226c1aa896d01aa25cc34285730b0215d452c83b9078e0f041e583c912c625943ba862512960c4c3448c5918de0dfc0a3827305f611fc1a5896f01ae394c66282a711e929664b983550352294c679886710d622a452a8ba30f3e25c46ca89df049e086c32486c9040617543d549df88b639a2342c02112da226c0d4824706aa03544ef897313a60ee41e383c112c6259418987751bda31bc312837f028e256c147896f0d360ad44b883130a1602b46a78e851d4e0a2a147c66308fe1e6414785b103d2126c004868519bd277e4b98969127634145cb49d38352294c4ccc86f118e293206ac0d51331226e01089348fc714742ef8113011234b423684d900821f8c44d46bf8cca1afc73e49c3880201043b28b270fbd26ee3ba8af288031e9c20087a893673cb4088499b8cba1ad431487331249074e2c781d2924b22d417a892492c300c4089490d8eea26ca3cfc5bd14b919f633785b28a4b1fdc6628d090a4918963ba81d7062631bc0a389d289ef160426585de89573a945c685d51cd910062e08ea4854f397c53c8ea50bf6206a0ebc5b10d861e620c1c147080205ac03682a703ae060c1be44a5894a12ac310444786ca3b7a147c6630c5e18a42238d5c804300844bb41d593261e9a08bc6d11426295473c4021804225b2029c5f9022d00be2828e568043008401783651d5624341b284f10cd62992010c96b12ce00bc0ea89750b061d74010828f1d060f1c1b285bd09f6270c4bd8efb124e064c4ff89691792014c75a428f8aa62b6c4b141d592d6259c74183c7005e0d940ea828f1d060f1c01783650cfa38ac232893f06ca2f941d4862512ca014c3378bcd19ce123c06b84b109ee06f4096467d86ca154c7fd8625927e25a44e483a904de24b449588b1112a39a422e8971155632844b78973083b1a6c604428f9d060f1c0178365051e07560ea8be51c5625cc4b88b25150a34ba0eac585029a154c7fd81d512d225c427d8d2f15562304747896e851f3a0c1e3802f06ca0a3c5f28e2b12e224fc4b9846509e216f459280530cde2f34496848f116212c427b87ad037a398a147c3c706ca154c7fd893f12d20a3c3ad8cc1125a22c4734845d16290a3e27d85bd12d226644b984f1099e196c555896f1cd610bc7a78da50ae615d43cc86891dc61b243668643112617dc20e828f0c3116262e08a608897299c52c44018752277a116c69b045a325a19cc2df1fb90ca61a782998d2e0a620ecc34f078e0762017c02f12d907663cf81d885af29cc4dd4233925a24ac4588891031106865868b5c83330c6c39f418988ba3caa073c5bd1e7500be4b3802f128d015e48a878a805f00844cd802f0042015c4b183c701ce219c52a897b12e9039e1e389750dba24fa02bc02f0042258c1e3897500ae273c4334057834200bc010819912c60f1c4ba8e8700ae25941c7840880af1d744ad897b124e287c02b83a50196039c296852f0ae616b42cd8f9d0f0e1df4143868919ba00240398029056d039e02b83a501961cf439a85050a0e017c004844b00e6126c1438385067227bc159868900522bb43c3405f80ae0e9439e87350a0a141c004837f08960a1c24d402f928e00844cd81990342008401789650e62017c491893e80bf2594312850504de24bc4388d3112b63514119402f92c616f41e3818911e224fc433886d10de))) (q (q (ReplayFast.packedGroup 6 0x1f5c6be8f9882571b44068895b074a024c3ae83131b9a333c34483b90686313416882410efe0a0c1658fed0935034e3ae80a7127d03461cc88ec814f0e6c035804b94421422012c94712ea25c44b9875d027e03ec00685d30da226744b28313004a24d42a887550cc6029c1cd8969127e13ec025845d1d2a070410d822319b604ac1a185c501ae0ee40d68e5b1cdd029e189875d01f6333c1dc834304361d74025402581f626744b2813f004a3ddc1cd8935127e013c6b9402586261b443ae80fb001a14346678dcd07721a2434f8343043600942a887550cc6012a012c313068a029c49980d101a60e94013802517be18b209fc97512e225cc07d899d12ca03b61898f8712dd02ce076813f016503ee188835501ea0d342018fbb128e04147b2897312d2391475e897112de117456c884301f61984470404b92d211740258b9f1d251a162d287928a5313ec294466d9ef21a8c48d88d1171519864588c0c8c77198435889fd0c4d184e50985f919662ee448045c18aa23b4a2c4c5511dbd15c67bc86a303fe3da2294c58f1b221422292c39b1f99143e3368a8c8a130e6c51c44cd89f623aa255c6b113fa2b3a21dcab5171510062bd878a862324d41a68b7100190a9e3688e20851f1a5c5c5404b92e2012c4b942819e3e24fa025c6d104e625a2021c21b0aa21434025804312d201fc11e897108ba09cc60686d11ffe3b3c4b9427388ba30347028638846f07fc34d82b4840f17e467c418383fe1a4c69f82931aee0a02006c00d12d9055e25c802a826306943f740a3941e29541bb8d190f4d01060a18c790a5202cc03a87350a123372006c4030f3a00845e689350352028c4ba827303ea04c40ab89470fc60a9c4b981831172219c435886f14aa201c463820709ee29342b9828f046e044c00680410b7a3cb2020c40109561d942e08b271cf61f7c020428f8d121a6c3cc896f0e66296a11bc4030f3a008449a81a9179a028c13989750262055c3f182a712e622e443788c7046e135455585dc846f100c3ce8021126a030405c81a9179a028c13989750262055c3f182a712e6060c45c886710de231c526857309ee081c52a840109561d942e08cd71cf61f3c4b481fb15ca25ba0c1c79d080600840518975126a09cc0988bcd0622060c3ce840312b609cc0108935179a028c4ba813102ae251c3f182a712e608dc49f81a90eea075c14785730aea16044a586bf0d121abc4b7849b028e22e4433886910d621b452a89ff100e22542b881130a3200342178b1f13850a3e2c488b883071e74201895b04e6008449a8bcd014625d40988157128e1f8c1538973035202d405c80c1030625943b4828f0ae6143c35f896f00023634434840e851f06a457a88b910ce21bc52a88c715d9060e3ce840304e6008449a8bcd014625d409881570fc60a9c4b98237127e1dd40eb828f0ae6252c357818309350a3e051879d080625d41398021126a04c40d48999179a070a11bc0bf0b0a08da0abc4030f3a008413980a312ea04c45e6893502ae24fc14783a9062322e44b288670ed218ea147c79d0806028c4ba8021126a2f34139813102ae24fc0d480d512e633cc3cf8a5312e23654433886b10da1a144548a55100e22542b985750b02277c13789611296271c344896f03f2342458f8cd709561f3c06cc0b901b22e320abc14d017e16144788b1b099904c65e6893507720f041e3896512c60c4c098894706ba0d1406b815707120ea449f80bf1025055e1e38963128e0d741e0896506260ee452c4131878225941e481a902620e241d483a7127e256c05f89d303fa07dc64e8de1021904c61e38963078225941898775077206a41c0837f0262055c0ff896f136225cc21d893f1bda051c23f828f129615cc188443b835202fc2c2889a82af0ee41e089650eea0f1c4b18313070204c41e583c90352256c3128a9d127e25cc05f85851c1a34bc45f88cb1182231469087db102a20e44ff8895193a055c28e80690a4a12a443b843a8b1306a42c4423783522bd4266840e8147100c3ce8021126a028c2c1875d1779028e3ce8403078e258c11b834d004224d43c0827303ea0d744a3887b1eee0e6c49f80a312de0f1c4b183c112ca06a42c1875d0f3a266c4b983110cc6367c27d8f7b0d122284407862e862325a45cb84cf19922314368899681470f1c1e081a90b061d743ce820103f2028c3e483111b3e13ec2de86130bb2231c42640a38b0602e427f8c7f173a227445080a3123624043098786846f1e7420185830eba008449a81a9046e3f3a011c6b50cba18bc5b382b90046114a11bc79d08060f044b283c712c60c4c1dc834304e6008449a8bcd0fb2251c11b8971068a035c10d81a90b061e040fa8ebb12de2e747b080bf12e624fc5158f7707120c4c6258f311fb6126a515c5f90b061d746198a63122a1e8c52747d9878225941e3896306260ee41a280d70686086c1e583c90352160c3c081f510f60e247bb87d9145625ba3ecc1f9173a3bc43f78fe3006e1f625cec583173928ae12383c712c60f044b283b917be28ac4b9875114da198c4b889690da233225efc7330c060b425e6cbcd12692e765c2880513fe3d0430b851c84e71e74201850d04e62e72570c75d0e321c6c364868915c21e9a58bca45162d25860608960973b008449a8b9d179b03f41aa8973020a) (ReplayFast.packedGroup 6 0x3644498873111a20b444c80eb1aae135a03bc0fb001a174c490891b123a21c441c88a111a222542078d3f0e0e06540d2808b04aa01dc41580a7045503ae4338869141e2a7c1978d3f140e036c185832a814f24544908a0f10e220e42078d5b032a069454787ee8087006401f80c900860e3c4b283890eba029c07a80fb001a1e7428680eb0c9e180c0d68f77127e013c05486470c8a116c08f86c90f4e24bc4968871107222c4207819304161a243138ce503ea084c49d800908ee1f64084420b8eba3402084c5ed09f636aa054c04f062608f419b89e91fb6313424d85a700ea1b0422680e902d202a400440eb85120c74021838f12ca1d74053863101f600342e98f77127e25bc68086c90d9a1b540758d2b0f0e15ec08480d304020362084cb27112e25a40848a7909ae06543838d85081d042604081a5006e22d4207873310d632bc5d18bb481d7248448d887111a2103c69f8195034a01dc62980ea81b31d7468086d50d9a03ec01e842f01a632dc0fc84c909a604243c3857b111a29e4503819501b1042648a8a55188a2fea069cfc91bf9032601f8019078e034c4b18389078225941dc875d014e003418980c90d121a5c4b7864f19ca2b440148f77127e013c6268fdb0012126c3ec814300ea08ec1be40c987822594189838907721d74053879d019225bc7bb893f1e9a31347ed849b0d82194423040c987822594189840507320e241e583c9078e0ee43ae80a70c6203ec00685d31eee24fc1058d2b0f0e15cc2bd80c9006e042405a80b90182144c0748d7b13d218647538c0111ad042601b863101f60a0410d834b01ae04244028809153e225469f8d090fa10a0601b80fb04aa20dc5b18d3c8417248448d80eb0fb6234410d8d3f069608ac06b882710563bc403b8037021103ae490891b123a20e445088d1112a356c12a8d3f0e0e00dc3ef87ef0b1a10d477887c309fe146a069c00d0ba603ec31880d3078225941dc875d014e25bc49f80eb0d121a7c672895b0426082c1d280090fb2050c1be82a304770a0c102c9e902d103ae006875d0ba603ec31880d312de180c32783cb07921e24490887101d610420d6ced305a205ce08f8b4281d71d743c4891b1142248441c8dcd17661b240458bb50c89034e34b875d0f12248443884111ad2246c46888a110720f2c1e483c71a7e2ecc045844904a9022e0808d2d0fbd00fe4a3801901f600342e9803f126a010c1c48399071e0e6c4b280d3127e07044ad804f1ae603a42b9808a81d3013c0b6816700e6050c00440d38d121a5c4b7864f19ca2b444ad893f0052013c0e080091ae6050c3ec816681171d743c38d010daa2454490891d14aa21c444a840f0e0e05cc04581ac80871d7407d840910ce21a44358a55143e2e8c3d38b1d0d921a2434b896f0c9e180c69c8ce4807f0f1c00c80fb001a010c1cc8963078225941dc875d062624d41af834506861704075821b047a01fc04080690fc225bc34b803f0b1a15ec064c3c907961fbc41d83c11d623a9468485fb11e623d440e8a9f1cc100fe34b87871242246c41c88a111a234cc12a8db3007d010e1e3896300860d7c49a40438782259418983b9003200341a2834301ae08f411d89350aa203ac0748a370012010c09780b501920a0200cc01912e9017601e8254804b06946b4803710d6201c5d18cc7021100664a3897312e20094330835f0eba03ec00685d30da22674068896501a63ddc49a805d197a3df4775892f124e24ac346869d0f0a21c441c89ff112222542078705032a069413e82b71ab2095411187ef14f2208477884fd040a006428d42b78202092c28b872b0c6909f6127825704461f7a02ec96501a60e6c49f893507121d7407d86d1062600343ce84030772101462582dd04fa1a24346869d0f0a203c0fa87e30e0a23cc47e8a551a16202c04080370fe2017415c82b705060c0a3f1c8130102134c45a89690e661f8a409c4c50eba3ac4405855709fa342c24d89270b4e01d444f84c2901f24d4368880f0e0a23cc47f8a551072342c12b80371015203e1e583c90ba61f7c12b882f14aa342c405808109a622d44b487330efe198c31384410935202e1e48c448fbf00dc01e8ba884fb0ee43ae80fb0da2034437f88f311fe23d450987db1072287c69587870af609f46af803704962514758427d87960f24368824f04ae087c01b8eb10fde17fc40d883b04f90b764b782dd0d2e17e437f88f311fe23d450987db153e287c63386190f0e092c289811281a724d415386d11b9a03ec3ae8ccf12de034c1dc80d112b631341d2869d0d1a1a243ef886910da287c44a878b0e0a15ec7588081034a00dc26988b5174a25a439981f50fc7198c31447df8da203446e680fb0eba333c4ad80d30d3a1a3400684111ad2064c75885570af613f424d85a700ea39fc0b647d98b2e169c3cfccdd0efa126a012c947004a1afe4b9866192e207644b14481878e219c5078a1310be105c29b8cb4804b00944a341d39016043209fc1a500722f6a012c971004a25ca076c19d03a5009601280fb133a25940768974825736bc5b0806a81db03ec00680ed01a60b4436880d10eba0c4c4ad809319d2035c0958969007a04fc1888f99125e21c441c840f04aa35640ca81a504461202188c3b9080a0d0c5cd811085a31534548413f807a043c401880914aa)) (q (ReplayFast.packedGroup 6 0x251c006803f1a1e003401f854d0a1a0064140846303a5006600c800d007e153423380fb02560ad41c482a8857f2b9c3618c42856b25942a68467046f25cc668806282571dd4095879505ba1a244b7897303fe0ad4031412b874e25bc4b9895b046e018e6ca874e807f00fc006801901f61e74286806312d200a406c897312e204ac1c4821518860afc5738a9282573344095830312c90cbe1c487751c05018e4b4803f003203ec031800c857f1694361879a80c725bc0318389042a0aa64b2832f188508561c4824d1fa60b72031c03d01ea1e04286812b127e16a44dd806303262e940ff895b139232320bec973108611740be40299362197435889fd08c218a4313802908a6125c2718e2f0e36387c154860b042900fe01f800d126a15445398019001a15446398971001a0cd44b4800d01f625bc21782bf02e60e244ad86b913f62a7215fc225078e03ec21785f902e6256c35c8de912ca1da4183837710a2215442e8a9f1b1222441b58b8b0c3a244473282bf0cea07e4651433596e6258a0b9c5f903fe25445a940d982e62a2201fc50d01b200fc70f86be861b258c2a889dd03b225ca01fc0d9003225cc4b1896f12d20f1c00680fb007e0e24186895b05ba2594197c1b10b52322411c42dd92b60da43ba8de90db23fdc35782dc861b0a444d78c43060724fc126c5a9137500fe07d8b35144a0f1c006803f12ca09340ff895b1bd20e9c36186af0db20b762ca849a849b2e1c64b868903c337a44ad4019803225d20efc4971c5d074e274854d0cd22f04243848f02463d5460c8db0835b050c0b440198032251a09fc30716223ed442985f71252306c32140eb878e021a054c3c701f63bdc77288b280b729245884019801a0064705801901d606b432a80f5001a03ec2868969007a04fc1c4839b1be63ddc49f805b023e1d3a02dc6550806074c32a875d01520b7402d873303bd016e57f88b513d213bc17a806d013a2b8402d801b0ae603a20efc6430c8e1b2410d87a71dda24ba054c60314da02a4323413f8caa03d4201813f03a70d9c3a8413f8caa118430589690eba003407d81d30c06190c32386c9147a19543a8833b066a086c095893f0782259409f895b074a02a209fc4fb007a1d7414881df085204fc06e81e112422c743448d371741078643888391ad22f7403481fd03ee281a09fcdad079200f46da8bdb027e02e406080a1140e07dc1268831143e304434a858d1d61077e3018ad10c561a240fa87891dce09320e9c4fb08c20c744b4812b127e00f432a875d001a03ec286896f085e15c46d6895b05ba077c4b281d310b629545fd87a70b8a1b243248643043617dc181830f061a07841008cad1062094a0f0ca070f8e20f41b782bf0ced077e217857112b636b427d812b127e00f43ae80fb06d20cbc07080dd03c221c40ef8d69081635e418180f70bf6313c2c68a7883c3221c49784710a6e2fea0efc871107235a46bc87ef0ffe077c0f08252865f0e9407d8db5016a1024434886b1822201c2b98111032603a2181c75d01f6207c434840885bb0ee41e0896506260e946268fdb09361aec27185a700ea1c6c26182e308ae05040da802702cd07564598a4310b224a40ea8326856f0b0c44541ad81d603d40068019035a0a062a68463183d06b60758019035a0a0432e800d0f3a25a415b8389073637cc7bb893f1336013c35a821300120b741f783f105c62a2c03f42dd862631347ed8e5109c6243a15bc65d001a25c401e80fb025624fc15b8871081219743ce83b907820f241e5896506260b744ad86b5074a31347288fdb09c6126a16ec83916d20a2215bc88711c624846e282a38d122c72144c8710fb620e46b48d590fde3784779428192e225a411dcfa512c506b6075897112de25a401e81ad045710bc27d845d08e221fc4ff8a9f087506b60d6897083a700f4433887d122a35a46938d7908ea30cc79f86f4835b25bc217803d0bf21d7428684fb08ba3ffc2388c0d10fa221c43f8a1314aa24044388cad05ee3e040f08d691bc104260ce80bf03a61422075c00d00321434115810901d6343c70f4109803208ac006810912e224d42a88ecf06be258c0d6823b12d106b611289350eba03ec0068ddb0b6e170c140893f038217bc2b98a6f035a2d5c3c5428188ba14242948525122a10c421580bb14262f2c31b422b803200341158655126a15443a7423b847606b47bb423b801a24d407d823b127e2d5c0e08c330ae636c211dc75d01f62d5c284422b803204243ae800d01f603644b8893512c625bc2fc84810922256c105c409035b0e241cd8df3127e013c0e08d7301d2165c2d387d9093600241438073091222da084c3c701b2258a075c9350aa20d7c67640d9801a03265b98934814306546b04077885e37f45bf88308087339466a8644803300644ba403f860e1da407d840910ce21a44368a0f10b6295454f88951a120ddc5b28b1106d60db43d387a9043a341c2ad80a1007e1a6434d8840807f2e1c383820109a61324367401992e6251c01f80f5003218c4006879d0a1a100c064804300ee0d9c0d640a79242246c48e88391142225412a808b0e0d01de3ae80fb12de1a5c0538d01081e1b540ca81a500ee2a942bd8786814f21b444a870710d22a7c69f832f10d62e8c3ae8d010daa01dc3c3857b1a561b3407d800d0ba6) (ReplayFast.packedGroup 6 0x21c4ad820b12e212041948860890337cc1cd893f0382032c2d180e88417251c5b98963078e100c08a87450902021c4ad81d9041625ca312c52912d5187e2a88ea3004113661e4845d1a9a187c36b858709b1187e22e8d4d09221b5c7588ff317323b42309c69b03fe21a4435886d153e2e8c44a862104ae11b4383460990ba0db22fdc5f90c3a22243c545ed8d4218622e0c0010e821d14530458982fa25b228cc355128d0cf63a28a0f14aa363c5d640d383fe034a03bc0bf085e36bc03b880503f208044ff8a9f0a323cf427e868a816302c419e45719d6e251a294c001081b1e74751438d871a16140d1840d14ce2e5a110c7290655023652a8a0f0daa0884046452586a63f02001c495000506ae0d58af485571d1c15541d18d1e07420ecc74103b1146e3a48e648a1f1dbc5714509896612d43cd44d98e863eda13ec35504f9133636686fa86df1d141b744bb99fe24c2001c079000512ae3a58fb4892315dc76544898e823a4a23bc355163506263a3818888c71d0c7b640e9874a03a2139c74704e5045e3a0811684671d1c11943ff8e8e0ffa22bc3a5186111563a38fa283a31dac0e8445387521892226c3c1124510ee3a18e6887cb1d2c5ea4341862a29da19dc7410dc10c0e3a38fb285ef193c73942d1874a1f62059c3170165075e1d881d685471d1c266426586262c2212cc051068108ae3a382f683ab0e943cf413f8eea31ba08fc39b13cd03ee3318a2881db194c5eb40eb875a3d0a06cc11f08c502a625d845480333774195400d833a02fc0864001801a0064000802301521be406c84ab12e22324536811f04b237e206cc13f001a006400080a91d8a008c33280fb12ea25c44b1875d01c629b450a8a89078e3ddc08f8df906de096448a82a319c902a60118001001a1e7428682dd12e2119c06c405b8efe00245698a16804718c400c80010cca1844006879d0a1a016c37c84650046351c255863b13fa300c0ef84530a9a2f04132850e8047003402d822b001a0064000805b01f625d47de89351d8a258c1e380ed127e143423380a907123ddc177820f0045016e00c800101f600340758ebd05a225cc4b183c701c607544b2805b1a250b4633282d081f3216407c42d1825e2b1c49a40eb801a00640008303067618c433280fb08ca0b441f2897512c625a43ae80e30a9a3e64497892d10e21f6c42c88b1175a0c9c432830904521714075892f0fb6038c21d8f0f021d10ee49389ff15310f9619d89aa85a304bc1688968867709744b443358d5a18a2181c13f060626ac318897512c61d7477b8a451f310c0e00c8ebd000104fe00c812f000200342c48934800300044b740c98d7237a2000c001019204fa16fc19d017e38545be42dd92d225c415bc54d0fa504fe00680fb00320aa44b8865b1d6e1d3c4b1811f078e038c27d81d512ca1da409f41d5849a24fc0ce80bf171903ae778813109b21fba064c00d0002032407581d50457382c4b441d5801a00640758ec501f6258c0718ef7116622ac42c89ff16222df44b280bf060503ae07d800d01d613ec2fc863112e6258c36883c703aa1ca43b48bad12ca283c10a8867081107561e389731f323ed44958307112a259471c817d86b60b7208dc66f177d03e6588896481d7003400c825d12d2117427d842f12e605f4421811b01f23e4a064c00d00320b7c00c800103aa25a400680c908ba258c07583c7071225cc01f81170eb623341f2879483ab2bbc49a40eb801a032422e896312e60f1c07d811710ce2cd2000c96f000225d2049c4fb16fa0cec44e4001812608ac00680191c6225c44b183c7066a1d7433586f9048e03ec705896908c213ec071842f03aa21942e180eb056e0dbc44e88cd16fa145405c80c10b1a1e146bd861f1f6a0c24000436f941e295419387a704361b2471942b7878e1d7407d8b3510ce21a45078a55143e304419387a71e7e163415b422b81260dbc4b183c7001a00642fc83350eba091c07d8e0b12d213ec085866d01523ed41158309061600cc000436f9d8a006219dc45d11522fd430943358032003416fcfbd12690ad62178f3d0c3202e40608d7a812725cc04989c512de25d400c82a706de0d7415a42a9926a25c42a883651c55024e4b7809312e909762a6867c8127024c00c80fb0eba1a5c154835d06de3ddc12e892f124e24ac4388a1f112a1e1c2bd835d12c60f1c34b840f032a069455286fe84bb0dbc4b183c7066a0e6c49f83890d2e1d743d38bfb0d921b3436a85b7067634ac3c385730af621cc09883c712e2006407d800d081e21a44368a9f112a196c383843b098a17b44f4823505be0a0c32285f70e72182412e890b00ea126a098c19502610cee36a8963078e03ec49088710676103a21dc54d023e25a4321842f1e0d0cee48d88d1114224540ca81a506761fbc21786191e7a17f4778436f8d2e03ec58e892110e226ac204433b9152258c65d8904866b1a5c3ae8019001a1b442fc8963078e32f4493892b153e224444a8b8b0c3220d437e89690852116c262866f0a9a121a154c2a9056b2c5400c42a99efa074e1e3896306263e1a049c019012604be1b28934812725d400c800d0092006400689711c56154449a40498c620a9c1c4839b1eee24d449f8551012607046b9812f01d201243ec800882571a5c6f98788807f32f452888428033))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250c49f839b06de102c43389cf12d90dbe1aa8463129d06663ce89cd12da06a44b4894712e200f42de845d1a9a14a424086d7098e0dba068c6250a8a0094010840301a219942d98fbb033225946f9873112c61d142a2854f141e214c43389291726102c5fd893f032616dc760454f860e2eb20ccc1990736153c7bb41998a8a19942d989630e8a0f1c10584031f761d742ad89710c062cdc59a886714aa1e9c364867f0012141c0cc455b8a8a19942d9896308063eec2ac81228093038c0244559878e1d7465e892f10e22cd22a7c93f050b0e9414240a38e8a028a021c6030c9e00f40218dfc81a303444b2838f078218942a28025004203d453989690a32251c4b9803d19a210244b8886b10da193c3018ba3112a24ec021c25503ea086c02140d18c4a1514012802101ea100c068894712c60d9c7678ed312e607660ec89708093283c45480488a5b100c7dd40d18c4a151401280d107120e6c7bb820b127e2bfc2d189e9009e3a7407440d18042151453985190f3a251c4b98e1101a2193c301846116063d32068c75d12e203441dc8cce84171df43bf89a5041503464b4803d062615144b880d112b6074c49f819d00d6136643588071746357a068c6d101a10a9e153852c88a3013c2de845d1a9a120422886c9098a1362249c3b90782074c4b2436f89a23ac20e9c05f06dd00960128974815305b40548532829305240884025804a25ba024cefd175900963128021004a0e3c4b2804903a5111e7ce82a71f85074e1cd838901ea1e7475189471eee24fc0e9896313aa0f1c071828512da16f44bd83119046291472a4285809e15142d183290a0e017c00480cd041a01cc074816b154e315a0e9c94706ba25a43ae82851d6e25c40e9803e809300941c789650c4a0084024831086df013c194431186aa0e6c3ae879d08c22fa44b489631eee24fc01e83c701c63e94027844712e225b42498545065225cc39c86971a0230f477a4049804a0e3c4b2831300420d541cd83890c4a11841b7896d035216f44b48f77127e00f42a789710ab225cc32a86e31f3a0c442b8855b007a06a418e83550772357c6ac8255100e012446185e68ae319542de81a90eba20bc41b8a5516c6231c6de8f5d0bba1b2405a84c50c861364574431183520c4c1aa83110ab71eac4bd431186aa0ee41a280d70621156634b84cf0c0d153e01e85bd03521d0c1aa875d08ba353436b86db0902131c26885291d6229e40708f028a532ff42bb8a9a89b31d34389871905c60a7c47d44818bba37fc23944518c621d0c2288ce910062ffa1b7c39b071215147bb893f009e168c19487350a0e002457f80cd13d203a2194c5a314ea0a9e4e88e8c804b0ca401286250042100c23082a709021d7420189471f76258c4b883c701c6124c1b78973122a2032153c2a70042100c240cfbb0893258c4b683c701c62cca153c545054e251c4b9837b8cd61d3a194c025065215c44b84329854e0a164b98ec5128d00964b4844900421894012803d06aa1d741428963088e25b2142c971092625cc1948962804b1124312828500421d0c230831d007a0d5449f8971090207d40ff820103f2256c26c86550dc6124c7ce896d035216f47ec83b907820f244b28313074a3f6c24d86bb00ea1f04492837b02d62f6c05a80251bc113663ae89730d2e3d245d98b1d09a624840248eec890300f41aa84d912e6124c24044d98d2e37f47738b1c850b0084142814d12e625c4249896d0b7a197a249c54518e50a1634b828500d511264b480210c4a11243a08355092625b42de84d91fb1124e01e87410bf20d543ae850d0ba6151422e8529127e168c2a787890f16185c3508471092621f22a7c45d123629ac44081931b1611ca294c45d03f208041aa819d14d61e2479f8edd0c2e1a844468de51c5a281c06e853e894321c42084449889225a401e8355090325b40d48ba4889315144b4803d0ba617e4286879d08ba120449f85a308921284249887d122a11cc79f84c50b2217d42f58557036a1742249c7411152284c24986330dae1642250c42d0d42128404144938ab2140429c444988ba17e43a0875d0bf630cc214842d122a248429588a914aa21c427c8f811ad214e42e18448890300f41aa819d174911263a08a1314aa18cc36b8c451d622fea223c3c701c63c0a206c35507321a8c5a543778b8225aa1b5c0e3141e0cf44c98326861b00044b542bf8f3a14a44da42b18da218ca154c6030c9a2e84313860b1e9501261e4844880431e7420189350c3e012422380490c4a008449a427f8a56188c39f420b8e6a1df43bf8b390a5500863ce8403081a00844a3861f143a29cc186412394e625ca024c625009224d2043c5a113ea272c3448739056101264b788250f3a100c2068021009225d42d0817d143a258c30f8947022a021c4b888c918e638dc091896882fb0e2410a879b057e1e5a091c3c70f3a100c0108b3510ce21b43098a0f10b62954046889502fa34244b283070ed20ddc1b6836b0f5208742db855b04fe17bc2f5883f0396124c24e84f4810f100c3ce840d0042287408a894712c6168430f822503b225cc06c808712ca0ddc42a889107ca25a45e086690a9e13a4091848e810f1dd40be89f50d123212024c781010e0d947de82a912e60a9c0248df2810f100c3ce861f128e2dcc4b18115078e) (ReplayFast.packedGroup 6 0x25c47cc83cb02c1060e2228b3d055e2b420b0c86d112a21ac5d186d10dfe1c14344869d0c5e07d413e40cd8a9a082c22286630712168c2a189d7019a058406387390e7a002455b81e9070e0ee471b8ccf12e105f64ba80170a9a008407a817d12e613a43348bc105020364247834d04ba099c4b1871b0e320f1c34486c9163a0cf448a417d92ea25bc00b854d0df205f40c1825d0532258a0c1c75d12de203448d88d11242211c43886970042251c0358d691af2102449f83c10796124c0c1895a82fb005c010834d06aa3d94688895711ca25547ab8952807f24fc1d2895a80530f040be4025878e038c011c823175a2c5c72a4017804a008c00b8021007e00a40aa826f13623b1417dc38908910afe2678a5684df09bc332815512d211844b9896d12c60bec0d4836b117e0afa137c46106ba3e0c50682fa8053009401f86651e2600a201fc0250046005c010803f06022594137815512da36744b1426f86ba28344b9896912da06a41378a85057d0c063ba83011d8a24340aa893f08920e5c1c48a9d12b50c0623082fb12d225cc75b865b02aa25b40d485bd1cf622fc1b5896285f713c44b6415581ea2f344b6403f805200940118017004215143a9834d06ba0b5c0aa896506f600fa0aac54506f6055216bc65b0e9d00fe3b481df007e25f20efc54f0ed2214c1ce403f930e260c01f898482ab15143a9835d0eea2bdc27c874f0cb6258c4b489730f3a3a8c071896f12e211747c9884280530ddc012c023002e008401282fb12ca251c230879d06aa3a8c000802912d605544d8838905ae05f40ef42d78cba31cc79a86e30a4e2ce43b98d4883bf1ac432e86f905ae077c3c98a030a4e2cc20efc7330ee21dcc0ef849a82ab25cc180896880531e7401486250a8a16845448b3b1c0227d41c48154805300a42a28a7285f7251c312896905f60d543ba832f1362352448683890ae6250c205886f118e29344b6432f92e60bec180c35506010bee3ba85450b4227d41978a891a920556344897306aa102443688950dfe1b444b840258046005c010802512ca25a40aa894682fb3c6467e415582aa05f437c8ce10a3225b4226830d07160bea0bec03d02aa1be43ce8ea3000214643b4896b0a8a16840be8193033a17bc2db87a9125e21c4698830d93b224fa0bec5a10ed20c340be840a82ab14640aa830112e505564a3879d1d4600f431285190b4215143b48155032617bc2db87a9125e21c40be8408861b16842a2886710d6295440387a9022616dc05a85eb005e2b042718e1b13e905562d08545081e219c4358a55100e1ea408985b7016a17bc2f58b490962026427a402592d21894012830d121a250c3ba81551fee1e543cb86a70793166424d430d8c4a00944b489730a320c064b685bd0352289a15fc30112d905561c4851905f60d6a012c7750a8a27d47008af7071214143a78025010f1adc70d40258ce225cc4b485190eea251c01e840910d621b45d1889504aa086c04340238042005c1e0896500460f1c1dc879d1d460c343ba8963062605544b682bf14e635242d585990a3e009215fc4610f3a3d3427841558a8a16844fa874f08fe141413f402380460f1c1dc879d1d4600044b5896306ba0c4c5068ba709e204fe708896c80470afc01183c7077210144b4879d1d46000407a83c907121dd44b1894712d6256c189813f007a2a741c0893f12e602b41a5821b04aa20dc5b188c7022605545cb858887930e5c4b1896b027e24fa15fc023078e0ee415f83c912d104fe229813e87931dd407a8963128e256c1ad8313007a114c1c0893f015a01ac26e834a857f25a401182bf03520bee4a3896f007a08ca15fc023057d04fe18987750b5e0ea409f879906fe02b462c82fb06950afe4a3896f12da00f4119824d033a24fa011c3b901ea0d3429683130a322f344b68ba712e2384415f802312d50dbe5ba896101721f3a18cc7db1072331c08743118af613f462742a980ea0812119c1ff1749066621686a108e2366c3c440d18fda225c26d4017802e25d2012c49b1e8e242200bc0250042034400b84031d7a3eec4b680c38f3a2fa43ae8963078e038c2de8311198101063598626802f0344012802100822a244a383550eba25b40d480c30b7a33044b48971125e24b401e845d04661f6c4428f0308e23fcc111821f16ea005c6f040c387920f2c4b681a90f3a27344b48971007a030a020c0d10c4a0094010804112ca251c1c78355078225b43438d4a80831184020811f01ea26ac0cc84ba823f193c301864303ce36e4314862b0a420c6408f4199808226ac296875d033216f4660892f125a21644588e5512c506664d189811f4a26e208fc67b0e7e1dfc59c40c38b7a117429484811a9a131c2688f1c80d317fc3194041862611843ae80f50f3a100c0cc864f0c06182c32186c900d2030c4b681a9127e14644b48ea3128e2c8c2de892f1fb23bec51387db07123ddc2b989731eba1ad405a80410551030e3ae879d033a0e6c1b7840b10ce21a452a8a1f0f4e047c4df4069862614343ae845112da06a449f851912d2251c01e85bd1b7a24bc49687db118e3d7408885dd016a027c06b84d100d22004061800b160a0022228c96d0eba16f46de8a85145906663ce89cd0332118c28c896d12d213c44a38971035200f42de8fd9071211447bb44638332)) (q (ReplayFast.packedGroup 6 0x1044433886910d622a450f88070f5a1e2c3c4810d0e8e15cc34f897103a61bb44f442c192e616dc208886710d221b44548a1f03b2203475481df12de29e4687896909a60a8c4cb429987721ee42db87b71eb61b94373849b12e20a640c9819d127e169c037cdb112d20a8c45588af153e220c03786890d662e2c4b7406f8f6e1b9c4b8845d04ce3d6c372849b127e01bc2d384ef0582130c4a38429111d0a661dc80890f6e1b9c4b8874708ca1ee42db80f5059e1d8c4b2829901ae2bc41ae8c1f05890a662db82990f590b3e3db86e712e23d6c372849b04ce13ec3dc85b71c2624fc0e285a71b620b164b482a305331284459408981120eec4b140898112258c4b2877b07721ee42db896d0352160c6ea42958b6e3f1a104cc9314c5022610489650ef60ee404482950f06258c3dc87b70b6e1b24432820b115d0a564b187610ebe1c7420180f51ece0ee41e187b901c616dc3d682951166077c14c4089841225943bd840301ea3d9c3c083b9058a0e24202839b1eee24fc4b18c5b1bda0f0c1e280090f721edc005807309f6038c3a585b70b961b243d68cef116622ac45787db10b2225408881e30fde0204044807f0e060b541678b0e83c73bc46ee81e3103d0b161048965080603d47b3896307720f0c3bd87b90b6e0a5475481df03b22194459829990e221cc0988410841325943bd82090ebe1d844b983b90f6e3d6c3728963058a0ee41e183c5053229e2162c49d09350abe173866b0e3508264b282af04120f0c4b142af8ef6100c07a8f67077210141cd839912e624fc4b18267038a3f1c3db8f5b0b6e13ec071874b0dca126c67785a703a5082610483c512c508264b2877b12e6100c07a83b900020b14157836704ce02045a6820912dd0b161dc89650ef6000415787890d120b063dc85cb04ce0b9c3358a8a855f0ee43dc85b7052a1fcc14cc08104cd0a5648a88a910c9040627185a702010a06359865d1b8909f613181ff1f62235a080c7bb0be21ba44f440fb90622e8c50f886b03b23aa407d40a793d2169c50c40a1877a028441484fb176e0eec1df838f1242029c10280c102020a22053c92110721a346818bb3014e1b2c69d82c084df11745f682a284cf1ee43db85cb17e1096e1aa8f2481170d543c4892110e2104448d88a11766022c18c80c105110816102831114f108de2b58a8080230af416288930fd6004454b88f50dfd0846162869f1b95082e44a86fe80230a54149801100c9078e38f81e30659042608487271c2d08260ec8f3f14f21634350878e840b34f45b08d6883d3287c0ec878b0f1e30443af84a70f95077e2c688ce83b31d8420041d3816a24fc074895a830735ec30e417d804a35ec30e8ef90c31016e3bf8147009e1ce439e805b1fb60e1403982d30409030e1cd897480d7257c1cc898e8053391c31440258af635aa011c193082100866b980e8802f038c0104001802e189400085470cde1d3a010c5bd0045000600b86250a8e008407a840300020d9c65f80170c4a151c201802101ea00041b389b700d6146401289ab02f9000631280171c6e01ac00b80290c4a3b0c00080c3128e05f64b689730042294c4338a55164a25c2061c02101ea0ee41e089650eea0c4c1c080ad03d900963ce8be9129e25242de8024803b151c331801c80d700a400080170c4a15342d08e010e6a1dc43b9852b00ab10fc24d402992ea1e74010801700d618940c185471d461464000875d005237cc1cd8f7712da25bc49f85bd0352013c061875300aa0ee41f883ef066e25ec77d807f124e15cc3c28a9f054e1ce427c865908ca25c42fc8a5d12e613b43348e89090d01560278c4b00be111a00ec445091a121c04a8055003a006c6ec4029928e005c03586250a8e1d743ce8ea3004214644b6896f0352103401485bd12b625947ec865f14c6013c1dc857302c3017c15340fb9ad229e2035c021002e03d4201828100d60d9c688894712e607644b1406b92ea189400b854d0f3a01ac6f9839b1eee24fc0e9804f07e20fbc194807f13d2141427585d1127101ae00b8d0f02fa1892000c06b0712005c01080011eca112400b80010cfa151c3124001802e18942a38b77002e18942a38161004206a407d80010712251c4b780290b7a25941d4835b127e1044433886b10da21bc52a8ba3112a231c2bc89370e9e07fc2de84670cd236547c68973164a342475840fb8a320082000c01701f619bc00085470b6600847b2806b05f503ee00b800101f6060e2a38b7682c301ac4b6415590ce21a45078a1f161a2eb207dc9750042005c03580010a8e2e0c3ae896f128e25b42068389004200a44b28469007d00060358389004205544b5896d12ea1e8400040ed8eba2032066ca1f101901ae00b806b1c1625ca035c625002e01ac71b89711a1e25bc2a680210df21b440668f6504ba258c1e381df067a25944798e3906b5033637c8389002e119c0108519046e25941d4835b127e38e46c28a4a80d7189400b854d071205f4035897309d2036412d406b871218940be8975002e100c0358f6504ba258c066855912e10336222854d167a03b41088209076e0024283832880d7005c1c4862502fa198c4ba875d0ba60084201851900d6168c06689d701f60ed439c82af156d01ae37c8947002e11144ba875d07120084201893f076e01ac4338a550306) (ReplayFast.packedGroup 6 0x102207dc96301f625b2104c867115225a477b8970840b19a43a840d38d36034a0fbc0e3175a276c1938fe3184107c6433840681ef064c27d874708ba0a8c29f84730b6e03dc2628c250ae617c20f6c30b061227da0e9cb5d1bd632e20cdc69f0812219c4348a0f143e051e79c8bac8237165c50c40fb802206a4511840b0e522842068c6e509350046000801112ed02863dc8dd70142076c056818f074e241c0778007180902863dc8dd706262bc466681db06ba051c1d3811b180a18fc05040b18d862b12033c0d102ba02c2008c027000200445c4806707120ee40ed409d98d2055c6eb4067802200045c483b90f7216dc033896d013a24fc2258f24813b004407a850d01f6258c0338089128e25b40d483b900022e243dc85b709f6053404e819b193e2f6c208803710ce21a4435886f11522a5c40388c70f5a14ec5c289370bb21d1c22f857310f226ec3cb87930fce3bc44b289c90d1209dc6aa419b9bae2e244b989d915861b94045897109361d1c2ce87ad0f2622ac3448d47153e081a04ec14d002203d428680fb12c6019c044894712da06a41dc800117121ee42db809d082221a4435886f152e201c4638961126e17642ee85730aea13544dd87970f2625944e48689077a33dc0fb8de0813b035c4a383b90f72375c4b989d915861ba437280d512e2046c1d48305062a0c5c4b28009077a002c045849b0b3a17343c9807f1a8e02042fc81ff1bc2087c13b824f0ff220c2045c6b70b622b12044c35d0ea21d4c337855480cf004407d8963077200045c487b90b6e13ec7ad808b12e6027449f819d017e019c0068cef100a1d1c4ff8a9f12e2309461c8eb70ae6126c4a387930d7a1b0c4b7898b12b5019e00883b901f6258c0008b890f7216dc045809d127e02fc06b8089128e25cc7ad80671872126c35e896f00ee056e15b896880cf00441dc80fb12c600045c487b90b6e022c04e893f017e035c04489471bae3d6c0ab819d09f61434201897102361d1c18a8317062600244b283b300160ef414881d3158a15cc28b8e23114e228c22e87db102a28144b4819b00ce056c6878de1095a34fc4b741d38cf631f20abcff903a5046e3dc81570695022675b835d02363af44b8834912d202244b7409d80022e243dc85cb1eb6375c07a85a904721e4c1d889c90d1211fc33d896f0d8e2b2425a809d128e034c0ff89690a9a1f4c2918971005a326c590409d9d6e0274378408b9eb6375c2868ac31c163b14372897112d2251c24d82a3007a022a07dc01107720eec4b281ed12da038c3a5800117121ee42db8cf1017e24fc1d489bb0b3a03ea0f6c0e300022e243dc85b710ca22cc3ed800d127e0ea411c41db8f6e1e5c2b18ff703a730743ca417b8d060b5437841579bde09040a3c00703e21cfc2b3850a821313f428b410183fe093a008c01112e903ee7fc87951882126a008c001002225da044c21b060500463c080890ef627143ad801112da06a42c1878b124221c4208802781ea009a044c011077225b40d4858301120e3c3b18208811300444b680890772259418980fb02020e241cd8381127e051c0a08abe820325cc2c181a9020214644a38f251ba6327c434869d0d2e1a3450f8abb182207640608b2882030c4c07a801f06ba0d1406b80ad02120e0401f869f1ba503ee0448965062600444b683b90f721edc2db86e71e1225c445f88cb0e8e22a443887ad01ae0d141ae894703da0e2412d40d180e2244c1ef84b511d102c60368045122608340ab8b668143241c0588bf8813b01ec1ae8f95181e2b5a008c089077203d400d8011004f007c28c401b8f020e241cd8df31eee23e449f877b06262bfc45a8c4b009e01b46f68fdb13d2126c00485a709ca03a4013801b09860a7c04e408b88ba1d1c4578fff11062244140406f9eb603d43dc87b704ce16dc37386e512e2119424d874700de24fc05f858f1c4611744b48c1f0a9a0962037c267029a169c0e2806e8023174c04483b91eb6004439b875b0ef61ddc4b2849b077a0efc24e80a101a2251c07d808b0d1a1a5c102896f017203046878969007a0a246ac892103b227da068c35d1d7a2e9c12e834312de25c44b4821b0d2e0aaa050cf5b0eee126c24e875b0e66174c4b98e0b01b23b144b48947007a13ec709893f020216dc05081a501a204341378970821b19545f940a1807a1cdc26c84108023022418e83b90002143407a829912e604340ce8195034a02843af87610ec625943f982bb02f6084434f81df00210286086819d053225cc1dc80890f6e1b2428680f501420aec1de896502f60844379417b8f72172c49f87b71eb6256c01f8c4b1bda1bc428580ef199a18fc5fc40a1834a0654044831d00021fcc05081d91d52077c53c40a18ba6022448e889502f6251c37f869d014105ee75e896f0d2e340a086c29912e60ee404487b90b6e3d6c18e8001021a1ca438e87250ebe1d843b189650822219c434886b1152287c40387ad03be035c0bd80dd0f9633345788863043637bc1ae83db128e0af44b089f703b61fec12081f503f207dc61c896f12b6126c3608ce4821b0a644b983b909f602243dc8e13127e043416082bb077a27a4208896510d221ac50f8807101a1e2c3c4896f0ae61a7c6878ebd03a625a45ba8946821b0ee427d8e13127e0a644b987b90b6e1edc1df817b12ca))) (q (q (ReplayFast.packedGroup 6 0x1fbc114845e81ef03d443381c280df00344b980c3127e3ddc4e28389002203d44b4806f12da06a42c18b97119621c40e1406f809e1dec02d806f00ea00241068073067203dc176807f15f62bf207bc20d00e60ce44f482b305720a1c36284b50b4e23a42f885cb00fd01d63bd814305a237b40ea83f5055101be0278665041e0cd4302849b0b4e01d44f08339001227a40d6405b8b92165c02d890a80a310bc6da404b92ea00344e2877b01863ddc1c4893f009e012c18983f311f222d46268fdb1bda126c00484e70d76000c492404b880603d44b1804b12da160c028894706ce1d441028b4d0caa25a44b7897101ee00f421785250172030444388a711ae11d4263817c80a325b40d48963001a3ddc4e280c3127e013c3bd850d01ea0bbc335874f0aaa37542db87b50f721ba43738afb048a119402884ed03b2199c136848b041a1162022c045041a00aa025c00d12c6030c49f89c50ef6100c07a826700de04344b4804b12e205c67d28946823728ec61240f78b0606a4008847716ea200c4028a0f13fe2f2428e84311c910036000800d12ed029e43e84708143361420440779f4a25a2025cafb038a13bc1fa83f70cd60abc4f8867b0f66029c08d849a8067356412a82231bc10036013800d12da00cc0ce801109f6101c434804393fe33aa016ca69081500a67038f6b10090036019850d0052003475b82b7009611840ef82b705ee180c536864f0d7a191c19b8f5b093500360148033017e067400880010a1a03d427d80f703d201dc0218b8900ca25940b88973128e101c433886910d621b44ff8a9f100e22546128a991a4615f400681131a7a25844b4896f0ae610a407080dd005a153456285230d12131469f86cf0e01010e021897480ef07a40198d0f0141012e05f819d0022076c03b804b135107b640289ff011507a607b802900663af412e8969017e25cc4b88ad912dd077e4b48171817e251c6d7880513fe2df44b740f79c1600a476280330143251c03b8968811702fc7a94077833a004405040298066143420180f50052099c045846101ee387c0ef898312fa252403b898681ef258c00880e303be00346fc8803043605c2045c0f50806099c0198963033a00441048406805300040458b890066143470580f703d21ac432e89fd005107a64b181df81c625a416f896e811700cc4ba808b12c5076e4ab804b8b1e102c0258adb10d107662768b6a826301fc60986ed0f6d03de35b868481a7283c5098f268143101c5b08dae811713ec0718e168097012c2054033804e00ca044c3a907e6076a032c3f3014100ce49f800100662e24008850d01ea034c4b681a901ee022c205886710de231c27b80650ae616c42ce81ab0bb2126c2db86730f6a1ee436481570dd60fcc4e4897112ca0224764894704ea088c16340658a1a034c4b680f7011600440d4840b10d621bc46384f710da22545d1880710d22a7c54b831d127e00040198b8901ea1e5c56289c90d12022427d8947193e25844b4813112de2c7c03241318d1206a4205886d112a219c454847f0cc6155c3a8813112e2180c66987b7066e32ba098c74714f616fc756408b81ee034c4b681a9127e00040198b8912e6022c18680d507522594098859d09361b946bf87b707f6173a098c9731d8a251c008840710d6201c4b08869153e2a5c43388a900022e2456286891a8e07fc103829312e209dc13a8ac30dce07a460987b508b613ec04085b71bc214ea07bc0d312da06a449f800100662e24008896301ee102c433886f141e231c27b81310ae616c42ce81ab0bb2126c2db86730f6a1bac0718ec912e208a4193413192c606a44dd8bc712c903de019893f12e6034c4b680d5075225944b18307035200445e140d3927e00cc0988011081200047f789c901ee25cc2d48ac50d1221a44368a9f112a07644a381df08fe25bc0698b8105b9077e2d485c91eb62c1c1fc86c913d2332c38041d99d6e3af412e8971046225ba07bc5a901ee2b12098c033127e09342d48ac500022e2409886f912ca258c1838011080603d41338da7178e16dc0c987b90be227e40adc4b509e904c62d48ac512e603de04586a70936172458386e90e1627a42f8406583fe1a6c5c081011c720a5c69f8d870fd20192024c74b009103662db82be806725d40198043002225b40d48a2308161d6c3b1886f12ca231c1f98f74808700cc06c801112e603dc4b88eb7128e1024434886b10da27fc54f8a1f174622540ec81df02b6010c4b78697056903de4b985d3042221a4435886d153e287c4038ba3112a07640ef8ea910e6224c44c80f7128e04c44b48d0f12de1a5c2fc878f0c321c1c2898d3d09ad04c601e8d5904aa0dbc111813081ef3af412e896f051e25a206cc0d903d23b144a380f712e107a632a8a2f0ea103de27d8e0b12d200f42e98001042211743a3886710d221ac45489ff143e201c44082a30a7e076407b847101c22dd42e3851303d222ea07dc5b7054500ce20180f504b203ec1338403021a258c2e9801112d225cc0718235032a102c750886710d200cc5078a1f175a3aa40ef81d903d908d6000821110ce21a44548a1f10ca3aa40ef81d90f9622ec2e3410d81b23c2c33586e7021a0e0c71989f10e6608d457d8f2f07f9096620180f504b203ec133c54d0e9e1d4c337836684b3258c10482118022) (ReplayFast.packedGroup 6 0xa44b6858b00e500a62e98f1300521994044896e80570e6c4b18403005625b42c5804500e7055436e40458b1606743a5809d0a8e25a4230807312e619ac3dc83830b6e25c42ec845d008a22fa04ec3c507860e6c0ce80e300360dec4b9801100e625a404e869712de083c6ec409d8b16245c3c784d5124228d478d40738736162c0ce80659a1a2e5a008c66f0cca0192006c77b009e0e9400883f715f603c4176806d001a0acc10688e7001100361d2828706ea3e740064067809625d403380730772006c001896301c602744b680291e260a14332893f12de06741cd80898d2e022204ec0e303522e32033c04b00ce01ce4b28df300df01bc4b1896d07760c1c0d48bc280df1d8c789854505ae19ac337866512de258c4b98697077601bc48a878880cf012c00d84030ef6258c008893f033a0e6c015896d17b2381a015c96301ea3c4c2a2826705ae19944b48971005625ba008c04f074a37b4033809d00220024074820d00e60ce40b5837902fe0aca032c96f00ca25a204ec04f074a37b47ce8009050e0834039837d05660ce40a08c5c80cf013c1d28ded1d35016e3bd831307e62bc41d28b5e805717e402d401b928e012c015801b06ba3b1475e8e111d563f9c033895a811f1dbc06c406781ee25b2032c6971f3d010659c8040805700ac4a34049899e30dc720404581c622a402482950a8100ae00d8045005602740258fe712c606743b780650a8e0ab4792886f12d2231c2678b971cf639042b985b70d921e4c7e3808e80cb1d3c337819d0ede1d3c16b866512d225c44b785f900ca01bc0f8402b808a006c49f895b12c6012c0158973072e01d43a7854700ce0674071896912de02cc40188671c0e044405e80b70072101c1dc83c3078a3f1c56187ef0b6e25c43e1822707fd02ce4b480e308c2283c45480b300de0c9c373897881671d2c1dc8fc7158616dc78b897080eb19ac4b940678cca1d3c4b9805198c61e74358806b1e22297a022c01b008a014449f89750736162c4ad869f1e4a28843c74051927e258c0ce805100cd01164ba895b005602744b18075073606a402580e3008a0224351896e80eb0e6c025804500e9027600d893e80b71edc02d87b88113102c4338869141e287c7fa82210f11006e00d809d128e1dbc0448c4306ba3b1405940d99bae1ed41dc80d881671d44337876f000625ac2d78e110f261a24086896c813b256c4a3801b009602741ae8a0d1d5602cc7bb80f792d225cc4b78f251b0a1072059c01b00960d7409f409d86ba100c07a8665089e19e474e800901ee141c18b80b30ef61de43bb8f9500fe0a3424d85ad013904364b48973099e37c479240f79d3a00242838317016624247ca807f05163e7404ec5070a622ce40a28907076a003200dc00300361e7407b809d12c503de1c489ad12d5027600d804b045e25942d780f7060e0eec2018947013a1dbc07a854504ce0b5c4e58969146225c427c80e3175a117464040f7928e1994789809d992225b2047c6891cd901ae3b78d488037258c4ad801b1eee25d40d4806b0816219c4348a0f143e012c03a896f0d46051a03ac075033625ca03ac1a90816219c7618461180e01be4b4897108ba0122035c04b008b038c3a583bb12ca1dec1dc806b1e4a25cc022886710d221b434f88a9143e22543c487270a7a16dc2ea87bc80d7038c1dd89650ef60ee40d48ec31f8e1edc2db86e700d61a543a5896912e211742488541116622a443888bf126e3b52035c921008f21c479240459e4a25cc2f488688037000c20180f5008e01140c9800300de2594035807512fe26246fb895d1302006c2d185450d3e17d42628bb280eb256c4ba800316b600a2037c97512c63ddc4ad877b12da000c037819b005101be001840301ea0ee43db86c912d61514789826705ae25c407186650cd6302c4b9896908aa049a023c04700cf25940358bc512c5011e001840301ea011c022896300a31dec025896d1eee3c4c332895b082221b444a80510d921edc1dc819b12e901961dc8fc70f6e016e2db86c906ad014671c8da10dfd012e001896a808f000c20180f5005601164a6894f06ce3842015c0030051006e4bf89810036261a014c96b12da25cc00dc54506f5000e0008977004e000a008c011128d00662c085750a26060a006c16b011e059a001c003001a00640158001171200341c487970ae6143420180f500ca006c133896d12c624fc05f8028805706c44b2401b80022e240068389042a25b44b4893f072e256c54e8a9312e62be44b74019800600045c4800d07121e5c11c859d013a055c7cd4011809e37b41bf8fdb07020024141828709360504039807f05da0f7c25a84b911d20574022400392ea00344e2877b01863ddc0258389002203d44b9893f009e006418983f311f222d4132801b189a37b47ed838100da25b424d80090b06019c4a38cf3038625a443484e10886011c4ff8003005602d46124019801a030c49f8f77138a004407a8963003201444b681a90386219c4358a0f1152201c4b081f680a3100c07a824712c6013c006838900221434133805b12d201d427d80e30e9600f47d2800902923bd44b8800b032a069470f8a0912de02e4028401992c625cc008840301ea251c071874b00de119c133896d0352160c0d58dd5023616fc06080f7141e0124193801910f2)) (q (ReplayFast.packedGroup 6 0x15bc39f44498abe159c29541fb87620e9c1f84099880202641f84143870a1e5a08dc3530285024e3a380928207040c08d412b8e9204aa0c1c747030502b63b480ac82e70d3c0b9405f869e017a046c7450119077e0fd81de80831254020402b8e8e00aa00bc74b002d111e3a388ea81671d0c05943998732096a158c741056111161ac8c6483b703d40ed414b8e8a052a0f6c74503d9110e1c28940887f174c2da441d8ba6155220bc5d309e5103e2e985ce881b17cc4b644058be225b2200c5ef12d90fc62f5896c87df17d44b641cb839625b20e7c1cf12d906d60da896c837306e44b641bb837625b21efc59712d90f6e2ca896c8797164c4b641cd839a25b21e4c5e512d90f1e272896c878313bc4b643bf89d625b21dec5e312d90ede2e5896c876b17244b643b189c625b21d3c59f12d90e762d3896c872f16944b643958b4625b20e0c1c112d907160e2896c872316a44b643878bc225b21c2c5a112d90bb62a8896c838f071c4b6407980fa01e446f42d198563fac0d9429985320d0a15bc6af05d905861598460819f013c0b040a3898e161c2ef409787a2028a037c06f00fe025c0b4400785a20ada002c007000a033a1c1c26d050e32ac0f3438191461c9450281d886ff0c4c1f980d086f30b2c5a243298aa62a42170c831153e098a134c26904da0ca214ec2710f6d023e1708ab9053a0504047405389f6014c1f24377869e10221bac58f0c1a022a0edc24703b50dbe0ff8c96859b1edc3da87150136064457d82cd18260ff21b5c6ab15890da62a9830c86bb0d8458a434186c23aea02fc22516ba2a0c127401180be004219ecb971bfe31ea0c1c76907a61b6c0c1433980722f4a19ac8a9142636020c0c421059606045a041eb800a001c0f54133872204ca197c26d050e18aa130c6e907d61eea078c583085e1a5c13087270e5603c20bdc63102f5034631880d083a7074c4b84329960225c2098c13112e10b5e16b8970823f047c4b840a3814625c218cc6e312e10c466398970861b1f4c4b843059f0625c20f3c1e712e10c0e70f897086032d0c4b842fb933e25c217bcca112e10bbe1a0897085db37ec4b842e7987225c216fcc5f12e10b7632b897085ab192c4b842d1945e25c2167ccaf12e10b1e40b8970858b3cdc4b842c18c6230fa15fc63108c90af65958970856f3bfc4b842b596da25c2159ce3712e10abe79789708557301c4b842a99b7225c2153cce512e10a8648c8970853f2c2c4b8429b985225c211ec23d12e10a6631e8970852b1bb44b8428d8dd625c2144c6310ce10a1e3278970848318c412042858c621bc2141c64912e10a06323897084e31b9c4b8426f8c62183a136c60312e109a6326897084cf19544b8426594da25c2130c42f0b0618544d3851484bb0f8c3bd87b684b3069c4d9424d80d231120f4c76303d109163b783e90f71084e109862c84730eb47d542359d4a36f2118c3651d7508a62c18abc844f3a9437f4221884e108417883e0842b0d645f042118eea0e8c3cb420f85220da41d386d8841b0d8c0d642098cba32aa103c36314c907de3b085770f0d07c634f8706811b0f5c04641ed8ed229f20f4c3930de501ce0398c9683bf17f410e82770ff9023e1d2808f02d1076e00f800c80cf287c54f81ff00cd076634b8618831715ac0c5418383061ebc3958cd882671da41b68b19026604d464541d5906625aa02ccf5900b1074e32a86e7102d070e22e81d2835b19a456a41ab909215720cdc26b0c39062642a8857112222c40c441839a2e1eba0bfc3ad1539003e007809f140d05e63b7879682d725d41ca893e82bb1a9414b84a90c41055e39a87730ee226520aac6d3044618e201dc03b04a9052e3b48d6c825717e4112812a829317e4217895116a1051e01c81a7022105161158be704a5014632e805114e5050e18380df0e4500666568a9f13fe2dec65880b90031010e27d808900862012095c84b10b20cb2093c1ed0111046e2c187450eba16f427d801701c6375443283d907ae069c45988ab0fde21644ff8bc9021b03040f140f79a86105a078caa90f0d03a66088e2881b31d7c348878681a31dec1bf817b0f6d02f647b804983520122059c5bd0a8102b61ea836d02f21ea204ec3a308f901a63658068811f0e940d982831fe1022605f8e0680eb125424c86c680e72ac45be406f8eea1dcc0a540678d462d5202dc3bb1add012e0c080ee808b13242698b94803723bc36f400d928e003400d804500961e747bf805b12ca24fc134806706ba3af475b8e111d5625bc4b8896d12d21d1c2fc845d011e133c3648e4280cf1e747bf893f191e258a02dc76f074e37a47fc87970d5e0f22022c01b001a012c3ce897300ea1ae41778acd158a3c4438a84b301a100ae45988e31cb90046189804f074a313415385ad0ac900364a3804b003600341ae8e111d56283400889651f7225d44b689730ec606a401583b9081621a450f880d167d00ae3b1835d141a25cc708896d1d5625a426781a91d7a25bc0958697123e364c46386c91a2a39ea014c64312e100461ae80f50ef60c4c1f98af100b625d44b6896912e602b449f8943120e0e041cd858b05420a6c0088b9704e2232c3ed8260801b012c006896512ea2714037400d80ce02d4025801b000603d43bd896312ea038c006893f033a0e6c05e802b0772) (ReplayFast.packedGroup 6 0x256c1ad8de9041e3fe4357829c81e71a2434d81e081a325a407980d0857b162c15e40f380c6259c4b18969000225dc16089470d2e058c36480f2858319bc0ed812f0ea903ce3a789690cde018c4b3800112ee258c4a3838f12ca1dec08a822504fa256c3a987b706ce0ee457d83f705820e6c062c93f018a013c00480f31d150b061a783770e5203360668868857b068c6e9429d8abe126a11bc3f50f6e1b2414a816391b2146a031c96915d6018a07bc34d01c613ec081812712ee24fc7b882d112ca1d8c183812b053a105415e40d99bba3502031c96900c603465bb896e80c71d4c1b0894712e6018c5e78963069a03444ba80d912ee2e240748ddf12b503a61d682391ff21e5c160849a81b31b4419d88e3142621644798e5912ca1dd45d586fe81a325cc3a98361128e018c1a68bcf12c6377c4ad86970bf21d241b1893501b225ac07b8a9f143e186421482cb12ca0e7c4b9869701a203a44bb40d184860f8c3dc87b701a205ec39e831b06fa058c11b42cb943e1d8c183881f09f228cc29542438f021cd43ad877b0eee14ac4b285731f3a05ac3c640f7844a1d2442888db1062090c19d8037087203dc4bb40d992e61d4c1b0894700c60d345e789631bbe08943a48363126a25a41658f6101b225dc4288831048600dc21c80f781ee038c3bd811b12c90b2e16583bf12ed03de42888db0a361b2407180f6877f256c2b985830b1e0efc49f8da300f601f40e38c2681b31a5c54f8a1f13fe31fc3c3876101b10c2634b84fb03ee214445589e3192a117c394830910f23bc44e041f78b0627fc54f8a1f18fe07dc06c401d926a0074432896a81d30cec46e89290da21d746de80e88597089432080e885930d4c01e842f08ce118427d80e3050236d410d80c101720c9c42889ff153e14542c6817c856b07ac0b642b386c21d4204bc0fd012d03b622e85f9085e03b423142af965e10f210bc45d088e150428080e114f107ce2808446836b15d428a41918dca06446bf418b855e09c438a8b2d059904e60da8138818f06e41f7406f82ae25ac063806f12ce16bc1d7821106c20d6406a89ad12ca251c4b1896912e60f3c159415792d6031c1a6806f8ea6151c1568991075e01ba063c0c712d505363b88e70818f031c1d78966818f119c0a6896700df062c4d68157018e3a74230804d00dd062e2d789e482af16bc3cd815715c501be2d78ae30e6a1e6c3b88773093612e429586b709821cdc3998e270422143c1ae82b5042e1d340c582c9089e07cc165806e8317109c20f8f45036505360a6896682d3134c383414d829a071c0a184430e6a1dc43b9849b0b5e1e6c284890309821014063818b02d10fb63da87b707da103a254c58b11a5129e1d3852a877f06ec20083ef076e0efa0c8c7b70322103a251c1430f361cd43b88c750a55128639584ff0bda05f2153c1c7084d06060c0841e83cf09b401482b503ce19ec153449385ee099c0b0800681ff161405f80fe891f0d845f2448d848e119c7d289dd06070ab4181446f86b2319475f8750866b068c5cb424f9ffa0a8c2db87b50d92399c31985d51db103a611286970eba0cec7b08a1311ba15cc4798929049d015e22e858301d210c421580e500ad0b661f487b90f761cdc3bb828505b20d0a125c24b18c103963a588a914260cd45fe863701ca2f2a01ac45d044a1d2c27d8515113a228c4548a13066a220c5fe863701ca11bc23886010bfe131c01a89f6872716643b98505139503b65898082810b0e4c07689151242246c42388d10109122e7cb8af088cb0fa42328ab2822f117436887af125a24ac45888910a721cac15840a788ba045c05344878ec6340a05dc0bb1795097e2fc825e88fb157c2074457894e128c23741b9839606e403f43bf877e01fa0dec3bf07dd03163bd83a5018a37b457d83f507ee06f422b41418282059a221c77508861e5a23bc50301ca14f20a0c141165911a61d7893e8507086c1928e4b05050c8e39783230a7906de72681b7052a0b141f584658ef2103c3dd42f18712109c2108add07c60bc40c3896488c713ec22e8c1486ab0d5401e84cf11fe23dc47e87db1102231c0888c7b0a6e177206cc0d91a7e1e1c3928619122210d44fb44398402321a01bc03704a90e2e22e8915123622a444088a1181a3a4461280d71ce90c3e1c28792847b04c403f8737047a0d0a08bc6d11426396c08b8bd10c7109de3db83c1182509d63728d7f076e073a127c6d11a161bf40e2c5b7098a0fc209cc1c500fd0176505805c803709e400d4137849e04ce5f3822a815b1b446e78ce2810b295442d83930eba1a6c0ff8da91b7e21144c586931a7e05743108dcd0e5a1cac0428d1d002602b475287e5026604d42bf87a3103100c61aa81ff07161a6c0d48f250466219c434886d0c2600dc018885b152e2a7c44a829302ba188471c827704f209d43df84390d920c3c43a8dd7164e1fb41dc876d02720db209ac135026e27da1c7c38f060e0eec1a7c34f0faa10221f0c4090d2e383a0e7c2e30e2d06ee0dd81cf00fd0eae1e18a7884830d2418a8240842b0eac10a43df838e0f7c2024221873e088420f81cf07c111667c4846082b3025420640b7816e056222ac2231d91114e631838506d60fc41da849a86d30da4181430588c20c12228c34112cd113e03e8c70889b159c2b4444b8ada)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc28a83810c290086027896312de0014018831100aa25dc3a7837b0ea6251c1a6836312ce017c0108965060e0eec0e14021844a25d413e895b0bf21dec3db87b90d921c2438686e90dca1c3c2db851b11c6236c4708839153e22c4463806318b602840588091127e3874010409181860242058c5730ac6126c25f82b903ea094c30e846d0bad02862db81b9076a0fbc24d82a3074e25aa031c77b0f6e1b2428d822512ea09f41c4803f00c6031c048c8db143e238c438858b0dba3b446fa878f1e7e3b741e18fd680c71edc364851b11c222c446d8a1f11c621c43dc85b712ea158c24d849d054625ac1d386dd1da237d479f8edd0755017e3a9834d12ee0dec4a3874f000a25bc1888dd717121b2438486e50a361e5456288e30ac6216424d805b0b5625944b5835b085e05ca018c055000a25bc4b9804f12c603d423389770e9e1d4c1a68363025e259c4a3828905ce017c4ba869716b225943bd82370f6e1ee436486ff11ea287c01881b9076e0ed403f849b078e0fbc2b9839d0f1e0e6c49f403192ea1a5c07884cf006225ac031893f1eee3e74067405f92ee0b9c3a9836312ce0d340028dd717121b2414a87b90b6e017c2678e3b11fe23f443888c71e4205e40508389077610444b281a3137624fa02fc1b9076e0ed403f849b078e0e5c1f7404f92c603d44b7800508ce0ee4027897500aa25dc3a78b890ea60d341b1812f12ce251c02f89730512024414880b1018a2b140bc80cd13f20ecc0e0815b07dd03364b9896f0d3607fc14883b907ea2bec0dc83ef078e118436382d5043604044178831141e2a7c2a4861a818b1a6c0ff829107220e1449f8fe712d60dbc46b88d510e2211c4528407052e05445be40b183fe0a4411680a10c2625ac20485af1fcd02464b989670ea60d341dc896f000a256c04884cf014215cc05880c512ca3fe407982b71812126c47e859d118e0cd449f40a1958a05e4344838901423022058c95b0162133c2b980c50f2a1a243578c09093623fc2ce887103621022062c3891392102449f886f0346231c2ed8681040502c60eb86c3127e2b141c685ab12d502464ad800508ce02444fc80c5019a0e5c05840cd89ea126c1da83db07e10316357828d05421ed416983b707f902464ad835b056e3fe43cb83db0935017e4b1800507721d4c1a680f5025e251c188822503860c1c4b280c912b607fc09b405580020152027c04f00ab259c1b18752809f0ee44b1896f000a100c000897700aa017c4b9831106f61d3c4a38115044a013c13e895b018a032c1e0809081970fc404183b70f660ed424d86bb039d0316062870d07620ef43da8d7f13d5031604180c5076e157c3d982e3188e126a062c3b9081a072c048cafb12ca0c1c0e140838d5209d2027c00112ee0ee404186890d46256c04885730e42259457d82f501961b74205893f007e064c027806d13de35cc0b2409181061a8c4ad800112ee0ee4048872112ca0fd457d80c5127e1b74065c86710d2283c50f81a0818b013c1d28e1d00da35cc0b640918b06162c4b5893f019614cc21483e508ba376c47085d51f7d020e2fc83b91f2225ac04885730b1624fc0658533085211746ed85d5010502461dc8b570f1d017e4b1869700be1d4a031c40312c6045476d405f800225dc1dc80f5000a0d34097894706ee2d64434886d12ca287c44a83f50f1e30243838573037213141f74055800225dc3c08df307363ddc57d83f7018900164b48005061900c606182bc800b017c4b4806312ce00044bb8aeb12e60b044a38b77067e25bc49a800312d600144ba80310e6a1dec3bb877912ca015424d8d1f094d00c6031896912ce00044bb8aeb12e60b0402f8753069a2ddc4b7800512ea00bc34b833f126a000c4b589470f6e1b2437f88ff11ea21c454f86ef04c624fc4ad801112ca2634243402f92ce00044bb83b907e625944c68763019a1022016c7b50f721b241dc83f3131a0f82002c06312ce000402f833f126a000c4b5896916ee25bc3a9834d12ee0b044a38aeb12e62e240028673005e1ed43dc86c90cf60ee46098795158a0c3c04083890ae606a412d820310ce1d1c2658a1318ce1154016402f800a018c4b3800100be0cfc49a800312d22ddc4b789770582251c57589730b6e00bc1fc8c1307e60fec4b28091158a05e4357895b140200c409c81bc8123018c4b3800312d611f41c2402f800a018c4b380011712017c19f8935000625ac4b489770582251c6eb867b0f2a2b1418783890ae606a4534825a800b018c4b380011712017c19f8935000625ac4b4897715d60b04002828500fa37bc16d87b9005e015424d85ab158a14cc25a840f0a4604741f7402f8ace157c01789d11bc633d41a5400580c6259c0008b8900be0cfc49a800312d625a45bb896f0e9e1d4c4bb8aeb12e60b044a38dd703ba0ccc3da8c1307f6259404880d109360ed42af8a41005e00c40bc826f13920012068cac909c2148a048c48509060244224849b081e16ac1f7405f92d2018c4b3800112ee0b044a38aeb12e6258c08a80d112ea2e245bb896f02c6259418383bb00b6017c42a8a0f03fe2244433895b0a361b243da820f1a8a07843ca420f8abe05e40f0c3890811058e4b4806312ce00044bb8aeb12e603444ba8b7712de0b045c48963128e045407981e10d92058a0f0c7b5190a) (ReplayFast.packedGroup 6 0x25bc3bc85f9019e03de06880f3028a0bfc10f822308663782079c03d03f208046f08033044604ca068c7470222200c4548c551cb5033e04084d11826324c24040cb807a11740d4878112b63ddc1cc886b17b62e945d1888103fa0ce401940c792d6000c49a407786b2258c1b1893518d6251c063854700ee124a063c363126a0d644b180e30e9631ac4a380a1018e25bc028874d069a25ac20e858309f6049c49f82d112ca1d8c18380cb057e0894196885110ae21744ff881f16c622c4612851518fe17dc3008fe3003a030421487c9140e16e42df862710220f3409e86b5030e0db2065c2ab04e209a423c847b0e320de419740c786c624d4028835912c60d3412380c712d2151c4b584fb01c603dc09387330eb61dec3bb8779127e259424d830709be04ac13882dd05360b3c25e84c105d2106420d82b5047d031e1b1824708ce031c249841c818f0d8c043c93506b208ea038c93500e20ab43a68f8908b202444b58969000e251c00180839f4a259c1ac896280e30d3449a8071128e0034247896680e30c441a6893500e2000c4b3835912c600147d2893480e3001401e896b0e9e0c442fc8fa508ba1d1c4b1806b12b601c43bb877909360ec40fd86bb076e1ec40e74071810e020c058849b074e0ec40fd80cb076e1edc36486e90c6601fc4708071110a1f7426140b1876a0f2c04c8c130f71020e37282770105021e38487b5076a3bba035c2e118d901464ba876f00a2184403580b112d60ab4761830f0726021a058c97500a201ac3b7834d0006259c0bf835912b6258c0ff80a1000a0c4401e81488143091c7c4845912d23e940e9406b92ea0d3400d8969000a151c4b5800312ce0d644b18043014101463b786f912de351c32e8a7300a22d3c035896b0006259c2098419075e1ee42b1871b070e12cc21f405b80b6251c1b28a0c80b71be44ba876f0162259c062896f1a8e19745398b4d00a22d3c0c582cd05da154c1a6835f12d60e24364896912c61d1c22e82250c72238c470887110b222c402d82a312ca16dc1d48fc71a6a24fa062c2470c22008402f85530a963fec4b4896b018a099c00382f6818b13ec21785f908ba1d1c12740b192ea1dbc10688331ee205fc1b1896912d639344ad8b4d05ee3f8427d896f00be0ebc0ff8119127d006e4ba876f0122251c01e801b12d6000c4b3817f12b607fc00c887f18c2116c0e9825f11aa229437b80a1927e0ebc06a409198d601860ed8966803725d43b7801b12ce018404885ab155d018612384930ede1e747888fa512c629c4655401b848e124c2fc803d0df225d43b7879d0352009c03080910b323c444f286890d720e244ad8fa50e8e117463681ff105e20c441b8ba3171e05145098a97110a21ac07082230c660a4c19c840700361fca048c1910935018e4a38027035225cc1aa804880c300044bb8ff90b560e2456286c30466256a009c61112ea119c37c801312ce00044bb8b8900be24d400181db12d6251c1568393070a04fc187874f06ce0a24230806109362b2425a86c30a660fbc4ad80b5032607fc5c8406185ce0cdc16a405f85da0082009c97500260bb4156893512d613ec217805f0ae60e441ed83970a2a24fc573849b114602fc5d58239140a2b64310895b06ba07fc4a3405f80260ab44b584fb05da24d44ba805f1ec62b64451835d140a251c1b78ca712b5017e05a80bf127e0ebc0e3816d0f2e1e6c2608ae68027100c308897500422f3c49a896300be0e14108896500c2004c02ac055128d01861c283ad16de1b0c573814280270d4c01e8307070a143430886f912b601bc251869b03fe24fc1c48c6d105e20c4507885b03be2a5c54f8c4902ba018414982971316188413c8013085204d45dd852b0a66046c27c80b50fe9017e3088021126a2f3c4ba896b00c602840bc87970f3625dc573805f0d86251c54a809112b502864ba896b0c22008449a8bcf075a256c02a8947152a024601e8fca80c718440108935085e25d42b9839107b60e5c49f8ae7093602fc5d582390a3a256c4518a0517160dbc16b8946808b008449a800500be251c01e800112ce2f3c54a896f12c61d1434b80630daa1b3404880a101622fec2e285c3008a32da058c697125e249c4958859153e22540ec86210e5a08040b48bea814325bc49a842f12d610b42148697007a1d1407180a10b86311426987071dea23fc42c821d175a0c2c13540a18eba1d145fd8f010161024603186d512de1a5c4b1875d0e8a000449a87a3018a02444018805101222a454f8a1f0fae34fc3c380a10ae6031c214842f12d6033629584f90a79031e4b789630f461d140ec872b0a79031610084332002235c41c8d5a81231e8c4b786970eba24d401e89630e8a0244214842f12d602c6071810f016a14bc29984f90ae63b3429e40918f46258c1ec86cd0daa25bc34b875d126a00f43a280e30222043c0c98cb7098a134c26483ef1a8229e40d787c50ae63774280814f0bfa06aa031c96f0d2e1d744b18745000224d4031880717462204468809081430c9401b84391775024669f803d0e8a038c08781111a0200f43a283d707b21f1426980371f4211cc6e8847506420d4447985351b05018e3ae891b11ee24a43c386fd0f4a15cc0e2405f8002259c02ac3610ea5008619f802080a7256c10a893e809f1d24029403189f6)) (q (ReplayFast.packedGroup 6 0x133c47f88f511ee1f6c41c8a1f110211d4214842f12d6006c0148975005a16642d583ed051a126a016c03d048e2b140bc83ad12b601d40ff8c6d04a20d3454a821b07d209141a4818f081d00a60018247007a005447f87db11ea287c0038973099e23dc4408475085225bc217896b00360b1463d845b11fa231c41c8697095224fc0d98029101a1e3c03387630ae6256c4b2808f185900a6001838905e2365c1a6874d12c6095414f80e304363e740878281016a3e3a00dc96f0006001c4b984cf0e6a1d6c3bd876f12ca25d434b8e990f0e05ac0c385731d0214c44b18a95016a2fda00ac03d000e25cc12384cf0006005447b888118f611d422d84290036009e1c1832e8037001c4b9801511ee220422e8c7a802b119c001800712e6118471d86c9001a3e94008c96306b22acc2328acb05b1003613682870051000e003897312ce000c0ed802712d6251c00682ad0a8e11844b4803d099e00444b7801b002a3a444ba88810ede02f2008c947002225ca00dc26d050e00a414086c904362a8471d40158352133c01e845d1d22120419e8887110216fc2dc887111ee29ec3c2825a801b0014003896703b6251c001896b01ea25cc3a7875306ce0034143801b002a1cd43bb877909362ce4253401588ba1d1c4b9801b000625ac01380b1005a00cc4ba802f002a25940ce831306fe0fcc0ee893f007e1ee436483950d3e16dc13f86ff09f22d1a019c47f061d00be22e8747007a000c4b5802700a200540c9819d034a065449f839508020fbc2db84c51d2221f444088a9142623dc22380690e0e140434e8a78802b117401e80d1174a10444358807174622040898e91002a134c019402d8712050c1bf89c4803700f4001896b004e133c0d4801b009223dc011c8811d21006e39a877b0ede1ddc3bc89c516723a5c032400d800a259c0ed8947000e25cc4b7800d0023018c3bd876f12ca347c4ba400d800e0014233896703b6000c3a7828912de03d43a9836712e625ac01380130f021a5c01782e7001a1d6c3bd8779138a126c4068bb3074e2484262887100460fba006c007000a119c4b381db00061d3c144897301ea1d4c1b3896f004e004c01782e70d2e251c4b5802d01621edc1db849b0d920a5409883a7078e1bfc1f788ff027221c4377893e800f001c5398021126a00342478060801b001c3a9800714e60084006896f00e20d340028935128e00f4188801b12ce0d9c035895b006a00442c380408023259c001896b0f02013c4b283f300221ee449f85b7018628b402388ca809f06a43b18d7114c61e2c2db89210f7221c41dc8d4a8083001c0028a7312de008449a803d001a01c4188801b12ce06a41a6803500b601ac4ad800312d61e042bb858b127e00444b289c500820144027401187e6004202dc45d019d013e0278a7880a3088c02e8d24809f06a401e86911e7e248448d87db11a204440798b20808306a401e8d2710d6201c0708110806b000c4b587810eb61dec3bb877912ca271424d849d117a02d47ae8805100e287c435878b1e7e34946938ed11fa9006e0038005062229cc0108086801b001c5398021126a1d4c1bd8051128d001e0038b4d12de00344b3803512d201044ba805b0ede283449a8f71128e006c0dd80a108de258a020c007001a259c17b8b4d12de00d44b485f90082013c49a806d12d61d4450682ad128e3e943a3845d12c63afc212841f030a119436486e90c6606cc46d893f153e287c131895b073e2f8c4b2406d801a259c0368c6b128d01b6286804f006a10744b48007001a259c17b845d0e8e2d344b7842f126a3e947168963054611bc2db82610375013e0038b4d006a25a417b896f0a960bb44b58583085e13ec3a3845d1c321454506889d1146251c5098883049632ca020c007169a00d44b4800d12ce0bdc4b783e907c6258c4b28763060e01b449a81d5009e0102036c00d12ce0fa44b1803512d2001c17b8a0d02e100d60038204801b001c17b8007006a25a40068041941a251a01ac547035a031a006c007169a25bc201845d001a24d40018fa512d6258c156801b0146009c0d4803d08ba17e407b80cb0f023e944b1803d08ba17e43a387370eb61dec3bb877912ca271424d8491033200d4509863319661b2410d8c2f1edd00d643389151a4a349c79f8a78801b001c5a6896f00b6152c17680c50f0225ac3ad877b138a1442003c34d0e9a01dc4b3800d126a04bc02d85530a963fec092812106be0bb44a3896912d6001c4b1858309f61d24112845d006a1c84217842b086225944b780e50ef620bc43388bf008211b42ef88ad034616dc49f8fc70f723a1c1fb8afb12b600fc171806d0d6a30ea020c22504a9003603b89670e9a0d3407a8091000600341b3896b00a20ab42a38493035225a422e803d0202026c36480a30082044472d8802814700f40d48339019e221c3bd8871131a35a2020c96703520034048800312d6124c22e803d0202026c37286c901961d1c08c811b0b6e010438d84c508e621f44408a13118618cc31c80a30bfe1152020c96705c60fec3dc8fdf0ef61de44c6849b174a0104100896e823700f422e802b0fb620e47ae801504ad026e389809b098a304c68a8480823300f43a3845d0232180431988e3107200ca08cc7471bc200cc11184b68203032c01e845d03521aec35a86a90936) (ReplayFast.packedGroup 6 0x22a45098dc30545007622e84fb1f5e3ea200dc003126a20cc4b58363000e25cc4b7802100be154c4b480f1085e133c27d89750ede03b40db835d128e003428a88a3140a0dbc4ad83ad1b322b7a006c5730b0a11a43cb4003801a00142338003000e25cc00e896b179e1d4c4b1834d06c2038c3a58947007a3e944ee896f003e1a5c0178039072a071c1f78401098a0ed40128a1f007e00d4209801b109e00b201fc777048612c424d40399f4a00f43a580e3127e00e40878111016a053c0a9803f05ce00d43bc88bd093500fe1dc83e30036259442883070ec6182201ac2c505ce1ee401a83b7076a01fc1e3849a80731a5c7d2803d0e96038c40188051012283c4548a9f143e220c00d803908ea10a412187b9006a16dc1de80cc807324fc34b8781098a134c26480350eb61dec1218965085205ac06f8b651aa61e342bf8a78806b0b9c16287b903760ed41f783a7093500be4b7803d099e008c017893f033e3724254402f899e25bc34b8467004a287c017802d0b363e743bb828d07d900be26788031012283c441889508ea1bf421486c90486006c3db402d821e044405a819301510096428880510fe006c087847505ce02d42148f9d0a65008e267869707123e7c6d181f100ce23d200fc00d0006001400e8bcf12c61d4c1b089471f4a27744b7803d0e96038c1a6896b08ce001c4b9897500261dbc1c9850f07da24fc146819f093604447fc85ab1006104c4e588a90f7213e467d401d801a0014001800712e613ec00e896301c6007c4ee896f085e00941a68361128e00f46da80bf127e008c4ba8013075e133c0bc857307cd008e07880290045009600687528047214400a401f803a258c006800500063e9402a401d801a2f3c001400d8006001c4b9800d055a3e244b58969003a258c1ac801f04ca0b642db83c9070e0edc1da82a3088a365c4558ab913fe287c4ad802312ea11fc5624023811624fc1d081e912c9007e001801d12c60fa41ac800d1f1225a4156896b000e25cc4b78013005222ac43f801f128e00f4630845d00461eec3dc87510e6e0a62011c003003a258c1ac80f5001a3e244b4800712e60ab44b5896f002600a443f83e91156007c4a3803d18c2117417782df085e11d426484d30d2e0f241db844505e208f455c807b12b60a2c1b781ff00e6122c46b88d5018202fc4b28847114a009467b401f9c6203ec628401d801a3e244b482ad12d6000c07a800712e60c74011896f002600a4428801d003e2a52014c42f09f627fc54f8b7d0a2a00940ec80c1017216346bd4023863a0d042468946803b00347c48969055a25ac001800712e600747d28ef7128e22ac1a08a9f051e25ba00ec003001a0c747c48969055a25ac22c800712e60d744a382fb12de0056217874b01c613ec01e8db5018202e405f893f038e004444e88a7114622a43ed8883140a14f4088847503b205d4269872d0e45004621784fb0a2a15cc2c6817d119a235445488850a7a11d42db84c50809003600a89690a8e25ac27d80111b2a00744b180e30e96003422d847913c622cc45588a90fb621644ff8a1f117e00a44a38a9500463f8c3ad877b0ede25944ba80df16ca2f2408687ee80530d74001402392c61d2c0718d9509f6000c0038973128e2a540448fe3127e006c3dc85b705ce009c4ba8309004625ba013c3af005e05e2011c01b04da189c344802312ea160c5e487871e0a31fc0608729032e1c8a011c3af1c4e158c23f400d92c636544b5896900060a7c013834104ca09b40068023152a0a041548295088207ac24d81ef13da010c225873f089a24fc2b087b90366104c0b340279b2a0a7c4b1896b0006001c4b9896f004e25d43b782b31756251c54a82c70d9200d44b28307005222cc0168c948053038c3ed88591fc600a201ac3e307460844017cff90ac6126a016c20b10a900a6183874b01c6037c5b2832d192a1fbc10d821d116622ac1408ef10fb62a7c2fb8e4f0c35009e3a580e31b2a13ec001800712e61a5c3a8834d06c2251c18481f71ca61dec42888ab12ca037c5b28cbb13c500766558002802300544b4854700060afc008866f056500463a3896b09f6000c07a8007128e0044364817b003a258c54a80e3044a010c49f802712ca1dec1f183a100f20df43dc856b081d009e183832d10a221544488c6712de198c01389750ede2ec200ec35907d20b643d8801d081e12641428def155a0d0c05780ee803b0fa403e818f04823592008c94712d613ec001800704ba259400e896f0022000c003897306a6038c183812b1bbe1d6c3b1895b01d225d200ec00304ba25944a3874709f603d4331875119560d344b180e3044a0c1c196885110ae22c400e80270b6e2c1c4ba4027943e27fc2c18763103e14543c385f712b1008e1a0802680370ee41f18f7306550056001800712e6133c23380f5002a251c1a0896f003600b44ba80290839006e001834112de0d742fc800712e6133c47988f71152284c4408e9108ba1d1c11580391f5201a431982c3085a3b2410b4015800e25cc267803d002a23dc011801a802b00544b7803d000e25cc00184cf005a25d43b78bab005225ac07f842f127e11d41d7887f0f2e27fc54f8a3e805b1a5c60440298f3a1dbc5d587010d920fb424a84990b323c4436383ad02f1006e00a896f007a001c4b982470006))) (q (q (ReplayFast.packedGroup 6 0xa94017896306ba251c1ac826512de1e44042858b00a5008e00189770002259c0028467054a00bc4b1835d128e0d64132896f01ea0f740bb8f29043206040118974805f000c4bb80fd01c636744b2800312ee001426786f90e8a0c74233800112ce118415280170b7a0d741ec8947005e00f44b780331006202440388a914aa220c461853d08ea39ec3938501085a069c11a4033800a000c4bb800112ce0d744a3803d099e051c088819f127e08bc4ba8dc70f2100be14381e6804f00f43a28147021e359c06080b914120c9c06c832c802b2594002850d000625dc3a2831d08ce00044b384fb08c2006c00e853d1dee16dc1ae82fb128e25bc01e842f1b6a02fc49f801512ea00961c88210802b000c4bb800112ce1434002846708c20d7418e82fb128e00f427d896f085e36d405f893f038e02e40608745002a00444b988a304ce220c18c8475098a10141ef839d0935007600189770002259c00d80050e8a0c7445988ab0fb627fc00e8975011624fc0e3815f128e00f4246810f12de030405c8010803b000c4bb800112ce001404e821107b60e4423f893f12de02fc5be401b800a000c4bb800112ce16f4081886512ea22cc45483a304221f6c45f85730112039c49f80d512e5001600189770002259c4b48005005e151c7c4893512d616f400d896f003a258c08180e310ca25d445987db10b200940448b11127e25941088baf013900967b28a94803b25a400d896f0cc6000c4bb80011956259a00dc02f000625dc0008967003625d400e876912ca00944b183590431009600189770002259c00d8975003a1da44b283a3000a25a42a3896b1f121d6c00687650ece13ec2de802f126a038c43288b3115622a43ed89ff117e33ac28a893f086a0354439897301fa005c12c8d40803b006c4ba800512d2151c4b584fb1f12000c4bb85bd1d4600bc49a800112ce00744b180e310ca22cc45588a914861f6c42c89ff117e24a4675893f075e03544b980fd002e34a46de82591fca0f646a086cd0fee29e466b81b5021210dc0f1401d800625dc000800512d2151c4b584fb1f1216f4751896706b232ac6ca86690bf225cc5238f851a15006e00289690a8e25ac01789351f12000c4bb800112ce1d740818d9f12c61a5c4b986691955001e21789ff153e32b4003400f807a10bc2b9858d0b1e24fc0e383ef098a11d443f89ff153e32b42508d5102f9001e25085148007000c49a802f000e25cc007801b0a960bb44b584fb003a25bc078842f12ea007c4a38aa312b61dbc26780250a2a3d3c45185b7112a1ed43648e3a804b15cc2c28c990f2d007e1b28b14803b08c4132835f06d1006e4ee8020801f000c49a802f0036259c0038973001e0084118833f128e258c08a8225003a007c4ba838f12ca1dec01385b708ba009441788f3007611743a482251bb60ee41e283c30f6e1fbc36486390e0a1bfc47084c90d1a22c40f98872804f1ee43da8fc705b61b240dc840d098a1c1406988f2803f00740078003126a008419f89630e9208c44a38225003604540038967005e119c00f896b004e16dc22e8ddb05460ee44578dd711221b2431c40278ede0cfc23387b90f6a3f1c16d86c903720a142068401092e1264302814d0ae613d44fc809506e6382427c802701ae04a4055850a804f1d2411283271dea214442a89ff112218e42358514803f1dbc631838508a600cc27a83b5013100760018935005e00743b7800f004208c44a3833f12c6089400d8115000e25cc013845d0049003e0038973000624d4017854b05da25ac267801d09f611743a3876f006a08c44a380271152284c00f82a317fa14fc0aa80690c0216dc2df87b90f6a0b6c36482851c763a541b588f511ee29e43e6857313fe220422b842b095e003c691403592d603b44b740278ede23cc0138b13181100be4b48553000900764ba801b12ce000c49a800712e600744b5854b143a20940108963022a251c308838f044a25943bd845d004a20bc43e88f3004e34cc7d48c090b0e15dc34682ae803b001c4b989750036259c001893501e225bc118801d128d009e26788bf11e6175c3408e3a804b1d245078a130c7218dc3648d430a9100764ba858312e6133c27d845d0e8e22b42db801d0f721ed416d86c9050a38ec74a8e430ce623cc47a87251426287c0aa8d2b1d9100763a384cf09f625d42c1845d115a16e42df877b0eee1de44b289c5093608a475c849d122a246c3468a13110221cc0aa8ff30fdd006e0018935000e25cc1b1883312d6006c1a0832904ca251c3a9896905da133c27d845d0e8e00743ad877b0ede25944ba8583115a16dc16c8963044a015c0b581bf05e10076001893506c6006c1328747065225a422e883312d613ec00389730ea60bb4267801d12ea160c45685b70f722b741f181c912ca0bc41c58228803b000c49a8363003609943a3832912d211743a982ed000e25cc1a08947106625ac075800d12b600742158431004a00bc01a828500fa0fac01387b9127e16dc2078e230aae02ea01ac72d0e8e117455987b70f6a0fb44b183b90b6e155c11281891c462f2c04f8330805f25cc3a3845d003e21f44798ff3005e2acc3da89630b6e08944d082a2805f1d1c22e84cf0d920a14380863305761a3c4708ec9005b22c41514025892e12640a6836b075e10fa00fc74708ba) (ReplayFast.packedGroup 6 0x221419c84710fee1fbc219842d11261f0c13d81f903c9007600d800508ce00244b9800312ee00044b38935003219ac4a38fa512c62f3c20e850d06b2117401e801312de17e43a088b3115622bc40a8839153e220c448833908e208ac3198433085a086c10f82c30dae24f44b2801d05e60bf459682e90e22256c60b8f5f02de06341318c6d0692012c3f78a790e6e25d40ab84210f861e4c49f8389027615cc0cf80b6803b000c4bb800112ce001400d8935001225cc00c866b128e3e944b1801312de22bc448822b043624f44b287690e8211742fc86330d920d64005803d110611cc2628a43125222ac54f88b30fb61c5c344801d02220924590401d832610941dc8cc0803700244b980190cd6251c00189770e82004c4b7800500be00842a5896b08ba3ff421d4019802625bc2fc8005000625dc3a0800912e600044b38019126a017c103896b0b7a117421784fb08762fbc4578ffd098a22444a3863305f2308a00cc00912e6000c4bb800112ce32ac4b18005002625bc07a80191f4a251c1b0848f05f204141568f0d12d6086c770810a803300244b9800312ee00044b38cab12c6004c4b785f9000a119c2de8fa501c60d5c4a383ff0d920d8417c821b0e323fa44de84168027000c4bb800912e600044b38c6b000625dc0008967001225cc009893506c62d32009c00312ee00044b3800912e6082454a80f5128e00640098963000a119c7d28461083a047c6ce8964803300240914013801225cc539800312ee00044b3800912e608244b1800505da0ab449a896b091a038c4a3810506ba3bdc006c8b3003a03e2004c00508ce000c4bb800112ce0034004835d002609944ee83590605004e002800312ee00044b3800d00120d744a3896f00be004c49a875d0d2e00f402282ad1d4625ac0188375085e00a42b9858d0af624fc455887f11ea071c23a84c509a610142db87ad01c2089a004c00d000a000c4bb8019126a00244b78013008a0ab44b588430052236a004c019126a001400189770002259c006800912d60ab45e789630eb205c2004c019126a001400189770da21d0400d89750eba00244a38ebd12c63bdc07188b3148609cc42c892902961e9c18f80148013000c4bb80230b8a001400c8935003625d4759845d0eba1b443a0800112ce00f47d2801f1d2a258c06b8359014e05dc0058429085610c44b284890c72236c46e80088047006c4ba800312ee1d740028d0b005a24b200dc019126a001400189770da21d04000896708ba13ec00d8947007a3e944b18359043225943b48023088e00ac08b8183115e0f5444188911d2211c431c82b100d2127c2698431043e002c3968a790fde1f0c778813b0149008e0028019126a006c4a38fa512c6000c4bb800112ce0d6410c8965007a117436887410b86171400f800b0c72236c4708891110a3a44238849f09a610a421888dd001224ac6714009803224d406e8bcb01ae000c4bb87690002259c1ac86d107720f4c1a28a7900461cec18b831503a21a24004821312b5008e53c8af31bc1002e06b821b043e088c1a38349062e0c5460b80090102002c6f0401f807a117436887411cb63034139887d115e088c74884711122127c269824c8037000c4bb800108a10066002800312ee1b443a0800112ce0034233836300be0bb40e68757179e19944b1845d128e089461a88e1116220cc4b582730546035c2db812d02b20162006c6f9000a119c0018977009a003400189770002259c00c893506c600141328a1b12de03c44b5400d800625dc0008967003224d41b18005099e119c4ba82a50b7a007c1328a1b128e25bc4b5842f154613ec4ad8f4f075a15cc644800c8033000c4bb8005099e00044b3802f127e006c00c894706c2008c4ba83af06ba0b941dc80ad0d121e5471e8ae6804700644a3800312ee006c3b4802f127e008c4b580f5000a119c00089670b0603c44b780270f0e287c011896b0b06000c4bb801b0ed200044b3800508ce03d4017893f0032251c078896f004e1e1c48a866511ea3a7c1368097060a258a013c6890d3e0bac4ad4019800625dc00d8769004625ac07e8005099e1be4233803d0032160c078896f004e116c18087410da22a1c0198475085610c401a88c111ea29fc74f8eaf1e4500d62c184cf0e821b4454385bb13fe287c63f87870d1a27dc10f80348067160c3b4887d10fe220452a8a1f11863474695878714fe3c8a013c58318f621fc4408a1f118600ca00cc02f127e000c4bb800112ce25d41d780191c4a25ba00cc005007a000c4bb801b0ed200bc49f802312d603f4267800112ce10bc551847512b621f4443887f042a283c42d8a550fb6006465689630296009c6b381f903da0c1c04686cd01b6328c2dd87c706e1006e011896b12ca000c4bb80fd006e006c4b14037800625dc0008967005e24fc1d0835902ee0f740c08f28806b160c3ae803d04aa20c441b8ba3143e231c019c8f71a561e1c2668e3a805f008c4b5800312ee03f400284cf00022de44f9894708a225ba011c00312ee03f400284cf08ce00044b3850d1d460a942de802f12c60d64132835d12de251c01e802312ca1da40198975006a24fc0cf85dd117e232c52a87db10723f943d481111bce0ee406b8349043600dc12981f91bc100d610a806e8067008c4b2800312ee00044b3800508ce)) (q (ReplayFast.packedGroup 4 0xab40b083190b7a038c005800f021e044405a8193033e24fc7ce80171b3a0ee44b283a10282108a007c1ff1006201440488a9153e1f5c23b853d18ee1cac28086930335002e0048973000625dc0008967000e099c655896305ee0d8c49a831101c60ab42de800506ba251c01e8745069a256c00581111006283c4548a55162239544b2832301920cb44ba82830d92041a005c95b001225cc0038311055a000c4bb800112ce0bdc1b1893504ce32ac4b1834d0326067c49f8dc10772005a003c00912e6001400189770002259c00c866b128e006c49a800b000e25ac1568bcf0475001e0048973003219ac4a3801312de003c0ff8006801f0014009896f085e006c49a800912e600643358947007a320a003c00912e6000c4bb800112ce256c179801b126a001400580190cd6251c009896f000e02fc007822112ca3e943b4809312c5003e00d8935000a00244b980190cd6251c00189770002020a003c00912e6000c4bb800112ce256c179801312de002c00280190cd6251c00d8935007a24fc6d1821501aa0a9c4b18a9512ea1d34112800f000e20c412a400b803624d4002800912e600643358947007a004c4b785f9000625dc3a0800112ce16f47d2845d12c60d6400e844717fa02cc397850301ae038400581770456259447188e10306) (q (ReplayFast.packedGroup 3 0xd8c49a803d04ce32ac4b1834d01c613ec6da80c1017202fc49f800d10ca170c0088769060e0f4400784ab03fe17dc6d182c901aa25d2008c00912e6001c188800312ee00044b382f706c60014233800b0a1a107449a834d002625bc1ae8947007a099c655896301c610bc27d8db5017e24fc0e380b901821d144b28015004a21444ba89ff0021003e27d80e30ed20c1c1e88b11095621446bd89ff153e129428a400d801225cc00189770002259c00382671956258c17b8363126a038c005834d0019002e002800312ee00044b3800912e6001c1ae894705ee0d8c49a803d04ce32ac4b18745069a0c44009896f12d6) (ReplayFast.packedGroup 0 0x2801312de002c217800312ee00044b3800912e6001c1ae894705ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570341 : (runProg 6 (evenMask 217) (s1570341,get4 s1570341 0) p1570341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h24 h26 h44 h52 h58 h60 h64 h90 h107 h122 h123 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570341 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3415,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z880,Z1604,(R u57 Z2503 57)⟩,⟨⟨Z334,Z3654,Z334,Z334⟩,(R Z1049 u5 5),Z1856,(R u101 Z2740 101)⟩,⟨⟨Z557,Z3833,Z557,Z557⟩,Z1231,(R u57 (R u43 Z2076 43) 57),(R (R Z2882 u24 24) u52 52)⟩,⟨⟨(R u71 Z736 71),Z4043,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1496,Z2340,Z3158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R Z1655 u128 128),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z398 1),Z3710,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1107,(R u37 Z1907 37),Z2770⟩,⟨⟨Z588,Z3879,Z588,Z588⟩,Z1352,Z2145,(R u57 Z2921 57)⟩,⟨⟨Z773,Z4105,Z773,Z773⟩,Z1529,Z2367,Z3230⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3525,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z966 u67 67),Z1750,Z2639⟩,⟨⟨Z455,Z3759,Z455,Z455⟩,(R u7 Z1146 7),(R u101 Z1941 101),Z2798⟩,⟨⟨Z628,Z3971,Z628,Z628⟩,Z1388,(R (R u43 Z2195 43) u44 44),(R u57 Z3010 57)⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,Z1557,Z2392,Z3318⟩⟩,⟨⟨⟨Z261,Z3599,Z261,Z261⟩,Z1004,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2686⟩,⟨⟨(R u43 Z500 43),Z3791,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1210,Z2050,(R Z2832 u39 39)⟩,⟨⟨Z684,Z4015,Z684,Z684⟩,(R u124 Z1438 124),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨(R u1 Z825 1),Z1582,Z2462,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3436,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z894,(R (R Z1628 u24 24) u64 64),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z341 7),Z3661,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,Z1866,Z2753⟩,⟨⟨Z567,Z3840,Z567,Z567⟩,(R u57 Z1250 57),(R u121 Z2109 121),Z2886⟩,⟨⟨(R u71 Z745 71),Z4048,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1500,Z2344,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,Z1712,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3716,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1113,(R u37 Z1912 37),Z2783⟩,⟨⟨Z594,Z3883,Z594,Z594⟩,Z1363,Z2156,(R u57 Z2925 57)⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1536,Z2371,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z181,Z3536,Z181,Z181⟩,Z972,Z1755,(R Z2645 u123 123)⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,(R u71 Z1158 71),Z2023,Z2806⟩,⟨⟨(R Z647 u69 69),Z3982,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1392 u123 123),Z2264,(R u57 Z3014 57)⟩,⟨⟨Z801,Z4158,Z801,Z801⟩,Z1562,Z2411,Z3323⟩⟩,⟨⟨⟨Z284,Z3615,Z284,Z284⟩,Z1017,Z1819,(R u124 Z2690 124)⟩,⟨⟨Z522,Z3805,Z522,Z522⟩,Z1217,Z2054,Z2841⟩,⟨⟨Z702,(R (R Z4022 u26 26) u90 90),Z702,Z702⟩,Z1447,(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨(R u65 Z843 65),Z1586,Z2479,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,Z906,(R (R Z1632 u24 24) u64 64),Z2541⟩,⟨⟨(R u71 Z365 71),Z3668,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,Z1870,Z2758⟩,⟨⟨(R Z571 u44 44),Z3866,(R Z571 u44 44),(R Z571 u44 44)⟩,(R Z1256 u26 26),Z2126,Z2898⟩,⟨⟨(R u71 Z751 71),Z4067,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1508,Z2351,Z3193⟩⟩,⟨⟨⟨Z155,Z3509,Z155,Z155⟩,Z947,Z1727,Z2594⟩,⟨⟨(R u65 Z431 65),Z3722,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u101 Z1932 101),Z2790⟩,⟨⟨Z599,Z3940,Z599,Z599⟩,Z1367,(R Z2168 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1546,Z2375,Z3251⟩⟩,⟨⟨⟨Z186,Z3574,Z186,Z186⟩,(R (R Z993 u24 24) u52 52),(R Z1759 u97 97),Z2676⟩,⟨⟨(R Z489 u90 90),Z3778,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1167 71),Z2029,Z2811⟩,⟨⟨Z663,Z3993,Z663,Z663⟩,Z1400,(R u124 Z2268 124),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z806,Z4164,Z806,Z806⟩,Z1566,(R (R Z2434 u103 103) u107 107),Z3328⟩⟩,⟨⟨⟨Z289,Z3619,Z289,Z289⟩,Z1022,(R (R Z1842 u44 44) u52 52),Z2696⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z3825,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,Z1222,(R Z2058 u103 103),(R Z2855 u103 103)⟩,⟨⟨(R u7 Z710 7),(R (R Z4029 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1473,Z2325,(R u121 Z3136 121)⟩,⟨(R u65 Z853 65),Z1591,(R Z2485 u128 128),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3477,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z916 u90 90),Z1643,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z369 71),Z3690,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,(R u101 Z1901 101),Z2765⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,(R u121 Z1279 121),(R (R Z2141 u44 44) u58 58),(R Z2910 u128 128)⟩,⟨⟨Z768,Z4074,Z768,Z768⟩,Z1515,Z2361,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z159,Z3515,Z159,Z159⟩,Z956,(R Z1734 u33 33),(R Z2619 u52 52)⟩,⟨⟨Z444,Z3746,Z444,Z444⟩,Z1128,(R u101 Z1937 101),Z2794⟩,⟨⟨Z612,Z3956,Z612,Z612⟩,Z1373,(R (R u43 Z2191 43) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z791,Z4148,Z791,Z791⟩,Z1553,(R u43 Z2383 43),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3579,(R Z190 u67 67),(R Z190 u67 67)⟩,Z998,(R Z1763 u97 97),(R u124 Z2681 124)⟩,⟨⟨Z494,Z3784,Z494,Z494⟩,(R u71 Z1174 71),(R Z2034 u39 39),Z2821⟩,⟨⟨Z675,Z3998,Z675,Z675⟩,(R u124 Z1427 124),(R u37 Z2278 37),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z810,Z1572,(R (R Z2458 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3644,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z1846,Z2722⟩,⟨⟨Z548,Z3829,Z548,Z548⟩,Z1226,Z2064,Z2859⟩,⟨⟨(R u7 Z720 7),Z4034,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1490,Z2333,(R u121 Z3143 121)⟩,⟨Z868,Z1597,(R u57 Z2490 57),Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z885 u26 26),Z1606,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z335 7),Z3656,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1051,Z1860,(R u101 Z2742 101)⟩,⟨⟨Z558,Z3835,Z558,Z558⟩,Z1233,(R u57 (R u43 Z2080 43) 57),(R (R Z2883 u24 24) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4044,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,Z2341,Z3167⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R Z1656 u128 128),Z2570⟩,⟨⟨(R u1 Z401 1),Z3712,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1108,(R u37 Z1908 37),Z2771⟩,⟨⟨Z589,Z3880,Z589,Z589⟩,Z1353,Z2148,(R u57 Z2922 57)⟩,⟨⟨Z774,Z4107,Z774,Z774⟩,Z1530,Z2368,Z3231⟩⟩,⟨⟨⟨Z178,Z3528,Z178,Z178⟩,(R Z968 u67 67),Z1751,(R Z2641 u123 123)⟩,⟨⟨(R Z465 u26 26),Z3760,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u7 Z1148 7),Z1957,Z2799⟩,⟨⟨Z631,Z3973,Z631,Z631⟩,(R Z1389 u123 123),Z2260,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z798,Z4154,Z798,Z798⟩,Z1558,(R u43 Z2394 43),Z3319⟩⟩,⟨⟨⟨Z264,Z3610,Z264,Z264⟩,Z1006,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u124 Z2687 124)⟩,⟨⟨(R u43 Z503 43),Z3792,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1212,Z2051,Z2833⟩,⟨⟨Z685,(R (R Z4017 u26 26) u90 90),Z685,Z685⟩,(R u124 Z1439 124),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨(R u1 Z827 1),Z1583,Z2463,Z3359⟩⟩⟩,⟨⟨⟨⟨Z35,Z3437,Z35,Z35⟩,Z897,(R Z1629 u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z343 7),Z3663,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),Z1867,Z2754⟩,⟨⟨(R Z568 u44 44),Z3841,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1251 57),(R (R Z2112 u97 97) u107 107),Z2888⟩,⟨⟨(R u71 Z746 71),Z4049,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1502,Z2345,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,(R Z943 u3 3),Z1723,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3718,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1115,(R u37 Z1913 37),Z2784⟩,⟨⟨Z595,Z3884,Z595,Z595⟩,Z1364,(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z778,Z4113,Z778,Z778⟩,Z1540,Z2372,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z182,Z3555,Z182,Z182⟩,Z973,Z1756,(R Z2646 u123 123)⟩,⟨⟨Z479,Z3764,Z479,Z479⟩,(R u71 Z1161 71),Z2025,Z2807⟩,⟨⟨(R Z651 u69 69),Z3987,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1393 u123 123),(R u124 Z2265 124),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z802,Z4160,Z802,Z802⟩,Z1563,Z2418,Z3324⟩⟩,⟨⟨⟨Z285,Z3616,Z285,Z285⟩,Z1018,Z1822,(R u124 Z2691 124)⟩,⟨⟨Z525,Z3820,Z525,Z525⟩,Z1219,Z2055,Z2843⟩,⟨⟨Z703,(R (R Z4025 u26 26) u90 90),Z703,Z703⟩,Z1469,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨(R u65 Z847 65),Z1588,(R Z2482 u128 128),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,Z909,Z1633,Z2548⟩,⟨⟨(R u71 Z366 71),Z3670,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1098 u24 24),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2760⟩,⟨⟨(R Z572 u44 44),Z3868,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u121 Z1274 121),Z2135,(R Z2906 u128 128)⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,Z1509,Z2356,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z156,Z3510,Z156,Z156⟩,Z948,Z1728,(R Z2615 u52 52)⟩,⟨⟨Z436,Z3724,Z436,Z436⟩,Z1123,(R u101 Z1933 101),Z2791⟩,⟨⟨Z602,Z3941,Z602,Z602⟩,Z1368,(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,(R Z1547 u90 90),Z2376,Z3257⟩⟩,⟨⟨⟨Z187,Z3575,Z187,Z187⟩,(R Z994 u52 52),(R Z1760 u97 97),Z2677⟩,⟨⟨(R Z490 u90 90),Z3780,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1169 71),Z2030,Z2813⟩,⟨⟨Z664,Z3994,Z664,Z664⟩,Z1402,(R u124 Z2269 124),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z807,Z4167,Z807,Z807⟩,Z1568,Z2435,Z3331⟩⟩,⟨⟨⟨Z290,Z3620,Z290,Z290⟩,Z1023,(R (R Z1843 u44 44) u52 52),Z2700⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z3826,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1223,(R Z2059 u103 103),(R Z2856 u103 103)⟩,⟨⟨(R u7 Z713 7),(R (R Z4030 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1474,Z2329,(R u121 Z3137 121)⟩,⟨Z859,Z1592,(R Z2486 u128 128),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3479,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,Z1649,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z370 71),Z3696,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1104,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2766⟩,⟨⟨Z581,Z3876,Z581,Z581⟩,(R u121 Z1280 121),(R Z2142 u58 58),(R Z2911 u128 128)⟩,⟨⟨Z769,Z4075,Z769,Z769⟩,Z1516,Z2362,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z160,Z3519,Z160,Z160⟩,Z958,(R Z1735 u33 33),Z2624⟩,⟨⟨Z447,Z3754,Z447,Z447⟩,Z1129,(R u101 Z1938 101),Z2795⟩,⟨⟨Z618,Z3958,Z618,Z618⟩,Z1375,(R (R u43 Z2192 43) u44 44),(R u121 Z2943 121)⟩,⟨⟨Z794,Z4149,Z794,Z794⟩,Z1554,Z2385,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3589,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1000,Z1765,(R u124 Z2682 124)⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,(R u71 Z1175 71),(R Z2035 u39 39),Z2824⟩,⟨⟨Z678,(R (R Z3999 u26 26) u90 90),Z678,Z678⟩,Z1428,(R u37 Z2291 37),Z3105⟩,⟨Z811,Z1579,(R Z2459 u64 64),Z3339⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3645,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1041,Z1849,(R u101 Z2729 101)⟩,⟨⟨Z549,Z3830,Z549,Z549⟩,Z1227,(R u57 (R u43 Z2067 43) 57),Z2862⟩,⟨⟨(R u7 Z722 7),Z4035,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1493,Z2335,(R u121 Z3144 121)⟩,⟨Z871,Z1598,(R u57 Z2493 57),Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z889 u26 26),Z1609,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z338 7),Z3658,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1054,Z1863,(R u101 Z2745 101)⟩,⟨⟨Z560,Z3837,Z560,Z560⟩,Z1235,(R u121 Z2096 121),(R (R (R Z2884 u24 24) u52 52) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4045,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,Z2342,Z3178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R Z1657 u128 128),Z2580⟩,⟨⟨Z410,Z3713,Z410,Z410⟩,Z1109,(R u37 Z1910 37),Z2772⟩,⟨⟨Z591,Z3881,Z591,Z591⟩,Z1358,Z2152,(R u57 Z2923 57)⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1534,Z2369,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z179,Z3531,Z179,Z179⟩,(R Z969 u67 67),Z1752,(R Z2642 u123 123)⟩,⟨⟨Z467,Z3761,Z467,Z467⟩,(R u7 Z1149 7),Z2011,Z2800⟩,⟨⟨Z632,Z3978,Z632,Z632⟩,(R Z1390 u123 123),(R u124 Z2261 124),(R u57 Z3012 57)⟩,⟨⟨Z799,Z4156,Z799,Z799⟩,Z1559,(R u43 Z2401 43),Z3321⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3613,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1010,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u124 Z2688 124)⟩,⟨⟨(R u43 Z509 43),Z3801,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1213,Z2052,Z2834⟩,⟨⟨Z699,(R (R Z4018 u26 26) u90 90),Z699,Z699⟩,(R u124 Z1440 124),(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨Z833,Z1584,Z2468,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R (R Z1630 u24 24) u64 64),(R u121 Z2532 121)⟩,⟨⟨(R Z360 u24 24),Z3665,(R Z360 u24 24),(R Z360 u24 24)⟩,(R Z1073 u69 69),Z1868,Z2755⟩,⟨⟨(R Z569 u44 44),Z3854,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u57 Z1253 57),Z2117,Z2891⟩,⟨⟨(R u71 Z748 71),Z4050,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1503,Z2346,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,Z944,Z1724,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3719,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1117,(R u37 Z1915 37),Z2786⟩,⟨⟨Z597,Z3885,Z597,Z597⟩,Z1365,(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z780,Z4133,Z780,Z780⟩,Z1541,Z2373,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z184,Z3559,Z184,Z184⟩,(R Z991 u24 24),Z1757,Z2674⟩,⟨⟨Z484,Z3775,Z484,Z484⟩,(R u71 Z1163 71),Z2026,Z2808⟩,⟨⟨Z652,Z3990,Z652,Z652⟩,Z1394,(R u124 Z2266 124),(R u124 Z3098 124)⟩,⟨⟨Z803,Z4161,Z803,Z803⟩,Z1564,Z2424,Z3325⟩⟩,⟨⟨⟨Z287,Z3617,Z287,Z287⟩,Z1019,Z1831,Z2692⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,Z1220,Z2056,Z2850⟩,⟨⟨Z704,(R (R Z4027 u26 26) u90 90),Z704,Z704⟩,Z1470,(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨(R u65 Z849 65),Z1589,Z2483,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3458,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z911 u90 90),Z1637,Z2551⟩,⟨⟨(R u71 Z367 71),Z3672,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1100 u24 24),(R u101 Z1891 101),Z2762⟩,⟨⟨Z575,Z3873,Z575,Z575⟩,(R u121 Z1276 121),(R (R Z2138 u44 44) u58 58),(R Z2907 u128 128)⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,Z1510,Z2358,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z157,Z3512,Z157,Z157⟩,Z950,Z1729,(R Z2616 u52 52)⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,Z1126,(R u101 Z1934 101),Z2792⟩,⟨⟨Z605,(R (R Z3942 u26 26) u90 90),Z605,Z605⟩,Z1369,(R u43 Z2181 43),(R u121 Z2940 121)⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,(R Z1548 u90 90),Z2377,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3577,(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R Z995 u24 24) u52 52),(R Z1761 u97 97),(R u124 Z2678 124)⟩,⟨⟨(R Z492 u90 90),Z3782,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1171 71),Z2031,Z2815⟩,⟨⟨Z671,Z3995,Z671,Z671⟩,Z1411,(R Z2271 u107 107),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z808,Z1569,Z2437,Z3333⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,Z1025,(R (R Z1844 u44 44) u52 52),(R u37 Z2710 37)⟩,⟨⟨Z546,Z3827,Z546,Z546⟩,Z1224,(R Z2060 u103 103),(R Z2857 u103 103)⟩,⟨⟨(R u7 Z714 7),(R (R Z4032 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1487,Z2330,(R u121 Z3138 121)⟩,⟨Z864,Z1594,(R Z2487 u128 128),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3481,(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,Z1653,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z386,Z3707,Z386,Z386⟩,Z1105,Z1905,Z2767⟩,⟨⟨Z583,Z3877,Z583,Z583⟩,Z1341,(R (R Z2143 u44 44) u58 58),(R u57 Z2919 57)⟩,⟨⟨Z770,Z4077,Z770,Z770⟩,(R Z1525 u26 26),Z2365,Z3211⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,Z961,(R Z1737 u33 33),Z2627⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,(R u7 Z1143 7),(R u101 Z1939 101),Z2796⟩,⟨⟨(R Z621 u5 5),Z3959,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1378,(R (R u43 Z2193 43) u44 44),(R u121 Z2944 121)⟩,⟨⟨Z795,Z4151,Z795,Z795⟩,Z1555,(R u43 Z2388 43),(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z247,Z3591,Z247,Z247⟩,Z1001,(R u43 Z1773 43),(R u124 Z2684 124)⟩,⟨⟨(R u43 Z497 43),Z3787,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1177,Z2048,(R Z2829 u39 39)⟩,⟨⟨Z679,Z4000,Z679,Z679⟩,(R u124 Z1429 124),Z2299,(R u57 Z3106 57)⟩,⟨(R u1 Z814 1),Z1580,(R (R Z2460 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3652,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),Z1850,(R u101 Z2736 101)⟩,⟨⟨Z552,Z3831,Z552,Z552⟩,Z1228,(R u57 Z2070 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4038,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1494,Z2336,(R u121 Z3149 121)⟩,⟨Z876,Z1600,(R u57 Z2497 57),Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R Z1627 u24 24),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z339 7),Z3660,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,Z1865,Z2748⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R (R (R Z2885 u24 24) u52 52) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4046,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1499,Z2343,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R Z1658 u128 128),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3715,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1112,(R u37 Z1911 37),Z2781⟩,⟨⟨Z593,Z3882,Z593,Z593⟩,Z1362,Z2154,(R u57 Z2924 57)⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,Z1535,Z2370,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z180,Z3534,Z180,Z180⟩,Z970,Z1754,(R Z2644 u123 123)⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R Z1151 u24 24),Z2022,Z2802⟩,⟨⟨Z635,(R (R Z3981 u26 26) u90 90),Z635,Z635⟩,(R Z1391 u123 123),(R u124 Z2263 124),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z800,Z4157,Z800,Z800⟩,Z1560,(R Z2406 u39 39),Z3322⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3614,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1013,Z1818,Z2689⟩,⟨⟨(R u43 Z512 43),Z3803,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1215,Z2053,Z2837⟩,⟨⟨Z701,(R (R Z4019 u26 26) u90 90),Z701,Z701⟩,(R Z1441 u90 90),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨(R u65 Z840 65),Z1585,Z2474,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3445,(R u1 Z40 1),(R u1 Z40 1)⟩,Z903,(R (R Z1631 u24 24) u64 64),(R Z2537 u97 97)⟩,⟨⟨(R u71 Z362 71),Z3666,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),Z1869,Z2757⟩,⟨⟨(R Z570 u44 44),Z3861,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u57 Z1254 57),Z2124,Z2892⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1504,Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z153,Z3508,Z153,Z153⟩,Z945,Z1726,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z427 65),Z3721,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1120,Z1931,Z2788⟩,⟨⟨Z598,Z3886,Z598,Z598⟩,Z1366,(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z782,Z4134,Z782,Z782⟩,Z1542,Z2374,Z3237⟩⟩,⟨⟨⟨Z185,Z3572,Z185,Z185⟩,(R (R Z992 u24 24) u52 52),Z1758,(R u124 Z2675 124)⟩,⟨⟨(R Z487 u90 90),Z3776,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1165 71),Z2028,Z2810⟩,⟨⟨Z653,Z3992,Z653,Z653⟩,Z1399,Z2267,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z804,Z4163,Z804,Z804⟩,Z1565,(R (R Z2430 u103 103) u107 107),Z3327⟩⟩,⟨⟨⟨Z288,Z3618,Z288,Z288⟩,Z1021,(R (R Z1839 u44 44) u52 52),(R u124 Z2693 124)⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z3824,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1221,Z2057,(R Z2853 u103 103)⟩,⟨⟨Z705,(R (R Z4028 u26 26) u90 90),Z705,Z705⟩,Z1471,(R u101 Z2322 101),(R u121 Z3132 121)⟩,⟨(R u65 Z851 65),Z1590,(R Z2484 u128 128),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z912 u90 90),Z1638,Z2560⟩,⟨⟨(R u71 Z368 71),Z3689,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1102 u24 24),(R u101 Z1892 101),Z2764⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,(R u121 Z1277 121),(R (R Z2140 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨Z765,Z4073,Z765,Z765⟩,Z1514,Z2359,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z158,Z3514,Z158,Z158⟩,Z952,Z1732,(R Z2618 u52 52)⟩,⟨⟨Z441,Z3737,Z441,Z441⟩,Z1127,(R u101 Z1936 101),Z2793⟩,⟨⟨Z609,Z3945,Z609,Z609⟩,Z1372,(R u43 Z2188 43),(R u121 Z2941 121)⟩,⟨⟨Z790,Z4147,Z790,Z790⟩,(R Z1552 u90 90),Z2382,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3578,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z996 u24 24) u52 52),(R Z1762 u97 97),Z2679⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,(R u71 Z1172 71),(R Z2033 u39 39),Z2817⟩,⟨⟨Z674,Z3997,Z674,Z674⟩,Z1425,Z2276,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z809,Z1571,(R (R Z2456 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3635,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,Z1845,(R u37 Z2716 37)⟩,⟨⟨Z547,Z3828,Z547,Z547⟩,Z1225,(R Z2061 u103 103),(R Z2858 u103 103)⟩,⟨⟨(R u7 Z719 7),(R (R Z4033 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1489,Z2332,(R u121 Z3142 121)⟩,⟨Z865,Z1595,Z2488,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3486,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R Z1654 u128 128),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3708,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1106,(R u37 Z1906 37),Z2768⟩,⟨⟨Z586,Z3878,Z586,Z586⟩,Z1346,Z2144,(R u57 Z2920 57)⟩,⟨⟨Z771,Z4078,Z771,Z771⟩,Z1528,Z2366,Z3225⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3524,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z964 u67 67),Z1749,Z2633⟩,⟨⟨Z453,Z3758,Z453,Z453⟩,(R u7 Z1145 7),(R u101 Z1940 101),Z2797⟩,⟨⟨Z626,(R (R Z3962 u26 26) u90 90),Z626,Z626⟩,Z1384,(R (R u43 Z2194 43) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z796,Z4152,Z796,Z796⟩,Z1556,(R u43 Z2389 43),Z3317⟩⟩,⟨⟨⟨Z258,Z3596,Z258,Z258⟩,Z1003,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2685⟩,⟨⟨Z499,Z3789,Z499,Z499⟩,Z1209,Z2049,(R Z2830 u39 39)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,(R u124 Z1430 124),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨(R u1 Z819 1),Z1581,(R (R Z2461 u44 44) u64 64),Z3351⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3653,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1046 u5 5),Z1853,(R u101 Z2738 101)⟩,⟨⟨Z554,Z3832,Z554,Z554⟩,Z1230,(R u57 Z2074 57),(R (R (R Z2881 u24 24) u52 52) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4041,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1495,Z2339,(R u121 Z3150 121)⟩,⟨Z877,Z1603,(R u57 Z2499 57),Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570341 ok1570341)
