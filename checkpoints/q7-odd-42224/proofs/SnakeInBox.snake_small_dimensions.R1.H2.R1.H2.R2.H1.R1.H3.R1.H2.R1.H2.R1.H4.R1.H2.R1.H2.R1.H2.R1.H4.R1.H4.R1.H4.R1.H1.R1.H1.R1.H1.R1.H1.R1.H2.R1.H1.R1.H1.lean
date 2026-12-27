import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2480235 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 15906513101) (lf 1080992018976014504)) (node (lf 46732801187861) (lf 132503030800529) (lf 119311441748167) (lf 132507192107241)) (node (lf 7969822190145161576584) (lf 833265998702641304) (lf 139103053717661) (lf 2072796)) (node (lf 106113677893785) (lf 869299194036617376) (lf 486445941139210276) (lf 1835104))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 15772115115) (lf 114912724066449) (lf 68727060930661)) (node (lf 99516339626117) (lf 6863008549520194945170) (lf 119311441666201) (lf 1007699)) (node (lf 981886983952621714) (lf 855786745484361882) (lf 123710025162911) (lf 3187075)) (node (lf 15235080355) (lf 125908377215173) (lf 135805324288167) (lf 125354526933016))) (node (node (node (lf 10537279629) (lf 139651399532616) (lf 10537279629) (lf 10537279629)) (lf 129754184630412) (lf 14698586323) (lf 139104127590605)) (node (lf 118209782210711) (lf 64875347238962) (lf 14967070931) (lf 974935)) (node (lf 121506572181645) (lf 69823350956087) (lf 123710025212065) (lf 3244349)) (node (lf 15369314469) (lf 57179973951556) (lf 7047274597) (lf 138548935098396))) (node (node (node (lf 11879587985) (lf 131956428636256) (lf 11879587985) (lf 11879587985)) (lf 167133284016168) (lf 121510330785989) (lf 131407411994799)) (node (lf 119307817394327) (lf 9076653869361651925142) (lf 105180088500219139439820828) (lf 8389615723)) (node (lf 14966841503) (lf 140200551833775) (lf 7181492323) (lf 3309933)) (node (lf 127005875298467) (lf 8560226109437932765320) (lf 7584161833) (lf 102266661453876)))) (node (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123428) (lf 13758931085) (lf 4501501009324950700074)) (node (lf 86321931657363) (lf 3691421747) (lf 122609976533143) (lf 132507191877809)) (node (lf 102815008792731) (lf 34638710399027) (lf 9298167940976811344028) (lf 572024230805094494)) (node (lf 123708011454621) (lf 869299194036617376) (lf 1062977070778040484) (lf 2064508))) (node (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 11879669925) (lf 132506252353737) (lf 132507057873125)) (node (lf 6641530511650192507012) (lf 32988906012708) (lf 123709622395033) (lf 679987)) (node (lf 51131384602653) (lf 33539064504349) (lf 1008928926708973726) (lf 3277077)) (node (lf 55528894308389) (lf 117111747289221) (lf 127008828350631) (lf 92369446043676))) (node (node (node (lf 13758603405) (lf 126458065109076) (lf 13758603405) (lf 13758603405)) (lf 11879702695) (lf 14698569875) (lf 9298240007368016167116)) (node (lf 963870386419859607) (lf 105015777091763) (lf 1810525) (lf 8523800631)) (node (lf 990879889489084556) (lf 106115691405471) (lf 123709890961569) (lf 3178821)) (node (lf 12148056197) (lf 119310502125765) (lf 62129454243913) (lf 102265856147496))) (node (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 119311307415701) (lf 1080995317913796782)) (node (lf 101715631349909) (lf 106115288719541) (lf 123709890977949) (lf 8523833435)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 15772475619) (lf 3187075)) (node (lf 1035927981128999074) (lf 181426532859980) (lf 128108608659657) (lf 117659824472116)))) (node (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 16040943843)) (node (lf 117108525670547) (lf 12550840499) (lf 9076770979996205891734) (lf 1085498367919390896)) (node (lf 120409073885339) (lf 4501284810151336165402) (lf 69825498701915) (lf 572022031244836926)) (node (lf 123708011454609) (lf 55530505183301) (lf 1062977070777794724) (lf 98966247473176))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 15906201765) (lf 1008921229187940496) (lf 15906726117)) (node (lf 87421443301523) (lf 101716973740197) (lf 1008925627771322520) (lf 2023603)) (node (lf 88521223397525) (lf 68723839311925) (lf 53332690051105) (lf 3227941)) (node (lf 11342749859) (lf 954875284611965060) (lf 9076870068535266394310) (lf 105563585773596))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 46734814781461) (lf 1648379043718709350)) (node (lf 204820) (lf 105015642841255) (lf 68725718605853) (lf 17114783975)) (node (lf 10805829783) (lf 140200686117047) (lf 8302034753247350751392) (lf 3244363)) (node (lf 8412526037914533249156) (lf 119310502125705) (lf 57731273269289) (lf 117659019165736))) (node (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 12953460905) (lf 972894631594852500) (lf 1974385)) (node (lf 101715631349897) (lf 106115288719513) (lf 123709890928845) (lf 68726792364093)) (node (lf 1297089473536073756) (lf 35738221944865) (lf 1876069) (lf 1376296)) (node (lf 3221561380) (lf 15705260236) (lf 128108608430249) (lf 131953475846196)))) (node (node (node (node (lf 13221666949) (lf 126456320278586) (lf 13221666949) (lf 13221666949)) (lf 11745452195) (lf 1513271052884082760) (lf 1941613)) (node (lf 117108525703317) (lf 12282388643) (lf 119311441764553) (lf 974947)) (node (lf 120409073868947) (lf 104466155454634) (lf 1576329145255452762) (lf 140204243140798)) (node (lf 11476967587) (lf 1459221259950293061) (lf 64878166204514) (lf 109961363914776))) (node (node (node (lf 900812294652502148) (lf 125357748158536) (lf 900812294652502148) (lf 900812294652502148)) (lf 15906152589) (lf 5839167571) (lf 16175177957)) (node (lf 118208171548823) (lf 828761849185206420) (lf 4501428942933745877018) (lf 135255098540210)) (node (lf 121506572230805) (lf 11658900736126696767516) (lf 53332622934048) (lf 3211569)) (node (lf 15369281699) (lf 14362935495) (lf 9076870068535266164902) (lf 123155772080156))) (node (node (node (lf 14026940557) (lf 138552827412566) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 46734747664404) (lf 140203907735783)) (node (lf 84122774184073) (lf 135802505322647) (lf 68725987057693) (lf 16577781943)) (node (lf 12819095707) (lf 105015911309471) (lf 1013430876934635680) (lf 3178833)) (node (lf 100617059377319) (lf 128107668906181) (lf 7047258185) (lf 131952670539816))) (node (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 16174817457) (lf 64877494984786) (lf 508967238281003088)) (node (lf 6789122479188201341064) (lf 101716973658265) (lf 123709890863261) (lf 563017030879117372)) (node (lf 106113677910169) (lf 35738154827808) (lf 59930162274341) (lf 1572928)) (node (lf 57177826205732) (lf 7315497029) (lf 132506789159081) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 14027432077) (lf 1925227)) (node (lf 1243022086335823893) (lf 132504104607889) (lf 122610110881943) (lf 132507192107217)) (node (lf 7969822190145161560200) (lf 864792845495894168) (lf 139103053652125) (lf 16980476124)) (node (lf 123705863938201) (lf 106115624272048) (lf 125909316706469) (lf 1867876))) (node (node (node (lf 110510650499205) (lf 116561118134336) (lf 110510650499205) (lf 110510650499205)) (lf 129204361715875) (lf 132506252353741) (lf 68727060930637)) (node (lf 117108525670533) (lf 1482805) (lf 123709622493385) (lf 1007667)) (node (lf 1286173) (lf 35738222026805) (lf 140202833862815) (lf 3285391)) (node (lf 15235113123) (lf 117111478853765) (lf 128108608413863) (lf 131951596797976))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 129753781928076) (lf 14295916691) (lf 16980484325)) (node (lf 819742003801809042) (lf 64875347238962) (lf 14967070875) (lf 974903)) (node (lf 720662262378037388) (lf 69823216705591) (lf 123710025179345) (lf 3277117)) (node (lf 99517145063557) (lf 6979919940) (lf 57731273498697) (lf 139648446742556))) (node (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (lf 167133284139057) (lf 117112149942421) (lf 140203773485231)) (node (lf 119307280507017) (lf 9076626847213796245654) (lf 105181121531399715726917660) (lf 8389615707)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 15504023779) (lf 3211631)) (node (lf 127005875364007) (lf 8560262138234951729288) (lf 62129453998121) (lf 105565196386356)))) (node (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 15906611405) (lf 16040960235)) (node (lf 99516071190675) (lf 3959857203) (lf 9076798002144061571270) (lf 1085498367919587536)) (node (lf 120407194837147) (lf 34638710399003) (lf 9298154428528259072156) (lf 572024230805094462)) (node (lf 106113677861009) (lf 106115221553312) (lf 8707908163813707907236) (lf 2080894))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 11879669901) (lf 123709085524113) (lf 139104396091627)) (node (lf 7822122132367603810436) (lf 32988906012692) (lf 1008925627905638600) (lf 549504032302579762)) (node (lf 51131384569877) (lf 68723570860085) (lf 1144037465621479582) (lf 3326229)) (node (lf 160532187643941) (lf 125907840311429) (lf 135805726941383) (lf 98966515908636))) (node (node (node (lf 918820095555379332) (lf 131955623329876) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 981902380739747986) (lf 1957999)) (node (lf 963870386419851410) (lf 101717107957911) (lf 53332555817045) (lf 7986798679)) (node (lf 990878240020267148) (lf 140200686117051) (lf 123709890896033) (lf 3227973)) (node (lf 15369412773) (lf 128106595147973) (lf 62129454243881) (lf 105564391079976))) (node (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 121510330671253) (lf 1144046262788374702)) (node (lf 101715094446217) (lf 101717107974313) (lf 139103053766869) (lf 8523833403)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 15504007331) (lf 3219847)) (node (lf 1035927981531660455) (lf 1794253) (lf 128108608659625) (lf 123157382692916)))) (node (node (node (node (lf 11074117765) (lf 117660227125306) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 1712209) (lf 16040943787)) (node (lf 117110136283283) (lf 12148170915) (lf 9076798002144061472918) (lf 1085498367650955440)) (node (lf 102815008776339) (lf 105015911211163) (lf 69825498701911) (lf 140203773386943)) (node (lf 7084274890716363292816) (lf 55531042054213) (lf 1892455) (lf 100065759117336))) (node (node (node (lf 756688309946753156) (lf 116561655005256) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906201741) (lf 1080978823225868432) (lf 16980484331)) (node (lf 100615582834835) (lf 101716973625493) (lf 1794139) (lf 1859795)) (node (lf 88521223397517) (lf 68723839311901) (lf 53332689952801) (lf 3309861)) (node (lf 99517145063587) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 109961632350236))) (node (node (node (lf 11678236816) (lf 125358687682646) (lf 11678236816) (lf 11678236816)) (lf 16040452267) (lf 51132995510293) (lf 132507192090855)) (node (lf 262169) (lf 100617327796375) (lf 68725987057749) (lf 17114783959)) (node (lf 12819112095) (lf 140200686117039) (lf 1013431976714764448) (lf 3260747)) (node (lf 96218610196643) (lf 128106595147913) (lf 7584161893) (lf 123156577386536))) (node (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (lf 11879653521) (lf 990909030104334484) (lf 62129856946257)) (node (lf 119307817394313) (lf 101717107875993) (lf 139103322218709) (lf 68727664902236)) (node (lf 88521357631641) (lf 35738289143856) (lf 59930162520133) (lf 1474612)) (node (lf 57177826205732) (lf 1679437) (lf 132506789388489) (lf 138550545711156)))) (node (node (node (node (lf 13221798021) (lf 131953878499386) (lf 13221798021) (lf 13221798021)) (lf 12550791339) (lf 1513271053890756684) (lf 62129722712165)) (node (lf 99516071190661) (lf 12282388627) (lf 119311441764505) (lf 974931)) (node (lf 837756402579759250) (lf 104466155454618) (lf 123710025195735) (lf 140203706269886)) (node (lf 15235063971) (lf 117111747322053) (lf 64878568865895) (lf 116558433779736))) (node (node (node (lf 17985798157) (lf 126457259802696) (lf 17985798157) (lf 17985798157)) (lf 96768433094796) (lf 6107603027) (lf 139104396091597)) (node (lf 118209782161559) (lf 99517749035156) (lf 14967087323) (lf 2023543)) (node (lf 121506572230797) (lf 1564735) (lf 53332622835744) (lf 3260721)) (node (lf 125906229436579) (lf 15436677319) (lf 9076870067985174806694) (lf 125354795368476))) (node (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 50583239688212) (lf 132507192058031)) (node (lf 101715094462613) (lf 135801968320663) (lf 68725718556749) (lf 16577650871)) (node (lf 14966579355) (lf 140200551866551) (lf 1859683) (lf 3277149)) (node (lf 127005338443943) (lf 128107668971721) (lf 7047258153) (lf 138549740404776))) (node (node (lf 29139004497941) (lf 16174686353) (lf 64877494984786) (lf 508967238281003056)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 139103322218653) (lf 68726725247036)) (node (lf 123705863954585) (lf 106115691389105) (lf 486445941139456068) (lf 1638472)) (node (lf 92919941079177) (lf 7315628109) (lf 1080992019110461608) (lf 109963377180726))))) (node (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 14832738501) (lf 7449976939)) (node (lf 1243039678521868309) (lf 8855301943827497287824) (lf 119311441649815) (lf 132507192107185)) (node (lf 1269787) (lf 864792845361676440) (lf 9298167940976811344076) (lf 16980476124)) (node (lf 106113677893777) (lf 106115624272032) (lf 130307766132933) (lf 1884262))) (node (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 129205167022243) (lf 123709085556881) (lf 68726792429645)) (node (lf 117110136348821) (lf 29140480991253) (lf 123709622493337) (lf 811091)) (node (lf 33537319477269) (lf 35738222026781) (lf 140202699612375) (lf 3260685)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 131407143526599) (lf 138548666662936))) (node (node (node (lf 10537246853) (lf 123159530176596) (lf 10537246853) (lf 10537246853)) (lf 129754184581260) (lf 14698602707) (lf 15906676941)) (node (lf 963857191877664914) (lf 7919296562) (lf 14698569883) (lf 8523800679)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 123710025179297) (lf 3326269)) (node (lf 125906229469349) (lf 6979977289) (lf 57731273498665) (lf 98967321215016))) (node (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 11879702697) (lf 121510599237829) (lf 140203773452463)) (node (lf 119309428007063) (lf 9076653869361651826838) (lf 123709890978005) (lf 8389615675)) (node (lf 1318945) (lf 7084410014100092207262) (lf 15772459235) (lf 3285391)) (node (lf 819750800968704162) (lf 8560262142083443769480) (lf 7047028777) (lf 109963242962996)))) (node (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 14832738445) (lf 15906726115)) (node (lf 117108257235091) (lf 3959873587) (lf 8191327264458147414166) (lf 1085498367919587504)) (node (lf 102814874558611) (lf 4501284810151336230954) (lf 9298167940976408625308) (lf 572024230804963390)) (node (lf 123705863905425) (lf 1613893) (lf 1044961022799544484) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 15906250923) (lf 132505178546321) (lf 16175177963)) (node (lf 7822230218758660702340) (lf 29140413874196) (lf 977398781112287384) (lf 2023651)) (node (lf 3394471143134332141588) (lf 68723570860061) (lf 1144036915530088606) (lf 3211553)) (node (lf 160535408869413) (lf 125908377182341) (lf 135805726941351) (lf 100066027552796))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 1744981) (lf 69826572574827)) (node (lf 1253401) (lf 105015777091751) (lf 68725987057755) (lf 7986798647)) (node (lf 990879889489035404) (lf 106115691372719) (lf 123709622460577) (lf 3162443)) (node (lf 15369281669) (lf 110514274869385) (lf 7047274569) (lf 109962437656616))) (node (node (node (lf 14161191059) (lf 139653278580836) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 990910679573217476) (lf 1144046262788341934)) (node (lf 119307280490633) (lf 101717107974297) (lf 121510733455517) (lf 2072701)) (node (lf 53330676293657) (lf 1581121) (lf 15772442787) (lf 1245208)) (node (lf 1035927981531652258) (lf 1925325) (lf 132506789404873) (lf 125356405981236)))) (node (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (lf 19998916651) (lf 62128917192781) (lf 15772442795)) (node (lf 86321931657349) (lf 12148170899) (lf 9076798001593970114710) (lf 1085497268139327664)) (node (lf 120407194820755) (lf 102816351084699) (lf 69825364451415) (lf 140204243271902)) (node (lf 8265006124671624773776) (lf 55531042086981) (lf 531485236149411938) (lf 102264782405656))) (node (node (node (lf 900803498022609028) (lf 117661166649416) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879620749) (lf 1080987069898653840) (lf 139104396091621)) (node (lf 118207768879251) (lf 101167217918116) (lf 6376104027) (lf 1859763)) (node (lf 121506840682651) (lf 68723570810909) (lf 53332555735073) (lf 3260715)) (node (lf 125905424130211) (lf 1026937276964839556) (lf 8781695141208057757862) (lf 116558702215196))) (node (node (node (lf 9731940489) (lf 126458199326806) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 50583239802948) (lf 140203907735787)) (node (lf 2147688468) (lf 105015642742935) (lf 53332555767837) (lf 17114783927)) (node (lf 14966595743) (lf 140200686117023) (lf 1013431976714698912) (lf 3293515)) (node (lf 100616656707747) (lf 119311039013061) (lf 62129454227529) (lf 125355600674856))) (node (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 990910679573102740) (lf 62129856946225)) (node (lf 119309428072601) (lf 106115288703145) (lf 123709890928797) (lf 68727664902204)) (node (lf 106113677910173) (lf 35738289143840) (lf 59930162520101) (lf 1490998)) (node (lf 6979657764) (lf 7315529805) (lf 132506789388457) (lf 139650057355316)))) (node (node (node (node (lf 7231862348606289805445) (lf 138550948364346) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550758563) (lf 123709085556937) (lf 68727060930667)) (node (lf 117108257235077) (lf 12550824099) (lf 123709622509769) (lf 974899)) (node (lf 981871590655615122) (lf 104466155389082) (lf 140202833862875) (lf 1148553160883421374)) (node (lf 11476983971) (lf 125907840344261) (lf 131407277777095) (lf 117657945423896))) (node (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (lf 129754184630436) (lf 6107619411) (lf 16980517101)) (node (lf 100615985488019) (lf 101167217803412) (lf 14832853203) (lf 1040503)) (node (lf 121506840682645) (lf 35738356244535) (lf 53332488618016) (lf 3326257)) (node (lf 12148088997) (lf 15436792007) (lf 1908841) (lf 126454307012636))) (node (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 121510599237843) (lf 140203907735727)) (node (lf 119307280507029) (lf 7010591510958326464662) (lf 68725718556701) (lf 1144050110474928310)) (node (lf 12819095703) (lf 140200551866543) (lf 6913040483) (lf 3211615)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 57731139051561) (lf 139649252048936))) (node (node (lf 46731190542357) (lf 106114751733905) (lf 7919558738) (lf 508967238012370992)) (node (lf 7969822190145161576596) (lf 864792845495992488) (lf 139103053717709) (lf 16980476124)) (node (lf 123708011454623) (lf 106115691389089) (lf 486445941139456036) (lf 1736788)) (node (lf 97318121824393) (lf 14027432133) (lf 1049465172316979368) (lf 116560447045686))))) (node (node (node (node (node (lf 10872832132) (lf 131953610063926) (lf 10872832132) (lf 10872832132)) (lf 6789194545579406164104) (lf 15906480325) (lf 7315742819)) (node (lf 1243039680132481045) (lf 1466419) (lf 122609976631495) (lf 132507192074449)) (node (lf 87421711769747) (lf 1531963) (lf 8265136760400524181660) (lf 2089087)) (node (lf 123705863938193) (lf 106115624206496) (lf 1062977070778040516) (lf 1966192))) (node (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 132505178579089) (lf 13429734148749317144652)) (node (lf 117110136283269) (lf 33538661720085) (lf 119311307448473) (lf 811059)) (node (lf 51129505521685) (lf 68723839311931) (lf 140202699579551) (lf 3227925)) (node (lf 1351717) (lf 125908377247941) (lf 131407143526567) (lf 139648178307096))) (node (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 11879702699) (lf 14430134419) (lf 16980484301)) (node (lf 963870386017198226) (lf 7919353911) (lf 999920078253867162) (lf 8523800663)) (node (lf 990879889489084564) (lf 106115691405487) (lf 123710025113761) (lf 3350935)) (node (lf 125905424130181) (lf 57179973951556) (lf 7584161895) (lf 100066832859176))) (node (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 121510599237781) (lf 1144046262788374758)) (node (lf 88520954912905) (lf 9076653868811560468630) (lf 139103322218715) (lf 8523833451)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 15369789603) (lf 3252619)) (node (lf 1035923583082487970) (lf 8560262142083443753096) (lf 132506789404901) (lf 116560312827956)))) (node (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 15906480269) (lf 15906726059)) (node (lf 99516339626131) (lf 12282405043) (lf 9076798002144061571222) (lf 8892402629997261095088)) (node (lf 120407060603027) (lf 4501284810151336230938) (lf 1826911) (lf 572024230268092478)) (node (lf 123708011454617) (lf 46734412161093) (lf 1062975421309026468) (lf 92369177608216))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 11476967565) (lf 132506252353681) (lf 139104127639781)) (node (lf 7822230220957683957892) (lf 32988905898004) (lf 1008925627905540248) (lf 2023635)) (node (lf 3394471143134332141580) (lf 35738221977629) (lf 1843297) (lf 3277089)) (node (lf 160535408967717) (lf 1026937276964864197) (lf 131407143297191) (lf 102265050841116))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 51132995624981) (lf 69826572574823)) (node (lf 2147688468) (lf 105015777091735) (lf 68725718605909) (lf 7986667575)) (node (lf 10805829787) (lf 106115691372703) (lf 1013431976714764496) (lf 3195211)) (node (lf 125906229436549) (lf 114912455614601) (lf 7047274537) (lf 116559507521576))) (node (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 990910679573217428) (lf 1144045712696983726)) (node (lf 119309428007061) (lf 106115288719529) (lf 139103053766813) (lf 68727732019261)) (node (lf 1297089471455658008) (lf 35738356162593) (lf 1053968771944571042) (lf 1277980)) (node (lf 1384489) (lf 1925339) (lf 132506789404841) (lf 126455917625396)))) (node (node (node (node (lf 11074183301) (lf 125356808634426) (lf 11074183301) (lf 11074183301)) (lf 19999309867) (lf 62128917192777) (lf 1071986469458690218)) (node (lf 99516339658901) (lf 12550856883) (lf 123709622509781) (lf 1007735)) (node (lf 120409073901723) (lf 855786745484361882) (lf 1576312652513886294) (lf 140204243271870)) (node (lf 11208532131) (lf 1459212463857270853) (lf 531485236149411938) (lf 105563317338136))) (node (node (node (lf 900812294115631236) (lf 123158724870216) (lf 900812294115631236) (lf 900812294115631236)) (lf 15906250917) (lf 1728595) (lf 132507057823949)) (node (lf 100615985504407) (lf 101167217918100) (lf 6241869907) (lf 1728691)) (node (lf 86322065875085) (lf 11658630518499585720348) (lf 53332622934096) (lf 3326251)) (node (lf 12148056227) (lf 127008023060679) (lf 9076843046387410583718) (lf 117658213859356))) (node (node (node (lf 10805715085) (lf 131955757547606) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 50583239802900) (lf 132507192090799)) (node (lf 88520954929301) (lf 135802505322663) (lf 68725987057741) (lf 16577781975)) (node (lf 10671579287) (lf 105015911309487) (lf 1013431976446263456) (lf 3342667)) (node (lf 127004935774371) (lf 114912455598217) (lf 62129454227497) (lf 126455112319016))) (node (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 1761367) (lf 62129722499121)) (node (lf 119309428007049) (lf 106115288703129) (lf 139103322218701) (lf 68727664771132)) (node (lf 123705863954589) (lf 35738289045536) (lf 59930430971941) (lf 1523770)) (node (lf 6979715113) (lf 6241755205) (lf 128108474212521) (lf 102266795671606)))) (node (node (node (node (lf 84122371432581) (lf 139650460008506) (lf 84122371432581) (lf 84122371432581)) (lf 15771984035) (lf 132505178579145) (lf 68726792478821)) (node (lf 117110136316053) (lf 12550824083) (lf 123709622509721) (lf 1007715)) (node (lf 981886983952629915) (lf 102816283967642) (lf 140202833862871) (lf 1148553160883421374)) (node (lf 12013854883) (lf 112713432342661) (lf 131407277777063) (lf 123155503644696))) (node (node (node (lf 9731940485) (lf 138551887888456) (lf 9731940485) (lf 9731940485)) (lf 1062946280492531852) (lf 14430150867) (lf 16175177933)) (node (lf 118209782145171) (lf 1499191) (lf 14832853147) (lf 974951)) (node (lf 121506840682637) (lf 69823350956091) (lf 123710025212113) (lf 3195197)) (node (lf 11342749829) (lf 1646665) (lf 62129454243941) (lf 131951865233436))) (node (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 62126769446953) (lf 119311307530389) (lf 140203773485287)) (node (lf 88520954929289) (lf 9076653869361651925158) (lf 68725718491165) (lf 8523849851)) (node (lf 14966579351) (lf 140200551866527) (lf 7181475939) (lf 3318163)) (node (lf 100617059360931) (lf 7969930299079227113608) (lf 7584161865) (lf 100067638165556))) (node (node (lf 46732801155093) (lf 132504104607913) (lf 7919616087) (lf 508966138500743216)) (node (lf 7969822186296669536392) (lf 864792845495992472) (lf 121510330736797) (lf 2072812)) (node (lf 88521223381137) (lf 106115288670369) (lf 468429893160960036) (lf 1753174)) (node (lf 101716168335497) (lf 14832771277) (lf 1080992019110232232) (lf 117659958689846))))))
set_option maxRecDepth 524288 in
private def p2480235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9454c4a9b8d86202a3a8c75107d12a660b38374952f15742bd4a9581761242549c3930baa1602548c16d019d2a3e2bf86a508b12a361c9845a951702ec1704a8982d20352543c38d08b52a1635f8872950702ec17982e09503069c1564a7f8bd6162253ec049029929ee03f845894f3037c1034a778166001a53ac1d505bd29ce1d3858e8ea71d6c391c3e90e461d4a538c049048929be127819d044d29b61d2858c94d71a7c2be4a698442090a533ca31038e299610685890b1a101c00783b094c7071c4ad48df82f6237a530c0bb05c603f4080800b11e9297e2f18a5d882e0f1252dc0bb05c529662b186d7076e17a42db4a578d9a0b02462c38307160d54462446388c60ec252ac5c503e5294e2e881f4946f13ac51b4a5180fe0aba527c297068a0c6a526c40b0c1e0fc2525c06b097e0472524c18b04fa291e17d8388948b0a4415a4a438c421bd2520c1c7041928fe0aa8a3d80c2014a51dc1cd0372001a51cc3a708d928de2208472946b158c1d085e90b1928ce1d383f09463071c1d6858c945f196436885b10e2a147c1dc471d8cb21b44349826f06aa148c38e4a2d873a0fc2515c5630c5e07042c44a298ca615a42d84a278a362896222848a944702dc0294a2182ca0dd250fc1a7055128761368052943718a42b28586943302742384a17804e0e8c1f1426f850609bc0294a15885a014a509c63b07e11da6030824d00a51d3637986a10dc61b8422a83e907321d343b487488e431c843a683e8942302ec1db8490941f0a2c19182a8941b15742be4a0b877a17c41dc4a098dbe1bd2503c60b0cd609641298318940b0edc4be86b30b6d280e0ad84c30a55280621c847a93ff05cc02949fd80fe0aac35484588e23082410582f30012015401a470f8e221a5c38749fb8dd60c324fcc69d0d461c324fbc65d04da1a4a4fac271139d27ce3648343058527c635186f693df149c02949ed8a42014a4f5c9db13d3270c02949db8436276a4f3c21b13a125d617a897493cb0e842c349e38db60b824f0c10d1269277e10e831693bb1d3c1f449db86ae0c624ecc35900a5275e36a82e093ab0d741af805293a7147c369871891eb0a6447a49d18212014a4e7c1b1040d273610e831e939702644e4c501087e11ba4e3c11107e1271614b89c382120d6418d4349868e0d224e0c5130e1926fe0a789bd86360c7c4ccc153133126ee132805293731b6c3f449b786b60b824dac1d906ae0b724d9c6b308dd26c615b82b5011e22324d7c9210f8126b61a9835500a526ae1078197042126a6269853c934f0d1417049a583aa0b8a4d1c1d900a5268619887a4933f087411e499d84ea0704108499b853e0a74003499984a2014a4cbc1b5041926562b18586932706dc15d49918396263e3218588931b1afc36087d7076e1f424c5c1b70569262631a8588930f06f413a8210930b101c20286fc9307077410649818cba014a4bfc6590e2d25f61db86d7092125ee003808d12f3110c23849778dca1bda2d7c5af0e3d25d613881bd042125ce1d0858c92e3075414c82e292df0a24156496d8aba17042bf496b86a21b5438b43498692014a4b4c1d912c325841a682e58d620b924b3c1d505320b724b2c24b12c7054c0294961869a0b724afc26b03b2083a4aec26b00a5256e0da800692b306cc15a495785260ad24aac63d0dfd254e220846e92a31acc2b3893708e1253e21c8458929b18e413c84290d29252e369848e92930edc2db4947852a251604582b6928709c40de82f5040d250632186fe927f129c04680fe927b0be417d87e2927710a41f249398852156249bc08d000d24d622180768e6b1d9439a49338fda17cc3f8493185ee0be43e5492f8bee0be40e2820c925b18bc477492b813e1ac415b49298ed61d3a493c2df05c605740624925871a11c2491c4f508dd248637f87010c66229248fc5010e012476279846e923710fc2484919852a024c15b49178126001a48ac295000d244e26a891182d614e2487c2b7057a0a5447d490d91f60ae2485c3410585242622186b8920f158c2f585b2920b0eb40034903852a2406149800691ff055c03780c291fb059c1bc48fb8376073c00348f9812623de053800691eb0a6c00348f3887e123a478c5010e0523be32083f091db13e427483f091d710fc24548e98c321bd2473c08d088611ba472c46f08da023400c800691c31634470858891c7137437b48e1880e0ec246fc18d00a523762e7883a91b70a3419e82c291b3029415d48d78d9a165c35382c491ab0a3416248d380be082a468c4c90de5233e0208244919b05e40c580529197136429c48c98082019a463c19d03d923160c2805291871a7c2cb48c182fa064402948bf8aba165a45ec289058122ee31c81cb0b1122e60d482a8916f0a2c15548b5848a09040cc8226916713c41f848b182da0dd2455c1c5115522be2178554915b0bd41c148ab8bea0a04108805f0d2922a62228494914f0a2415548a589d6228e27e83f09143139c27b83f0913f01340278364913b13cc37e489b8dca1bd244cc42f05021a4a44bc28d0585225627383f091270c4c1204891830e05dc029488f83120e1a446c1b31117070c00348898bde077410748878332001a442c6a70581220e27788818a060fc243fc3a108d921f643e88670b8e21a243ec5d30b8221ba43dc1b3000d) (ReplayFast.packedGroup 6 0x113428484c9054609e45d78bad17722ef61808382977718641224bb98dda11342848baf04f217e45dbc6ed089a14242648ae702822ed43ca87f700fe25bc22b845b034e1a841c686f30c3215e42c88816976b14245ba813502ea2ece029821b06390506264807902822b3422b81a70d4209145d8c6190de52ebe13c81850b492eb619d8349135a2eac54dc6bd15352eae5738ba5917a1fda2a4c0c7174a00b42a486ed089a2df45d4c279070d2e9e3618aee974b031c376844d16fa09e428485a50a920e1a5d0cae715de1fda4efc50916ea022409c8095000e266c4ef4b758a122e345d0840b0a09152606686ed089a0cec1a48549174a17b45ba4ba589922b9c3fb881914af0a2452b4549889a13245738548974720543fb86ef102d2e862848b8d0a0a10340a189e704812e3625f88c902862c86022899a919312fc18d46618d821b0c3ff4549935a1bb43308549069216ae40a881f0a26204a2d2c42d1191143602980410285031e264844d0dda10a42868279018e16ac0668b7d09522c843308557005a143c2d245ab84f213241518301171a2e7c0c48ba10b562cd25d0c33506560e0c1a487ae973f09e41c54b9b8c7e1a425c6c19107152c8613c842909921bb40668b7d095219842ab850f0976142c2d2cae7070e152619d8b270692207a285c067081a010428540c78dda113413c84290bf21a54349862d171a031c0188b2108521a4c2648549170612fc25d8557118209641298b35066a0cac18e8b9e8a9313242a48b35066a0cac1c38349173d031e376844d085209e415185f90d2a1a4c4a6862d171a16940008003037e2e0c1058211097a12fc25d825705f619bc46080530b5a169c2ab86b9093a0a84063834902c5169621485f90d2a102c2268b9b093a12a41da83e10b4a2c8647685ab810201fc3c645a58d2a186434984c917060ef425e85a50b561ae44cd8b3516420cac5cf4b9b876a0f9a5c6c40b009e01340c8802f0cde019c0208239007e142c1c3820b097a0dac2d685a713361ae2286cb9b051210a413c8b8f0dda113429787070a1a13245738b8d05562b3422b845b066a1a845cf86f3069615e444787ba971b10a413c8b8f01022e345cf834b070d2e7e47687ae973b17b432c8692973710a413c8b8f099223b45ccc7ad172f0cd45864b95835228325c9c165070d2e46091850a971f1954316869096bb12745ae4b8d8a82064446089ad0cba1c6a5c5c2891171143613c86390be61a544a6842d0a1221944d6850d02ea0e1a58ec43908a904ee022813b13360c7a377c6c305122c74377896f08b6115c2bc8b898d421bca58ec6fb168e15e415446ef854e114458e84550dde15cc35544518d4a11442bf4a61816a123a2c5c1c10ac6162a4f6c02b16e20e023d3c2e105be02dc4d146618d761af436086c3150a1e9c42d880b0bda2df42508b75076e02ec33082f114c2124c01681e313d92e1e21c8ad2970b076416f4b838d261a545c0c40b16ff182c1f84b7d8302063c2844b7b91ea0b8a5bcc33b16ef192c3854b7589421b5c1db8b730a0a2d7e25e84bb09152a1635e8a8495a7144c23d466189521b5c1db8a2716e60f9456983f10a7e10ac3308b5f09252dce20283ff07b92dc61a7834d00a52d76369851f0aae10ac5ae4b6f85120aa2517c5e70ac628ba5b6c6c310092dae27c83f091bb23742f285cd0fad2da620583f091bb23743e64b6789760fc24aec27d12b92d961b0836300a52d8e05d810096c309f41c54b5f8172014a5aec9ad0e312d6e32f83f096b30bec1c54b578caa0fc25aac08115592d4e04082aa96a317d45a7c629169b15942c44b4b95ce1f225a4cae70f292d1e37b8b458d4211525a1c43908f92d061f78504967f27c41544b3d8d860b12286c0530cba1a3434885f307fe10c2284c50d07d61422520c02914812cee34e82aa96731b7c37b4b378ac62c6259ac9f105552cce11083f0966306c410e823a965f08740d24b2d821a051a595c281165300bc1074b278dbe1c32592c04102fe05323a5c7670e952c8e19d82c096430cd437d4b1f83ba00c41074b1d89a62b5458dc6fb0de60a9c5354b198da219642d84b178da215ac35c4b15828e050c25e840d0a092c4e31d86fc92d30bbc4b44b118922124c222852a961f09c41c140e780b6002c0738034961b0204585cacb05552c262808b0788e611d421f84ae960b1b94581c4d90ded2c0617a82bc95ff0cc44184afd80f60aaa3abc75707d12bee03f82aa95f30a4415d4af78352175c0fc4af58c321bea579c6190e052bc6145832305552bbe14482c495db1abc23641ff85c207fc1734aeb887e12642374ae989d6131a4b1c2e305c209544b143d1891e0f4424a4ae7865625da572c4710d6e0aea571c32711352b8615c8adf8d6e11c256ec07f01a92b6e04a8ad98112001a56bc03107c52b56269845695a70edc51385b10ad20fc2568c6a108ad2b3e0d4896e916f0cac45b4a9787262a5a566c2ad15971aa422b4ac983aa249a367c6cf05852b1e0c28348958b09dc561c26700a52b063258690957f01e406a4abd80f20aaa55dc09f056d2ae605282b6956f0e341e14ab582b60482559c64714e12ac60ee82de955f05ac1bc4aad8872115a555c1c505ea0ad2554c1cb05752a9e204858e954b179c2c44aa380fa2a22550c4170a792a7e05f82e2953b)) (q (ReplayFast.packedGroup 6 0x2f8c076877697c70a2c372832b116e2f8603c8147020a0c3a5eec39307812e26372832b0de9224e2ed873b87261602189c4d3171103b61a48041164a0c4c0a48079011202540d388930c322f745ef8be101da01041898be300820c4c0d3873b055a201c3538a3b0bc215f44014be3834e25bc3e34be1834e25bc4004bdf89a62b325eecb31000d2596030896497a3159c0d24bc78d4e15f24f3c0bf05c10c5e14b8bb713ce2f74024822f07e2044418b49e797a22f1c4f34bdd829a052400b810d01592f6e28e87188b5f16bc1734bd98a1e1c325ebc57d17ab1a9c1564bd384e6014a5c4cb8915a9279e4f3814d029208ec088810d0c1e02b41f8800b0802019a5e8c23d048a0874022800713362f3e086831a8d13148c2aa86890e352f3613d826900a52f2e003899b1793087418c4bc7808a08cc4cd831893cf05244f3823a8b4b00b42d24bc5871a11523b1c21f03491d3e322863107e103b60208b25085e156407680668ca30fa4328874f0ed61d8a5e1c4a90852154239dc041164a0c4c03c81a712dd0c4e0a4831304751cbe39d87650e5d2b0e13e826b15851d360ba8052818f031c3a64bbd8db603041704b498816103412048ed866a2cd209ec1a70475031e063813d16922eec4764b5d81761232526c2a703f123b64768b5d0eed23b62648a4d15ce1ddc5db88ec949b1324573834509d213245b88041177a1e5403f8acd034e0914526823a977b06245bec2f107152d26063813d11da2ef409e8b7d049623b406384c9178609ec020882d16920a5c110835b063e20c40868ba10c3218841218a3b10512f0e06384c900a60d645a44bbf8062040a505ca0b0b652df609e88ed018e2df45decbbb176e20325ddc4c915cd2ede14b8bb584420c625bec13d018e13a42648b7d0c3229345d0883106b62d94406804105160cac50f823a97431b7c3794b7d89922e845a4cae7101904f60638779027a09dc13384c900a62dc45be817516920e125bec27713d70a5c4f54a718f1e06a43d0413d8ef21bb422680c7099204f45388b7d16930bc45a4807f166a0cac3bb4baf83c2001a5d5c65d0e2d2e961ff840b0d212e6603f8b3496fb0e040b28b7d15ce2b743ca4a71975e2dc2285c07f1599124e0d48868827b1bb42268345052e2324282840b09920a8c53881a7027a0e04177849300f22b32249c13d0a0a1034205824114e206641ff8bb5092607442858244972f18e42c8450b801a142a5c6c1a10283067c35c413b866a0cac3d740c78282031c2648b8d02762e9c3fd879300fe2cd419a832b0f5a1fdc5ae8baa82772e340a084c90f2e01fc5cb8b350f620cac476880d159a088422b81a702761a845d88242971b050406384c9171a2e9c3fd8bbf0dda11345be84c9174a2e625d6c08116692e965d28bab91da088409d8ba1047618643168631034e201c5498802974b099c13b805306922f125d0c8ed044204ec1204b8d8282031c2648821172e1ec4476818315ce2034110813b171a090c30c862d0c621bcc41688290d3e177c1c9857a971b069c56680790286043451d88290bb20e4c5bac45108a904f60c2813d1769277e32c868c8283132457381410eed142638f864b0cf105063bc86ed089a1424151814104e2277c5de830104ee099c561c05302ea0e124efc6ed089a2df413b82670a122b0c5e441418ef2277c376844d0a1205041518ac3176a06140208381171a050c1808505021a2cc42058a7116a706fc00349df8ef21bb4226850902822df456189df171a0104282814307fe0434285801f0816001c10e824095872ebc1a44493828609140868a3a827f18e40e08590818f1de4063813f09261a743618ac3135206243d644938992124c2648aef0f2623b403f8b3506561fdc5668b5316bb09dc13380530692042418e822111d92d4e1108457034e08f43508bb0827f1bb42268b7d027e2b0e3308b5d153504fe3a684c9174204fc133827715861bb42268b7d17912b0e264833b06922eaa09fc13f0dda11345be838693530cd45a9474d8992124e5cb876e891b123435784928ddf0cd459c45498dae0edc249413f89922b9c376844d027e0cec1a48ba4827f12a45be842b005a142c25d8556818f1de40638bad027d105603f8456827f1bb42268509177a15245ba817515861bb4226850916ea04f409f8165177a15241df8bbd09922b9c376844d176e2ed42de879510361fdc40a86ef00fe26a45668415034e2eec3a64b75977a0a8c5ba8ba384e20c041c247498e421d225bacbbd0a92132457386ed089a1424151838102820c045db8b750b7a17dc5d145498dda113428482a3030a09dc0208bc30a912ef62648baf06922f025d7c6ed089a1424027818504ee01040a08143097e14141f6840b112622d25d6c6ed089a1de45be8bad175e2ef41338bc697932f140294bc789922b9c376844d0a12014c3bb8bc582120c7410e822b15b6050a5dfcae70fed2ef6376844d0ef22eb45d78b7d0dda11344ef84c917812eb65d784c917592ebe376844d0a122df413b802d0082152603383ff0a0a12fc0a186ed089a050428440c7889a1bb415180c70a12152413c8baf177e2f0c13c82a3176e17e45de4bc3830a00bc1808380977f13245df8bac97832b9c3bb4bbf818e15245d786ed089a142413c82a3030a00bc5dcc30107152ebe06385490dda) (ReplayFast.packedGroup 6 0x33dc22a8cd1100a0e4c3fd86590bda09e434641718c4a187c26984cf06da1d54396817101a50fa6372832d11c506be30c861d0c42188c06883e900f201f40d7843b08aa0e34399876f0f06339467047338d861afc67b8cbf100620140e585630b1d0fa631186210c3a133c0d7c2a307d21ccc0d781f499a71af46688a2f8d861afc6698a9b1006201c4008805077e28ba65dccd119a61aac1468cd1100e1eb440588010ff62ea41a98cbb194933461748cbf071609e443b47378dca1bcc068807908a6334439b4ce38d4a166239bc6e50de6114c03c84d30dea0cb43b78783078633946698ce2842f32e437282171a121bda188c6550e29085e65c8d0b0ef21bc426d84cf09ba1b9468680d100f21dbc0a381050eae034c39b81f7042e0dbc1884d0d8c3e034403c8ced0f05342e65c86e50dea342619387789a0f09e40764d0589a62e82681c007008a0532680c6d90ad607842d94cff856a0af414a8293192133f664f877299f70cac3b94cf9864e0cac3f1476186861c2a313c62707d21d8225cc7570e7a098e13181f686171b9428884b906162c9a67bc6bd15361f0c672cce5029933d603c80d099e709e41c082e91917200c0e58c8b05260aea674c7c319d221b2678c7bf10d233a60a681cb008a33a2677c43b08a933b60e58c8299d71af419f870a99d3240c15d4ce580820ba45b88ce499cf1934385475387022ef456244e18ea613824ebc35113ad339615e82350701338e03c8ce199aa333266fc4db19bb188c3794cdb85d20a3c66cc1cb0569335e59e877499171eb40e58c8b029933561438aa899a71b0c3308a9b1002329c3fd4cd1990e15ec3538ccf8d3233361628774950f18643788a870b1d332e2b185e90b1133261a889d2998f111435c4cc588721b0423e4cc386762dc4386850f115d33061748c6d871631b41c24689870e1a241374cbf86a20ba41c24cbd8ace163a65dc5230a3a014c0208c2c99731c043c44cb78092104265ac045000d32ce3258616996301044d64caf867e097c1918372995b17840f94cab8c6a1bf2509c8ef142532a621185549427284c4344ca7893a2fea3a5c63d0e9528063608a00994b10a42aa4ca384ba0e1a650c041135a0e1a64fc28b15f5327636187de993706a41564bd783522f5a64cc28f05d20ad264bc28b06460c3a64ac32502d60dd23adc75b09c5324e0478c918142001a647c9f30ee932360b680d299170114644c007052a0aea643c28f05d20ada642c1a703e5320e15d82bd051e0c0a3a5c64310d10e663a583989903097c1bb475b88ae0fdc22c44e38e461d6c2714c7f98f2145a63ec25d03e531ee321870298f310ec25a845698ef31d43b944b98876132c28884b898eb01fc0684c7383920af2638c33f0e1931be19f8c5098db0d3c1374c6b86761c2a634c567000d319e32786c50e11186e30d855f0af9319633e85330e1d318e1ce85e90b0d3186028804d0509317e317870298bb0cec325871698b70e2c1c2834f158931661fe83f088331064390875898af1bac19f8c4698ab01a40034c5384aa079a628c6eb17d9313e1c9857e989b192c33d4c4b867e0dca624c38d0781311e36389c097db1b145f64c45811e001a621c6cd1883171461fc55d0b3130f62ee8393151d30ee31e87049873178c0fc4c378c8e30d631983f09867001c618c295011e0ada617c48f088a0fc25bec5dd16f930b60a68149011e0482615c6b3091530a62878538984f143c38c4c258da2197c2d8412d89b205ac0964c2390ba176c3e94c2182ae01bc0654c1f808208ea60ec65f0ad2185a4ddc2731375306e14b821d036207540d286ad05c60b7c05b835700a600ac139820698330d141788a470702099c56280b71831291e1388a4698330a5c16e82e10db20c6410e81e6982f0a7c60acbb507e1304e246848f0dae0eea608c5650d71303e0888a4e822f045c5274c0d8816101c2394baf975e2a12605c10906b20c72604c29706b60c62603c02100cd3016133827713b928ae358831a82270a7c49a40b1853e110c058811300ed27761a4805302120c723b5c29d063d1d9e35b84728ecb1ea40d487ba8b6b16d435685b882330464003475f8c5a0fc23a3c5eb1455118e00c84628e8b1d1c3a2473d8e8e1cf239bc7470e6d1cae3a3872a87d31d7c1f447258eca1c92398c7670e611c9e3b387268eab1dac4ee473f8ed61cfa1f4c75507d11e9e17987a6940b1b5c5024b2b8bf22caa2c5c5eb0b152ba62208ae8942f129c50b4a698c6629a2601c5c11419276e14b89da936b0a5c4da49938526264a4f9c28d13e526762fa899c92bf0bbc4af494d8be62532497c031125d0c5e1ad831693170a4c4c548c7849e231a525c1391495300632788be97ff20642e6880e97fb2b4437b4bfb8a3e154a076c0ed175b0cd426e8bac81db03b43b74bf18dae0edc2d84ad7876e2b5a18bc6d50e3d03b65fa87790546113406380ed062e2fc41c34bf980fe22da5f8c34d069e2dc40208149029a01ac05681210006005c1f78bf097ef01fc59d431797ea03b43bc80c7089a0a8c1a2831697eb2e9c3ba4bf38a2e24a61f489290eb92fc6113823a97df00841034b7d87260f0a076c77916fa03b25f6c64f0e152fae36c86b881db1de4076838697d3176c2f0886897cf087c11e4be58c96165a5f1c4d30de503b63bc80c70676))) (q (q (ReplayFast.packedGroup 6 0xd043864dd1829e28f22dcc6d70be20edc2dc4dcf89a62b546e486a1150e1cb26e6c25104aa0692663c6d3198d2a9e2078aa692af06ec4ab4dcb852a0bdc4a24939894624e2572c3a315c9372656886f29b8f1b8430f86f49b8b174c6b24dc388b21a942bd4dc1882e14da6dfc0b3127d36f605d86db0936246a6ddc4d91b730cd403d8b349b6f062c5b84db18da236c26b9c4d11ae536d635186f49b6713243824a238db2288a6d8c66506a61c5a6d7c32f161b1354586498385e6260a65dc3b7197536b604e80069b570bcc05b81009b530bcc4444da78206054407f4da588de368e03c82ae9b4300940034d9f83ba1b6417982de9b3b0b8c35b894a92ff1b444bf4d9b8d4e22e26ccc2a90d4e15fa4cac5e71329365e0d48580889f179c2274d958a062c4a3a6c1850e99364e13f82f50411364632985690b6511ee350847a942b2e746c68a149ac70d4436a83850706358c3b44b378bce2cda6b6cd6d0de933461db8cd09b1f147c38a4d8d8cb21b4438a81610e2d362e671847895972b2c1614d8984ea1a3228cc75d0a31361e1558d690ded36160d3858c9b071b3423e8d818d520b126bfc6a70b3135f629283f09af70a1c69e4d7986821b2445e4d778ac6159c0f64d75899a35ce37186f69ae31bdc37a83fb099a1d426b7c16501f135b634f857a9ad701ec1574d6980f2359e264846e9acb2f1c1544b958c422e526b1c1550e3135866a4857a97ab0e4c5ea4d5f84be2bda6aec1a7055d356e30e86e10de9356622180069aaf002c00b820c9aab08ec30782269aa7024405180069aa305a44654d4f887e21fa6a6c48f05c609540b08366980316fc3628c009a97132437b4d498d3e1bca6a3c1c9000d351635986ad1529350e04f8ae09a831a7c37b4d3f85321b640f082e69a7b069c15d4d3b882e14ea69cc32f06e9230e4618bec9a6f026c0034d358a1e14ea699c48d09222c4435b8161177934c60de82b49a5f324c15b4d1d9a3a161a696c43f08d934ae35285949a5315a435c4d27813a11c400780fe9a4b13ac2374d2387462862690c07b1511347e23d86a1188d347600d83b08cfb105c2f1867c9a3706145b04d1989de0fc268bc62b07e12f5603f8bd4926f027449b4ac985260bac5644d158c6a1bfa689c25f187134462b185b69a1f1adc23749898bea2622686c4a708e1342e3fb86e51011342619883270fc130ce1938c3299fb040407f817f015d2f2e5e78bca97930a745e44bcf853e2f3a50ec281143933ee0de8a44934f0a5c4d34bd583522f540d4857e99ef05440614cf388520f9a678c46d08de33b600c83b299d713c4211855899d3067c0f24ce589ca14742a94ce180f6335619482aa94470bc45b882df05c2078c5114cd3851e0bb41714cd18db602ec48d4b9b844a0692213c27b084e2e6a661c09f15f132fe1d08cb10b1932ee28f88ea99631acc2384c3386620ccc3f087af19fe07240db8c32994b1b1c289870899431b1c23d4c9f84ae0792645c3930bba31162bd86a508a92b4e26786f6945f01e456a46578f7a028432b4a2d99221eb24a7cc910f65253605f844712f923f604782ba8e3b097c47e468988721b1c569417182e21dda25cc6370c520fc2184c449052a1ae20b8c17119720c243be876d0bc21e1c37285e10b9e17942ed85bd145a31143c1894d0972327c37a87e50fde1fac30c84290d16155438e864b0a1e1c243fa44b98b7a1af43608a2f129e16f425c83510d11253619587e5129a1faa622c6e519f61cb2516ccf919f9253e43286bb0d7a1b04542884110b6158c214849d076e16c451383dd0ca628b2185c4dd16710c263be8cb902e20c2418548bb89a62ce2184c6e50bc2173c2f285db0b7a0c242de8279070e0e2c19d82e9117620e44338803129e1b0c6118429194a1c74349850f188a21b245dc1cb117618e411e85670aca0944113494f90ce200c3618be30c321a3432586590e1621b2184c86910de158c41e86e503960c242c686190c6219141c68be310c20fa46788079129e215c1f8849d0dae0edc5134c6b86761c6a185ccb9061605c2622c64b0e112f1641b83b710a11cde372872d89a61bda2b9cc8d0ef112e6428883710be0edc59b430b8bb617942e785e106161b942de83e90dee1bd426984cf09b6186418484b90e5a15cc313886d0c0a33aa396c1cb19da22ec5cb85630ace006432bcc450f7915ce2de883910ce308c21486590d1512e6414882b089f158c45d430990d220f4184886e86170c9c4148821105620b431c83098396332a10bc277119d05c60b88776835f195c34841718eda1df40b88cfd197233ec0b8c76d0efa32e410b87370c3206bc1f4817101a201e4227872d00f20fa4372830906162354645430b99e20afc66d8cd119e6330c42e43098dca0fa437b84b900f233c42b986270616334467488d5061115ce03c8cf107f211543548cc1199912e603c86050ae612e4399c6a919990c263d6830919e51cb634d8bc50e65113e03c86e509a6133c26d844f19a6189c2b9c6050c0e12e4355828d19aa200a25cc2e919a231ac1c24309996205320b8c3e901a21b9439b861900f205c4312861f0f0e1cb437b836d097210ec65084550ae60e4c3558cbb06122c9c2878781194a1dea650c6e508760c2c22a8cd10f1615cc355828d0f5a053413c8ca08e5b1a6c35e86c30d7e) (ReplayFast.packedGroup 6 0x3b4648f8ec3158a3b62761c33b1da20d6c7618ec98faa1f646fb87d69d873b0c7648ed310593b2676484c9029a01e47708edf1dc71fc44b788069dc31fbc4b788049dbf37546fb87ec9d873b0c3ed4ed18b7e3b5c7688edd9dba21a4506886e9dbb3b6c3f78dd510553b6e7018ede9db316fc48f83451d460d241c5830101322c942648c811da321d44358df710e13206379869f0dbe15f44364c1f8006317c10e8eb71d9a0a7446c8965183e08ec74c81a7158f2b1c0b2833b1db60d6c64087c50fb61f2c76887c699033b7464087f1105a201c768c33116dd320676c8edd19023b4276dc16506763b5c76e8edb10ee3b7e4188dd50fe93b764178c8110e93b6e76b87871c063b66640882a9daf1f543ed87d91bf21f5a76ac4f50aa13b4e4158ed18fc62e544144ec3905e21d412f8ec29d9f1f643ee8e030fad3b360dc874f04853b267648ecb1d9a1f6c12f88749d9b0cc437d4ecb8fe2097c3e24ec99d863b143f687c51d8f29543f74ec586620dca761c7db10d629544384ec1853a087418c831f02b23adc0018c5f179a3a62539c1b90c8a29ca75fc6df188d3ae675c83769d7b08743b54ebb89fe0fc275cc16d06e626843c84eb7843a000c62f829d009201041f8834913aa15b43b5815913d60da46e682590472185a60fc21d0006317c14e81b11662307c02483f10ada1dac6e6815900a53ad60018c5f0a023ace61b870291b306dc46c4eb18fe22fb43f745cb84963ac22dfc5bf1d66219c2e588689d6717142eb886e8b7f1f543ec85bf0fad3ac66028368827311b409c84708bc7178c3e687d50fb2175475745e39d623acc2eb85e310713ace43485dd10793ac67598eb10fe13ace75787ed1d630cc41574eaf8c42160261cc82d104230e43e54ead8746028c2384eab8dfe3aa620587009d4f1a5c37a4b4187da2d02752c291056d317e088899b139919ce37485110e1219cc29b48ef98be23bc3814ea386960c62750c34706393a7e27d87009d3b0eb43b34e9b8d2610043464e999cfa090274bc3931b853a56269845a9d2706ec15d4e91808a0912747c5db03e93a36088831a9d17061401e814c9d13147c530c44714c12cb6045818316593a1e3128e8589ae1bea741c2f105c13a0628f849f0aa539fe0db8d46965f0a742b581b1165d39f631f875e9cf7088431686530c2d39e608884c69cef1acc2c34d2b9962161a68fc4eb0df9284636d8a10923b10fc48e4b9b8ada2e6a363c6c71a3d31563658d2a886b071c21a494985de252260dc6b318a92b0e1778ac2972b172c5ca4ac9800a2b22533c2f3183529065208a6694231284508495f85de257a670c32d16092b4e3718ad297df0a2c670412d866604b25f3c63117cd2a5e1398bee85a71ac416945c38b862a5a703c5f71c0d363e3698d8e952b1b6c54a4aa58ac62a925cdc29d173523f614a88fc98c7158c6314baf975e2a6a4dfc04d137d2a7e36d8a9e9c7b1b6c71e49958c6a2652612c569184902c604680b097cf06e45f34e75829a051c022810d000d33ce2548cf29ce706740f34e7184be07ca737c4c908a939b62ae85c3189d39ae35688e09cd3026c0e182b89ccf369c0654e6580b600da731c221063d398602f80329cbf0e842384e5d8c661bfa72dc417078139661a483189caf134c1988b989cab0ff42194229807e000400d800d045208c418d8067082204d408e4e5382c2130429545c98b9234ae695847c9c1b1ab42c444358bee0e9470684350b2139460ee86d91a21393e13e8df09c9b0e4c22c4e47868a0a5c16f4bef837e2fba704c6db1bdd25262f886d903ba0edc4a485b704fa09ac723494983ba17c47048948948317dc5204e098d6a1ab40ee85f11c11392e45287029a3702440034ac39586346c5b84d118bd63442724c62f0dfd0b4e35b82d30929391e35a8bbc92bf257c0ec826b1c8e00341044e47809e00d44af4bbd96e22ef40294ddf9bbe00d41064e45852e07641ab82de98ab11b4237801918a9390e6f782e09c83140c3824ac395860e0a71fc0030016355c00c82110b1a09242b181ec9c7b111c05f84949c7704340a54e398b8630fa71bcdc71ae1347e2898d1e9c6b0b8c0ae82de9c6700641d84e318f4a1e4419887969c5f1b7c3844e2d86b61c5a715c38b07060d4c3a64e29801e081a713c44b0d71389614d80c49c4713a42634e218886223435b82b89c2328c41d68e110aca387e27f84ed07e13876238846f080a0eca70dc295011e0ae270cc16909b214f270bc209001a083a70ac2730042384e0df821094eb0a6453a4e119462028c707c6b308e5338e671847c9c1b00a41d283e09bdf01bc6f74e0b84fa2dc2704c2df041e00bc5b84e07805238160e38210886b100421a4e038dbe2fb2700c00712b30a4c4ac4dff89921c026fec3b707c537ee1c0825b0e9931461a18c50922f245c2374bab86a62eaa6fcc6211bef15742df857c9beb0a6c5b88053017a0b826f9c031042137c601782109bdf055c062491d892e24726f6cd27000d37ae14c81e105c537a607e800b0201168e2d183ba9bcf000c0f34de589ba2ab26f1c299000d2f562ee8bd49bc30c8c1ba41d1800200140e84ddf841201741064ddd810201ec3cd4bd384962f4a6edc335065e20ba6ecc6df16052a7e14d8a9e9baf0a4418d4dd586620b9612f837285bb0b9416e4dd38d7a)) (q (ReplayFast.packedGroup 6 0xa12243c097060512065d885cb0006317c10e8eb71d9a121c3b481a7035220a41988c8509011da614e821d0b962ec412684871d821da4493c33116de249c403476997621de22f1c0c71045121e7748770890308ec12e8372849b3ba42e5821d053a3ae42408ee5043a302c75c8bcd04ba000c62f8eb71d9a0a742b581e1034a069c1268cad10d10936240821d18163ae45e6829d0ad607840d281f30006317c75b8ecd034e30245d885cb049a212c416887706621b7c5f48d9b055e15fc22986f6849b172c0f9800318be087414e856b03c2069436c8eb9046e09346058bcd04ba30240028c4d0bc616ec1db8e26890308746058eb9179a000c62f8eb71d9a0a742b581e1034a06dc0d38c091dd2172c09187ed0fe21f143fa86210bae30e45e4424d843a302c75c8bcd053a15ac0f081a5046e09740f9800318be3adc76681b7034e1b646048bb11dd2172c37686011a0216dc12685e30ed20ee414283ed176e019435c833b090e12042ab8505029a01e45e98bdf1dc218846268ebc97bf211c5ef885c97a71fb45e987f09d730a7410e8c091dd2000c62f8eb71d9a090474c8eb90c02281c6804ebd8faa1f3c3ec8a930f993ae60018c5f043a0a742b581e11d6e3a6412086d918123ae41db8a070b753ae614e856b0db207cc0018c5f000a389a640c6d903c234fc06d82de97632ec41a28bc89763087475b81f30b963ba4602823b036e3ae41b68bb10f9e03b43e24bb19d7a2ec414e821d1d6e000c62f8ecd03e6172c602823b036e3ae40d382410c323a8c1b6830702463b8c3f687e70fea175c6408a09099e136c19b87430c361c8a771c96f01da1ff275ecbb10006317c10e8c051d6e08ec0db8e99034e3b8a5d8c29d043a3adc0018c5f1d9a172c7748c051d323af475c8bb09ddf1f3c06387c4976301e40a684c91762090275ecea30d3e1b7c43b886d0fba175c60f480b9d72000c62f821d180a3ba475b823b036e07cc766829d1d46172c37680051d7a053403c80ad18323bbc36f886d0fea1f74567880a9ddf3ae40f98003000a087475b8c05047606dc62f85cb0dda3af40a680ad183201e40d382410c320db47778be30fd703b43f54eef8fce25bc3fe4ec587261fea75ecb490a093ae63a68347179132ce6ea8c8586762f22626c5d70c42313430b492786320cec4934bd38fce188454987e480bb102c0a4403380ba00ca160c6a70d320b022f1c24d0cd5172e2e58ec10f0d172e0018c5f043a3adc2f18bd30bc2097464285ca97a7172c0d887708b97000c62f821d1d6e172c12145e38482172e61b878883e73ad43c4800318be087475b8ecd17a63ba43b8829d11b2172c74c8bc90ad607cc0d281a7048218645f4833b0b26178c3f8886918ca1c1c36f86bd19022c9c3858c1f1b2e12d42af83f70ca131963f8833b10ee302445e88068bc7000c62f821d1d6e3b345e98ee90ee20a7446c85cb1d322f242b581f3034a069c120861917d2048c2f187ed18721fd47518e710fc530e619d86bd18721f8c5d0825f06ee132433f8165164e104c299850f0aaa1faa61cc6bd0dbe0cec183836d1742282419b8b270e161d0c25a864d1d5e0fdc39145e38006317c10e8eb71d9a2f4c7748771053a172c74c8bc90ad607cc0d281a7048218645f485e31dce2e842648779068a0d240c2814d00f225bc15688030d4e307a2f1cbd31dd23adc3b8829d043a000c62f8ecd179215ac0f981a5034e172c74c82410c322fa419d85e3124f37543bc45e39d460d141a4880b030a32044b78079099205322e5c29d043a2f4c2b581f3034a2f247748eb70ee223640018c5f1d9a0974602823712ca092c75e815900a62f3403285cb0676178c0a684c909fe249c60e83f0924f249c6328c391baa1fb2632cec50fe130e63108ba11d8a1fd2493c831105220b43108ba08bc705642b581a5034e001403c80991496249c60e83f108220e341cd85e31871249e18283690db2249c21f86b88b972f241258eb712ca3af40ac805300ca2f3414e821d17a615ac0f981a5046e301412e833b1dd21dc475a88d90006317c766800510d620bc43a85db0b961b64604887906ee31940a68099060a3ae44938863092e1562632c4f509fe218c1f88cb318c9172e75a821d17923adc4b28ebd02b22f4c0018c5f053a23643f9856b03e6069411b81a70b96202460e896f07e201e427f814c83e72f2419d8bd31dd23adc3b8829d11b2000c62f821d1d9a065c0f0823b04ba3bbc0f98803117b1b0c45e41f38bb606a40f94eef8fbe0b1e36182c69ddb15543c04eeb86621fe275bceb717913ba60eb8b2e9dcf0cc45044ee584ba30143e5833106320cec1b94bd397a62f2276fc9bb1661307e120823b0c32069c2be4bd39d6e3af40ac8c1f17a62cc260fc29d11b23adc48f8ec10006317c10e8ecd183e069c11d825d180a124c76cc33b1da21f143ed8ec50f953b4619d877303523b7c43544938fb2124c3f84c1f853a236475b891f183e3af476081590006317c10e8ecd06763b4430c824104ba301476c88751dc31fc4762882c9db3000c62f821d1d6e3b3414e88d90c320904602833b1db21fb443587d51dbf37544144ed98006317c10e8eb71d9a0a7446c8ebd1d82186412081590496014c0328243033616fc19d86210fe621c42ae8a570afe20241c68c090cda185c1f884ff0821) (q (ReplayFast.packedGroup 6 0x242278cc5630c72279278bc871066220aa6fec029073e37f2775ceeb10113c562778c349e27050c0a684bf02413c460d486210af93b8e3e388031dc61ff2787ca03091d3c363228f0a8047008c1cf842107cd3c2e0e683ab0b213c266ed87c106621ec257fcaff10f13c1e5db83f09e0b08844524f03871a11d2780c07f15213bfe0df820b001e002c23a4ddf8bd6377a77ec46d003211ba676c46d08de26146764ddf8ac6298c5208dde9df7017c032820e9df32bcc2bd4ef78d3a11bc03c82ac9deb0cac5214ef3893221fa778c69d19353b9627484451cf13b8e0d4869d1dc301fc1564edf906a210c5ea8852954f005455383b09dbb175c2be4edb87de13ac7644ed98e9618e443a4ed790e221d4769c5691cf53b4640487fd0a021eb2767c3a108e93b3663d88469d93213470f87c094af111c52b4de1867e37826c2c29705c529ee34d869d00fe29ec156838d1b093b1e1c98a7a9d870cf41b94ec181022bc2541c6db052e2a0a75ec01b07653ae60e18c649d6f09c40764ea38c422f8a748c035040d389e05080450295382631184df0df537ee17b8aba8013050c00480369bf30a2c66a4df785be382416e4cb385e206041c04cad812e302a642c045012a053263ec1bb039e3562632c09b0579317e0ce81e4989b07144c44c39851e0bb415c4c0b851e2f7e17682b695171b6c5454baf867a3252563c1cb15f1295e0868bcf059e01da52ac4d3141b0e4c5a349dd837e3a424b7c3351bb1249e0de8b0090e70294643476b835207d2333c6db11d516fe2fa81c51b250da638383688a6b0bd44ac44879c6a3914029437789a61bea189c29d043a017461c831883e70d04163413d908e01fc3d0405d843a3adc09e805d18160c4c64281f286272f3431f824083e73adc10e805d18163b7c604813d07da172c0f9800318be3b3433384870a6a06dc11d824304ba186420584010ed60c4c434884b10de21dc36286df17c62184439816506ed0c4e2df886d109e2a141bb8165029a21cc03c831310c916fe36f8bed10ce2124542837717c60594439885e8a6b1bb42df8ed70a6a1dae41588311c0620b229ac5350f0d16fe0d38493047616fc5638a56890f0d14243405d827a0fb42e5800318be087475b8ecd053a01746028ea31662090411d8b490c3218fc0d381b70cce121c1a48185029a01e43b58807141a200a3b5cec90ed625bc3f6476b959e1fc46fb87ee890f087475b8c05047606dc0cb813d048210045a481f3000600146fd825b13ba1d34033814d01d602b202ec13d0b96000c62f821d1d6e3b342438bc90ed6259449381b11dbe090c084805c924f121c3b8476b843a2cc4120823b0c7e066c5d787d88b7f2f347674487890e16fc5e44487890e04f42e5821d1d6e0a74120823b0c7e069c0db882d124e1fc22dfc48703de04f40018c5f043a3adc766825d12ca16fc3b58243081618fc0a6886910de025c2498a548ed70974243800318be087475b8ecd034e3b0463245bf92ca0974243813d03e6000c62f821d1d6e3b3400285bf0486069c0db80ad18ca1da60a18109179916fe19d863f1c4d121e0f7829d0b7e06dc57c8487056907ae12481ea8b7f000c62f821d1d6e3b342df829d0b96295c0f7825f0dda3b6418c45bf8006317c10e8eb71d9a172c769825f19661da209ec5cb0006317c10e8eb71d9a2f243b5833b021204f41218241034e06dc12e8c05179a16fc6268c6517be3b4a632c86f14aa21a25efcdd50ed33b1c3f645bf843a000c62f83f10ed6042475b813d04822f3412181b71dbe15b45e485cb1d9a1f645d784810f8904f675b821d0006317c3b581091dbe172c766813d0b7e1da43ea87cb180a2ec411d8cad0fad1da675b821d0ed206dc11d8c05027a1de23b4ceb7043a000c62f813d1d9a1da452bc1a70476301441481a90fc51da62df813d0006317c2e5821d1d6e3b343b487e309023b4a3b4c5bf0006317c30c8eb7043a2f2419d8ecd17620d143b44a0d9bf220123b4c7690fda200c52b88668ed337dc3c245bf827a000c62f83f10c5a186475b821d0ed6042476f8ecd10d220b46028bb1047616fc43781a7141904f60018c5f07e218b430c8eb7043a1dac0848edf17923b341b6813d0fb21da45f48bdf036e31f411d4bdf8006317c10e8eb71d9a2fa419d85cb0fe2319424087071db91da60018c5f1792087475b81a70476259414e83f10ada1dac0848edf06da18b43b48065034a3b3409e84930b9607cc425861906763ae460482cd10ee0af436f86bd14962f7c4308bd90aa93ae60018c5f07e218b45e4813d0676389e1638806827b3adc10e876b02123b7c09e8770975f1f543eb8baf195b069c6fc4baf8676087414e81a51b9a07ac6048ece958f2b1c6ea8e030fe92b1e43381a90fdd14d61b68edb1baa1fba09ecc4d06da000c62f83f10c5a186475b821d0ed6042476f8bc90b961bb40f98ecd0a6a32b45638965027914d631685bf06da186410e876b02120cec2b6800318be0a740db823b034a1da46e6806100ca07ac60482cd057a292c12f8003000a2ebc1bb867f0a6a1554439850f164e21b229ace27174214d43c04e27909e2f7c43248738aaa1564287852d164e127442788730b862102656ced11d8531365e48c3986760b1c126877497bf1bb429784d3168205345e9c0791b911da611d81a50492) (ReplayFast.packedGroup 6 0x332442c44158d7a250443c41398d361a7409c807f0fd6105466a87b919d30cd41554cd580fe2b5264dceab07e11fae0198139082a01fc361836d05461a7464d880105560cac40a80d5149e05940848ac50fd532e603f8c9b8d362b5220ac1390d3610542648cb88c5f1bfc3808eab0c5e34625ddc76505512eae2f285db107124e619582a882733d0409c884512721ed46dd807b109a3bc44a08846927300cc35f88490d861ff47b9884b0bc21a6449c884703523c442be884d0c321c14720896b09de2d6a49cc0330d7e212436187fd1ee6212c3608843019a1aec09d884d1272297c419493986a217a452c83b703c60784612874d12722f3c60780071e1a0fc249cc811177605c21f0c3b70bd2158c2228447000e0fc41d28c630802163400683e082770d444b587191d5635f209cc6bf193604e409d885f1b761ef209cc13919363d0436186bf00661aec09d880510ce0d442ed8f1110de2eac3a68ba882773d04361813b0eea00cc7b9878685ab1b043308f7310ad04ee64d81390bc23c443c1413999363d0436186c10d7e00cc35d81390276217c42888010f72158c21f807b1ea637e440a413b8d861b0435f86bb1b761edc3de87ad087e158c7b98f530f7e04ec7a78cd48273326c36186c10d7e033435d813910be21444008563087e398435c8f5305360a6440a8007075a028c5dd8b068273326c7a086c30d821afc01980cd0d7604e416a880510aa21bc1a8896b0e321954292893919d201e45198ebb160d33a606a8165175124e61a887190a4a10fc77985f312723cfa16ac6c30d821afc01980cd0d2e1aec2b182d5166e10fc67486b9100e0a5c14d82991036001c19583ad01463dc437b413999361b0c36086bf00663cbc4028855087e297c41d83a109323cb409c832b149e2062797cc9b02463d0436180cd0ac60b5466a8a5f0ff5335636186c10d76335421f8a5f0d723d4c7ab8bbb101d335652f883485ab158c3608e611e9e28d42f486610656279416a881299373d0466a87890d3a247c79787b910ba01ec64d4f2f923e1b0c35f8f2f1eee00cc69087bf0f5a3dce1a8897e9e5f178469086991e5e1eec2be86190dfd33567a086c30d821afc019869d0d763dcc7be880910e221643e08563087e01ec7a98cd510393df636186c10d7e00cc35d8f7d1efe217c428880106a225ac38c8d7d8cbe35f27becf7d00653dfe27e86418c821bf27bec6c30d7e1c0427e84eb1eee34841f887ad1ef7197c4b54f798742158c2f4899513ca215c496843f09d63bca7bbcd210f793dd651b83f09ee71b0c36086bf019a1aec091891f10c62024438885906a2158c730843f0d7220fc674829b053221d40038417075a028c23984c91d92197c38f850f0a6d3dc62648b069e231a647884f6d8a0231ea7b0c5670d7133a65d585630cb2179c35c85b312d633a2756c3a70c8a164249cc283085a2e0a16ac231181100ce01989390f9e01fc7568f410d821f4436187c70f96274c1ad82d50f9124e60198ead0d821f4424b87cb1a9e1f6c198843f1e59008e1f880530046001a019cead1e8200cc49c8c75104526de14b89b69e070ca474f87b092731b04412851f0d7e20ac35d849711d60edc41085e501a201e403d87b109ea3c0c1e142d586462cea019cc751d5a3d040668f6b00660cc416a8f611eda24e27b7c8b9108d3db619886bf19763b7c42449398d821afc34e8b3712713d863608857109632ee21f84971e590b5619886c10d7e1a5c35d82d5085232ec28f849d1a96153a65dc6c105461a747b689399172214a16ac857109624e443740339ed61b0c36086bf1d5a3d0406682a30d7600cc16a8cbb10e2216443a8edf8cb2363a65dc6bf0d763d843608d4f1dbd0b5636086bf0d760b54426887110b224e62518cba85ab1afc35d8f610d821afc421866110aa215c25184f312fe10a449c8361173a28fc2a7403380662cdc28f8f61109a20244388875087e125c2b185e70cb2252c38d82d50b653d8628f87151a9e212432c884a9a9f13cc3804b378772215459b885680673db424e8f610066353c43a4f619ec221226a7c49d09e6353a7b6c84310ae128c0194f6b84be17840fb4033874210a42f983e707ba00cc1de843f0a3e3c84238894b001601a40544033946a2e7400680329ed3104c1e24f6786620aaa7b2cad5105d3d7e19783230f523d7c3e44f638352283a7b0c84310960edc59b4f5d8ffa1ed47ae88109ebf31ec7aec35b0a0613bc7834f5b8bda2c625f4c5bd16322fa27acc3a308e93ab62b987809cc310fc1d085e909320edc1f183dd1d5a39827abc7fb0f660a6414d8007075a028c2394f5586620c8c775881d1ea70a5c35c4f5188e2132403c8b349e9f1a5c2f4856311d227927a6c3230f913d2e32386331cf20fc27a4c7fb10720d6c0d48a0f101d3d1e2f285e110793d160b68499087e0e8455f84709e870e6c1f84f418d7a1e2a79fcb650e321c5c29389809e7b1a5c5214d639ac625aa79dc84509f61ed2432c86509f61f0a79cc941107d3cc603c838d1e613cde13989ea9e6b158c0e0858c9e53069c79441e5832e0792799c69d15f93cc626484749e5f06a43b2891f10d53cb634b869d1b0d309e6138d3a9e572bec4264f298c321622793c69d1e4b0aa40d487829e47097c1bc4f2189ea3c7e21f8ef29e3b11041f84f1b91ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fae1778351161d1f7635f86c110a901ce36187dd090a3d0403987eb0ee9228e34b869d05523ca437a47eb8066033434b869d0d7607741a88a9105de0b7454f8e4705be03046ef895d1ee627243f582ab05521bdc03c81a70992081c3b3800f11e91fae34c832b0702206c40b81650c42033c153857c80e71b0c0398921101101ce35d80331e8212143ee86c300e61e2417781dd06a20b74548843f1ef61c642928483114633b23a3c1dd1c2e23d2039c43f0bd6158c51887eb1012247c3a38f7f0d720fc42928ae9133601ca3f5c1dd06a20bbc47a82de80e71c640ac80728fbb12147a08033019a1aec33081dd06a20bbc16f82dd053603140af8718890b1de435f87850d861dd47a08b070cb200cc2f787dd0fd60cc434b869d0d76077454885b30b6a1ad42b18485106e21742ec82a90dea2f562bc83c2890b10fc19886bb02da3cb424282e716130cec1ba4b078d861dd435d80330fba10fc3f583310d2e32344308a43135e2172548c1dd087e12644a683b70be2122c2db8c250a4a15ac0038dfd07e11f763f583310d823d0401986970d76198442881dd1b761edc50a88531486215c3ee85ef0cb201e46c885b50b660ee43598e1f079311bc1e48472942b1aec7a783b91a211fae3f58778935f17ac2b18a3116b51fae35f8f41006603343f589af142a21c461d86bf0a023ccc3de4a15819a00cc7a089af0d862854400897f067622c250ac0331e8228542f786590d7607746c88f3f0e2a0a042928e9b07e128562f786590cc207744bf85b51b1a0d841dc8a1d142926be36186bf0d760cbc1918071087e046c54881dd0bde19646c885b517621c0440e8cb909120c5a038c6c10d7e1aec330885503ba01c23f5c6bf0fd626bc5838c8d10bd2c1e21f86c31e8200cc06686990d3a1aec646880110c621840ee8b07106e177c155807900f61ee42808b09071a2f5477c885c97ab17ac2b18e1116b723d435c4b07887e12641db85f112fa122c2db8c250a4a15ac4518c1a9393326c43485d9107926be3f5843f0d861afc7a086bb065e0c8c08d8a911392218c4d788150a020d6c14b870306362edc32389c6952321c43de88190a023ad41ad8f5318f62edc2b749c99e821fac5ad816d0d860cbc191811b087e00cc06686bb17aa07745488079054e2c1c43a87bf103614044e48cb90e06120c7a54b078d762c1c40e883f06b6309a583cc9b0d3233242bf838d16122c1c3d984c91541332641c87bb102e34ec2808b0906b6143c38184071cf23c1a08dc43f089a20243fb87ad1da21c0c323863302360fc265cc35b052e0b9a64dc5df0ba620e25eac3230bd6158c51886b911ea266c3fb4b5b82da0cbc21f80330d7612645ad83b70be2033c2458c2500f214945d88f4308e92ec622688a51d912d6e191832f087e1b0c35f86bb10e220143de88191e8a0d6c75a8bb70ade3d4a3f5c6c10d7e3d0401980cd0d321a7435d866110a2215442c885703ba05b403887eb077220d468885df1542214c15584c900f22c1c1c68ef88fd71b0435f885500661a642f88b3b00f201ec3db85010fd6214c2e987030c32191c319857b07e20e3451b47eb8ac60e844f28a37125901c6191881306b60a5c038831a8fbb0cc459d473d8eae1cf413041399466163208dc5251cf101c66f782e680671af401980710fba1b0436187d10f8e0d444e986bd00e21f7401986c30f8e1afc3eb87d3023636ec3d487eb0f9e04e43ea8b5b1ee61f625adc7dd0d861f1c1a886bf0fae1a5c521832b0f922edc5e78c0f149e04245d889db000e0fc4029896b814613fc74547eb80e21f4c65c811a827301c401986bd0fba1afc3eb86c10fa21b0c3e38f730fb2158c3e9811b1b761ea406686bb087e39847a987c902360cac03887cd0fa6033434e84170bbe0aac03c8ae709923124583411b80e200cc35e87dd0d861f1c35f87d70fb63dec36087d10d760d4438c8525193501c6019836d0d7604e408d8f4100e21afc36180c70fd60d4433088050ffa147c27288b39166197c38a4071806604e47a0807112d60d441a986c30cc2147c4608553092e3b8a4b5c1391e821fae4e985458d821dfa22fcabd08e501c6361803302723d0408d836d019a1aec22f80c70a8a274c1a880708a8b1b044b584f11085117e01981391e82033422f844d0a8a0d2c1a988c102e1151608d803302723d0422f807f0fd61b0435d89d30e321edc2918189158a0e1a22fc6c3019a1aec22f83510cc201c63fe843f00e1117e36086bf0d76274c38c871710aa25ac42185230cca0e9c5ad854501a201e403d847308be1eda5adc8c116b501c624b851f1296274c1a8835506a6030c460807117f6339460888b288bf117c029804302992d6e2788559084a014a3f5c69d19d1105635e86c110b62a142b18a9b0d7610fc24b86b9052e0a6c14c881f000e0cac1d68f511df9046e09c80330236105436086c30fd61b0c5ad851f1a9e274c1a8835506a6200c3fe8bd51182014c3fd842b093a155a5adc96b0c8313dc3804415806604e408d86bd0d3a21e443686c10352216c20a8ee1109d1056279843f092e3bda08dc4150d861b043f586c30d7e1aec74f864112d6147c4e9871506a20d541a588050ac6197c1f884e7088a331c263807380e6046a4b5c6c10d7e1aec330885506a225ac5ed8b5a8c8313dc32047eb9012) (ReplayFast.packedGroup 6 0x22760f085b68f4f2d943d3489983aa265a447c1c7007a007243cc04f032921de6088a3290e31a642bf486f909621a409e883c90db007c081484f805a213a42dc02d00a5213e0bf8102900b009417981dd05ba0b8c3a38d570bbb259407c44258bd6290220ac0251bd203fc4b28017040d0c3e3028650827b1a6409e42cf8d322134435883f035204f61c985dd0afd01c64d0879680672c944f540298d7600a403886bf0d86109401987dd100a147c09e403380e200a421286c30066033434e86bb082a147c09e884f061e1b0c35d803300e2109401480cd082a147c09e884f0d3a0b3c57e87ac909f147c09e884f10120cac19a87f70f5a0d2c138888e909f147c09e89d306961fdc74f83290f59105635d84150cc110963608071005200cc35e80cd0d2e1aec54d8a8510b6077417789491c8e207c42f886d10de21c44278497087e109443c8a4310ee17bc6c8895f11822264675851b07e122664a485ef12be230417781dd182603044ae88891c2e00d402f8556884b1af4438884f006601c454d82ef0d762a140ee8e47103e21bc21248718d7a00cc0388a9b05de1aec54281dd1c8e207c5fb886f86522b0c3e1485f85de077454f89491bbd10560ee835105de04f416e82df0a463892167c497031213d45fd413d86a21c62038c69d00e204f435f8415027a1afc361880500522a143ee851f00661aec24b843f11d6123c1dd80c1059e17e42148a1d0a9e13945c142cf827a00a435f8d4f10e20b3c43380711e7a21ba167c13d0d7e1b0c4028029150a1f7428f807100660334151869d0d760b3c20acafb10910b3e24b843f11d6123c1dd80bf07423c842fb8ef308e213c427280a907e21594518413d80e21a7409e82cf0d860c3e57d87fc859f04f403880290d86353c4048cbb0cc104f6038830f059e105401981dd00521a7435d885f0a3e247444c86591e5604f434e889d15f6212a44ec0330bd61a7444e85df05523a9c0d38619156e164244ec69d15f620ca44cc0291b1e217a09ec13d0d2e1a741558a4300fe212a09ec0cd027a0aaa42fc6c110bd219650585ba882b0b3c1878071006607740148415092e10fc79680290d3a0aac21f849700f201ec49187c0882b1b0434b8859142a214c20a83b9090b290c42b85ef0cb216d220ac6c1142a214c20a86591e7a215a20ac5f10d8228544298f3d10ae10a46c6889913ee014a167c30f00e21af434e8879059e1af4360885b0066077401486bb090a210420a869d10da17641548bd51d4d121624b85f1076e28142db8a270ad215ac1f884f118350c3e038848510ca0cec1b1835b06c222745fb8071005214bc34b869d00a62044155807900f63cec3da830f030e04140a3491d893a17c41db8c2b0b6d217e34e885e913b353c01448658d8200a4038869d0d76274c38b8bdb0cbe0fc4323889d10bf2bec421459d8cbe15a42dd44858d7a01c434e82cf084b1af4360885b0052247403c8b3a859f2bec427407180e20b3c35f8b6c859f01c454287dd00521afc415832310320d6c4e9407180e20b3c3618eea859f01c401486c30ff20cbc74f87ac80e300a401986bd019a1aec2428aff00e20bfc1ad82ce85ff0a8c17f8cf90662203217fc2ff105d0b3e78482cf01ce147c151871f0cbe1994448842519f20cc40768f3710191096784882f0646207414b8bcb13d60c6c022802104e604442128066859f147c24b88eb087e2a440ee8c13017e03042ce871f06c22d94167889104e62a5c76a800700be273a2cec4f50cca1674029889104e63b5477f805f000e06c41054485805200cc35e80cd090a01c44e9835b1d3e1fae57487b9865e0c8c3d744858a5e20c419783230f86219440f8ee913d6061c1398041029204440868007037e301c5348425884a0fc2014c6c300663d0401487eb0ee908b642c832b102501ce426832b102100a636186bf00e63d04019869d0052217c422807f05562004413832f06620c8c3dc8863102a0d6c14b8bcf1dd20c6c5db822c805300a434e8afb00e61df2014c6c30d7e01cc7a080330052212441588051e2e395c19783230f7a20642e5835b052e2edc5e7831b045b001c4f58111037e09cc55983f0805300a411642ff86462072116c07301ce01fc34d8f011ec9039e4118331109900a636180731e8200cc06682a30d3601c4014848505fe1fe43fe832f064601fc3d687f71dd2275411687fb01ce17ac763880281cf1fec02082731c2a001c14f810d063e08844418c7b1c76052440180e70bb20e4c10881a7151d08b64ea82731dd217c41db802f184a38541088883045a001a242c0731e8200a41ad823114f63d045b2803303ba17c401784848463208c191881080531b0c0398033019a0a8c34d823105fe1fe43fe832f06461eb43fb8ee9179e001c02281bf14d2220c63d802910063b1c3fd42319e820334019807100e608c45408a7a95d3203419487b094f700cc34d8f0110423b1c41485eb0ac629ea540c03303ba3d0435d85f1076e16e42db86650d6a15ac17380bf0182001c0298021090b09cc03f80330d3a2a0410540718d8201c4412423190460cbc19187b510220a5c6048ee9179e0c6c003811113d606fc59982730c8e233a116c29f021a0c7c1188704805306fc2f880291c2a0844106824900a6042418e822d0e0501ce03986bf1e82121436188050066)) (q (ReplayFast.packedGroup 6 0x1a6c35d80bb114605140d482a7108e205c22b89b7099203bc01941458a8a008c03284a10236126c1918f410d860514437897f06b63d24118813d102d05160328545004612845d58e708237151401180650942126c35d86c31e821a6c2b88b3312462b0c08d8c7b1ce21324153845682371d2c37f406586460cbc35d86c31e82151401181ef00520a8c182879300e21e343ca89b706b60a5c5db8bc9063602fc24182df000e044418b83f10b3e191c78587a114e22a42011cf410d861b0434e86bb150a008c08d88250ff2147c74480bb1296123435b843f088a19dc2d7882311be0d8c1ad8b650242124c032882f018e26a415585510f6201e402c814480cb147c38a865f00c9124e4068f0305fd046e3618f41150a046c011854509261dd435d8f410a8a147c05d894b091a1adc76f85af06760b943c346778cca0d8438f44939dd602ec574448194660fc4322858e88b3158c2ce863103c2163c1d683719e36001a08dc023150a3d0435d85450a3e1c5432f866511be228474040658a3e237c74084f7185d008e5428f410d861b0434e802300ca20943fc8829017606a408d82a90ff23c2417f835b090219f208dc02300ca20a40d4869d02360aa2167c43f08e20274046800711ea2c5a08dc02300ca20a40d485db150a3d0408d8823059e20841c98458859f01944138023105206a42ed8a850d82209436187f901763d0434c83b70a9235142878f5b105a3bc422c857d08a614dc33b81f882371b0441286c30ff202ec35d843f1396123c77b87eb0a4a13f41ad8f0680cb1b0c08d837100ca20047758b3a80cb0dc408d806500462a140f78f410d821a5c05d8ae9059e308c431885d148606a44308871072620dc5e285ed1a8a2c62167c44d1ed6124c4cb82ce86e3046c0328023150a3d04361869906e2200c2ed81a91de202043d68a0f0afa1fdc30c89cf11061c0a1b8c3711e4d124e0f78f4105461a741db8d4505523d6c249437181763d04376832311460dc4422881491470cbc0f787b90f761d941ad85db12fe39c43df4371864602ec7a086c306e22eac45181a9027a3d244bf8e711079228e3768817108b0d6c2e5867d979e2a6c0034421812a228a1b8c32301763d041db8a11129a15246a28be9088a143c293842103523bc422c84530a720dc40fc44218dda205c1ad89db0b96014c0038f07007a0e7c32384210a06104208dc023150a3d04361811b1e4e0cc419780e71dd63c2417f809906b62edc7648032823701940118a850d861a7408d867d1172200a33ecf4103de1aec05d867d1846217442281a9087e21c42478da5071a149427e847107e202742b48b5a8cfb02ec0f7869d0d7619f45dd816b055601e415488810352211a440c43f091e143c23784c90a7119f634e89cb1edd046e376806500463d04361832f064619f408d87fc8cfb2a141978f410646220433e87b90f7e0d6c4bf48819e822a14197832304be19f457b87ba8cfb1b0c4e588471eba08c47788079006501960118a851e821b0434e866110a606a403288431de201e404087b70552283c198881310b20d6c14b8bb7063600cc088888080cb06a4360869d00ca216419882a880cb06a433086c10d3a0aa419783230f6e204c04c85010065008e34b80650a8a19f44138a2f00461cb441740238a8a19f44138f41150a1b0c3fc802316da2082517cf41150a1b0c3fc802310421a6c5b6882f05fe3c240638a2f00652db652f8d15105919f60328f410d8619f44008b33160e2cee4cb8808960f158c34d869d0552069c3218b0696670cbc1918eeb0f5a1fdc3218c7b139e220a33ec0650cfa1e045998b37932e1e22011c0bb076e28444a685e914b21524612844503c60784293802296671bb42b185710d361a747b582a9034e3b64583c58f071a2bfe7378c7a9247248c7a3467d950a01942a280bb1e8219f4574c2ff1e120d6c5e58a9b93d6293604a801f114705fc07d467d866215c433e8ed90dfd19f634d825f0bc231ec2648a4d08ad019654286c30d821aec03288250ff22acc41140658ae22a147a086c30cfa2a6c3fe88451586019442686c30ffa158c7a083e11066297c45185e71095019642283e11066297c032884a87c30edc50885e914b230940f083e095870cbc19180e71eba3b3254dc563150a3d0436186bb15361b0c35d8ab3087e2b0c796880895871b0c35d8f41156620044e587ad1586201c032c6590c6a0192561c25f155d2ace21f8a190ac62d6a54dc43f06620cbc1918f550d72046c4e582970f7119f67a086c10d7e210c559867d166e3de47a788588cfb1aec3608f411566214412f8a9b10b23d3c41a8dd518ba19f254dc25f0d8221445578a9a95670cc4197885915373db43db4a9180521b0c3c987971e82283c3ca835b12fe357c3d14a8f8c62163a542c0290ed9258617888cd03c625822d2c5a513d52a0617981dd100a2dea53dc2f303ba0b7250cc3ad143129a61d68a41839a163a513c1a902790f1e20983c6942b003c70e49a78176269a505c5ef1b112816292871480cb158c2f3899517e21a2c346898500ca10c24c7c1c1131d27de0bf805288b31a6c34c8459054e15fa4e7c2211839268678a87a8932f1a5c3964889943a22224afc1dd0f4e014c35a866510c9169613d817f0b49248e32c85e70c6a3cfc345891d80ca1a32460c095000d) (ReplayFast.packedGroup 6 0x3c94353828b101e205c0d48c4e8237158c35c8445125a1bfa02ac6ed001203d422684ab017601542e5811b000d19f61c98b751519046e14b8489007a0534277850307e215a473d82210c66046c30b4055852e295a004c05500120a5c33bc59f0b73342417f87f28b3f22ec3c44009889a12ac05d86d9084a0b8c17080f903c607840048367089a0d642848053003f007c0034055889a12ac05d8055050e0a5c2cf85af8b5e114622887e50646203a228c44d092617946ca859d08a20c8c3b944518fc2205c0d48393187a18f422885b59cde1c0a2d7cf4d0f89167e3b8877b089a17942498d950b3a167c375833f0e1a0dd429983c48b3f1f8445c88168b3b265431a83b100362a92249c7010dfe13242778619191624b43f68869195e205a02ac6d9084a0b8c17080f903c6078402a8367001301340ac800880ab0d64029801f00aa124c00345458ca21c22212c0e10849149e69483f08a130a5c059810d00ee116458a4493821a050a079c29701662782023c047075600742c780f308160532242c17f0909122624189e8890b007c01e814d003a140c1d744838db2078c1ab82e68903220c0a3445981ea10960bf896285ab0cbc15742cf81ea258a140c447017e01dc5018e3c84530ae40e18e1c828b0a6c22380bf1e1e01da09ec56b1139046e50386fe82172c44246815b02aa050a011c0230d7e1e12038c93f01fe027447a8065934a001a011c22900463d0435d82cf03ba151428f8a8501760bcc24f8d9c80471b0c01187748053043403b4023804601947a080290d2e0b3c0ee807106a20bbc16e80bb10be1e943d08f73027a290c3d14071859e077401186bb00e202ec1798a7b153e0b8c14c845880e30b3c0ee802300ca3d0401486970d3a1aec3d2807102161e8452187a30cb217bc6c885b90b6a34042d986b502362d941ad836105020aa437a8227034e1864388823e82371c7c24482e68217019401487a50f3e05144cb879a804701940118f410d8200a434b86bb0f3a21643e882f303ba042c1a88e4705be08b418282d51486214a085c6c100461f440ee806510b200a43ce8f410d2e1aec412833102160d6c409811b077234442428852821700a4360810b0f39019636180650d763d0433080290f26008c3e384250ff236c417d88cd09020d544ae838a890329244f78718884b019436186bb1e82198401187c70906201c0148793084a1fec4008481054e200a241c6590bde363450e8e9b140a345c34644818bb200a436187930cc21a7420b848117ba1ff2240c49b087e272c3d6832f02d60aac6b48aa0884b12841db80310be22b5c61283e507fa0fc42928a24854f158c2f5898e80cb3d045428065150a3d0435d854501760a9c16782f303ba2a7c1718299084911660ee82f31e8210961b0836300a6108654b800687c302ec24d8dec860b1ad40ee842511e90b3e0118770854f2a142a280bb00463d0453d897f0f961f643e982a70faa174c18287cd082e0f041c683930f9e126c1674305817634fc53d80231e821aec4c684a1142236f44a685490d6e1f3c003850f0a4e0b9c01381e300a6108448987a8854f008c7a0897f017629ec3ec869d0d76158c1828f5f0f9e0f843e685df082e0aac15483c1034e0e34229858f0a6e18642878508823700c42f88983034e283a085c6c100461f440ee82f31e821aec53d8a75016602dc0038a9712bd008e153811b00463d04085836d0d8600a435d86610f26202428f849f031e2fec06387fd19ca22ca153c0231e820d4401486c102160a9c178818f07090a9e1a889d30f39042e08582298d861dd2085c22900463d0435d835105e2042c05d8e8312c21adc7b98a111e8e1192085c6c10236216442882a70d2e042c396884282171b0408d88590d2e0a9c34e80231e820b5452188530ac621441a882290d763d3c1dc82ab00f20aa437b81a70992136422c87b709020604659814702162b12153c0231e823dcc11486c102360d4417882a70d7602ec74186b714223d1c4b0846587020c5e12e81f6860b126c55942a790b208b419a87b703023062114c0291e82008c361879302361e9409e879f0d2e3dcc3d18a430f420514396879a828b158c01486c30f261b043ce86970d3a1aec21f86b905360a64155800700f20eb46a58472827b0d441b6832b066a1e543c68c0f149e202c5db8bcf13b60fc4084800713d61d3456280ed12d61e6a09dc0190b19046e08d8f41004636c40f786c30d321aec09d80651282200c2ed81a912421ff477880810f5a04f42be87fb0c320edc3828883183a317c2ce413b82363d0401186c300521aec09d879282373d0401186c1005219843ce806585e2358a011c02900461514032849f0ed901963bc87810046019408d8a850a8a126c59b877c8237046c0328f26823701942a280230d8600a408d879309362c1c3fe411b8ac615c47a086ed00ca1514011869b0d3a1aec08d849b0942248c15481a7028a3b642c78aa5071a2bfc42541458d3a0aa40d387810ef6105c3218c490b1d046e2b1806500461a7415481a70c86332c2c784b108ca31ea032cf410d86019408d82ff1e123bac1ad829718122edc18d8bcb13d60424088801f008a02541f88b2507fe1014114801c8237151401180650942046c24d86c3028a200c3fe8a270ff505162a2802300ca046c24d83231e82))) (q (q (ReplayFast.packedGroup 6 0x1f02491c6db05da0a3c05d8cd305c209540f381970569237e4c58006916718e4454cbcd0489228e14b8d8518a60b82450c3311bb122761278e729113088430b403d8ef200f43c048718f6a25bc426403d8ee61e2c284849b0efa1e2c01e878910df0cc445d403d807a1de2430c1730285217e277852a807b1e043c5803d106f02ec28447118462120201ec781007a1e2a33ec0f70e2114363e88c570f9100f601e850984621dfa242c45d0ef912063f487b71b5e210a112c9c70635067618c822511061c020cdc10d0a1900f600486db093612841dd803d03361adc14c8297092a149c0ce82dd03ce014429584ef0e010676287833b02c21c3429586eb09de1f844088c7b0a11066e36d803d05c600241708255033a079a01ec00909420eec24d86db01de03d401e86b705360a6414b84950a4e280c65a8142807b03bc00484a107760a0424d803d0336149c36d80f706b2087433e831e833700f407a80ef001212841dd805d033508e619f877683371b6c0cd82e7033b0684207419b85021b6c19d82cd01ba066c0ce836702c2056424a84810d661d8a0cec2510496373411e86b30c1a125450184808337066c0cc82390e06220c3bb86170dd62dda07bc2e7033a0c6201ec0ef001212841dd828101ee237424d803d000e1214293c83710ba0cfc3f08527102121760b58c9506ea21463f587e0906f1eac29387b4890b1b6c242467d940622a408e44858e220cec1ac835700a600fc242801d128226141d74485834e07343b7816b1a721f9c3f2867d0fd900f6077800909420eec14080f701ea126c01e80f501de1b6c65a80dd1e260b9c02881e681bb3c4c0ac8142807b0eec14086db13861c441ab80dd000e014c242803d0286007408883ab1c920fc206ec0dd000d1c461738319049e079a06ec0130286053408885031cba0fc2004c00901ba1c4400440dd81ba302a388c2ed008e1c42413c333061516be1ba816b0b5e1ed233ec4d50cf91c4660585ab811634da210c71108420cfc2d588130f63280440844218dbe2c9c75f85ab10860c9c39642318a2611fa071c3270e6d002600482f301c61f8c418882704621ec421085dd90ba2092210c2f303ba1b6405d849b09420b8c4118821060a13540408a8d105108c607188271062002417985dd104a08c440686eb106d08c60718827106200242ee88250a260bcc0ee86d9052e0b7c19d8231094e28044114231904a209c255891f1d7e20ba071c781001208c421087f50f5605ac07187e10dd60cfc42889c10fd121460b582f303ba1b6405d849b09422a7c02387e70fca001c26a88050bde2a843f840e385e6077436c82971b0a38d405d80e311121fa43f8851310be129c428485f9a761f92139c2f303ba1b6419282730fc11086210881f85e6077436c87eb04e70a5c6c28b2f04e6121a118c00905e608c43fa881f0fd22176289847a90a31a243f3481f85e6077436c80bb0936128454f82e3008e1f9c3f28007060a20143f685bd0bde0e4c72d87f088f711ec41b4231801208c4210c78b0842207c422c77f18ae1dda41bc51303ba1b6462387090676192c16f86b510c9207e36c81dd05e60a5c6c282df01c60cec1b9825d040e069c15486a3188e1dfa210c2f303ba1b6405d8a9f14f60b8c023833b050e0dd4155816500f20b3e6d080f88463002417981dd0db20c8c118881f1b0a2cbc4f5827381661082118c0090bba09cc11882cf124216e2167c5dd0462129c48f82ce84630bcc0ee86d9046212ac5978d85006217c40598b53130509ce17981dd0db2113425580310be2260c10781bf04ca09cc47a8e3500a5177617981dd01762a7c53d8047000e06fc04a80250bba081a004c7790f020024253877d0fb3128422ecb430efd0026004845d0fb21fd440ac7f30f56202e26c833316711f663c5876f12de1e223eacdaf0b5f22ec3e0445d801211743ea87f50fc216bc3d547d58a4e1e2c3be849b0fa71aec0b58de10eed1aee3db8c570f5d16be19f8c9488bb002436c82970ee6149c3be870109d613f422e45279b5e1dba004c0090b5e149c2dc87d30d761fd23e9c78b0efa126c3cfc71116721ddc19f8de10a622c9a388c85918ae2072293c009052e1b643be85270e211c7e39380848e230264019452789fe13b422ec45d0a4d0b3e14b81230db2164c07383310936026407985cb107e21640038513008a1c44592814d01c20b3a388c4c91d92370476b46bb8fc21f9c24d869d98ae1fa22d7c009123e1df2004c0090f15142624486990ee1122619187768013113425580bb001203bc0448095000e011e36c8dea8013002407a80f7008e19dc189859f0db2113428484ab01761224299c7c506621f6a244c297089a14cc3f280070fe617942698489007a2c940a18b41097e0fc4202801d034e073433e87ec8a670a5c2268331107e001c2f28489008a2c940a184c9097e1414202801d034e073433e886a808f113402382990ad612ac36c840f8d72111402acc370dfd011e00480f5089a12ac05d86d9008e0a6c2238d2900ee043c1f88503029a103c382404780aa113425586d90b5e1dc429986b5050e001c02387e50fc2124c19f89fb06e6084c12e80450b3b18f412040478dda113434c82a9034e011c2ce84931e7114ce08d8bab0d321fb43f287e107261bac19f870d06ea14cc1e046999756) (ReplayFast.packedGroup 6 0x2454a848d0d6e280c72982e71ce60c8429341f985da07e436d8009028a02ec2c98b1107760f2c1e980fb032a018402b801d000e16f42268daf0b36149c3df85f30f7608742ae8c1e83f316f436d8009028a02ec2c9825105920eec1e980fb02a6055424786b703f20b9c0cb800685931b6c0a280bb091a223c0aa800d01f509462de86db0012051405d859316220eec1e980fb032a018402b819983f2001c0cc886f1b5e1f042cd859d0f7d07e66d78c3f039a1eea078c531081e00242c984ab04a2009c47a83b501e207e436d814501760b241e7440f8012164c2558251004e23d41da81f906b20f3e2c986db017621bc1e78051001212ac17381e70342103c1e6858d0e961e0a207c6db152a111436385fb081e1f6c0d4886a85931b6c16482cd02c2123c3598007034a087c617804901b90f3e028829706b20b9c2e581e6876b00242c984ab04a2009c07881f90db6051405d885b11ea001c0ef82e71b9a1acc1e88a030a5612ec0a3425183f200242c984ab0db6051405d82ed089a03ec0b2817302fe014c128800711ea077c1738dcd0d66159c247850f0a560fac1da83e7082614ea128c6db00a60594128867705ce092412783ce8e97170461f46779bc20a5c33b87c90b9e166c40d8045179a1a3e31e824484a3259412883cf808a08ea0fcc0090b2612ac36d81450176069c3a5802710f2223c1e788f5000e065c173835902c2123c22281a710de283c3e4881d0b9e166c0fc8c37103609740dc868f102e192c45f488f81761b6c54a848d0d6e001c729819705cd21e601380bb0db60024588885b079e23d400381df05ce092c12c835710de283c3e4881d0b9e166c40d863d0d1d1d2e2c984ab0db6051405d80fb02ca05cc0bf80531bc21b6c3a588f5000e077c17383570eed1d2e36d801b00260f9c209853b0a7a143c264848f088a27ac090814a8bf7283c2fd87c90b8a205a363c74f0b1114c6004859309561b6c05d853107a62a54588848d0d6e01442878a031ca60b9c73983210b7a166c2cc869f0aba1c3419f881b0be6205a2fdca0f03ea1f22298c0090b2612ac36d8145017603ec0b2817302fe014c29888f5000e077c173833b06ae16f41ba83230b36206c2f98c3f102d14c602981650b7a30fc36d8b11079614c4022801c8b37193c2cd45318b26004c0e685fb10de2f34338886b0e963784120821b102d12ae05d86db07762a54588848d0d6e014402681731ca603ec1738de7006d0026004878a886b06c44dd8206884b054c43c8366859f0c9419187aa85031fa419787b684cb00940798265037e0764103400980121e0201ec3a5111e10d450e8e068013002401e82f3181625642d5400980121de2079c025012a252c4ff80f880130a044fb88370d8e0a0401e800907761094255898d0a26281442c87e901320cc459c85311bc20dd4409833b01e60b3a3ecc2f30132252c4da80f313b20b3e179894b12ce26940b982ce884b248c212850f0fb11b1e41b82810d8e27de253877c8d8f0a0401e86c713ee281628989230efd27de36385130a1e00241dd803d0efe109617986db092a25c435b8adb08491b1e140803d0d8e248c4c649ef847221724cbc9f90e1e0aac327832f0e0618f43df498d88fe1dfa491c49b0fce1ed40b5832f1bc20dd4408833b15051b1e00483bb050200f417987d909560264280894b12461a744c6829b126a041c4d2833b0e1a1bac36388128d3b1a743f0498d85e602644a5898d01f205940b98de1134a204c19d86c6931b0bcc012800712ce25c419d86af0e1a11cc375838d101e2ffc1e14923936a248a4a5c02b02fe03e23ecc2f30db6126c4b88adb084a0a5c4c7881085031f6414084a111432e1c42fc7e910de21622d7c7ab10de1f0222cc17313ed0a063ec844d007a0bcc00483bb09561b6c05d89710502143c24a8e3d0d6e0b84003833b08b216bc3d587f30666135459c45af9e1216ba22cc09508490a0601e82f3089a12ac36d80bb12e21f6400483bb08b216e442f8281131a134c26a89970f810a0614d828088b302ec36d8297150627bc19d816508b22c9c4a5853890bf02ec179806510be0cfc40e87af11421f824f7c0bb0db60bcc4da8a831b0a0d64029833b03aa00ac59380f90fe62b6c78487d490bf2c9c48987c08fb31f6442f4855970e21524d2c9a305b9217e22684ab01761b6c004803d10be269403c89ef052e27a419f87e11b5e1eba4f7c44d001200f417989a500f212ac05d86db05c20cec4f4c3bb139e27866ff8456939f10dc3508bd909292696004803d10be113425580bb0db60eec17989a50d6e0a6c14c8297092a143c4c684d50f56001c3d787b9004a0cfc4e0cd6f06e9269601e82f3089a12ac05d86db05c6075400483bb0502217c003802501f205944b18057134a1f946d787b293531fbc6d787bc934b37fc29c850f092a10dc22a838d072600740e3878290bf113425580bb05e6217c032c089012a378c36d806490bf113425583bb10bd265e00382f3004a03e40b2817f02e6014c0ec8b0905b9263e3758c70931b14e40b282ce90bf02ec36d82f3084a1adc14d8299092a001c5018025008a03e40a5817310bd109605d86db05e60b8c212828103aa0b3a491c9c500a500f63c5878104621dfc01e800912452616298837492d7022c04d88de92bf027c605494b89aa)) (q (ReplayFast.packedGroup 6 0x14e20a2c099046209443db410b81d603dc00f810b0e21046e4d488488217042c1268ada8217215442440eb81ee007c00484770db603ac04c809d011a10fc47a80070216046c42e876e82370cec19f8c811031042e35c856b0fde09443de40eb81761b6c07b8079003e0024085877d0a4e025404488f5000e1e1469f833b01d61f84375870d0a1e123c21b89e081d71df457880eb0e1a143c2a4848905fd042e23b86ed01ee007c004810b0fce09443da85cb15b5042e05d86db003e002408589a902360b243d5411b88ee0024128876e82170a5c05d86db01ee01e400480950112001c0ce833b03f2278207bc7711816053c07b812313dd03de0a7876f01ee1a7408585b90f3d042e07b891f090903de0a7800901ee16e42cf877d087e359c59c878881ef00244e5877d029e149c00480bb003e042c35b80f7152a1e141db845112821a62085c14f0a4e02ec36d801f0012042c3f787e10dd60cfc386850f091e152421b87e50236124c3f6863d072616d2085c14f0a4e1b6c00481450176007c244878502160bfe08d8698821725f41db85490216394c0228d3f000d053e0a7829717bd053e00f814f00120d9c11882fe86cf0d9c40587f286cf0cbc1e542ff82d609443f787e90db202ec16488810fcd0b260b5891309aa143c2478549086e1f9422a8aa1071a0e4c3f889950fd909460b58daf065e0dd419d87850efa1dfc36c829701760b9c48d843f0b521ae20a7c2310ede007c3bf80090db602ec0a2814f0f09066e6cd857e829f0a5c241824d000e011452680530212218200fc01f0f01036e26a8aac80bb1b6c05d8d33033203fc0a783ba803f1de40cd801f00ba002406d8079013e026404e82510d760a0417f850d0a760b2217fc81315e21fa2140c32510a1094636d80bb087e23d46a682e081b7066c00f805d0b26002412880db081e16e43cf877284a3066c00f844d00ba164c00480db081e0a0434e419b803e01742c980090a120a5c36d80bb087e3614451848f03be39cc0cd41a1852e1b6c05d843f1b0a001c0d086b882e70e842f983dc803f094400f805d02e60f3c24042c998ae1f820b9c00901761b6c699896b0b260eec05d86db0a4e0254044800711ea0ed417082e30fc21f1412a81a1032e31bc2e783670b3205cc2ae810112661fb41e6858c84a3017400f82c904a225ac3f342518b2603c412887b4859300242c9805d08ba0a5c36d80bb1a66228c6c282e10776001400181df032e0d64029885b056a33f200fc05d0012007c1e982c900120bfc1478199084112064218c5710210b26004805d003e0b241e9c29703320f4c605877287a71df415188a0803f0174004801f07a60bfc207c28f056d0bfe2c980090fc2315c29382ff0fd10f4e14b82b70fce0a5c0cc8b870fd1007e02e801f05931df4151859300120b2417f83cf970e1dfa17fc0bb0956066407f814f804e23d200fc01f01e336bc3be401f8012017414b86ed003e1ed44e189db0b96014c0bf80f10205007e004805d052e066415186ed170e12040a780fd020602cc4f585cb003d066636d80bb01d303fc07e805b12c501763bc80e905da01740cc83b50fce1f8404c833f10ba1eaa0ccc05d01d20bb42c9800903321f9c3f08c570fd2036e05d80da83330174074819905fe00243be879f0176164c06d419980ba03a40cc80bb05031df448f87d283330174074859300121df448f87d301b71b6c48d843f0776123c237847109760f34295815501f5017617687730ee203a417685930012017406d8251079e164c1288079033214ec2c9825100f20a5c140832f0a261ed404e808d000e08745e4831f06760d645258996833301e414b86db07a60abc207816b06ea0cec0cc453b8b9e14c66bf82aa881f1ed43b2843f0c86304472543d3865e1ed404e808d087e001c247821d0337280c18f405d906e01740cd83cf9e121dbc1e5cdd90f110f26593837502d61f020cdc05d0012173c07485090b261b6c4ed819906760d6458883bb0b36014c42d80fb02ca259402b8375065e1ed43df843f0c7a0f24782824080bb164c14b89c3001201744ed805302fe03ec078c19b003d03a63bc80f101b601e41768593001203a41da87e10dd60cfc62b870d1d621fa428786db091e10dc56a84570fe6132461d43b580f20c86578877681d71a8c35082ad08ae06a42648c7b102d03a617680f10b2603a43e28daf04a21ea2074c0e905da1dca074c2ed01e203a407580db0b2600246d78b8706421edc36d81991b5e16bc36d85cf00f211342c9833b06b20d5c4f4859b00a61efc5e6842d00ce0044057806d091e143c29589f909760ab463d8764864303c42c9825180ba2b6a078c0f10ef107e621b86a117b2123a0ccc2970cf903c611880f10efd053e0b2817f1bc227ac40940f185da03c43b940f78db61adc14b848f0fc2143c4c740f181761b6c176859301e20b240a7829706b2014417380f703cd053e0a7819901761b6c004814510de36bc0fc87c10b361efc12880fb032a018402b868e84a336bc2c980bb0db6002458883bb10f20f340138765000e159c2c641998b2602ec36d800916220eec0a281a710f203ec0ca806100ae06640fccdaf0b9e1ea20a7c0bb0db60bb42c9800903f2014412883bb07a603ec0a98155029e123c35b82e71ce60c84164c44d0a4d094605d86db089a) (q (ReplayFast.packedGroup 6 0x60c1898adb10f2132427484f90de60fc430c814e8e8b1b7c385888703de0be43a24887910e1bd2374c91b06760cfc1a086e9123f1db422e8a830eed214642787d48dd31e4c3ef82f910a11a3e37386e90d421a3a461c7c105220c4c5db87b71185246e3c388fd9ed61dc2471c3131a05230e7468b6b10f1051619381449183136c31286f291671b6c52d42c1858215ea440c28915f51906320870111021bfa44ac6ff0e023aac3158894910318cc44a44498f5222044458e7f09d2112473c488b8f52220433e888b1cfd217e148831310be223c15988a3822213a4450c147030e26f244cc1c915f1223e3d6831310be07241598007111721841e7ce3b00920f3a444c3331a121eac3b4c31303062b6c43c84e909f221841f88007044201143b48e988f6f1f0404787b690df0c4c43748878cea0dca440c67d15f121ee163877490f30c4c73a4871821a21840a3486f99262be40e48007021a218471d8867828e01044de486189d213e41e7485f8f5a23f45168af890bb02ec5a1885890ab114c15740bd817a041c03b48538bf228746f8805290a31b7c41585830f59213e4a38e7e908b0ef442248498056040a422c5f9127520de24f8b5c8b0706f42c1482b8666238a240c1a70901206600b8006902f005c18c806b110d205644587a88fb31b6455847d5851e0ad22eec5dd0f011f4e3e08e1b057a25643dbcc910f811ec640482eb0fb51e7e35484548ecb00541d8475b85220aec33e82eb0f5a0c4c47e8a2c8bbb1c1c1b685dc8e8b0ccc1148c3319f619f2388c1cd11651c3631c86948d77111c05f848e881b2d242068ba50d3b094c45a469980fa033a347c75b15a119f63d48313192519de14782eb056d18be14782eb1a61177664685dc8bf71d143ab45dd80121db22dac1a90c4d16be3198221047916a6281859f8c8e1c0a2cec3310f11144637485110e19166e1fb83fb0b01160e04b82bc8a93001c04d81cf057914ee0d38af8801300243c54527813a2542286c64f118514260d881d7041512ae14a808b0571124e2208d2484533a94619405d813e017422182b9038a08a2240c0790579042e014810a88f7170445f445185f225644a38eb9000d109621282b480db0be4036444b83823832212cc651205108607b82bc87bb0c641ee831e881f05ac199837487c7006c00343dd82b204721e9c09b18e502e605c848c879f0a7c0868e6307e10f360db899e8797072415d43c993e61f82014c08900510d9e14885ab056d0bfe2f48563132100263bc81f300121dd216dc015076500a614f80b500510b662db85b1032e327a128c291049a0aec2ad81a70afd093614886b881071d44393808283f30d043ba411b86820cfc3fb4029888e00a207bce1d003611c201ec1b116a50026004878a803f356470e4009803e002401e828f05e6251401282f31c01017604f82b91cd221ea004c009003e0bcc01e805d051e39a4700406d838a0ad202ec08b016603fa01ec7810ef2007c004824d007a0174036823110b21edc4b787e880db00f402e801f001203dc357806d013211bc23884c909da046c01280311c3a28cc0fc80b305b6211400381b5173507e63ec898d0b72144c59c885882371abc04c846f05e603fc08182d9026a28ac422406d807a017403640f7807a017400f82f3001201b407b80b703f200ac08d41f981ee02dc04c82f3020605fc08dc0531c8a211207bc09905e603fc07e894b004a23d44b1406d8462217c421405d803e0bcc00486db0176017407b811b12e20eec0188251102a3c243ea8870807b007c1798009007a01b40fc85dc80db007c03682311049094649f8dac80db20ac17980090db6017407b811b07761b6c004806d0e9620a201ec25100790b262f58a6313050946004801f049b07e43bf85130012007c179847b03f3077436c82f301762a7c53d8971082a001a0d0c8470fda36bc3dd411b85e6017404481f8807b08c408d803c833b00c41d085f707c5046e36d877e807b00f408d87850b8209443bf411b803e0bcc12680bb033a00c401e897103421d2c08d424d803e067401882f3001209340fc891f0efe144c62b87b105e600c412682971c8a270c029884f012a042a128c5131b1500f600f8009007a067412883bd0f0600c417985f711320f941f183a5000e23d4059810100c6258a128c03105e6002405d805d12e201b43dd81a10fda36bc42341a1817610fc49f83e080db0bcc01880bb02020944212896500da381c49f81a084a30bcc01880bb02020b8416e86b711ea07642478a3f1c0d01b62fb82f3006202ec08082971506258c4b280631c0e08441f380af0b0601b435c419d803e0bcc00483bb01ee142201ec01f0012067401e878283f30bcc05d805d12e2230201ec2f3006209342fb8899000e07e404a83bd1b4e00f2126c0b3011203fa0fccadb00b9067600f82f300120eec07b862f10a6219c41c85130b9a362a0a7c5691111051612f8c4a81ef02ec699401f8f02007c3bc40eb898a112a00fc77101ee007c045809b05da237a00fc0f7003e03ac0a285b906ce167c3b780990ef9051614b8367028a026404e808d0f821e143d5800706622ce4640833b130a0f220a2c367028a16bc3da4145812a0224085c313000d03ae08580eb01ee01e4190869c821703ac07b801f0012042c04c81450f561fa40b585131bfe) (ReplayFast.packedGroup 6 0x21c4003802510ba03e20b7c03306620dcc1ba82610e5e05ba2d2c4490ed21f02224c5db0662215459c422588921dca073c77d06821dd419f8777073e0cec07382250a8b00cc3c34225927e30ea073c39f06da08942648545109a1b7c2d287e701ce1bda2d2c3410a8a1ff42f0876c8a8b0e7c11284c906821514404870f0b4a1f7a387c11b0522046c1a0833b104e1eb427484f9182916961988b388a8b1db41cf822508921e2426486bd029e2ce41988888873f1af42ee42258f060d0419d836d0eda238c1cf85b910f23bac7848bb7052e060c189822515b629f21cfc8e30a8a1db43be834106760e7c08d8809104e1eb40c1896a873f1af40a78789067e1ddc19d82970e1e20ec413839f0bb616943d4439f904e0cec14b870f16722edc42a87a903060c4c74683f1009221140a6839f15b121560d48855033520ee36f882b10751ba601889868a8b1e0c1b688e30a8a16e471888790dd23c2243cc5b90fe60ccc41d454586821dd43be833f0eda15143bb419b8352066a41dc7ab0dd3060c1898adb10f115163c486bd006614bc36f8dc71672230426787550eba20ec374854490771af419d8c3f052e17042ed85d91076367c3e648e3868227143c987fd0236202441387ad0306025c59688e2938b11242f0879a890f11dc24349b7851e0bb454549678c0a189a499c1bd0605248e26d862691df0a34367430f94122ce41fd84b5061d222e1fd84e090fb18dc2c345958c0a15842ca485f90be11ba436c0a30299217e77e8d1a909f0a4455c443d896a10f423c4845884618fc65b481f874217dc293c9730a4e32fa40cc09d1eb120561d6809d08e91f5e2b185e7154a161c09e83e28e1f12a4179803115061f6442246dd8be6009c1d28cf28caf027443646158062009470e45cb8136073c15c444988921db22b7c5cd0b8220e2243c6bd08b91126075824d995a1dba0d1c69f0b3103ae07586df0f1103ae4158788806700cc63a877301d6207c47e824d1266068a126c33f1246046a075c0eb11fa068c03c8ea505d621ea0d1c0d1006503ae40f80eb052200cc7b5833b06821dc40d187ad179e223467a82ba83470bac3ec40eb890e0a4435e85dd0a5e3dac226881f01d6068c12682eb058e217a126c2b712b201e432b868f17d9068e3eb864f0e1e143c22440eb85221c1c19d8341109e03ac0d1885f0b95068e1758815056a0adc4ac80bf103103ae14883191bae03ac43e87ad0dba13ec746824d11de18540d1856e90fb0a446eb82eb056a0adc4ac801700d6001a427c2910f523a34445481f8066205e0b380d2902b0bac4f147bd837a2be22e5c33b0236375c1488a45102e3a92075c07501d504ee09d88e0890f19c4190c6bd029d00ce35e80328503216c1ef41f99cfe0af2019c1f9058e00cc3ba4273914e1dd2019c0330502122433881f90bba09cc019828106ea05940a7876f09f61ddc375828b17c22bc2140c9b711f900ce2ee8671029e07e43b6827311fa1c1c1408033090e143453389db0b9613ec4e283208b970db440f87bc890f19c42e985ca8643213c02940338ce2053c13981f90bba1db447e82f306e621f4190881509f60c4c3c286d903ba00cc2438a9715b1205614b82f312ce1ef477489db06b2014c36c81dd152e29dc171432183f21432140c76d11fa09cc3b982f303de32b4522894712b22052139c28104e626dc0408320936f18bc3b942818eda09cc14081f9136e0dca140c5e1050126de338825f0f9217847608eca90bf217c3d6473b8bb21cea402c6d910091b3636c89b6890f0a5c24345c58d9a17123d3c6d50f4d26a62f889a893930a4466c428186da0a024c6c6db13191a3e36f868e8d371a6c4e7474586661d1202ec2f900b90c2e19a830a935f1b644d743e1887e0f824e1c6d51e7d26de2f58a808b931b2c2e449b5838e38fa0b8c1ef02e117162e288be9343102c4d049a989422b5a05ec29b0179269e2538d22933f1b2c71c428182460a024cbc2f91cd1264624c8cd0931b0bc44d349858bd63cd24c1c5e71e3124ee2b38a728d771b6c35d45b986da16e2241c2970905247e36a89b6827b1b6409e48d98ae23b62428c44d1db519b614988d885b7102416d424f849e317a2e5c6ed0cda13ec2e589eb109f2b6c592466d93b60a5c49d87bb09ee139c32183f10442159418f83dd0c2e01d45f5866c8bc30bb44284273930a247c19785e11306213c2e382730fdd17864c685e1109e1f1243ec25d10fa31ec0e084f709ce16bc1f8487d85e616f443e8b1f139126362f0878e930b07e43b688fd123e0cbc42782730a1a1fba48fc1f90eda23f4179830706e609744c28081055e0aac0d386a317da276c48f878506b20774029802b040d26163b9884f85da213c52249838c5e1e424b5cbcf179225124b3c29705e61f6449f87bd180224ea4a2cc85000d24fe27b84e71e0d24ee63d87ba83f307e419f833b123e23f2443c1670d31053e3c48787029e0cc4443814f18ea0d0448d877506760cfc48f46e99686145a0a7c77312361ba40a780d1126701e433b887a8dd3246c19f88270dd2046c3f089238f5e0bac0de8cfe8eb72d0c3f446e992361dcc413834103de06f43ad8cfa829f246c37488270eda053c3a288878dbe221c385474586da0c9c2dc87af0b070be42c1414f8bba209c36f8bed0e16192c3a287ab0fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7de2e881f691630cec45e48af8a762032454c00f10e1228e370861f0de5228626e8bfc912b10b43494675867e0c9c187c6df0d7a2c9c3858373141219d418745958dea1bdc1fd85950c4d22463a6821b1d41223e707858e9113174c75748878c42371243ec09315f11c362fa870c90f3215464c48719cce03fa437c287199921a622084ed098d219e47d8a3480130634466800890c71b042e6859890c30a3c17482de90bb18dc34a4855923239fa422c631169920ee14d89e6906f17e40e083a1172d2006519887c8f6306d410447598d5e11ca320c7510dc635c2308c6110bbb19042ee47218c5e1f22374c8ef0fd119de31787a88c2318443c480430c270ccc3b746118c221e2430180428c2331d43b985dd052221ba010c021037e00720a7c39313f9010e0a780430f1515861ad87768aab1b0422e441b8d7e11ea1ecc6bf0e950ebe390875908360f020b6c07d1bc9010e021816702d90dbe762880284730a2414587f682db05b41ba4043808608e2172c92d142618ac434415382a60d92021c6e9008631da166c3d90d290b0e569869f0aba158437b89230de908e611c878083e318dc2f9868a808705b416181f10f8220dc14782bf059a0ebc42c816d019a0afc14782cd089a0b9443a837506e6059412e836f06c60d6c5b2804302e210bc2748b8f07e10ebe0b6844d019a20dc28f86d505ca21d44e9836106b622444008170859b1ec44d887da83e30b0c662823903e21e0211cc16d116107c63b786d502da113406681f10472274c36a851f0e2a0d6c1b08363051e2d944488043059a0fc4334844509d221146638b17194e15540878563000e016402f8e7f075e028400e42cd851e184c30886b9088e39fc15a82bb059a0694648404387d6010a11cc23910ae0b943e841f18daa113406681f106c219dc5b28891115e2006274883a8cef0d6c1b086d50a3e204c44886e504721f441e5cd4b02e108e61758677159230c464841f18daa2f6c0f8871b07962d5a0f8c6d517b6148c0f88717047219540c3804307e107c61478c09179e08740f8404389f2010c61642c3998a20041618774908b111471142c3851a05b436182c2900320043bb48379162218a400c16d106e21144588800908b1ffc3d682910a3e3b9444783131a5d20ee38a865507e213e4654483782da0b1a06dc07d01b5209e15d8933056d1fbe55f82ba8fa70cf440442538c26094c33447698c260fc21b7c6d506de1c623b2c43b08ad07c60f880068e5f1f0427c88628bbb32343c045a5979a1a421e5c42309f21c6c2aa865d11210dbe2878a0084731c6438b8523130108be50e872e83e302841e5416d998a053c3c580d302da1dfc19d89d30f01053e3e985a50d7a07c41ba816506e6053c019844d019a1b7c59c8a090e16132426784db0c0a05c439e41f18472053e63b87650f1216940a7837502ce05941b9825d16722824264861901a21dbc03c814d028e04341e68cb4829f31dc40b86bd0eca07c41a0833b029e16942ee80d302ca1da4504861919ea06f413a822f057a233c17587ac845f06f415e8245047a0bac117821b13a21eb20f8c0d306de0a4406880790576069c0f887708fa71d943c44769918620223b2c6bd0bba205c374ce9f0edd169644386bd0bba169437487af064e19043e046e98d7a177474f86e90f111cbe01780668dd31694301c3270eed169635e85dd0066169430188950f7d180e2d286bd1d3e17722d2c5a50edd08be148822f0639169635e814f0b4a1774301862d0c7e1ba418982910f6e228c1f8470f82221b72374c9c70c322e8426483130dd21692301c6bd0b4a177430184e909f2218418983f11cfe001c11080450485180e18986bd029e169430183130dd31af42ee8e27000e0a4404788a08dbb219c0a5422f845e0aea301c109021a001c02281c91151169601985a5065e0b544aa87f08b4b1af42ee85a518ea3a7c3d545a58b461e2216ac33305a9168e19887728a8b15142d187db064e1f222d1c1c505f21d143e94545852201b43d48097158d121e29985f50c72070413a8245172e0e7e2048764821734742c4402980661e1c0148d1501cd00a63c488270052169459c40298682042c35e814f0eda039c1cf8b390992133c26d8a09090e151408d87ad00521ffa2a2c6190d7a1b7c19f833b006615c42a288130c4e127c30287090a1e1aec5ae8a3b154a0eea2a2c6bd0dbe00cc2b882970efe02ec36d82e70c06168c2a288368c070a5c05d86db05ce127c30c85710a8a1aec5ae8c130776111473b8ed303c2001c1d583f08a8b143c4b3870880530c4c0c180291289042e35e814f0eda0e7c08585448b4b136c26786df0d7a00cc07385710e16259c50445458d7a2ce42648b2706ea143c0b28bc28217209c19f876d073e039c35e814f0dba17cc25486df006615c459c84cf09b62824243810b02361514409410b868212a436f80330efe169408587ac8b4b1af42b8854581761b6c31386190c061814384850f091e30bc1ce8e7688930be42fc86e881cf039c3be40eb8fde0edc3f440e781d6039c16342d5865e1fca075c0eb0ee909862678cee81d703ac112c39f112a15120b7c08105a903ae3c180eb01ce0e7c2978261044a11240b7878888933d8c224881c84c303ac3b686bd029e039c1cf852f044a16940b787c10fb6060c179831315b6) (ReplayFast.packedGroup 6 0x13cc3804b6b8952063c2ac4b658d8a11fa58fc36d1a0d2b661b68eb694f31b9477a44798d9611e2400c3eb1001278e17d8a78833b129c0ce487985e22b62117c04d045d2126174887890330bec424478189422c7a20fc2ef13c507c620f81f08e8b1bb43a24009809e002209fc5f5027d14be2538818896314bc25841958a5e0652283c52f0a0d14162978504895f14bc25744318a5e10c2295c52f0a5514a629785288aaf155c3c045518aa21e022a9c5530f01153e2a787808ab315643c0418d831a1e020c8c1910f0105de0bb878082f705ec3c0417d82fa1e0228dc51b0f0113a6274878089cf139c3c044e589ca1e020c7c18f0f01125e24b8780893f127c3c0449d893a1e02254c4a90f01150e2a187808a97152c3c0454d8a9a1e02217c42f0f01151e2a38780885710ac3c0442988521e022a0c5410f0114fe29f87808a4314843c045238a461e0228ec51d0f01147e28f87808847108c3c044f189e21e0227cc4f90f0113de27b8780883b10743c044f589ea1e020c1c1830f01061e0c3878089f713ec3c044a5894a1e02279c4f30f0106260c487808947128c3c04b638dae0edc2db4b5b838225aa1e2c5e5078906b60d682a896af21ac40e8f630fb52d3614582a896830e8425389509133029c44c45d78c42175c0d48d648e9b0bdc1e941638a1e058a1a3ca0502ea1d345628347070529e646681d914f225a2456c27111592cee059891e966f17e46f946ab8d56283a599c2210c62090a597c1b303ae17bc6c94b2d852606cc17a82b8965717dc536484983162122590c06f01f925160c58a22903f0774177827f16562dc44a2419d8742207c0ce81b5038e0ef4003843f011a11c2115c5630d71010e6028ac5045604240214ad995b205e60bc826e93ef07244fb4b1f876e24fa58dc3251d852c66359858e8b970bb414785ca962f196438a497d893225f2467c4a7119d2c564668100962315ac36c82990d7101c603883bb1b792c1e145832905512bfe36a8e2c95f736cc5664ae986920c6a56ccad71b6e0e0a56bc2f118d92b4605b82dc8ba3193c01185d095930bcc3ec498185e607744c04ac396f20b7a51ec3850492054451e492d940a24b40bc8ac487bb372c0034005800a087418983dc95731b641734ab5887e1b5c35c4ab389b21bea558c8f501760bc46f447ad8fee0c4c3d64aa58932122a54dc64f0b91273e03d8593866a229a129c59304a51e164e7878492d725ac3c249cb93961e124c0c9810f0925164a2878490cf219c3c24a979b521e12514ca290f091f5e3eb87848fb31f643c24a959ca21e12153c2a70f091426284878485930b243c242d985b21e1217fc2ff0f0926464c887848907120c3c24047808e1e12548cd290f091f762c987dc920f241c3c24305860a1e123a3c7470f09282e505878494f729ec3c2496192c21e124d7c9af0f0926164c28784827b04f43c249a993521e12402c8050f091b36366878490cb21943c241eb8b2607aa44ec5931139260e4c18784951f377c3c2494992921e12542ced30f092a067748784889f113c3c24a7f97e21e1253ecd3f0f0929de552878492ff25fc3c24995932a1e12511ca230f0925364a6878494eb318c3c24a7399961e124efc9df0f0929c6680878491bb164c46e458b8b161e1252dcb9d0f0928d651a878494b329643c2497d92fa1e120f1c1e30f09076e0ed878483af075c3c241e183c21e121dbc3b70f09196e32d87848ccb19943c2465f8cbe1e12329c6530f0915ae2b5878483bb07743c245a18b421e12368c6d10f091b5e36b87848bdf17bc3c245eb8bd61e122f8c5f10f0917f62c985fc8db31b643c245e98bd21e122f6c5ed0f09231e2c988c683cf164c0f346698b2619a20f6c59303d916ee2dd87848b6716cc3c245b78b6e1e122d8c5b10f09196632c87848b5b16b43c245a78b4e1e122b4c5690f09158e2b18784877b164c1de466f8b2619ba0f4c59303d10eee2c983ba8bcf179c3c245ff8b2617fa52bc6290d15293613f85f50d29292e5d183868ecb133c3b24127824e034a524c403086528fe3a18336945f072c2b28a8e945b01ac4ad446585e21192513cc1913b62332512c4d30c422c6c2698a138c423722508c8cd01c225a20cec4a70339084601882fb0421019605d8064940f12845b14a0587160e1413b834892730a2c49c4a03804a38123d8c1d50f6127fe3a68891043604cc12049fd887e126c23745278742129c29349f781360aea4f7c5f313c927a637184cd0de500360068066856b13741968b3882770af415a86b50275279e48c8e7f131623de47b82bc93c70e2c705838493c303cc00349d985e602cc14d894b0f4d274e56280530082355410b486d808a21b2021c891029100a6021802893a31d3c65e45d58c4217542bd45fb8bf60cda4e7c5ed0ca61a32166c46f08e60f5416649cb8da234a24e2c74f0b1d26c66a4857c930300c42f8820c8d570a2c1958afb0dca0a2c0118ae71b8e12de37a83fb09c215d425b86aa92d7158c53f40718062126c17986db017601c24adc4c3156925162f787470fb124fe22380b5092124ce1a889b6925b0e2c1c1818b0691248e0c5838a91533874238800111511b76088814b16421b72471c0d700d233da467c81f0bee28c44ad48c380461b043f448bd874235742c74761886e11f22e8c6eb0ec1)) (q (ReplayFast.packedGroup 6 0x1c20d0c0bd09aa01b43bf800901e2126c01480bb0db6066424a89110f1506663bf80f109361adc22386db05e602ec4b88007132e22cc0ec80f3004a02f4038833b00da00241ba816502d603e43da87ab00f200a43c58af1123e1eba078c07101e21dfc0b2806d023f002458440f180e21dfc05d82f3020237a4018802b11ea22cc0ec81dd023e014a05ec0710efe1b6c05d82f3093e02f447a88b303b20774078896300a6278c08fc16107762d72078c02b031a040205ec77f093e01c436d80bb05e637a420a818d05a2258a038c77f0db602ec1798a8b0d6e01c424f88f5091e37a4290818d134901c63bf80bb14f60f6405e877f017629ec03882f305ba076454586b5136e01b40188a0708b223d459581a0817b01b43bf80bb14f626dc03882f305ba076454582870d6a2a0c36d883b001225c43bd83bb05a6143c05e80070fce03cc07887b4817b278448987ab0f5e001c3dd8737004a071c15587c100f2262407c878702ca34ea036c0df0ef101961798199093e02ec22380bd00ee38f40ac84c3169e247c08f400988a2019436d80bb01be0bcc3f1802300da203414b8a83123e39146c28359067620c40ee805300e200ac00488230b9603e408083bb104201e424f850d105a1a6c7268ad508ae20a441784c9195501b617986db017625c406f830704ca1faa032c2f30db602ec4b88065064a01b413282ce80db07bc2c1867680cb02ec17980cd03de0194147806d1576039c3c5891f0e41019617986db017625c403287e10f7209961358265000d019617986db017625c40668a83123e39146c2835900a607740158071083e0ed41988064883f0cbc3fa87e701ce00cc4ce87f080cb1b6c17980bb1b0a07740388a8306b23914029802b123e25c41da8023001203e403287c10f6a08943e1406585e601921dac7ab15b6252a100c29b04021e9c3c5426b85360bcc459844703b202f2100c2f300561e2c59d83b501660a6c17986d505c20cec59d89d901f21ee451041ff8dd60cfc64b41fd804a384a08ac2f30b7a171c2e685c1107a20e44ce81c1005600940fd800705361e9c42084ab01be20840f7811504023454243411581660a6c01582f3011a24d40fe81ff134a1ab408a813883fb00ac17981fd02b2268c1044201805220ca0fec0b3053600941798a1d03fa38d40ac86af1cd6023403b41fb85e609d43d840df85e6107c0fd826b0402037c4f6441f883e09ac58a80b319222d4a20fca11083d143635f850c86a30d443c54ad1869e2b4258ac2f31629324e3758ca4992306c41354c8b96ca1dfa58ac969162907ee13582f303f600ac5b882dc8a1b171c28649e3806212a4080426b883e09ac4f14c858b9a320635f8ce298f7143c71e46a58d4a11f263bc4751caa013402f810301f6239c4fe82f10195217e6ac885e82f706340bd805288570634215855698e715ac0eb8b6298e3128c214855898df1e4419587a498db129427988e6977f12a45df4c6b86820c3a632c4290d151efe3df804310351e363ca878d0626354a427c16901a51ea63e487a9109e1f3a135c26b1199251e4a38a450f2f24c43cb82f50f1d251e3e48795101a14d417a8b01128e34da631c51318bf1b0c23f4b2b838e2caa62ec18f0711151668a854498470bbc20f8c2302fa25741c14c5785de09fc611838298a70c1c0b84b3f866a2cfa5dec277007e09125cec49b143125ce214818309521562303c5f712e518163038605188d2e1636d8b71170a2ef247bc91912b2223447b4249849207b21f3c5f908520f9a2e5ca07017600244b1426d973a26c2106c1c505f2000c0128a030b96083413681ec817b02cc044894b017a014a255c2f90955313e5888006989713cc37e42c98d9a02cc1644c478b9a165a61ec50f0826153a4abc18700a5152617b8957128e1522619c58707fa1a2a618c42f0d2530be28e8aa4985b05f42908556970717e413f8b829857154c1ff85569223143c488851e8c7718ec613c4f70df92d962898b64984b0bd41488383070a26fc4ae4c2396e2064420f4c1f877216c260ec1cb14e50bae0de82eb03ba17bc13a8208954f158c5398aa70b1d2666122823d00ae266234ec69d0481306e1f583ef0c912a661998a98982b05f40c8805294cb1884379869f1db924be2b181c50bd624bc5324c11885e155a5bbc5f916ed00be017820a981f28743494bcf940a0e0c0c8834896cf1b645e7496787f6259a52ccb670aad0f9625480bb14b20edc24681e307c930260168b711515301e14481a9066a0aa250ac09f05ee03dc0818a1515c12d3e261852a82732d3c09c4c058882139443f4bff87423c7c50d8bf097f70a3c36c86b894af194c52b4b1783220a0c1c34aa58da22c5a3a4c6d7087e2a921cbc749072d2fde04f899286e709745e683730a4631aa5f8c4f117d713941f84be980521df25f0c4d515992f7e0118ccc832f065c0f34bdb884615625ecc9f30f8d2f5654a81dd153e0ee25e7c1dd120d2f2e2ef8e5a978b177c3e64bc396e23a0a5ddc19116e12b5e4f987f88153048c054487990f22b5a5d2c42b07bd130626086b8898b131435c4ba38c221db25cec1a705792e6e21581910aad12ae0e284aa87cb1284290805310b610ac1f24b87831e03f25bdc42309e2153a4f2c5e90ac62792552c3b715492de62a980630a9d2dde214869496db) (ReplayFast.packedGroup 6 0xbc462d88cd069a099c1c1437d84b205ea1a3c2ad1b2e3cc437942b3866a1dba158c27906562c7c0c082b10f2a18b431f89c711210ac60c089ff0f29085e60c82971289037656d82b308e101d61a382bf03de1e2c0668279078a1964368888f080638ac180897f06aa26b41a9837d084e010410b82b3056205340a180dd097e01d44e583f088071dbc6a8850f1549085e32c84270da2223c13c81ef030a085c46289d30c5a0c0433683f102e212ec55243c598861e0a1a3c2bf03de1e2c066863908060c042b9827913be235c50e864b0d221a3420985f31c320f1440783470f65277e2f389de88070afc0f780cd089e072c46b8a1d0c96100c1818a45191a2032201c1cb0c7209e4348868d048a100c02c85f3086127460dc89d08497125c1258559078f0e341e34b2b814e29a435a8aa896530a540498aa891bf029c04988de90bb108c42e4a1b843608f20b9c4a3085217cc1d081730d9a2ffc50d83f1077a18dc53a49dd93ba001a58cce371d0e107a4a8c639172e161c695801712a12c5631f83f0962700243ff491f8f4a1844426420f923e083a188c3ef06212c2644e8197047d15b63b687750ef2037c3b840718eda1dd40388770843f15b410f861695ff163c30c8be295cb072c321858e81370a3c481809b0f25211e3fc87fd0c221e4a3d0c7a1108d2b863b3882908e52b7605381c915c92b6e0e481b71ab12b5644c80051ab120a64c982bb039235623d0c7a110512b0e14a8d46951f06dc1f14a8b880e102c2364a8397a609b253dca7b09023a5253dc4d316ea3a52536c2f51d49298e2198556947b096433447638ada1d8a111c1c505220ae20e9c56d03a6088c0d248e5893610fc4724a178116249a395c72b0109275e1db86d70be208bc3c08a17000d068600487cf0fa21f3421f80bb1322349c0d088f513ad288632788d68dcf1b9c67349298396027c1d089a7145e24a42c74a1d851a2cf250ac2f707a62fdc1ee49c5974e1dca080c10100d2040a2a4c9c50a921f9a4e2c3a10d9a2712508c2f7173d27ee21485f30d29269e35989a7168114ee29d896c91f70bdc04f88fb15c127e617b8dcb0e9a237a46bc5cf11ad27b61498e9293c3356414d86b8860b2dc41c140f181e20c124ecc5e70c6e30ca4e0c51f154926de30c81cb0b1d26960e785e914d9268e1ca8b4511812676251887e840310fc2218d590772298c100499780ea01ac23949138852244a225c5f5089526262fb81c10421010e0638be3008618644ff80ec92e3127c0c7843f1429255e27883f08e5f13a4397494b88522daa494ce5f1d9e11045b447a18c221e82421c79d0c22210a419c83309a620fa02fc6931d3610c477d804f00be247e4d581ec8fb3078c029472f87e213dc3974305860a1f6248ecb670db207741828ac2882b059420a488d8952128c446491382f6155a3f6c7ed0bb21f92488c47108de0e342648d608ce7133433989e891ff135c66e47658eca24a463f48eb851a0d0c4fd48b397aa0774547488f86961c5a446c7e7108318443c8483b89fa2c4a41cc6df0de619e438484c918791eae6a987aa9063215c550883490470bbc6b1878a900b125c47547f58fa21e3c6de87ce8fd71e6c24b879c899700246de87d088b3132c22a43118caa116418847c382ee255a3e0c91d08611eee07e8e6501fd0b1e19d82c68f73193c64947b58fbe318c3f447b188e61ec423a42cf8db60b3a3d8c43f095d109617b84248f5f05a45504421887e0bdc04f849b121e1082065c443087e032a294c4c302b614a23d3cb1908bd1cde31085d31ad91c865bd8beb0a9d1bf60bd85508dd710fc24b846e8d9b128c60246ad89ce1c0234dc443111919de30880e68c0f13ec38045e5871a25b2067c12b0252033a2c1c473181a3af415d426b8dca23a413545198ace0a7435c448791fe304a22cc71702c214a2216c5e50785107e37086e30ea110562878550876b17940fa433f870a0cfc1c14359947a0e0a19fc17d04dd0b4e0b28adc81e307742f880f085a3128c24b8601183d0b3e14c8f6084d724e445b8ae7034e01e4264888e84cb195457f425589f61bf2125c4971a5908be2f88c728403159c30341c7867e0dd20d0c0bb093636f436d843f0776349c24788f5151622cc2e5825502c2216a0ccc4a5170d055e216822e823f37dc51540f982ae131a079c01b1c5103c6177834f16e2257459440e98ad2185a05ec275166d01b6176828f01d101962038702804b1d5428c400985e603343bf80bb0db625c4004806d00e20cec07884a1093601941dd81dd0d9a2a7c4598cd301ce001c143802501f21fd43bf80bb0db603c425080650776077466982f312e22a7c00388050bde00240368071067602f424d88b3050e009407c87f10fca1f9c1b080f30f5605ac26a8aa081f30aac03c89c080cb1dfc078849b01f201c414d82f3153e0764032808b00f202ec36d8199092a143c19d806d0012047c0d0820113f20aaa0d0c7e700521fd208fc0f90efe01c414d82f3153e0764032808b04d603c424d806d0e0e08043be81a10f5503e63bf80bb0db60bcc4b880070efe02ec078849b017a01b400482f3004a071c079811f02ca05ac07c87b500f2026c01487ab0f86247c155828b0f5d071e3bf802501e2126c038806d05e603340ec83610496081c0e380e70f15047e036877f023e))) (q (q (ReplayFast.packedGroup 6 0x177c22f874f156e1e9a22fc51d0ede0264308877d064612cc22f80030a42356c27e8561157a13d43bb45619ab61a8c4f886f50c461382290c2a50c221df41b9c37301a1147603d80d088bf18443be84b3065e02641918023054a048c22f878706e62cd47b382af0d46069c37a897d07f61814270445f824611042598d5b0a3a188c2708b3913e2117c3c5451d8882282437a878b0d46117e28e886908be043c48244fd8c822b9a27ac99b0e1d1226573880e865f0cbc3bd43318a3a1e2a197c0990c221df419182a5094621fc76786b300f222f47b386191b690c8e26484f5154a2cd2189c6db0182148424742a58c221df4066878304aa0a943c442558eda32345b640e789fa167a04cc32f0ede167404c80b10a02122447880e70b5230d2073c3131aa61b72058cba30ef90266197876f0162167415180e711062c9404c82250c0d02c619180b10eed039e31988f1044a0952058c0cd0b3a0cbc3b78bdf01622ed431989d511e21e2c4a080e681630cbc3b7859d0162044460440b1865e1dbc5ef859d06260334198831b063e26f44ea821b0f16250402980e701622ec443680068a6f344c41f435997be3422170c2e9051e21841ac82e086230fb44004225938200a43be87730c221db4011822518761aaa112c7730ac200a43be8daf0ede1844112876d0046132429b841311060c44355c6ab0f0d0c4636a8b8f062209ec4e1402980521e222b0c0290f1200a43b9898f0a1e1df411289c10daa158438c49c197ea1dca038c071000d0896112878a931f1df4011828b0d52333401186110eda1aae2da88fc8d531e1c350c9550f1116d65a180088b471af44c74071809a26ec01f81bf048900a601480230ee500a62d1877d00521e2c269861101c61bdc6ba8377168e1a8c37083f9058a1dcc3b68777199a2d0c154835b001201c447e85b48b7b231c11f44b78f3636ec3f3447d898a27321fbc2750bde07f2074c22101d10f3e0d387ee86e71e1c198817316aa008c3bf877b08fa32143548a1f12f90a9664682a51ece0dcc55242a58662371c30886a3051627c437a84c90c4a0a94157807b09c212cc19886f514863a3c19882af00f61dbc03c86190f0e1dc43bb827506260f3c4ee42a5854a03421b9c3310046371c09186ab0c220aa425b869f0d421b7c371878b13821bec27083f70af61cdc2ec85c115261e1c1b98a5b0b7a2e9c40789eb0ff5270601186210aee1e1c2cc89c108fa1dfa25bcdc7096e1bda445c6e30c220cc46ba86f7096a0344011877d08fe2d543bf451f8a3e1e2a320c88b17110e662698b471ab62c1c1cc864080870db436f896f0085070e0e18b008087010c3b747c184e208ea345c7c10d1520a635b882895b711bc6878828850b110425284e508dd091e746876e80c309146308247050a089c03083ed07de3c4c283414d829a1dba439c49d0a36155a159c2e919822eec19f42b1819a0ac415946bb89d632aa30bc8730edd13063188a6888d302fc21f84c5098201dc23486ba8973093c30b42e585ca12e443a40b5816a1eea537cd050ef913be277876e92872a3c56d8470921711045fd472f8e5e1dba458c6df19491e7e315883e8c27132427a86131671195e3cf890a89db13b43b745b7928609c4537823a801f1b6406f800f119a062c0f18a230d6a1adc2dd85b71432196c300400f813a0bc432b81031446003c56f44c79162291a243c51b090e131a5b7c2ef170928e62788a3896b30cd43b94b57843630545254a41874a29024d6c44313592d5603c807b15aa1baa5a9c91f105d2d3e3fe87ff02da1e4a5a6c6950d2217f432d48e380fa01ec3f34677969a1dda315c6ad0c550d0e1a188ee82a319dc3be40c982a2238c37580c88c772d4c3be462b8c5618ea4b9c9f30eed152e3ef8b550ffd06be60a854b035d210e0c78b588c5718ac37f4265908620920b7c44d00521e2c5b7816f0ede25cc5a7872f16ae09944044c339012235c3ed472f82461cba617c8d70ee12f7e1488773052e0a1c5ef45e38fc6178c4174c1f80461b243ef4c098b520fc2602c02319392ffe3fc87fd0066201a5eacae105762f4e1c681a711110296052876e8a4f027c72f8c7d0a4d2e1e1cb857a96eb02cc3dd4b6b887e126472f493387421b344e845cb851e24cc36d85ca94b710a452d4b69985e1e2a31dc63b07e12d9e2268b538cee1de25a7c4fb12e5015638084e700a9172e60485ca8307060c3b74b4184e20e2a59ec4c909b211d459dc0990edd217e42f876e960f188c74248cf8742233c04684431a1926be12b820a845f1b5c1174201952a17ac2b189af1462080256ac4f50edd2a9603d876e83bf077c10c8bd08ea71d4c72148df904e0c0c46f40cb806e0134065418983121dba06eccc31d4a069c56d80dd08de0e342648d410afd2a4e2e085d30cb21e1a53bc77703522c1a4ffc36d05f624c43e245bd8b7a17042e98787085e196434949df865a25da44dc32d1135274e60a8ba893970bd44f349c7843a0a7472c8277047926b6534800692f30a4c7b048fb8742129c04f897911f526262208ad492ff186411e497d8c7229da4a2c7bd150223e246dc43f12f923161388988912301e422982bd034e3aba240c5d31526120474b422f845e1e04003488f8dc218745f147b381a60594076466d831e30622b9c6c311b5100e17a8a44878b) (ReplayFast.packedGroup 6 0x83e315856f090a19743af84bb09ca13a4363820f08f6247a107c4850cba15bc3af84bb0d8e13a4272862b041e10a42f186c910e61df43c480c70fd205b43c8475f97021216402875f09ca2da435f84848d9330541a986c88adf18e43c188030ade17645d58659147a1f32401c77b100621ac1c9877c90d718642648c450ef9201628f86d30e291d7e205875e9007139473e47a18a3e1b4c40246f98daa2622364c54110063052341c6bf15962d3a340c61909922e8432dc62b0f1112fe30c8a0886df0a1c364420f8c162fc4305840b07e21df4274865b041e12fc17b82f505d20db4341864b0c321324340868500fa2e8432e8c15185e2ab43ff887308b618e41b746858f2e235c3c9465b841e12fc17b860b081618ac3d283f109ca13a43be85c380fa034225fc20f0c16192c205862b0b860bb417c8beb097e20bc61986590c72054225fc60b0816287c2e1820f05da102c30c84c90c562e4425d84bf0cb61bea340c61909922a9232dc683065a0ccc4068a5b1bae0df42ab45c38c16102c31583f109ca13a45a9877908f7186426482b386661bea107c20f0566083c147847b15761de431c820f08f618ac305840b0c321df40a8865d0cb2196c4358e7d09761b1c2e1883e8cb7132437d8333143d11ee315860b0816186426483f109761394274877d174620bc5d086d50e320d6c406832d0dca1be2107c6390d0a182c340840b0c3213243158a590cb62a4c12b820f07e213943be88470f421b0c5d1864b105e2e8423d86588cb7296431c860b0c96102c30c84c90c56196c10783f109ca1df442387a1152a1f2c41788d7154b2e8432c4a958c9618440a8878f0b8a196232dc64b0c56196c54a865c94b31a14340864b0c3213243158a5904ae196c32e8a93152b2e846194a5982f62962549c1bd04112966341860b0816296452dc4a5093e19863be866108b9083e60a8b9e80570964337820f0056292252bc189071503de04f8e2101ee350a524c35506a6014a51ec5ef0da21c5438b853f02c2303a50fc4e907e127ae1f883b9097a304a4eecb6907e1200e32e871a8b5b1b5438a45a18ac62fea1b5c6d506a21c62127c04f009a0dac58b415f8db21ac42d085ad049e39641418c30829f1fec3ef87fd1006053c3c940f982be03e2150c003054105062b5814092cb29dc3f048f387060e1c466830091c7307c38548db91c62a2244ac8db11e61d222f6c2fb03020e2a0e8c143048a074409044358bda225216ec2a50ee507560ea84a7006210d410380b71b56259416e4801887e125c369851f1002304a4ecc0410291019616d814b003201941d949d5808205324e6c5ed18c9271e63a877c9387179c4f7868a937b2cec4fe49a581463562110c22107de398c18c81590239268e2728952933302440518006931f13b44a9498986b61c5a497cb3b15aa11d2494c60f0489245e10e800502220c7a489c49111e7057c29548f1821a001a00ec0450039233e325871a917b043473148b38ad2197c38a85bb0a3e0ee2445c04100cd220e050808f000d21fe38a8a3d0e3121b627783f090d30254044800690c3154c5bc817700a51e2e27c83f08edf18b42d247078cba1c5a0cac64b0cb21574365412382460652283c1230a0d064e09181928157048c05540af824602ba025c12300950476091811c8287050c3b7414982921dba0a5c14b0edd051e0a3876e82ef05dc3b74187830e1dba27dc4fb0edd13e627c876e89d313a43b7417582ea1dba020c0410edd0116022876e812b02543b740a381461dba050c0a10edd04c6098876e830b06143b7417f82fe1dba0c0c1810edd1406280876e811302243b7409181221dba047c08f0edd025e04b876e809301243b744ff89fe1dba281c5030edd0446088876e826b04d43b74137826e1dba084c1090edd041e083876e826704cc3b7410f821e1dba086c10d0edd0dae383836a8a571c1c295466f8e0e19ba335c7070cd514b6383852c8e2b1c543c547198e321e2a38bc7170f151c6e38d878a8a47148c3c5465f8cbe1e2a331c6630f150d761ae878a86bf0d7c3c5435586aa1e2a1a9c3530f150d861b0878a86c70d8c3c545258a4a1e2a332c6650f150d2e1a5878a8cbb19743c546558caa1e2a32cc6590f151c4e389878a86b70d6c3c546d18da21e2a369c6d30f151b5636a878a90031264479434783520d1a0d6c289035911a614d846883430bc40d047c38d7a1c22206c3ed081915160f785448d931b24162432f80020cba3e0c4db13451efe1b988b28c0b1b0430246cb8d96311a0cdc5db03351e9e0dc89c68b970bb42e54781894e24a2387c56313b11b1e254891288b306e4363443b88761162106c5f504190f962f483e48e1b09e43df46dd8dbe1c2a357c2f9125d1aae0de87c08a4f129c29341df8372077a078c2ef01e1001614e80048c83158c4d24115822a23720fdc5f503f5181e13f8b76885712a421545dd8bce295a2ebc0990bad16a64b289988b3f09d43864021807e00822cecd59122d13062b284c085cb15c4172456185222622225c6390895150e1788ad08a431b5c3c0405980b2292227ec6af0a7e150c67844f58c561e1a22fc9a7119d0dce0048a9508ee0ee2197c08d16e90c8e3e1876e854b0a942ee8788854b3234308877d054a0dcc04c8611065e147444585610552069c152877d0646)) (q (ReplayFast.packedGroup 6 0x2f5a089c51f100a154c1be8718806f1dc401b877917461df40bb8a1f15aa044a0bbc783006e1de45d1877d16da05dc0c3877d15aa21d43f980a515b6320c25181a70a6d061e2ed81a91ce21e1a0bbc783006e1de45d1877d15aa13f420584e3014a2b6c46f880315c2320c25186d502ee061c1c682db034e2a3c029814b12da01bc1b081e305cd138e271877289fb138c3d18791014a2b845e98c8289c7175c3c343af8142001a089c0a515b60ebc40188291326320c2a68177030e2b0c08941318262014a1fdcbdb0ab2154c217852309fa0b7c02943af95aa31c421484a302ee061c2a78053066219743b78b150b49066e03f8a511dc22f1c3788acc82df17ec37d41138b062d3201bc19b006e2bac3ed40378336060c459816f12d21df4461862b0fe600dc25484290ab2155c3978523022500de04b862b0f0600dc0d382bd05da20243618bb1075e207434b8896806f18ac41f8393012e176c0c18e6d0cb22da40a681470082011401b8c5d093e216458e873b07f615fc2af84e3096a280262ec10305da03ea5b4c4c9163a201442c4969894a21ac468cb6d0fe5230e3c1819b1166176c0c1878704be1e2427d87050c3218cc32383f106623bb4209867e82df1e0c0cd88b30bb602640d48e710f0e18ac468884d118605bc41f48c38352176c1c98d989167015441745338da222ca0cdc7790dda1e0c0cd877d094a24bc435838d11a21e1c39b88c30a65234656a818318e22962461c19b0efa1294449c86b12d1222e4618c451809216e468814c83371dc43bc81831842066c130c4a9085215642ab847b0a462f342d2865d10b6222c029419b8336025c13081a7057a0bb43ba8bb1100a1b0c22e43af85222da438385fd085e09ec34942618336025c3388783112631741308c0b0ff50986312861f0bb60e4c13083ae98bb1e0c3bd85db0d860afc1c98c038afe1a9c666489398062da44498ae3101d2da632c8291150a1c1c5b48c55884e0fc20cdc78318aa1dcc04c82a9055e066c22989f098ab06a43b94c2192361de24b4c9690ef12c1e14e88f092d31e0c2eb87728e0f2eac59280528dc72c945568b07029903ee2a980fb0a3e30822fdcd610de6228c1ca86e30dca17ea1afc64b10090d7612c835f00a50b7e1ae8706823f0bbc06f83451862047c60a40c586a20bbc06f86d502fa30540ec896905be0a6c1b5851f0189313e23d854e988f0bc462e4b99866a13745cc426984d22f34363c5230d8d0a0621484a90daa0d6c37c87190cba195429183311e860a02622c0bb10012d7628f8b5c988706241a58384826b01144cd41319792086c556831d053e04d40998131000e1d9c00d823a801b01040a68143022204342828b49001a08740034c3d871630d61c28c3386aa2b12618c27105de0e02549c1471526053252ccad5094a2cec52c4c2f8e320e1c60fc52315892bae27d87008c1b140421f8aeb0146313a305c60d0c1629fa14ec29d122d304e08889d902920d24119831c981f0d2c38b40e181c22582606ca490e3130261a5871897f713ec3824b5586620daa48acb550299070e0e18915056d248e13789228a5b14b42ac4bdf85ee06041c2838b06aa09ba5ddceed08f61a422a3c3870a8e1a425d8c64b11ae1962129c71b06321c6412986d097570a445564803814a21ac56a8ae10946200a294c71b0e2e1b4c2944b9f89fe01240a64b8f814a3a925c2ca4907012e0619d847f18aa143c46742e186a21b54170430598b605d40c28ac506092dd60c2805296df0e0c1c2826718292d860c88b6096ab06240478eed12b60522089c6550edd0396000810d022622f4072898f08e23d0c70e4b4d80a62f345a64b2586be2c92556c35d15592c96084831a960f01040294ad18ef2262477386190ca603a433a87768027090411e8013009525ee19d8a4906960d4421787e10fbe3bb4146851f0d9e1fa22a4c7e70742269c366854903721d3c534897a953b063c2ab487786a21b5438b446188c20eb447a887693c315940dc8a6913c228ea29cc1690a7124a63688a4915a102e624f852301711f4e04b82bc885b147c38c440b85ba102c14786110efa0a4421685010eee1dd419e8a9c885b0b741478291085a1f4c3618809064e1fda474c92904751f4e16e828f10dd10b620582dd09920a3c143842d19991a5e3e9881c885b1a5c36186f71011102e380878905ba0a443bb82dd0c221df41498295000e23e474e87830dca0c9c16e829505260db4308877d11f21d9c1f180cd000e3a741d182db1906290c3c3827511d2091218ac11107e106fe02280a30d6e06fc13a824504763034316831507e213b40a543ff871a10b201fc5b1100a0ee2006c03f08160ffc00682449603028c5d8814c95bf0a0c1c44ad18cb21c5a565c35107110256022809502992ab610d8318940734843d242498006355c1248a02823f0a5c0ec811f1c892a96020804506922f24003829f021a2ba254ac14d028e343c48b8a93808a23c252dc29715912966401892e947b12942798b3b09263aca50fc2dd0ed926263c4892102a123de17c88f683670a4c0d982ba923f174c3c348738a021c022f2cc8308e2069c2f2486b814a2b5456d480385b605323afc65b10e91b26086814688d711ac719452d88f6155c34884bb0a5a1c4a2f1c47b0d1915be1998be8890b0a1c5b7447b8d02) (q (ReplayFast.packedGroup 6 0xcf63c185db006e0cf429d40fb81f603ba093c32d148503ee27b8783019a03ec068812701a60494271454791d20fc22a0c4dd00fa284a07dc7830c42176c01b8a4903220d2c1b680fb0efa05c4264816e89ef1e0c2ed80cd006e0a8c0d484fd14f20c040cd80fb188620420f3c0b70a86079c14c8e8281df03bc27b876c8a7706241c34537900e19545f844fd83520cd444344f7806e13dc5b782f10ee913de1a8877481df03bc3c4442787e2106e368865f0e2d03be01b878301de106c0c684270f2a0cb4372878f14861e8c5d8827906c630541a984e78e36151c1988e7c86c709e41c3835506c62922213c18f05ee30f220dc7710f0603bc200cc070ee50f5e2ed82bf0c42226c4b2834b16de0c040c784a519460e1c33f8ac5082614ea140c3d70fe103be15f803706da1e0c0c480fb01de0a043cb8c3514ad0a060c6877d054606241b6840116de0e1c17b82790f2a1e1c3728280880306343be82a303120db41aa8a49158a295c17b87950dca0a043c383d797620d8e21784270ede2eec19883f08503176c3108a4302e213242fd40ef806e0afc07d87830ee2062414080ef06c30e1c13c878681df062415f834b06aa29241a98ac507160c0407784e909f21e1c5d8842f0ede0fc2077c041029a276404480ef12b62182140c5db031218841408387067b0974562867b0a46233a140c6210bb60afc0c4836d06760d2c1aa8353158a0e2c180833d01da05bc14084c90a3e127c430433d8fce01cc5c5428181da1ba43f04273831e0bc41a883848193125c0644127824e0342130cac50a460daa064c51f100203242a94259982a0e1a0c6c34b05222eac60a89d3070e307c12940fb806e062440180fb0602292c619838a81f72b5401b8189094a2cec52c892f0ab2051c1eb80fa82070d2c525407185e20c1201bc07116da00dc081815d902e1de201bc7790206102c15280cd00e200dc0a9c773022718bc05c41038eda040c3b9807111161e243bc809900e2129401b878302261e1c13a874b01f20984200862d13b9044e39b8a4309c60e3435184c9157a11d2081c071094a00dc17c809f1c421854237810317e205ec2a0866312561c5205cc0a5104d01c601b87790efa18443b6833d006e06343bc87830efa18443b686610da6127c08984fb04e6127c28f88050da61c6412c817b0aae104c32584770c561e1c2e986790c3201c4215828100a6057405c82f9083603aa038c49f0a3e2014369871904b205ec2ab811309ee139c530862b02a610cc002807084e702640408272867b002436085b484c319642f78692831b06340588778831b1e0c01b87790f120d8c24f851f0efa0cf43c3827506c2063414087450a6e147c24f8787031a0a043a2818304c2154c2648a0c831b063460843618852313c5bb42618f0e09843bd433d8efa188423b800906c20ccc19e43638efa18443b6877d06c61554004436386c61e22130c18304c10d8e1b0833309ba28341b184fd0f0e11243bd43658666138a1b1c36106661374271878704ea28345fa86fb0fca18645bb436186b627021aecb25155a014a1adc1bd05f21f4a19ec4dd0df5054e31586d30a3e127c08988050e3213dc12c8153113e298a140c51f0da620141ae871882bb1b4c28f88050e3209640a9836502ba278a0cac3310e31064e2e9862109ba2a0a07cc659141501be148870680db025c49882bc80a30a7444187bc806f1dc419e878300da0a043b6877900a200dc50f8b6d00de21d407c885906b619540ca81930a990d6e1408051006e1de40368a1f16da1db419e806f10ea1b541ad406f96da19c40378167103a0c94791433d8ef201b40288a1f0eda102c46f4281806e1de4028806d06c60cf436a878705021afc32c835b86c21c5a140c77900a201b43c180370666176c1b1833d0eda059c3c386d506ea0cec140871680df1b54147835b0df222642b08dd7176e2ab45e480070d7201bc33485a715710cf650f82df0eda2a643ba833d0eed0d8e3b683330e39064e251842903261c821b0c36106c6014c21782e7066216b20c9c33112ae064a29dc5230aad0b7e14888de8503192c45f865881bb257c404406d8f0600dc3bc805101ba0a0403684f5006e1de402880dd05021e0c3af806d813e0a1416f806d07f730dc625406d813e129440486d500da30e40598e7e85bf097c04f84a5163620a456d847109e62fc41c6881d0a760a443688a9085031e0c3bc80dd00a200dc47e87870c561fcc16a81a905022024622885905be18ac32a865d032a05ec41f8bf118e10b7e37c867685031e0c3158b8b0fe503760288779006e1e0c14084a512be1dd42ed833301ba15cc3bb40dd813e0372140c77900a200dc47e87870f061a5c252854f0eea1b5462286f905be19640bd83bd050219545f883fa8d2f29dc3b9454f86662e2c3b940518ef21df4308876d00a2153a2ebc65b0f0d153e02a87888a9b015441f40518f061df43bc8037066613742ed84fd0f0e153421480510a9e1afc2ae86fb0c322f942d2454f8cb22bd44e6454d866614de26e8a0d0ef513f619984dd09c7188437d419398e210a40aa81930662015c173865507e23d0c31f841081f3147c400843f092e2dec1be83f109ca03e42a98b7903250df632a880485cf1dbc62a41e386b62f220c3c32d1019014602886c682ef06a42ed8afb0c32) (ReplayFast.packedGroup 6 0x1941d982db0cca2c046e880f282471de401b812302d600ec5d7814b016227140de81530f2a05fe20587ee82a71e0c2e986c3187e25120a5cba7029623dc3b9414b88a20892091c7790076048c06682a50c22102c0a9877c826b0a7c45e412380420afc3bc803b0f0604d42e98255021f140438186330c32039c3c1835b1676048c1f88441092628dc1c6857b02fe129c03283b3021e0a82091cb3b02460fc209ac779007600dc112835b0ed9048e0888123026a052a0bec393179500863bc8037191a00843c44029837a330a010c779007600dc3c1833d005200843b685c102fa06fc6708773128a1dda0dfc33309b2020c4f88577055105f63c3835b0ee6176413a8099037e15dc0be82a9141e27c4264820f05e60a343bd420f8ff6083c3fb41bf81322cec5d38ae30df61bd426486a30552069c0df82b2841f129c18c417d85120264154402180521db4010817d0c4a187c0f7820f02fa11341ad8773013202160118b190e4e02140d3857517ea1dec2cc8980810b021415742b38fee203c17980bc82fb1db4226817d01060cfa0bec0990df61bd426b84cd0d3e1b845c340218eda07bc010861f0c4a083c1ad817c841f0ccc5578d750e7905f6010844d0ee60264071cb190e4e0f0c0428579055d00863b6808306b60082041c4d905650086571844d0f0e2cec01084c9010602646e380990dea1a8c15584d713d21c7c3a84083967606fc3f040219ac21bec1c68d0906b20d740be804100422c1c0a140298efa00a41a986190c3e18940de82a30f0e09d40718083041e0d6c3ca8245008201ba107c4d302d60ccc107853c8107134c1c98a55151a10ec199808286a71df4014876d06b60ccc1bb433d8ef200dc01d87830eda0cf419f84d906c90cfe1ad8772867b174c3108099144a138c37a84d709b21a8c20f871f05550c6659d8d0f02450c3627f82e789da0fc2163c245047a010402288c71d2106ce0d98c88851b129c01885f9166e36fc59e827b93560f8a0dfc123037e266a11cc6ff13421c020bbc07f02ed04be38086ff09de30da01dc7790076255448d412d81022f82091c17d0dc500ee01d8779191a00da01dc7710f121db411c8779024600dc01d812f09b20ccc096412f8c0603d4264812d92ee1dda07acbf7013e20a456d8473094e0b6c096814d158603d43e9412d813e2b6c253882908e62aec4fb80f5173e0eca043c58113620e34264876680770a4404f82a3089a00dc44c856115762fdc13d80e509b205ac199840f0676375c0828119025a04bc60b83f3010e00ec392872884f72fdc44c800684731de409180370f0611343b982058bb602640d48d650c3e189445c82af1aea27c43ab84d90e5505fe2ad855d0da21ae20bec17f06b9048e3c4877902fa1e0c3be8037044a23f43b6816509a614f407187c1040a1ddc148806f137e048a102c8a302fe0ccc6b98a0d0831080e4f88ccc82fb1e0c01b817d0ef206543c487870efa134c3e088a3040a080c0b583330a7a2834107cd75083108160718776840701bc14e827b110600320cac8fd0ef105f601b812780521de208ec21f000d00de02a803681f7247c3c14037806e1e22077c6d3085900de077803701f6031617780c504e22b2a07dc11d006e03ec3c38127067d055e5458cf0824f03bc07d8787023a00dc13f8127182a19742734127806e0bd417d8a4a81f7047407780370f06053c09380fb04e22f3a07dcc25029e0bec5ab8a4b063205f4358819501f5053e138853a823b055c08e803714920644077835512ba0d441a58203085e2eec776865508f61a545b0847b0c0e0cec17a82fb0eee081420686e5065a08f410983f1061a1394146814e8407055c01b834b0f061e1c093c7770dca049a0abc11d006e29240c880ef06aa25741a98351069601040ab8203085e0df4776847b1169080e01b80ef06960d441aa8a4906a604740ab86d316c206444ae87830f0e174c3108203082619e4325871484070104776806709f2080c122823b0c1e19220abc95d108601040c8833b041e10bc0ab852d1dda2b54256420f808225743c187870c42083c37984c913b20534035812107de306c45a411d806e2924077811d16c1083e35186e51a161b3c409411d806e0d443898a49032203bc1aa895d06961e0c17a811d058e1ddc372832d14861e1c2178691041e25ec11c8afc858f00dc0778331149206441aa895d06960104140853f09f2019c1018546850301044ec8a2d0299047617d82f50e2629240c8834b0f2a31bc3728a4306c61e1a07dcb5706320c7414f811c81df1e243b880ef01f60b1c01b836b05010b1e01b80ef01f60a0417087730f0600dc07780fb05020d442918ac50a7606a419a8d6a850300dc14082c70e360b9c60a836085cf192c32e866511ae201a163c523158a0e1c0b280d28503033401b833b06960d545248ac503220cf414082c7100e10bc1738bbb0aae3bb432c84c908f614dc34a877d0bfa01f424e868285cf10bc198871305cd0a0601b8191158a01043ba82810f0e2ec421785a5041e245219eca4903220d5456280cd04b30a8c5dc40fb8f0600dc07d835105c21dcc27e853b04ba2bda07dc7830c4203bc01b84f701f60cf42a0877d04b21f7c0c687f71a16049a12cc6210bb60f5c44d854d0e36192c33d85c504ba199412c454d831a143c28f8c5f1025))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce00686bd15dd006e3b883530d52134c006878302a2006c0798155151a01e4493877282ab00340a886a906a6006c3c381550ef603e440f877482ab03cc3c3827909a6003415f81550fca1e6449381bd05ea2e845518619058e0284047816e82ab03cc3c381550ee633d449341558bf2003463182bf04f21e443ce8927037a0bd44ba800b1b260ac40bb86d703b6111c03481548563003436f88c712fe2f8a079c78704f21ecc3b6401b86a61aa43c3878305f60ac400d80f30bb20e4c53d877281e70ac413c84d3001a1b7c3f281bd0e9a285c079800717c61bdc30c832d079a203a00dc0df05f609e400686bd0f0611242fc80310fbe07f44d58c63000e1fa4290801b187d0ac600682b111750df632586dc86eb2d7c489848a86cb0bbc18243638a1e1f0a0b0cc750ed9055642983d102aa05841c0436183ae27d202ec2f501be01744b8809f0d6e22a21aec89106b303443b643538c76003212bca7f0c162d8c12b866a867f12644a6860c8543062456a8c7084fb0bd413f8a5684db027c710861484ab2a7c0034251943a207211ac7830bb6027c0068c63104a10fc24d86d708e20e34128822f93e62032108c00d0f06318c412896d087e126c49241bf82f21ea20bbc78f02df2cbc003415396ce003204dc5110ca1006e3c185c10fda08bc108801b135101be44a806f0e91021e00686bd0e95016e006803793121de2010c091000d003601b809b109e026c01b81530f06176c0bb802100b60a8c1b681bf0c4205bc0068cf50eea176c31089e905d209b415e84d7034e222430d82a0801b33d40068087034e2be436188d50eed021e31085db14ca021c2648bd4801b33d41b682a30bb618840b786ed143a0034408416f89a605ba0dfc02100b606fc04d803702a605dc01080750f0d064e05284ff07522b82037c4ed0986051a006c00d00dd054e010805b02ee00dc3c1817902a6279c0bc82350f0e064c3be423582f209e402b8383069633843e441538042054c02d41f9814a24640fc417985ea1dc204dc02100b61e0c0bb8037046a09f43b685db09b20bdc3a6809b0f0e18840bc8255120637ec408834b17920f7212ac32d09c508d60bb805b00421e0c12a85db067e18843b682f7012e1f4c0c081a714d6216c020823517090cfe02d80210f0e2f7c3b6413186da1e5c098878f0f360aa6052892682630d6c07988550f9d016e3b9805b026205dc6dd80368263016c3c18177004204c418c80cd0f0e2fd436a835103360a5c527835d030a1d4a0cdca790eed04c601b817700b61e0c01081310ba6188451289e9033606a46cb8a650c36135c150c3b5072d066e0a58020826704cc18e4131819a052c0f781a90bb60c0449c819b05420aa40ba818500a60cf440d813110950cf632e887685530a841a88386854309dc13c881b052e0d720a5c77105de2fd2091c12304ee052c562405b82ee008401b878304fa0aa43b981a900b6136459f405b8352176c49c805b0f2a0c643d18a2514ca22243cd84c9071a0a843c6876704ee0d7218cc27902450aa6154876c85670d2c0f78279176223cc38b86b115590aa63b9802105e22fd2032c06510ed09f612a827d0eda05dc01b8021125a33843bb4255804209f412a42a1869604c41c0427d84fa1db2098c34b02ea0614098429f830a0d72146c079116e1e3213ec02105f61dc212ac05b024609c43c7400d84ee0614006405b8246060461a4057837a09c417a88ad07160d2c52485a900ae016c355860f0b6d05de0bb8789006e39743808255025e22940b486990ef909564aa80fb00421e0c37f82e10c3209540d384250ed909565e38ccf0af905de0bb89210f1108462f88210841f012420841d18da215a432f85b2825b06a4096417782ee07443be803700421354107876d06d6143c29c420f806e1354010878307b21b44107834b0eee095446d879084ab37741948b0a841f292c38c8165185107460bb877303a200dc3c181a9025a1df20e8c0210ee20bec5a08b0f031629220bbc1770f11070e13885ec82ef07440e1877d0f061dcc0bb876c83a3070c1078021030207bc38084ef0a060fc4319841b0cbe074410f8868841f00841e28c050f0631040e141d180420d2c1aa8a49158a01040e841c380421dc441189c0837f0b843ba417f82ea2dd20bcc4d31505054e3b882f5024609f44ae814b949205d41c2412387060e2c0c28a48821f0bd429a8883038503e61ec878281e70db4036409b81360e0c0bc838481370d544918a4880cb197417883510daa233456f81e700a500f63c186bf0aba174c2cc403b8ece11cc34d82ba80471e4c15287de804300ec3c1802100461e1c31e83d901f1008e3bc8021007600dc3c1812300ca05ac011803d0c5e06f40bf8792807b008c12a82248047033401181bd05f234c404d82bc80471dcc2e98023013205ac1ba822501ce00f40798af100f20fc42758a370e0627f41c6861916261a942bd40f38676174c3bb8bc9114a23945898bf5052e3204564403d844a039c3b9802302d6174c04c837506760de412e86330e061324550803d0eee283c0d38bf50ef630fc4c0403d87de16bc60b803c80cb1de4010803b0f06174c0328255016101963c186ed006e0d6c3b98225013214040738b3b137a1c0c30c86331aca069c7ba838d0af6156c2ae86d1021e0bcc0ee898110ca) (ReplayFast.packedGroup 6 0x156c35c40a7943e03ca035c02300d612940ae876c80d7003401c801f004601ac06987830bb6029c3b58772814f027c56d406b80b6003401c87830046007c0f781130ee6029c14780e909921394278861313be0fc4416880d150a398c2b085e500d60882079c0230ef103a600f80390eda1e0c089877319ea2b6a053c0230072003405380d38c261de2053c01f004600e40f783030f06044c3b98159003e008c01c800d0eda1e0c0898773014e0baa02dc00d00721b7c00f8783004607bc338805b15aa034c24b84a50946290c30083b901e600f4074813d01ee02941478bd481ef2b5467c87ab0fc22a4c0c8832281d30c0c15880a504521de2069c05b004600e4449801e80b700e43c18621001a008c50483330ef100e602d80238072008c56a80bd12961e1c01184a501ee034c079877281b30d245d4403980461294069801f0f0600e406c84010ee9036606c8023094a034c0c7801f0f06306453b88790fe100e606c865b0071036601184a501a61e0c00f80f709fa1dca069c09f05ee372c4a182bc8127027c64340678f5a001a01ccb6d10e9008e00f87830bb6036407b8129025600e4251806715ba008c414899315b6268c4888471099213c47a18619071a001c4ef8093052a34f44b640938126206c13c87848127003435e8c1701d20cec1be4023801a212404980d304f2008c214824f09ca13c423d86910ed2004a069c00d100e27cc40d40938126128c56e878704f2008c23d83cd000d019e06c87728073036401c88490ee500e609480f701b2034c3d187910f2609e40a080390992139427889df07e22a143ca403981a603643c8800d02521e8c3c982790282049447c803913e61e5201ccae105b620a413c801f03de0a4444c858300720ecc12083fd043630544e98067069105063cc801f03de1134006878313e6267c46b85fd0f2a1fac32585e3014d04960db8293003e07bc006856b13e61e542b0821d034a057c0a040d3803e003407b812903de05bc069880704f233d409284c917e21a044ef81af0fee0e1c1a48a85085e17f434a4125803e1fec3c185db156e2b82069c00d01ee055c2648b3901a20494069415782de007c00680d100f22b844b9838d00f21e0c2ed800d0d7a2be40d38c02814f2b6c053859d036e158410e815682df007c3c1800d025203640f787f106021f7c13c8bcf13e625920accadd13161672083cab9020e1f62094c0d9025204ae0ac8772825303dc3c18621001a28245d08129025603543b6415788da055c16d824282b3062440140d9803e1e0c07b80f302260364150878681b31e0c00f80f7022606a449c80f302b22b54386801f02de0364407416f868a14ea0acc783003e03dc0f7811315aa06a449c80f30e1a062412c411383520cd4157807b0ed903ce00f87830bb6003436f81a90d7a07bc226867114ca188427e8eaf172a186c264859b1dba0e34270855b0d4e12d415683470e1201e4325875905a103663c181a9076901763cf883c805302340598198803f1dc400f800d0f06017425180d901e605643108113043200a43b9411381e600343c181590c42044a0acc00d01e6262441784f318da14bc0038a3d036205644068ad705e607520acc00d0e06266c10e8bc914ce191c18f815913760da4598804f009503ce0c782fb177e00c40068783126e30041b040d9801a036402e84a3003e1e0c079862102de077410cca09040f061c4358cf90fc1061e199818683bb00343c186210ba61af42518ba1099220e43278a8105622b742ce416f803e1e0c0798621001a036408940f380b603660ee80f302de212406c877282df2fd40b740f381e605ba07bcb6d0f11017600f80f700ba23dc3b9878300b618840cdc00d02273b9c3bc405d803e03dc3c180bd094a01740898621031e00345048335065a291c01e87e106922a0449b88188227066c46840f7803e1134006878301ee0db44c4876d0c420a942058a0917420ccc19384c902261f8401e87e51502266410387df1526276c19142078f0600344c486210d7a28241998ba10dbe0d046e986e7096a13841c888850ba903de07b877903bb066c4e588d08337308c5fa40f781ee272c3bc40f78ee603dc3bc41918436120c1ab8def063903de06c80f3823e2fd206cc01f03361e0a00fc01f0ee1008e2518add054209e4638859d182a06440db8219047608f431f804a803f1e1c006878304ea03cc35e8023094a007c2fc803107ce0e6c1d1874b0a12001c04680f715a2036207bc023003e1e1c224877281b3268c1f8401f803e008c252878704ea0b1c06c809f037a0be407b826d1c4211bc16d8987040e11ec11f88c70bdd036600687731af21dd205ec18314b1007e01184a50f0e09d4179801f0bf200c405e8dbf04f60f9a00fc023001211dc17984a50f0e09d41dc82dd0bde1b6454b81dd07ee04f43a382e301b2007a16ec0090f06267c3bd42c781e61de20e3c7e1038e10542d14023801a03cc3b685d7058e03e401182dd128a102c175811285bb06f400682dd1502226443e8006804700341a981f300450d4e3f18ba70ff10bae16e811b15310b7611787f8858f1e1c07982c70eda0a943bc42c781f20bac158c76d05ba1f8a12dc21b04b5071e3f187e10b72071a0bbc62d0ca6282a079c0f302df272c3b940f381e61e1a0aac9d5069103ce0798c570ee9)) (q (ReplayFast.packedGroup 6 0xa94102876d0132038c0428770810f1e0c00f801b054a081404c800d0cea0c3c19d877114b61dda033c1290076006c3be80670eda257c3b9403b80361df44398783010e003403680fb00361df43bc803b17423b9c26480670eda03d43b94067991a007a01dc01f00da00ec3bc800d01f61e0c33a801b0efa026c3b68205167602e43ef87f710522e3c148889901ca019a05cc1f30019026e03680fb0f06189430f8621001a1af400f87790dbe006c3be80cd054a102c05c87df0682026c471403b807601b4097876d0262066c07d4131801a01b407d801f0f06006c3be877106b61f8c3ef834118c61fa424d89d70fda2e8459e838d058104be00f8c8d025301b43bc403b80da03ec3c1862100761e1a07dc00d131220ba01dc61917ea00ec3b887830bb209d42f78f690d2900ee30c877100361df40bb830d0075039e3e282df0f9100ee00686bd00361df400f817704ea282c32588b11c5e143c09480a5105200ec16687bd05b61a72036c01b0efa00343c1806d0212300400686bd003e08c403680e7003e140461d80fb02121dfc19f80f394ba1dea073c01b01ce1df201ec03d000d039e0068c8f17ea007c00680f300da140461d878701ce1fdc3f08c63014a2b6c4098499020b297c40740e780da1404082878301e6176c38180e7053a18cc0968f75071a16040d38af90ee504b605287aa820b01b42808af281e7006c079877c80db006c3be878300da04142ed876b0c2e1dca094c7e90e921f92082c06d06ca1dc2036c1290f1201b4079cbf50ee201be154877280db1dd400686bd0f061d2c037810519ea1ddc1b6806f019a2fd403681ef01e613fc2768787150a0fc2079c70d01e605d40c280f900a60d243c3863f0c5a086c18a831c81e705340a380f3008a04341808993000d01b600686bd0f06007c36f8621148619cc47f89f300d903e60ba8185158a0d24029821b02660902037c0f900de01c43b6412980361df2037c01b00de04c44e0411389da11ca037c01b003e00343c185db0efa1dd43b6876b1676318c0c087730efe01bc21040f382aa0e0200dc01b01e61aa2084c9550f0d03ce006844d0c7603cc084800d0d7a1e0c00f877108ba30044a4817d0ef503ce006844d02a21de408480f3001a006c3c4877513e62fd43bb80d10ee601f4089867d024b06f4201411394da08e2040c29d000e266c0404109801a11340a887790226042407980d10ee601e46434113821203cc00686bd0f06174c0688773199a07d403c8d7a810304345748041010103ce094876d024a03cc006844d02a2044c09280f3001a1af43c1845d0ee62df42e5877a8257062c4b1412981e6003422681510ee215b43b989f3037a251a092c1530eda03cc00687750ee627cc17b898b06ce1dda079c00d01e611340a8812517ea0afc2b641258f0604b400f41138bc21f8a084c7830ba61daa082c9f3001903ce09787890037007c2698783001a006c2ed8ba10c4a187c36f8ea3089a05440fa82630af21ce421d8754810306140a1401b801a1b7c226801f0f063a8c00d40239b02115a00fc01f0efa003400f815100461de201ec1c901420aea011c023007a03cc3c3800d0102062435e8279070e036419d842f0dba2c9c325850f1775008e01e8783004603cc0408189020a06a458f8939103504160408189007a0414006810900e2323a084c7e11422206a082c03d01e60034011808103121af400f81710f0e11ec13c853b06761b743258691085e2dc443d403d81e6003436f8783004623040408189003e05443108a4317421324267810500da314c3c18023001a03cc3108ba1020a132401e8081031204243b98097051e05340208a228213003400f81510102008c3c180f30dbe23043108a431742133c0828c8f00db01b451f41058bb6365c2298bd680db00343c187350e46157c32682150c1101ae1e487de80732a9456281090291008e01c802301020624035877115b21dca035c5d7010201ac11c87da80d7308c00680810312008c35e801f02a201b40358a4700b60a24591406d80461db403680810f1213ec5fa81890fe61c146098c3680db0034011806d13e631d43ef406d8f06174c00680810d7a007c0a8881d0fc21fdc5fd807f1102053c30c86470c660ce419d8dc307e21d0c373839509661c8a011c00d0046020400686bd0f060624079806d0f0e09e413e838706761b74593864b0a1e2eec20984290f9a17645ee40f786b61dc2036c0f30f0618840408189001a007c0a88ba1099203dc498835b012e01b424087cd028e39fc2548b2081ef003407987830ba618845d080f705d20d7207bc00d003e054415180f30dbe1e0c52180810ba618845d084cf09b6041419b80f705ea2f62082c7830e821d0c39887230356186a07bc76d0f06174c44880d081e7020457587888103007c3be80810b861db2040c03913f20202074c64b0b4902f627a87f2810302f43b987830072063c0408a77159e30643ba40d387d21dda05ec039001a007c0a8806b00722fd4053c18f05e2316a035c18f0f8a24f45a0405b831e1f1c17d8b4080730034011c63b003f016c011806b15aa007c07a87871676060c2528039001a03cc37680bd028e2a5421481050eee07fc0e3401f814e03cc011876d0816007c3c185db03de01ac56a80a5017220a46418ae1034e0e344b6857f0db2) (q (ReplayFast.packedGroup 6 0x321e4c5a100190f164f0800c8787270c0064311862200321daca3900190ece260800c875b1aec006417382e60032167c2cf00190e66520800c85cb0b94006401b80360e621b9c37300190eae3d3800c8753293400643a796a200321d2c97d00190e8e486800c8403080400643a188be00321cecaff00190e6e4a8800c872f2174006439596d600321c9c8fb00190e46499800c871725e4006438395ca00320efc1df001907360e6800c83830704006437d918a00321b4c9a700190d9e554800c86cb1e0400642ff85fe00321b0c6430019072e0e5800c854f0a9c006435d928200321adc58b00190d5e225800c86a727ec006434794d200321a1c70f00190d06756800c867f2724006422384460032197c459001906e60dc800c864f28bc0064315936e0032187c99d00190c3666c800c860f397c00642eb8c820032173c91d00190b8e28c800c83f707ec006422b8456003216fc9e5001909ae135800c85bb1514006420d841a003216dc6cd00190b461f2800c859b006c4b342c9954e0032163c5dd00190b06255800c857f307400642b985920032158c6af00190ab6599800c833b067400641ad803606b2154c9ef00190a862f5800c8513241c006427d92d6003213dc563001904ee09d800c84db29cc0064263889e003212cc5e9001908fe51a800c84773b3c00642399306003211ac5e7001908c65e8800c845f274400642298fae0032110ca75001908663a7800c842b006c2ca42118b3e00320f8c1f10019081665e800c83ff211400641f99156003209fc13f001907d641b800c8217042c00641f3902a00320f2c7110019078e470800c83bb286400641d5946600320e7cf1f0019072646c800c838f2b1c00641c59e1a00320dfc5bf001906f65f3800c837724ec00641b79b9e00320dac9b5001906ce626800c836328ec00641af932a00320d5ca87001906a600d862683432e5c006419b955600320ccc6290019064e318800c83231634006417d8b0a00320bbc1b5001905be0e7800c82cf06ec006415f8be600320aec3a50019056631b800c82af0eac00641558c8a00320a9c3a7001905461d6800c828b161c00641418b12003209cc58f001904ce2c8800c8263159c006412f8aca0032094c6390019041e2fa800c820718d400640fb838a003207ac39d001903c61d0800c81cf17dc00640e599b60032071c15b0a55033e3b1866b0b7502ce00686d90ac6179c18889830c720ee453487d711ea28a404680b3126a13141f840c9801a13b427f874f07e227842c74037801a0a5c04d81e3006e1ae205cc6eb0312051c0a68def008a01045b88a7d000e0a6c083409b88823d4a012c00d01e20bbc3df401f8f12007c3b9809b0eda032401280b91841009600686d10ac6179c32c80250a4e16c435b829505260ee45ce80068193003404d8773003e1db404f844f158e02e406780c9094a081c635822e819f1fe43e38807028a1fda064c6df00da061c58140b9801a072c04f85630bd628c417c84ab12020ae205ac90f0019026e3b9801f13f21db2049c49b0169021e0c784a516762b540a388e7152a256c63b8550803f007c3c44025801a1b442b185e70cb216c455a86b90772110c433401f803e1dcc0128087001a033422781cb01260c0c3b889c9030e026c0b38f230f0d026e0068a35030e158c410880d0dca1bd41ff89b6812700340e586d10ac617ac5188ead108a0fc4220830912f2001a043c0a5019a024c0434025803e00943b94093801a158c2f58a31038a06ca012c00d019a00940f7830313920bac043c00d039602946414025801a072c066806d05d60c1c44c887d01ce2a04003401f803e1dcc036802519ea0034554890309822cac74e864517d5009600681ef02d213640128aa119c2072c51a880f157e2b1a012c025001a13645d08ce1089e2ca430c881b16561e9c00340858a1e317a036c00d014a2aa459489ed000e130474e819305cd00960128786806f1d3c4d64025801a158c2f386d10cb224a42d985b10e2a013c141843503ca0ee42928138803f007c01b808500da1dcc0668057031a1f1c3e486e5065a1bdc37a84c909be134430e80c9004a317c3e8406d80da003426c87c50f5e024c3f240858ee6272c3e3800d165202143e883430f92226400387a70c322e840678a08810b00342b189f30f920a4455a406d82f2279a01bc01f0eea00dc036800d019a2b5406481890eea021c066810314961fa43f0833b11dd01b600680850f8a01b4049c3a11309021e59480a513da2414570406f801a1b343a789e4806f11344f9806f006d02160bc81f880db00343e287e5130a00ee2ef84171891007e00f8786806f06fc3e2401f801a18e45ad844f0f89006e2b8800d8036007c00680371016262200dc01b0efa1de4036803b010e0214049801f19160032049c00d0d7a00dc00d878308ee126c6de898d077629dc1df81a0810f00ec0368085057e03343c18037042e29dc2b6408581261dca023c0df05e2126c4c880bb065e011c1f0406d97ea00ec00f806d0fc61fe404f8085046a28744578210810b1f8c47b87ca80db00ec50a8772807700ec3b64067876a0a441e7403b806e213c00f403780da003401d86ed006d00ee036800d01f600ec0338ee7025100ee03680fb00761e0c0338129054a1db404285c1010d02163c1801f0036) (ReplayFast.packedGroup 6 0x1de405cc09917d1018610c84e9019500a60dc81e2800300a405c89c1054e098c007827b06c2072c1c182ff0e020b24202846b0762090c4c981c700020182067c079038d02e605c80290ef22704131891a8173270401482a101f602e415080fb001e030e17c82b10582075c00382eb027502e6007877d04f6059c5a9402980521b44007827b138202e44aa877d0e02397475584c910da141c18484bd09760e2c38c800706aa0bac3a680c30eda12c44f5849102d2036c41840b9938202e4089827b0f12072c67081b700f201f40e380b505ee1e5205cc9c10052033c089878904c61e1c0e582a306da09ec0db888f00f2071c05a836713260a54001837713d22f8c05c86e5066e203c3a1838f0e45000e0e5800f04f6186418a82c9048a000c003837b02ae109a0b3c19102820e3430c80b8819f044c12c827b03960afc0c88619071a1e2405cc4d3168a2f8a01dc0f5026500ce3688665019d00a60078167036a1df44e0803b00662ffc0d78103071a1c0c01484c9163a1ffa019c6bd001e06d43be8c6302ce270401d8033035e30ec014838d0992195c41240338efa1e1c01987788053003c13d81af020608d461d84050052042a01dc00f0efa09ec15081b301f605f40c88bff0f0e318c0198825017200ec41041d1844a1de20dac16713821af4089845d12aa1e1c0da86ff01720f9c07941b58542068617a819b0a6a249c14a81b5000d059e0b38127032b003c3be826306421de2093c00f024d059e3c481670c32003c537416782ce1e220bec0fb04f9059e4e089f91382044c007827b057e072c0db82c900f2091412181c7016a264c1bf8267044e000c0bc83ed0a0a05c2089c00f0ef904161c6813281c3003c0e08271008e0d6a06bc4c9018e2b9c40840cb8222304c0c2817506922eca05cc27b04b2095a001c00f04f604e41f783eb073e0ec412282430006099c113409b8342011e1cf824480531b5c13d8259076e0b64136402583e611bc43880cb0f75003e00781050815003e007802907e600943c3820103290096368827b0cb208d409483a514e216c41a383c50172001a00fc3b3068e05541f8400f87e600a401282730f120fcc014801f06a2035c0be8025042e08041f3800f06560cd43e4818108c9003e1a880d7004a011c10b83b90136003c3bb828b0dca361c35b811281370d4406b817d04020f9c01280e108ca026a06bc02505e2129c16f823f0372073411b8d5907020c1c06b8960819f076c14440b38a6609640e84087831e01be1a58c2e805300941f98029010e02cc3c3806f02cd02ce01284a50db208d40598129074a02ec21f83130372123c5e688e50a7e1a52043c029004a0fcc0438787019e059e1b98194819f007c01284a7047e1de40d381b9039a02646ac8da3060d021e01280b3025208e41f1404d809a10bc141852c80531e24014861907e6009402380b3003e033c0b38086819f01c419a8ab280530fcc012804701660b7c1dc827b068e007c17888f503c200a406741e192de01c2012c40b020a00920bec27b0cb204a41a183c2804b1db400f82a50ef2007c012840b06a205f45aa841b04321b6413d81d5045e0d1c1b8417d881600940be81550326078411482e5107e0fc46908bcb088221441c68b11049108a66dd8f1d08161b6413d8b110d720a6c1f8800709da028a0f0c6d904f6103411f41a5865609aa0bec27b068e1b640be409b8db209ec3ed809b068e05f647a86b9022711046ac81bb03c206e43b183f0813718640aa819317120fc404d87c8804b102c0128105820a06ec14c81e103721d8c78e8b10820b09ec1b083470db23564003829b04550096012876c81731b6413d82df028a10441dc40258f12007c152810508161de4012861917422824264833519ea02e2048c1a5098a08cc0a440258a3a09ec0898347004a2b5405c8079012222dc00383ab0372203c3e483ff0271044e16f823f072205540c98112820b1db400f82a50ef204143c440e3853610fc20c80bf1c7a038c03b41058816009400f840f1b7608a430c812902aa064c5d084c90f0e028c08284af07720fc44a98441012211b4003817d02790416051801f08161b6413d843f020a106410c40a382a2028c3d841058c322e2436c82e3020908a600f8dbb081e102c36c827b068e23d420a84af077208a448488f5019f100c36c827b000e077c0f080ce84531b6413d8235062228a411483f10122263a20ac27b0816007c1a388f51b760094207843f07c610540d389390806024405f8077021a203c40d8a5f0f91106600384ed012211a43d84415804a0f9c13d8139071a1e1c72d877a87c71b6413d823506220e9434581450372194c1f1841188d20752207c23f08161b6413d840d837207341b8440b92420fca172c6d104f621d432c823506861a2c38a85b105ca14941dc4107820e1e1a201c1b9000d041608287c8880304e41fec19307e10fde4de877e810f129459d8ad50476021a1f3c3e70f0d0fce5fa801e87cf3d1c5e243e5897e04e21e4c045029909264cc87b082cf0cd45044113839a356407883f1000e0b6c4b780910225007e00f8773049209ec14783e502ce07843b183c887cb09ec485424991f20f840b7824887c30a3c15d43c983aa0fc40aa8138849335641e4400d849200321eecd7700190f66230800c87af31a400643d18a92)))) (q (q (ReplayFast.packedGroup 6 0xdb43e281b3169500be0c080f1094e2cec1b48307173e263c22181b1080100a6014802f0f12039401e81cb036e01e415d828719ad00f606186b5026200f2017c02f00521e242698bc10ee500ee073827103820bbc1048e4f03b22dc40bf8c30805f00a401787890ee6010c045402f8f1200a4017830101960db406381b30076086407c40cb800200a401783010fbe1f1446b864b140a00040c280f901ea0d2410c80cb03d2067c46440f5830a05d40bf8349158a096a01dc0cb01f22812017c271038200ec00080e702ce1ad40248111005d036e07381a0805300a43be402f863e2ba4463802e807707040738155007500a6036802880c3264c148834b05760c6c0b788f0805327043c480290ee603c41178051034a1dda014c061005201e4068828c805303c41ca8029099213fc27680db0daa01241f88193078a04e206dc00101e2069436f8ba10c3203241f88813025e144c1548c67103503261a28f0680c30004078812d072a00a43f484ff09da08641f8812f0766018400382a9117a1fc43f087b90daa0322047c7df143a1f82024c12f07e100a623986b3003f110400f8d58801f0a5404782b680030d7400080290bc21e240148049001e09ec3be83e90396065402cc4dd1b9206ac4504049800200a412680290002003c0588779007f0a3c1748058805300a40008049001e03d40e8803f0f0e1de408088fc805303d4007802901b604163f9856f0fc500a6000804901ea003c06d802882030dcc01882b88053003c3be87e3024e0c8409d8183046a2a140da8095020200a400380890d91040644682d108521fa42a884390a1e328207ac049000203d43c482290fe6003c3f3821701a503d602480010ee61e24007877d06da031c0c0809501e900760e6801c81eb0bc41b686d901da099c13b8a231bea378a024c049001e1df40ab876d001e271a075c1c507e101263c480490ee6044c26e800f1bba23b206bc335161a0242069c3e90fc10126000804906a2034c20d81b50312000436c806f03b60daa069c773022602b62698ae70eee022e1b68297053e06ca029c08b01ae05c2024c0490f121dcc18581128093003c058877900a6003c000818900921dcc0568161109902b600780ad15b20382056c6df0d7a003c0398b39099205c406987ce80c30a6c0d881388093003c01cc051068a06240308bb707e206d40248039029a05241228017021a02b2070c0b1018e05c43c780af97f21f22045c051068a01845db83f1036a03d420e820e80a7049c02980af0115034e17782e6815f049c08980af0fe602ce63a87a4815f010c3b9408b82261e2436f84d3001e02c439680e10ee6031c19587c90f2a0b4c0b840538d7a003c000805304b2022c3be878909a61b7c5f186890c3202845e0825904f61fa40758a7f027a192c0038c7b0e1102860ae81cd0265022e093834504322edc11083f080a70004093800f011602443c482b500a625bc3f040538dbe0d145f18bc90c32276c52781170232014c0e68bbc812312dc426408b8f12003c00080510efa096436f872d17c618640458c6f0f29022e26987730a1601fc0d381051d29014614b8345048d000e198842b181900060008055000500ce7548c26800b040405740038f12270402880030066003c3be86d104f6034c0e5829115f227dc045800708fa0012019c00113820144019800313f2025c01f81cb038e030c4c980070306011404a814309d213e409083f118c223a2001c03313820004028800306060244007877d09ba09ec19f81870df62d1c1c68314812300044e080510066000c181898b1106320c15b816f120501664c58883056d000e001800f0efa137413d81cb031a0fa43ca807d1b9206ac5fe4003812200fc368827b031a02cc00182931326016427484f908d608ba02cc18903b63bb402c8149098a316411740038186048c0c68189001e000c05081b502e1028606187c9000e1b94050804510b5030e14a808f06cd024612c81890da209ec0488293065e131419884e913b23032048c2bf02aa096413d81cb03fe0bac368800706120fc2019c9c1001e0a8407d80c3001e00044e0805100ae1df40be82a104f603ec0c88407071a00cc26e8b1d04ca0ff4007877d09ba0a8413d80fb03220e3436884450d720a440c38b46806700cc191817d054209ec07d8191080e1b440ff83f109d20c24048800701420f22048c17d01f609ec14981d7012101463c489c100a208ac0f8800f0efa13742b781cb07d22e84406861915f20b24121821d0b5507c600781f10ef908ae4e08051022627e40f8c4dd03961b7c13d8ba10dee0fa40d5819580f201f40e3879480a327040288001032a044c3b881890d7a003c13d81f1045605c42648ba1062a0e343998454845707c40e58af900f20d620f8c1cb05ee1f4a028c78913820144007817d0c321df426e8ba080a32704150800f034201443fc884717fe0b745f44051801e1df4131832113e60144406403f8cb208d401f842903e20b1c4ee4229975a044a04dc1290135089e5d6877c840337742c940e19742186407040b384f6197c0c980b283c706242a981db8312148c1408ac5149214ea059c4b9016500a6007827b005106d6274878a8367031c01c80ec835f10a413c81290d29013606c804d175100fe368827b0cb200fa0abc8410fc504ee2dc8be881b7) (ReplayFast.packedGroup 6 0x1e24000800500821dcc018836d09a607844b78ae70302070c0d9808b14421fda020c001000a00c43b989c103c221d40e48b6510b2263440e804106522c32020c001131a09e417880df03020e045b8834d069e010445a8b0903ca06f412a40378002000c17d8787020e09fc0e0813f025208241cf85bc8063000400280370b8e1dcc52e8030806f1dcc002844d003602cc22684d300862b9c07082d30f2900c62268003107e20cc02184888037000c3c3827f003500163be800100622704001800511ba00dc084400580020074002403794ba01c2002c2ef00061e1c08381030e0209fc1d6883b000a1a541ec843100c63bec16b838080631df44e08059006e1dcc4e087890002193c458877f00021b143278e2f0a1e000c4b783051c060cec1dd843f0db6125416580c1158a0e1c0b2817f03be1dec55084c9006100de4e08059006d01c6001877a80b3000400183bb1b7a0164038896f16ca216202cc00116ca1fa201bc7870ee600dc4b78a02806f27043b9803700b213b427f84c90f122b9c064877680b3000c25782790146217c0dd81bd07e2263c03c80d1051a1e9201bc001000604a41dd843f0db6016401884ff09da0dd40248467068e00da02cc43f059d00c600180a3004200c201bc0e3000d00c600086db087e0eec05187b1000e054c47a80e3017e38f402484c300ed00b6000801d8006171c079401b83821e1c083809a802f000413f8003025204fc0e0824502a208f402088c7006a082a001c35d0005003601b800080171e745f78812800b040c41d81451a3e0122001c789001627e4005800d002e006c13980010006006c0c7801d000a1df426e8bad0a961f1404788d7010e0d2c3258a2b070e1c6c0ad8ac4800b000400d818f0952007407382fb0009000e00d818f0952007428f86d30aa630ac0018b90802f006c139801b095211345fa83d0801b002c00d818f003a005c0168058800b00c45df800d000901661be805918321df45d680d280b3000411380378f8a28843ef402d86d203c4226801b095200741e88391066a0f9459c81cd0992356418740178002006c0168017077a1e1c00d84a9003a252c214815f16e62a7425d8b90802f006c2548787129610a400b402d82e61e1a005c00b005a00dc3be8001003a137400d89df031a016417087950f921fdc0b688d706be204a01bc02d001600da052cc1506fe286a02cc1cb1932036a01bc01b003a00dc3c380538002193c36f836d18ce072c64c805309ba0fa466f8ba10c3a0164342807d867e1e5202cc07d02da1d92029c0010c9e1ff446b80530f9e04944084017985a11ec00b402d803600b4005801d0efa00fe26e8bad13be1e443f0816d069603bc3f440378036032a016c037005a007201bc00b003a13743be4027823e204200bc26f06a5002e00d800b05b603c400b84f1064e0fc200bc01b0946002c02c823a8017000401383bd0036128c16d80f1003a00dc00584c909e2005c19a8b35167e01e40d38cb10801005e1f889df0fc20ecc1a5899b1769002e00d84a305b603c400e830f15da08ec35984430152002c00b8ba507be04e4524841d16fe1c5a01bc001004e0ef400d801d006e128c16d80f1061e08ec22180a900160f7c20e83b307e1009e00d801d072a009c01f8059872223e201fc1cf006f1324016c6ef0ee5009e251851f0da62e6c606401b80361e2200fc4a701e200b200dc03f13f2009c01f801d077e007c01b801b066a0cb43f487e1052e30640b288cd1196144c556401b80362c343be401b8fce006c02c403786d200dc19a832d144e1f8201bc0f109b22ce436a8b030df61b9430c8139034e2cfc01b87e080b321e43c3401f8002007401387dd007e02dc26c820306d203c419a87b5011e0d2c5e48937003e3432013c0270f1100b60af839a804f00fc00e80a513f2128400e80b705e200b436d80bb0316258c35a88f5004e03fc03c801700b21df205bcb5900021afc26c89f1058a1f7c58687fc814b12841c9843f03ba0294178802d0db602ec47a812a814b0e5403c843f01e2136405286d311da24dc171808e814b136436f86f3126e18640dc8204807f1db4427801c805f1dcc19a84d9166900a606b8772803b00a44fc878900020074014803f0b9e06241b6802f0efa1dcc18b80ec807f000401f8787095206241b6837d005e1f143e780ed0366031c1338277158a1f240f1832b0dca174450487c70c320bc45b88543016e22740cb80fd0486319c09b8162807f0db40b9894b085213a45c18eee805300740148789007e044405280cb0f0e00f406181cb0312045c0c6877d01f2132427c84e90232342c1f883cb0de6064c08041198002235c32583f103260e6408e41178002044e5108774822300fc06d8770814b128c56a80a5047504060d58399000e01e44c940f98312076c0f18eed07b60f540c8405398a20002014c0290f1100ee1a882610a7500a600e803b031200a43b9805301eb0db406381b302e1014e065802903120db44258053000207bc18087fd1442048a01dc01d0ee62fd40c4836d007600a4057c78f0f9e06cc05740cb82be06ba014c0f109462b541c88475134a11b200ec02913f20072016c2f10db602ec50384a1005a2ac45e1401d80520074038802881030e0413381e71589007600e8bf5011d007614e886901020574013801c8117)) (q (ReplayFast.packedGroup 6 0x9e40e383cd00f223e4011879a805b00640f7800b000219c40028003039600f42ff81410c323414036877c8017001401e81cb000601b43c3812904f2002a00cc019005727e400240198dbe00140bc800f03960c3405a86b5052a00ac055877d00320e72015c9e7000900a600281790f0e008600281cb025209e44c5830d016a091414a8011000d003e002800f131639fc1d782bc801b001400182f5124e2564007894e8017011c09c4005800a002c00682731381006e00088d70c96005c40288590c56215a00bcc85000100360058005001a1db44e080170daa0d7401d807b17de035400d881c802f00040028b5500061fcc3158033186e03140248c4b0bfe042a006c001001a171c00180050016005c1dd803f0efa1e84009877e802f27040058005007500363b980170019006e0b2806e802f14743b6400d80160034002878706a209e429d400d800a002c01a8bf500021fc43ef8d83176220143f4400b8042002c00b8005000200a40068e03067600040c785cf08ca2fd2006c0290dbe07bc00187e5001a19b43f0801b065a000454d8058803700040f7800d00061f945f6833b153626e400d40298ee61e1c00086df0d7e09e45fa8029188d009e00082790d7e2ea406c833b085e2b0436e400b801600861ae87888017000400b85cf0016004e640800080170004001801703de1b7c002800b0ce2380c63385ff06761dcc5fa80630a1e19c43768189002600b40108813045a2b9c5c48d5b096a188c5f9402180a22edc1f880eb037600845cf401383121b7c37680f5007201cc1e5400b93821dcc00b800500e21e1c00080030dbe1afc1dd8279002600a429d8335061635cc0058a09004e2ce416687eb0f361c242878666804f0cd436f807b1b7203542648165004d00a6094833b069e2dc4385842f01d1004e13c8129052e0d145e78ba913a6077c29d8b17014a086c19a81a7039a004c120831d055e001c5a48409132e3772013c0010b9e092c1e54017800a009c015818f06ba005c0148037014e1f6c263805a806f00043278003008617243e6402980021f1401b87f2802f0d743c38029002e1f6c00080030f0e005c46e818f08ee1afc36f8b1f0f9e129402687c906562b9c21e8214802f000413c8129020e084400b80df05f607040fe8397085e082402585bc806b1e1c3b8800518ae2702015c7710002000c013802b06ba193c01a85c9107d00d600080270056000c00280350c9e1b7c633851500820cd46ad8e090ea21cc40d680650002000c08f8a9b0f322fbc407406580021e4c3fd807b0d961a9c15540418002193c35f86dd067609c40c4814b070100d6000864f000617243f2402b80020014001802708ee1e1c014802b00820cd401a87cd1672282430284d109be06a201ac279025200140018107027e08440e08c570d1a10bc0188201169d00c60008151074e00d44d7866e805300043c380030fca00c43e24027800a00a4013877105f6063c000850d06760e12031c33500b3000436f8c671ae6356c7048bf28087000401bca470676380a013c77f000200a43b9800500060eec1ae8037004e1f6c3c783351732010c3be4027806e00141ae877300b21e2436f8ddd066a229c37b84dd0f361ff45f7802680b300dc1ae80290ee61e24000800500060eec19a804380021b7c21f84970c9e1f0c37b850f099212343758efd00d202a201bc001000a0d74014864f0ce21dcc1b68189006e1f6c36f87c30a1e02bc016c1890006125c21f8ad5005a0ed42a88277086500de000818906ba193c001836d04e200b401b87a5109a01fc34787c317da31e419d851718621d74404873f0ba20ce445340378002062436f8bed067630c45fa402d80020eec24b843f15aa0ed477e885f037a0fc428d8667090d00a600080050f0e1dcc0948279005a063c01b87d1020e070406f82fb0d1a00a41c440378002063c066878704f218ac00183bb06da127c01b87db01da1fd45fa4037800209e400183bb020e0d5c0e080df05f607f449f80370412001c21f8b8c805b00043b98787000600b441a80310fa1010600087870c56000c41f87db00631734018402d800200ac00287870c56000c1dd802d0b9a00c43ed878f0dbe0cd45d68b391412273c6b987cf0f8e0b3424b83630ccd00c609f83c7042100b63158003107e1e643e6833500f608442c982ab085e12143fd402b8f0e001400b877080530e9c0154017842210bc08381c3029e2dc400b4005805a001200dc00103020bc404040058212001400d80290f0e000406f80648053001400d8bf500521fcc3f88ce10fc21f7c15989ff125900a65fa80430696023a00dc0050062006c36a802900b22eb4501402986a2010c01480ad10e900a61a88279070e0cf40bf401b8062113400d802915461e9200dc00500361e1a018c041000a00c436a80591a421db202cc7f30f2233846a887e10a1e3022020c00500621e1c1a8804080871fc4020c12904f20e1c0b2817f0cba1a4438d84131a6900c6001800500820244018878704f2010c02c8d210f4a1e4c67082b30f2901663ed8dbb0f1d010e0948107038208441a0868d028210c432e83dd11a500c63f987f10f221f7c70c8075025200c2020c00517ea010200dc3190602041c00bc017003501063ba87f30fce1fc43c880750f8a041c00b403188260ea43e2400586ba) (q (ReplayFast.packedGroup 6 0x166200fc00f00020eec00f86bf0eb5004600780010d7e34243f08ad30021007e005849f16b9005e001800d0016073405c813b020a005a00ec00b020e09d417981fb03fa001a00cc12902be028200bc183008a025415681b48027000c00681d0801f1df4006c005003a003c47e800c801f23dc005400d80160004006801d013e0a14252801303de005c3158c6d09e630dc73f800f136617fc0a0401780160064009801d001a0d9400b80dd0036017200bc00b0002000c00c800d003a0d941dd87a1094a21ac04f81c712be004c2e782a30d7e081c6b980171a16008200bca1d101e005c40940198016007c00e809f12be071c08d80190002002c001801d013e071c35f800d094a21ac15182070dba282459c8d730599007e0058003003a027c4af81c70ff2287440640138016004c00ec0010d7e001400e8079003e173c3b980990a61008610a8000803f000400287730132007403c800d003e18ac0108786803f002c0008005003e007459d82d50ee601e4010c5c705561afc6bf401f8ee61dc43c4800b020e007459d800505aa023404e83d700f20aac35186f5055e18640d38140803b002c006828507f600740f7800511fa0034002802115aa0b543c48001099200742e786bf003d0086005800d0f0e05cc00e81ef050a129447381f308ea343c4d9800703aa00840058199001a12940ef832f043e05ec34385588043000c17e8020803b00345b687710016000400e85c70d7e003414284a5033a27143bd8023004a20240048a9b0ec21b541ec8470804b002c000800d099200143b98099033a1dec1dd86130dee1e8434f88631625008e000800b033a1dec0068285094a239c0f986eb08ea11bc687800716260e340ea843702ee0f0423c81d30826143c37e401d8ee2002c0068787050a041c00e40218016003425288e70dd6009200ec00b001a12941cd81c1074e075200cc251101100361ae800c801f002c253823a801b1e240068019001e01b400e825f02d60ccc1bc401d8016000c006806d013e071c010400f801600740068019001e05ac04f8365038e13646708aa1101d003e005800f0006027c3cb87cb0446008640681871609007600680f70015006600086bf001a00742e78005003201b200fc1a30ded0076005800d0027027c3b8800100161e1c160820d05f224041d1400d8016003403c802f16750036006801303de005647e8004802700343b980010b8e004c000800b002a0eec2658bf4802b002c1ca83a10fa100360058003001a2cec26c80790dda00543f18ddb1669005626c8333166a1dca006c0010d7e00342e78005002a006619981a316050056000800d0b9e004c0068787000a07bc00c801d002a1dfa00ec00b01322ce426483f680330004001800b003e0eec3f48dbd087e126c00a806b05fa077414e8093000d0036002800d066613640b58d7516060de429e86e101060fd439e400d801a00043c380150efe32140058787003e1dea00ac0010016007c1dd81290da610fc24d81dd127e263c238800703aa195410f40118dca0852006c787001a1dc2007c0cd00170014058876d000a205c036800a801b000433881070252084409f81c104ea07d40a983a70d1a10c4027866e8017287c002c77900070014072802b001a000c3c988090e02397475588a507e21ff43568aa309dd000e0018055001a1e22001c00d0016003c50e835d0006001441f881d00220a4403089170f6d003e000801d00020034005800500061e1c4aa87db02f203ec08381bf04fe017c6c1865d10b20f740f686d302820644596815908c60e2a006c7750002002c00c8671001a235c50e864b001e005400b80210002192c52981f7005a20144094015800a000c40782910696094c4028022801f000400c800b001a000c33881ef0bfe0014038876d0396105c5e58e19071a00f40c8400d800219c40028003001a003c01381cb00ae17fc00a81ff0fa2147c369887e804f003400086710d7e001401380570f91009e0028291024a0d2c12980ef0a1e11fc3e8400f800a000c02b87cc801b00140bc800d082e009c670800e804f00140bc800f1c3201f200cc0010d7e002c0148019004e005c46a80010016235c32580210002294c0fb8777005b0974002829106962e4c1e740278006009c50e880e804f06340024023810a20d200cc0010052235c325800b143a00643c3801700ea00863ca879d0da6303a00cc0050006203c148834b0a520c6a00ac0010b9a1afc5c088ee801b003467080188017002c00a835d1011006600280030f9a0494407401580020054510800506de066c3b840158f0e002c35040118f4a20740b480668017000401081130eea002c000802111ae192c50e8019000a072c011881b049e04a413c8691048a108c0258015002204e435a83668047001419f80270f0d0086010800508a21dc2010c021004600643b8800505ea249c4c5800511f2014a010c78700461b7c002800300421f1c07d812505ea041c13f87f7065a1bd41f486190ffa07e43468031026500863c38023003200140e58021025209e417a823d0426009c3e4832d11d5009e0948005039602940134023800a043c3b8400d800600343e64019800a27e4011802d00320004510884f0f25008e002802d19c2008c3c987f7019e2a22011c0010d8a13640028ba10c32338442787a30f2a) (ReplayFast.packedGroup 4 0x380150f0e255400187870252001c00480050396002c3ed800f00022074192800d0026017400d880900321f52007c00b00061e1c0948009000a072c012800f038e0f8440e85731011003e03c802f003e0e34102400b8006002400e83330df600ac370800f004e0fe40d440038f0e000c4aa8016800700140038787025200040018009003a277a000c1cb0522071c522802f00320f3410e80010461001e002802d0042262c01880068013001400580290046072c43782ba800b0014008800911f9002e04b800a80630f4c005402f8b56002a016c2c10015003e569800e801b00345f4402b9056003a000c1eb000100a6605800a804f2d1c007402589aa003a011c6bf0001008617c800a803f116c007401d89ba003a001c00310190066176800a802f000c4174009801e000435f8b4300161dcc0048bf48023042400689c1000a08940088787002e004c01140178006003400580b9027604140868135030602240da814680231e1c4aa800d138200141128787002202e40104011801a1e1c4e0801d000a089400880070032005c00f40218042004e005812904d20d4a008c0010026009435f80bd0f8a173c008800f00020a7437c82d50c960b0c2cb40258006003405c813b020a0a72011c01f00431e24005800f0002026408a86bf0586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480235 : (runProg 6 (evenMask 217) (s2480235,get4 s2480235 0) p2480235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h28 h44 h58 h64 h94 h122 h124 h125 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480235 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u101 Z1934 101),(R Z2699 u124 124)⟩,⟨Z459,Z1227,Z2198,Z2886⟩,⟨Z597,(R Z1444 u124 124),Z2374,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z796,(R Z1653 u94 94),(R (R Z2567 u58 58) u178 178),(R u3 Z3925 3)⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,(R u86 Z1058 86),Z2050,Z2764⟩,⟨Z483,Z1282,Z2258,(R u57 Z2924 57)⟩,⟨(R Z651 u69 69),(R Z1499 u125 125),Z2415,Z3318⟩,⟨(R u65 Z853 65),Z1752,Z2629,Z3954⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4113,(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R u86 Z1126 86) u94 94),(R u121 Z2096 121),Z2796⟩,⟨Z538,(R (R (R Z1363 u19 19) u28 28) u155 155),(R u101 Z2313 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z696,Z1560,Z2465,Z3601⟩,⟨(R u86 Z903 86),(R (R (R Z1839 u35 35) u44 44) u164 164),(R u60 Z2649 60),Z3978⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4149,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1205 u8 8) u22 22) u23 23),Z2148,Z2845⟩,⟨Z579,Z1390,Z2351,(R u57 Z3110 57)⟩,⟨(R u71 Z751 71),Z1597,(R u57 Z2499 57),Z3816⟩,⟨Z958,Z1867,(R u60 Z2665 60),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,(R u101 Z1938 101),(R Z2722 u181 181)⟩,⟨Z467,(R u57 Z1239 57),Z2214,Z2895⟩,⟨Z628,Z1448,Z2378,(R (R Z3232 u64 64) u191 191)⟩,⟨Z800,(R Z1657 u128 128),(R Z2589 u122 122),(R u3 Z3935 3)⟩⟩,⟨⟨⟨Z183,Z4073,Z183,Z183⟩,(R u86 Z1103 86),Z2054,Z2780⟩,⟨Z487,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,(R u57 Z2928 57)⟩,⟨Z668,Z1506,(R Z2430 u103 103),Z3417⟩,⟨Z879,Z1756,Z2636,Z3960⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4135,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z2800⟩,⟨(R Z544 u67 67),Z1368,Z2329,(R u57 Z3012 57)⟩,⟨(R Z702 u94 94),Z1582,Z2474,Z3632⟩,⟨(R u86 Z907 86),Z1846,Z2653,Z3983⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4154,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u86 Z1212 86),Z2158,(R Z2855 u103 103)⟩,⟨Z584,Z1421,Z2359,(R u57 Z3117 57)⟩,⟨Z771,Z1604,(R u121 Z2525 121),Z3866⟩,⟨(R Z967 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2676,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1022,Z1957,(R u101 Z2738 101)⟩,⟨Z473,(R u121 Z1268 121),Z2220,(R Z2909 u128 128)⟩,⟨Z635,(R Z1471 u157 157),Z2385,(R (R Z3236 u64 64) u191 191)⟩,⟨Z804,Z1724,(R Z2593 u122 122),Z3942⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,(R u86 Z1109 86),(R Z2059 u103 103),(R u86 Z2786 86)⟩,⟨Z520,Z1316,(R Z2275 u124 124),(R u121 Z2938 121)⟩,⟨Z679,Z1513,Z2439,Z3491⟩,⟨(R u86 Z891 86),(R Z1760 u97 97),Z2641,Z3965⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2126,(R (R Z2829 u23 23) u39 39)⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1378,Z2339,(R u121 Z3036 121)⟩,⟨(R u71 Z736 71),Z1586,Z2483,Z3665⟩,⟨Z914,Z1853,Z2657,Z3991⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4160,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u86 Z1219 86),(R Z2167 u122 122),Z2859⟩,⟨Z589,Z1426,Z2366,Z3178⟩,⟨(R (R Z782 u8 8) u15 15),Z1620,Z2541,(R u3 Z3899 3)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2683,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u86 Z1050 86),(R (R Z2034 u8 8) u39 39),Z2753⟩,⟨Z479,(R u121 Z1276 121),Z2251,(R u57 Z2920 57)⟩,⟨Z644,(R (R Z1495 u94 94) u125 125),(R (R Z2406 u15 15) u39 39),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u65 Z843 65),(R (R Z1735 u2 2) u33 33),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3948⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4108,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u86 Z1121 86),(R u57 Z2067 57),(R u86 Z2792 86)⟩,⟨Z526,(R Z1338 u122 122),(R Z2299 u173 173),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z685,(R Z1524 u22 22),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u86 Z897 86),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2645,Z3973⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4145,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2837⟩,⟨Z574,Z1386,Z2345,(R u121 Z3040 121)⟩,⟨(R u71 Z745 71),Z1591,(R Z2487 u128 128),Z3689⟩,⟨Z948,Z1858,(R u60 Z2661 60),Z3995⟩⟩,⟨⟨⟨Z440,Z4167,Z440,Z440⟩,(R u86 Z1223 86),(R (R (R Z2191 u35 35) u44 44) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨Z593,Z1434,Z2370,(R (R Z3183 u58 58) u190 190)⟩,⟨Z790,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,(R u3 Z3909 3)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u37 Z1911 37),Z2692,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1010,(R u101 Z1935 101),Z2700⟩,⟨(R (R Z461 u2 2) u9 9),Z1228,Z2203,Z2888⟩,⟨Z598,(R Z1445 u124 124),Z2375,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),Z2577,(R u3 Z3927 3)⟩⟩,⟨⟨⟨Z180,Z4070,Z180,Z180⟩,Z1062,Z2051,Z2767⟩,⟨Z484,Z1288,Z2260,(R u57 Z2925 57)⟩,⟨Z652,Z1501,Z2418,Z3324⟩,⟨(R u65 Z856 65),Z1753,Z2630,Z3956⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,(R (R u86 Z1127 86) u94 94),(R u121 Z2100 121),(R u86 Z2797 86)⟩,⟨(R Z540 u67 67),(R (R (R Z1364 u11 11) u28 28) u155 155),(R u101 Z2317 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z699 u94 94),Z1566,Z2466,Z3602⟩,⟨Z904,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z2650,Z3979⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4151,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1206 u8 8) u22 22) u23 23),Z2152,Z2847⟩,⟨Z581,Z1391,Z2353,(R u57 Z3111 57)⟩,⟨Z754,Z1598,(R u121 Z2516 121),Z3820⟩,⟨Z961,Z1868,Z2666,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1019,(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨Z469,(R u57 Z1242 57),Z2217,(R Z2906 u128 128)⟩,⟨Z629,Z1450,Z2380,(R (R Z3233 u64 64) u191 191)⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),Z2590,(R u3 Z3937 3)⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,(R u86 Z1105 86),Z2055,Z2781⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2270 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z671,Z1507,(R Z2432 u103 103),Z3420⟩,⟨(R (R (R Z885 u2 2) u17 17) u22 22),Z1757,Z2637,Z3962⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4136,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R Z2112 u97 97),Z2806⟩,⟨(R Z545 u67 67),Z1370,Z2330,(R u57 Z3013 57)⟩,⟨(R Z703 u94 94),Z1583,Z2476,Z3635⟩,⟨(R u86 Z908 86),Z1847,Z2654,Z3984⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4156,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1213,Z2161,(R Z2856 u103 103)⟩,⟨Z586,Z1422,Z2361,(R u57 Z3118 57)⟩,⟨Z774,Z1605,(R u121 Z2529 121),Z3868⟩,⟨(R Z968 u67 67),(R u101 Z1891 101),Z2677,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,Z2011,(R u101 Z2742 101)⟩,⟨Z476,(R u121 Z1270 121),Z2221,(R Z2910 u128 128)⟩,⟨Z637,Z1487,Z2388,Z3257⟩,⟨Z805,Z1726,Z2594,Z3943⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4105,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u86 Z1112 86),(R Z2060 u103 103),(R u86 Z2788 86)⟩,⟨Z522,Z1328,Z2276,(R u121 Z2942 121)⟩,⟨Z680,Z1516,Z2444,Z3495⟩,⟨Z892,(R Z1761 u97 97),Z2642,Z3968⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4141,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1171 71),Z2135,Z2833⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1381,Z2341,(R u121 Z3037 121)⟩,⟨(R u71 Z739 71),Z1588,(R Z2484 u128 128),Z3666⟩,⟨Z944,Z1854,(R u60 Z2658 60),Z3992⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4161,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u86 Z1220 86),(R Z2168 u122 122),Z2862⟩,⟨Z590,Z1428,Z2367,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z785,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2547,(R u3 Z3903 3)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z1905,Z2685,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4061,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z1051 86),(R (R Z2035 u8 8) u39 39),Z2754⟩,⟨Z480,(R u121 Z1277 121),Z2253,(R u57 Z2921 57)⟩,⟨(R Z646 u69 69),(R (R Z1496 u94 94) u125 125),Z2409,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u65 Z847 65),Z1749,(R (R (R Z2619 u19 19) u35 35) u179 179),Z3951⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22),Z4109,(R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22),(R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22)⟩,(R (R u86 Z1123 86) u94 94),(R u57 Z2070 57),Z2793⟩,⟨Z529,(R (R Z1339 u94 94) u122 122),(R u101 Z2304 101),Z2999⟩,⟨Z687,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3548⟩,⟨Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2646,Z3974⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2839⟩,⟨Z575,Z1387,Z2346,(R u121 Z3041 121)⟩,⟨(R u71 Z746 71),Z1592,Z2488,Z3746⟩,⟨Z950,Z1861,(R u60 Z2662 60),Z3997⟩⟩,⟨⟨Z452,(R u86 Z1224 86),(R (R (R Z2193 u11 11) u44 44) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨Z594,Z1437,Z2371,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z791,Z1637,(R (R Z2562 u58 58) u178 178),(R u3 Z3915 3)⟩,⟨Z999,(R u37 Z1913 37),(R Z2695 u124 124),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1011,(R u101 Z1936 101),(R u37 Z2703 37)⟩,⟨(R (R Z462 u2 2) u9 9),Z1233,Z2205,Z2889⟩,⟨Z599,(R Z1446 u124 124),Z2376,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z798,(R (R Z1655 u94 94) u128 128),Z2579,(R u3 Z3929 3)⟩⟩,⟨⟨⟨Z181,Z4071,Z181,Z181⟩,Z1067,Z2052,Z2770⟩,⟨Z485,Z1296,Z2262,(R u57 Z2926 57)⟩,⟨Z664,Z1503,Z2420,Z3376⟩,⟨Z859,Z1754,Z2632,Z3958⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4133,(R u86 Z290 86),(R u86 Z290 86)⟩,(R (R u86 Z1128 86) u94 94),(R u121 Z2102 121),(R u86 Z2798 86)⟩,⟨(R Z541 u67 67),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨Z700,Z1580,Z2468,Z3604⟩,⟨Z905,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2651,Z3981⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u86 Z1209 86),Z2154,Z2850⟩,⟨Z582,Z1392,Z2356,(R u57 Z3112 57)⟩,⟨Z758,Z1600,(R u121 Z2519 121),Z3823⟩,⟨(R Z964 u67 67),Z1869,(R u60 Z2667 60),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,(R u101 Z1940 101),(R u101 Z2732 101)⟩,⟨Z470,(R u57 Z1248 57),Z2218,(R Z2907 u128 128)⟩,⟨Z631,(R Z1469 u157 157),Z2381,(R (R Z3234 u64 64) u191 191)⟩,⟨Z802,Z1712,(R Z2591 u122 122),Z3939⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,(R u86 Z1106 86),Z2056,(R u86 Z2783 86)⟩,⟨Z490,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u121 Z2936 121)⟩,⟨(R Z675 u142 142),Z1510,(R Z2434 u103 103),Z3470⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),Z1758,Z2638,Z3963⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),Z2117,Z2808⟩,⟨Z546,Z1372,Z2332,(R u57 Z3014 57)⟩,⟨(R Z704 u94 94),Z1584,Z2479,Z3661⟩,⟨(R u86 Z909 86),Z1848,(R u60 Z2655 60),Z3987⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4157,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1215,(R Z2164 u122 122),(R Z2857 u103 103)⟩,⟨Z587,Z1423,Z2362,Z3158⟩,⟨Z777,Z1606,(R u121 Z2532 121),(R u3 Z3895 3)⟩,⟨(R Z969 u67 67),(R u101 Z1892 101),Z2679,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23),Z2025,(R u101 Z2745 101)⟩,⟨Z477,(R u121 Z1271 121),Z2222,(R Z2911 u128 128)⟩,⟨Z638,Z1490,Z2394,(R (R Z3258 u125 125) u128 128)⟩,⟨Z808,Z1729,(R (R Z2615 u35 35) u179 179),Z3944⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4106,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u86 Z1114 86),(R Z2061 u103 103),Z2790⟩,⟨Z523,(R (R Z1336 u94 94) u122 122),(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨Z682,Z1519,Z2450,Z3522⟩,⟨Z894,(R Z1763 u97 97),Z2643,Z3971⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4142,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2834⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1384,Z2342,(R u121 Z3038 121)⟩,⟨(R u71 Z740 71),Z1589,(R Z2485 u128 128),Z3668⟩,⟨Z945,Z1855,Z2659,Z3993⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4163,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u86 Z1221 86),(R Z2169 u122 122),Z2863⟩,⟨Z591,Z1431,Z2368,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z787,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2548,(R u3 Z3905 3)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u37 Z1908 37),Z2686,Z4033⟩⟩⟩,⟨⟨⟨⟨Z87,Z4063,Z87,Z87⟩,(R u86 Z1054 86),Z2048,Z2755⟩,⟨Z481,(R u121 Z1279 121),Z2254,(R u57 Z2922 57)⟩,⟨(R Z647 u69 69),(R (R Z1497 u94 94) u125 125),Z2411,(R Z3262 u128 128)⟩,⟨(R u65 Z849 65),Z1750,Z2626,Z3952⟩⟩,⟨⟨⟨Z284,Z4110,Z284,Z284⟩,(R (R u86 Z1124 86) u94 94),(R u57 Z2076 57),(R u86 Z2794 86)⟩,⟨Z531,(R (R Z1340 u94 94) u122 122),(R u101 Z2307 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z691,Z1554,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u86 Z901 86),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2647,Z3975⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2144,Z2841⟩,⟨Z576,Z1388,Z2348,(R Z3050 u124 124)⟩,⟨(R u71 Z748 71),Z1594,(R u57 Z2490 57),Z3752⟩,⟨Z952,Z1865,Z2663,Z3998⟩⟩,⟨⟨Z453,Z1225,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨Z595,(R Z1442 u124 124),Z2372,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z794,Z1638,(R (R Z2563 u58 58) u178 178),(R u3 Z3921 3)⟩,⟨Z1002,(R u101 Z1932 101),(R Z2697 u124 124),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4046,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1017,(R u101 Z1937 101),(R u37 Z2706 37)⟩,⟨(R (R Z464 u2 2) u9 9),Z1235,Z2207,Z2891⟩,⟨Z626,Z1447,Z2377,Z3211⟩,⟨Z799,(R (R Z1656 u94 94) u128 128),(R Z2588 u122 122),(R u3 Z3931 3)⟩⟩,⟨⟨⟨Z182,Z4072,Z182,Z182⟩,(R Z1075 u69 69),Z2053,(R Z2776 u22 22)⟩,⟨Z486,Z1305,Z2264,(R u57 Z2927 57)⟩,⟨Z665,Z1504,Z2427,Z3415⟩,⟨Z864,Z1755,Z2633,Z3959⟩⟩,⟨⟨⟨Z291,Z4134,Z291,Z291⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u86 Z2799 86)⟩,⟨(R Z543 u67 67),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R Z2325 u125 125),(R u57 Z3011 57)⟩,⟨(R Z701 u94 94),Z1581,Z2470,Z3613⟩,⟨Z906,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u60 Z2652 60),Z3982⟩⟩,⟨⟨⟨Z386,Z4153,Z386,Z386⟩,(R u86 Z1210 86),Z2156,(R Z2853 u103 103)⟩,⟨Z583,Z1393,Z2358,(R u57 Z3116 57)⟩,⟨Z770,Z1603,(R u121 Z2523 121),Z3854⟩,⟨(R Z966 u67 67),Z1870,Z2674,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨Z472,(R u121 Z1265 121),Z2219,Z2908⟩,⟨Z632,(R Z1470 u157 157),Z2382,(R (R Z3235 u64 64) u191 191)⟩,⟨Z803,Z1723,(R Z2592 u122 122),Z3940⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,(R u86 Z1108 86),Z2057,Z2784⟩,⟨Z491,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u121 Z2937 121)⟩,⟨(R Z676 u142 142),Z1512,Z2435,Z3472⟩,⟨(R (R (R Z889 u2 2) u17 17) u22 22),(R Z1759 u97 97),Z2639,Z3964⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2124,Z2811⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1373,Z2335,(R u57 Z3015 57)⟩,⟨(R u71 Z733 71),Z1585,(R Z2482 u128 128),Z3663⟩,⟨Z910,Z1851,(R u60 Z2656 60),Z3990⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4158,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1217,(R Z2166 u122 122),(R Z2858 u103 103)⟩,⟨Z588,Z1425,Z2365,Z3167⟩,⟨(R (R Z780 u8 8) u15 15),Z1614,(R Z2537 u97 97),(R u3 Z3897 3)⟩,⟨Z970,(R u101 Z1901 101),Z2680,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23),Z2028,(R Z2748 u125 125)⟩,⟨Z478,(R u121 Z1274 121),Z2250,(R u57 Z2919 57)⟩,⟨Z641,(R Z1494 u94 94),(R (R Z2404 u15 15) u39 39),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u65 Z840 65),(R (R Z1734 u2 2) u33 33),(R (R Z2616 u19 19) u179 179),Z3945⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4107,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u86 Z1115 86),Z2064,Z2791⟩,⟨Z525,(R (R Z1337 u94 94) u122 122),(R u37 Z2281 37),(R u121 Z2944 121)⟩,⟨Z683,(R Z1521 u22 22),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u86 Z895 86),Z1799,Z2644,Z3972⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4143,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2836⟩,⟨Z573,Z1385,Z2343,(R u121 Z3039 121)⟩,⟨(R u71 Z742 71),Z1590,(R Z2486 u128 128),Z3670⟩,⟨Z947,Z1857,Z2660,Z3994⟩⟩,⟨⟨⟨Z436,Z4164,Z436,Z436⟩,(R u86 Z1222 86),Z2170,Z2875⟩,⟨Z592,Z1432,Z2369,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z788,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2554,(R u3 Z3907 3)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u37 Z1910 37),Z2689,Z4034⟩⟩⟩,⟨⟨⟨⟨Z178,Z4064,Z178,Z178⟩,(R u86 Z1056 86),Z2049,Z2758⟩,⟨Z482,(R u121 Z1280 121),Z2256,(R u57 Z2923 57)⟩,⟨(R Z649 u69 69),(R (R Z1498 u94 94) u125 125),Z2414,(R Z3263 u125 125)⟩,⟨(R u65 Z851 65),Z1751,Z2627,Z3953⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4112,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u86 Z1125 86),(R u121 Z2093 121),(R u86 Z2795 86)⟩,⟨Z535,Z1341,(R u101 Z2311 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z693,Z1557,Z2463,Z3599⟩,⟨(R u86 Z902 86),Z1818,Z2648,Z3976⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1200,Z2147,Z2843⟩,⟨Z577,Z1389,Z2349,(R u57 Z3106 57)⟩,⟨(R u71 Z749 71),Z1595,(R u57 Z2493 57),Z3756⟩,⟨Z954,Z1866,(R u60 Z2664 60),Z4017⟩⟩,⟨⟨Z456,Z1226,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨Z596,(R Z1443 u124 124),Z2373,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z795,Z1649,(R (R Z2565 u58 58) u178 178),(R u3 Z3923 3)⟩,⟨Z1004,(R u101 Z1933 101),(R Z2698 u124 124),Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480235 ok2480235)
