import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123156577386536) (lf 286725) (lf 286725)) (lf 10920940892388331929636) (lf 5436448837) (lf 1908953)) (node (node (lf 1140957193) (lf 15302418532) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 1540282755513466950) (lf 3473693)) (node (lf 7969714099905612644488) (lf 11585104751532957909018) (lf 9298167940976408625308) (lf 3490135)) (node (lf 123705863938201) (lf 869299194036617376) (lf 1908965) (lf 12483354682))) (node (node (node (lf 10000343173) (lf 11543560236) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 1543675923) (lf 14228774996) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 123709622395033) (lf 3522861)) (node (lf 1286173) (lf 139100906021021) (lf 106390194929471084095537184) (lf 3359079)) (node (lf 1351717) (lf 55531042021381) (lf 16040960235) (lf 1106022))) (node (node (node (lf 40134925950981) (lf 105565599039546) (lf 40134925950981) (lf 40134925950981)) (lf 11068532859376786243596) (lf 15101206729) (lf 14093889002892771967038)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 51133398294557) (lf 3391803)) (node (lf 2214846491) (lf 4362592315) (lf 7181492323) (lf 3506547)) (node (lf 99517145063587) (lf 57729796874311) (lf 16980484325) (lf 14228324436))) (node (node (node (lf 918828891648401540) (lf 13893107776) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 12544200348022960848916) (lf 3449251)) (node (lf 7822230220957683957892) (lf 170428463464470) (lf 121510733455517) (lf 3195211)) (node (lf 1318945) (lf 105565935485086) (lf 61029942616163) (lf 3441023)) (node (lf 8412526040113757855906) (lf 8560262142083443753096) (lf 15906709713) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 11275321384) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 7315497029) (lf 8523849851)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 1540282755110715414) (lf 3391779)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 8523620447) (lf 3318163)) (node (lf 123705863905425) (lf 581699) (lf 15638241449) (lf 1105987))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 129204227498147) (lf 909391) (lf 16980476092)) (node (node (lf 10403094675) (lf 15302516836) (lf 10403094675) (lf 10403094675)) (lf 12953460905) (lf 1794139) (lf 3391797)) (node (lf 10478164982626875818004) (lf 106115557073053) (lf 123710025179345) (lf 3506535)) (node (lf 55528357404707) (lf 117111478853765) (lf 68726792478821) (lf 1106046))) (node (node (node (lf 92919001391241) (lf 12482895930) (lf 92919001391241) (lf 92919001391241)) (lf 130304812884139) (lf 696403) (lf 70927023611969)) (node (node (lf 117110136283283) (lf 15301656676) (lf 117110136283283) (lf 117110136283283)) (lf 1387137825643986964) (lf 53332555767837) (lf 3375425)) (node (lf 2080595991) (lf 4362592287) (lf 59930162520101) (lf 3187075)) (node (lf 125906229436579) (lf 99135754527523827993837576) (lf 16980484269) (lf 16912679036))) (node (node (node (lf 9961593105864873607174) (lf 12885737536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 119311307415701) (lf 3211529)) (node (lf 253975) (lf 106115288703145) (lf 123709890928797) (lf 3342667)) (node (lf 53328528777233) (lf 70922862583857) (lf 56631493189671) (lf 3342721)) (node (lf 1368103) (lf 876635) (lf 130857723298000) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 14027432133) (lf 8523833451)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 11215908654132681342992) (lf 6510288969) (lf 3424553)) (node (lf 50031738724379) (lf 106115557187757) (lf 8523603999) (lf 3490145)) (node (lf 2617548835) (lf 1630403) (lf 15638012073) (lf 1695879))) (node (node (node (lf 188423) (lf 12080242740) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 1958095) (lf 70927023825007)) (node (node (lf 46731190509587) (lf 16913129596) (lf 46731190509587) (lf 46731190509587)) (lf 434227) (lf 14967087323) (lf 3522869)) (node (lf 88521223397517) (lf 139100905971885) (lf 123709622460577) (lf 3211631)) (node (lf 29139809902597) (lf 8412634141899923931268) (lf 59930162339885) (lf 12080840756))) (node (node (node (lf 7379454313395251101828) (lf 125356808634426) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739076749) (lf 679955) (lf 3187075)) (node (node (lf 99516071190661) (lf 1032294) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 68725718556749) (lf 3522881)) (node (lf 10805829783) (lf 4228341807) (lf 13134568224772871192612) (lf 3416479)) (node (lf 99517145063557) (lf 128106595131529) (lf 139104127393965) (lf 98966515908636))) (node (node (node (lf 1695889) (lf 13423370312) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 118761551593620) (lf 3260687)) (node (lf 88520954912905) (lf 12416622761) (lf 121510330736797) (lf 3424597)) (node (lf 10625756950164884652048) (lf 11806492703664705503264) (lf 13208337187768711561254) (lf 10470088732)) (node (lf 6912532515) (lf 1794253) (lf 129757943038128) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 32438747504683) (lf 15906480325) (lf 2072701)) (node (node (lf 11879587985) (lf 13422608456) (lf 11879587985) (lf 11879587985)) (lf 11879702697) (lf 14564368585) (lf 3244331)) (node (lf 102814874558611) (lf 103916399665309) (lf 53332690051153) (lf 3424613)) (node (lf 11208532131) (lf 55531042054213) (lf 7315742763) (lf 15033491552))) (node (node (node (lf 1237127) (lf 125356405981236) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 53331750363153) (lf 69827243663423)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 53332555817045) (lf 3473719)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 1013430876934635680) (lf 3482023)) (node (lf 55528894341157) (lf 113263053914246) (lf 15906726061) (lf 1597592))) (node (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 8707709974640019669132) (lf 51132995510293) (lf 3285391)) (node (lf 117108525670533) (lf 101167217803412) (lf 105181121531399715726917660) (lf 3424585)) (node (lf 14966579355) (lf 8523341855) (lf 130307497435301) (lf 3539325)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 69826438291503) (lf 13087506460))) (node (node (node (lf 1695903) (lf 14228676692) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 5973270551) (lf 3195163)) (node (lf 119307280490633) (lf 12953526425) (lf 8265136760400524181660) (lf 3359063)) (node (lf 123705863954585) (lf 106115557105825) (lf 57731273498697) (lf 11543830572)) (node (lf 26940786663461) (lf 1794243) (lf 811091) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 6241787981) (lf 1908921)) (node (node (lf 3288473613) (lf 835651) (lf 3288473613) (lf 3288473613)) (lf 26941189365801) (lf 1540282755513466902) (lf 3490077)) (node (lf 7969822190145161576596) (lf 105016045559963) (lf 1826911) (lf 3539287)) (node (lf 106113677893777) (lf 869298094524989600) (lf 15638241481) (lf 12885426183))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 663631) (lf 1711438235534458972)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 15101272217) (lf 3178801)) (node (lf 18143888236565) (lf 106115557138605) (lf 106390194929471084095471648) (lf 3408231)) (node (lf 29139809902627) (lf 117111747322053) (lf 15906726059) (lf 16912449543))) (node (node (node (lf 40134926016521) (lf 12482797626) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292645) (lf 14027399313) (lf 14093884496544365527102)) (node (node (lf 117108257235091) (lf 15033221216) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 68725718605853) (lf 3522875)) (node (lf 2214846487) (lf 35738356244527) (lf 6913024035) (lf 3539315)) (node (lf 125905424130211) (lf 44535120453641) (lf 15906676941) (lf 15033630816))) (node (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (lf 7449485359) (lf 12544200349672429617172) (lf 3482023)) (node (lf 1237015) (lf 170427658059798) (lf 139103053766813) (lf 3244363)) (node (lf 35736342749213) (lf 105015844126878) (lf 57731273482311) (lf 3473791)) (node (lf 8412490009117514285188) (lf 647245) (lf 15906709681) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 5167947789) (lf 8389615723)) (node (node (lf 3288604689) (lf 1032259) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 1777753) (lf 3178789)) (node (lf 1269787) (lf 103366643761306) (lf 6510338079) (lf 3375457)) (node (lf 123708011454617) (lf 680003) (lf 1908937) (lf 13422362631))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 1712335) (lf 16980345020)) (node (node (lf 84672462880915) (lf 835663) (lf 84672462880915) (lf 84672462880915)) (lf 11879653521) (lf 6376104027) (lf 3424565)) (node (lf 10478164982626875817996) (lf 139101174472877) (lf 123709890961617) (lf 3539303)) (node (lf 55528894275619) (lf 125908377247941) (lf 68726792478765) (lf 10470227996))) (node (node (node (lf 110511187435657) (lf 13893058618) (lf 110511187435657) (lf 110511187435657)) (lf 103915728511141) (lf 6107603027) (lf 70926889394241)) (node (node (lf 86321931657349) (lf 138553766936676) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 68725987057741) (lf 3408193)) (node (lf 4228112407) (lf 8523358271) (lf 13134568226422340206660) (lf 3219847)) (node (lf 99517413531813) (lf 99135754527527676485877768) (lf 15906480301) (lf 1245310))) (node (node (node (lf 1187975) (lf 138551351017536) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 121510330671253) (lf 3162383)) (node (lf 87421443301523) (lf 106115288703129) (lf 139103322218701) (lf 3178833)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 61029808136231) (lf 1245191)) (node (lf 2751782947) (lf 12175328519692063703106) (lf 130857723297968) (lf 10470015004)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 14832771277) (lf 8523833435)) (node (node (lf 10805715081) (lf 116561655005256) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 53332287332425) (lf 3457321)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 123160269275294) (lf 3514795)) (node (lf 2885984291) (lf 1613893) (lf 1925227) (lf 14227767303))) (node (node (node (lf 319495) (lf 13893009460) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 1712209) (lf 70927023726687)) (node (node (lf 46732801122323) (lf 1032271) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14832853147) (lf 3359031)) (node (lf 121506840682651) (lf 139100905971869) (lf 1013431976714764496) (lf 3285391)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 13429720636300764741676) (lf 12483493946))) (node (node (node (lf 24740957921293) (lf 12483084346) (lf 24740957921293) (lf 24740957921293)) (lf 6936768500368374268044) (lf 1744981) (lf 3195139)) (node (node (lf 117108257235077) (lf 16912466044) (lf 117108257235077) (lf 117108257235077)) (lf 101716973625493) (lf 68725718556701) (lf 3547567)) (node (lf 12819112095) (lf 8523341883) (lf 13134568226422339960868) (lf 3441021)) (node (lf 125906229469349) (lf 119311039013001) (lf 9298226494919463764140) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 1695811) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 120960574849172) (lf 3293455)) (node (lf 101715631349909) (lf 12416622745) (lf 139103053717661) (lf 3473749)) (node (lf 88521357631641) (lf 11806492703664705503264) (lf 13208364209916567142438) (lf 11274616839)) (node (lf 6912598055) (lf 1925325) (lf 1007715) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 13758931085) (lf 14020102025499227553884)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 119311307448473) (lf 3309867)) (node (lf 120409073885339) (lf 139100906021045) (lf 53332690051105) (lf 3457381)) (node (lf 11476967587) (lf 46734143692805) (lf 8255299691) (lf 15301640199))) (node (node (node (lf 1368199) (lf 12080431156) (lf 1368199) (lf 1368199)) (lf 59926403964965) (lf 12396576851988690042896) (lf 14093889002893577404510)) (node (node (lf 46732801122309) (lf 14227914836) (lf 46732801122309) (lf 46732801122309)) (lf 417827) (lf 68725987057755) (lf 3506487)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 6913040483) (lf 3359091)) (node (lf 55528894275589) (lf 1646665) (lf 139104127639781) (lf 13423018056))) (node (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488437388) (lf 12544200349672429731908) (lf 3293443)) (node (lf 117110136348821) (lf 103366241058964) (lf 123709890978005) (lf 3457353)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 129757943210180) (lf 3359103)) (node (lf 125905692565637) (lf 8560226109437932765320) (lf 13503516619794991923246) (lf 109961632350236))) (node (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 6376022039) (lf 3277083)) (node (lf 101715631349897) (lf 12416524441) (lf 9298167940976811344028) (lf 3408215)) (node (lf 123708011454623) (lf 869299194305118384) (lf 57731273498665) (lf 12080021511)) (node (lf 22542605918217) (lf 1925315) (lf 811059) (lf 11274936360))))) (node (node (node (node (node (lf 1106053) (lf 11275124776) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 7315529805) (lf 1777849)) (node (node (lf 2214731785) (lf 1597542) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 1540279456575832086) (lf 3178785)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 6510338139) (lf 3359067)) (node (lf 123708011454621) (lf 1597507) (lf 15638241449) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 11543756844) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 647239) (lf 139104127525053)) (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 14564270233) (lf 3326257)) (node (lf 51129237069845) (lf 106115557138589) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 55528088969251) (lf 125907840344261) (lf 130857723322538) (lf 16912539772))) (node (node (node (lf 9740061023700435124228) (lf 13087752250) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 130304007577771) (lf 15101206673) (lf 70927023841377)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 169328347856932) (lf 53332555767885) (lf 3277119)) (node (lf 4228128799) (lf 69823350956091) (lf 1876069) (lf 3252619)) (node (lf 99517413499043) (lf 99135754527527676485877828) (lf 15906676909) (lf 15302066276))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 3154468903) (lf 121510599237829) (lf 3514795)) (node (lf 2080563219) (lf 170428463366166) (lf 123709890928845) (lf 3260747)) (node (lf 53330676293663) (lf 1581121) (lf 61029808365639) (lf 3506559)) (node (lf 8412526037914533249156) (lf 745551) (lf 15906513073) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 7315628109) (lf 8389615707)) (node (node (lf 5436088337) (lf 1597566) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 6510288981) (lf 3375401)) (node (lf 32437673631771) (lf 104466155389082) (lf 69825498701855) (lf 3408225)) (node (lf 123708011454609) (lf 811075) (lf 1908905) (lf 13422878792))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 1695943) (lf 139104060407996)) (node (node (lf 1220629) (lf 1695846) (lf 1220629) (lf 1220629)) (lf 12953460881) (lf 6241869851) (lf 3473717)) (node (lf 10478164982626875768844) (lf 139101174472861) (lf 123709890961569) (lf 3178861)) (node (lf 29140078370853) (lf 125908377182341) (lf 68726792429645) (lf 11275534376))) (node (node (node (lf 6198790635083801870468) (lf 116560715481146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130304812916909) (lf 5704933395) (lf 1729453183866765376)) (node (node (lf 99516339658901) (lf 15301853284) (lf 99516339658901) (lf 99516339658901)) (lf 169328347742228) (lf 53332555702301) (lf 3440961)) (node (lf 6375596055) (lf 69823350956079) (lf 13134568226422340206628) (lf 3375485)) (node (lf 95119098552453) (lf 119311039013061) (lf 139104127590605) (lf 92369446043676))) (node (node (node (lf 1302673) (lf 12885934144) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 120960776315076) (lf 3211535)) (node (lf 86871553228934) (lf 12953526453) (lf 139103322218653) (lf 3375445)) (node (lf 53330676293649) (lf 1441222253865320496) (lf 13208364209916567371846) (lf 1245319)) (node (lf 3154452519) (lf 1695949) (lf 130857723101360) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 15906513101) (lf 8523833403)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 15101272277) (lf 3522857)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 122610177917086) (lf 3375461)) (node (lf 2886000675) (lf 46734412161093) (lf 7449976939) (lf 14228185172))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 1417261) (lf 53331750395977) (lf 70927023726655)) (node (node (lf 29139004465157) (lf 1695870) (lf 29139004465157) (lf 29139004465157)) (lf 3557187619) (lf 122060556427418) (lf 3408183)) (node (lf 121506572230805) (lf 139100905906333) (lf 1013431976714764448) (lf 3309935)) (node (lf 55528088969221) (lf 1630279) (lf 15906726117) (lf 12886147136))) (node (node (node (lf 24740957888517) (lf 138550948364346) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486564) (lf 48933972369477) (lf 3227907)) (node (lf 117110136316053) (lf 103366442524836) (lf 68725718491165) (lf 3375433)) (node (lf 14966595743) (lf 69823216705583) (lf 130307766132933) (lf 3473789)) (node (lf 125905424130181) (lf 128107132035209) (lf 1957999) (lf 105563585773596))) (node (node (node (lf 1433735) (lf 1695939) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 990910679573102740) (lf 3326223)) (node (lf 119307817394325) (lf 106115288604825) (lf 139103053652125) (lf 3490133)) (node (lf 106113677910173) (lf 1441222253865205792) (lf 13208364209366475784230) (lf 11275395112)) (node (lf 95668720124038) (lf 1794255) (lf 1007699) (lf 11274838056)))) (node (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 15906611405) (lf 1711438235534573676)) (node (node (lf 14027202705) (lf 13422805064) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 14564368537) (lf 3440941)) (node (lf 120409073868947) (lf 103916399599773) (lf 106390194929471084095537232) (lf 3506533)) (node (lf 11476983971) (lf 55530236715013) (lf 7449960491) (lf 15301927012))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 11068262641749675245580) (lf 14027432137) (lf 14093889002893577404478)) (node (node (lf 10182981046450943836164) (lf 138552693194836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 417811) (lf 53332555816989) (lf 3522871)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 7181475939) (lf 3391859)) (node (lf 88255274378863047984037892) (lf 44535120453701) (lf 130307900350637) (lf 1245263))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 12544200349672429731860) (lf 3326211)) (node (lf 117110136283269) (lf 846777897163456660) (lf 139103322218715) (lf 3490121)) (node (lf 14966579351) (lf 106115691405487) (lf 129757943210148) (lf 3383707)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 13503584176538449985582) (lf 10469629980))) (node (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 5570617367) (lf 3326235)) (node (lf 119307817394313) (lf 864792845361676440) (lf 9298167940976811278492) (lf 3424599)) (node (lf 88521223381137) (lf 869299194305118368) (lf 57731273269289) (lf 12080701492)) (node (lf 57727649128487) (lf 1925339) (lf 679987) (lf 13892911144))))) (node (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 6241755205) (lf 15571026104)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 1540282755513368598) (lf 3359011)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 69825498701915) (lf 3277149)) (node (lf 106113677861009) (lf 565315) (lf 15638241481) (lf 1597447))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 778319) (lf 16980476124)) (node (node (lf 10134659219) (lf 15301640271) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 1008925627771322520) (lf 3375413)) (node (lf 51129505521685) (lf 139101174472885) (lf 123710025212065) (lf 3457383)) (node (lf 29140078338083) (lf 125908377215173) (lf 1941613) (lf 1032199))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125925) (lf 8265082710607389065360) (lf 70927023841345)) (node (node (lf 117108525670547) (lf 15033417824) (lf 117108525670547) (lf 117108525670547)) (lf 169328347856916) (lf 68725987057749) (lf 3350935)) (node (lf 6375612447) (lf 4362592303) (lf 59930162520133) (lf 3449251)) (node (lf 125905692565667) (lf 99135754491495030974873608) (lf 16980484301) (lf 1245286))) (node (node (node (lf 647215) (lf 125357211287616) (lf 647215) (lf 647215)) (lf 4228243499) (lf 121510599237781) (lf 3547567)) (node (lf 188435) (lf 1396149972701069334) (lf 139103322218709) (lf 3293515)) (node (lf 35736342732817) (lf 35738356162593) (lf 61029808365607) (lf 3539327)) (node (lf 8412526040113757855876) (lf 876623) (lf 15638077617) (lf 10469818396)))) (node (node (node (node (lf 1335431) (lf 105564659515436) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 7315496973) (lf 8389615675)) (node (node (lf 9731940489) (lf 13422420040) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 5973385289) (lf 3408169)) (node (lf 32437539397651) (lf 106115557187765) (lf 8523604059) (lf 3440993)) (node (lf 1335331) (lf 1614019) (lf 15638012073) (lf 1695751))) (node (node (node (lf 73735) (lf 109963242962996) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 1827023) (lf 139104060407996)) (node (node (lf 29139004465171) (lf 16912449615) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 104576584825608357357961242) (lf 3506485)) (node (lf 88521223397525) (lf 103915996946589) (lf 123709890896033) (lf 3309933)) (node (lf 55528357437477) (lf 7822338331541218279556) (lf 68726792429613) (lf 11543969836))) (node (node (node (lf 7379382255801213173892) (lf 123157785346106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304812884133) (lf 745555) (lf 3162371)) (node (node (lf 117108525703317) (lf 16912449638) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 68725987057693) (lf 3506497)) (node (lf 10805829787) (lf 69823350956063) (lf 13134550210374361710628) (lf 3391869)) (node (lf 125905692598437) (lf 128107132035269) (lf 139104127590573) (lf 94568469331996))) (node (node (node (lf 1433745) (lf 13422362691) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 120960776315028) (lf 3244303)) (node (lf 101715094462601) (lf 101716973658265) (lf 139103053717709) (lf 3391829)) (node (lf 10625612834976808796176) (lf 1441222253865320480) (lf 13208364209916567371814) (lf 10469212167)) (node (lf 6912548903) (lf 1679555) (lf 130857454665904) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 14832738501) (lf 8255135803)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 123709622493337) (lf 3195179)) (node (lf 102815008792731) (lf 103916399665325) (lf 1843297) (lf 3391845)) (node (lf 87650737709102135901454371) (lf 55530505183301) (lf 8255283307) (lf 15033171975))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 53331750395921) (lf 69827243663455)) (node (node (lf 46731190509573) (lf 123159530176596) (lf 46731190509573) (lf 46731190509573)) (lf 3557187603) (lf 1810525) (lf 3424567)) (node (lf 121506840682645) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3342703)) (node (lf 29140078338053) (lf 6912811079) (lf 16980484331) (lf 1245251))) (node (node (node (lf 95118293082253) (lf 12483280954) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 46734814781461) (lf 3252619)) (node (lf 99516339626117) (lf 103366442524820) (lf 105180088500219139439820828) (lf 3408201)) (node (lf 12819095707) (lf 8523341871) (lf 128108474179749) (lf 3506557)) (node (lf 99517413499013) (lf 8560262142083443769540) (lf 69826438324327) (lf 10469531676))) (node (node (node (lf 1433759) (lf 14227767363) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 5973368855) (lf 3178773)) (node (lf 101715094446217) (lf 12953526441) (lf 9298167940976811344076) (lf 3539285)) (node (lf 106113677910169) (lf 106115557171361) (lf 1908841) (lf 11543085063)) (node (lf 1384489) (lf 1925327) (lf 1007667) (lf 13087604776)))) (node (node (node (node (lf 2483200005) (lf 125355869110316) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 14832738445) (lf 1711438235534573660)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 15101272265) (lf 3457325)) (node (lf 981871590655615122) (lf 139100906021037) (lf 106389051217826615441096736) (lf 3539301)) (node (lf 93469629776035) (lf 55531042086981) (lf 7181459499) (lf 835591))) (node (node (node (lf 1122313) (lf 12080627764) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 15101206733) (lf 14093889002893577273406)) (node (node (lf 86321931657363) (lf 14228111444) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 68725718605909) (lf 3359035)) (node (lf 1302559) (lf 1564735) (lf 6778806307) (lf 3424627)) (node (lf 95119098552483) (lf 40136939708425) (lf 139104127639725) (lf 1695896))) (node (node (node (lf 918820095555379332) (lf 12885549120) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 12544182333624451366932) (lf 3350935)) (node (lf 6641530511650192507012) (lf 170428463464486) (lf 139103053766869) (lf 3162443)) (node (lf 14966841503) (lf 106115691405471) (lf 127558718357668) (lf 3408255)) (node (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 131407344681134) (lf 13892812828))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 6375923735) (lf 3440925)) (node (lf 6789122479188201341064) (lf 11585104751532957909034) (lf 9298154428528259072156) (lf 3473751)) (node (lf 106113677893785) (lf 869299194305052832) (lf 57731139051561) (lf 12482723847)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 1666398938913718322) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ae224845c94d317542f743b5876a2982355c6090d55299e2f785f1083a16841ff4a6582fe062c27d4a63882e104c1eb4a6187260f5a52fc1b9035a200a52ec2b11225296e1c7839107ad238e1f988e294b310c421585ee8a03112424244fb8a020fc427d49cb858e1aae35589cb0c3d295e0ea855c94ab0acc1654505889e14142404a538c12191431f464f8e92193c0014a51878a1204527c1e70da9258e29086fd92c61bf2078c093004203c40264a4d85e20b72525c02305b92926390874c948f0b1c48e845c948b16343034a43899e187a374c6e907d5290647a836e947f0c5c16d4a3d8a7615ec4ef8a030a9928ee2c589688d671d7435982e2947312dc3154a3785da181a51ac2f70c0d28ce279846e946310e41e54a2f8bee17ec310871b0a9928b6224848f0732117c4b8854a945715042a187449453131c22e4a278b16289624f8606944717d422e4a2185620b1250fc1b3143b0ac41644a1b898e231a4acc39912b125b619782d48d2725b43494a198c4226ee4dd845c942f06cc4664a15876e15c2509c2a1052601f24bdc61b0e3725ec38d4a1186460b52336c66d00d1283e1938940941b036c16b46638cc61a4a505c8d1128f0ae44a34a09887601a437587490cd5281e17682d4874b0e942c3855a8d231d1c3484a0585720d040f789ed0d1a081a478c8f10d211b8e37183ea94071c5c34749598a76152a39dc53b0892117c4ac873b0dd928062c088cc93ff0f1422d851909011cee3ae873a93fb02e44fdc4c913e527e62c5889c93ef153c2fc845e93e7124c4f949f5887e14e24b0c39912c127ce1cc846293e3068449e4421865a05fc3178421027927be2e8862e8dcb1c1c32cc3eb0cb21b92330c6ab0d5a198433187530e3618842f9854c831305e40c449ed83de0b7a4f5c5770a96154c29d81b9104127a603782a106c60e024f3c03100660b8a4f2c6090a12131c31f89e39346187a4f0c54d0be618724efc57b03de080237cc1ef0afa08120f3c75d0df107860f0800903cd02a6054811f8966047a4eec187054e0bd41c046c58ce21ccc36246778b12075410840bd800602f432787490ced276e193862a93b3062c29c49d783420b124eac34b06d91d6e3ad875d0d4d274e479874c85330a6403e49d181a611c236fc2ad053601f2328c6510dbe0faa4e7c2b3058907ce17082df01ce07cc0f88656939b182430e49cb8e8e1d4a4e4c449090502261e480890789271e30a82fe938b17dc31f49c38be617dc4e0c54f137f23bc16249bd84fa09d410949bb8ea61bc63a386f093730d4c17049b781aa0b6a4dac5f70c3d26ce1d3855a8d071b841f546658cca1a0a4d8c5c110cd26be113830a935b0d2c42b497386ba25ca4d5c5090c7d26660a783070616054c4cc49a985f608f62c88968844308f412085990441269e27989a5865a18aa250c441094214e24d1c92b0e99268615481998426066410a499d893a26724cfc91d08bd267606781049337089c12a499984ee01f24cbc331038a0b6a4cac95d0599264e2e0855c9323169c25b8626931f0a7c2e485f0931b0a7c10a498b8832105c313498986620b524c3c4a30c0d26161a0836a930718242d7861c930323e42b8497f8c1e187a4bec8f90a9d25ee39c875492f30e9c2af49778316128c083497591de153a4b9c35f00f925c638d87390de525be139815300f925b633186ac92d710ac21683de92d31294303469f8e721a7a38bc7510e2d259e0e082d492cb172431449638cc21c3a4b0c44908bd1a0634f87390d01257e26986208cf31d2c33c469d8d3a1aaa497c0c105ad1a763a3869c8ddf24bc37745cf8b9e18a24aec6a90d95126e24d80c302091a5e3a5869692b70bc424c85910c0d21e643c801692b311242ff495788820f7a4aac795114201f24a9c69d0e331d1c38c4845908a1e0400b49518552084a4a7c2a90bdd25362c0860692970bc42c4860692931c941b84947868223da4a2c5c10c51250e495870a8d1b23cc346494181aa0b5a49fc06907d619b43a586e0927b16042ae493b89d211ba49bc495126d24e6279862a926724cc303455988e61564313493789ce11ba49ac8ff06e91c4638987109267155c23849318a421d3e3a7892f8ea21c32490c0c905ad1c96490875a8d7b1d1c39246678cce1af2496c4c902d61482495c75d0eb524a639287470ec1249e3b086b78e8e1ada492c76112471d1c37e49218eba1b22358c6670d61247e2ff861f0e761d743a6491d8dea1aba48dc4d30c3d06260c4807c92331cec2ff4917855205dc1c0491581b60b6a33ac05704b5197e034865f0ce9244e0d682c4922306e4162490f8b02242a486c5c503b21572485c5c50ab924260d982c4920f237c3a946f58cca1bd2482c189094614da481c2b3058d24061b788ff8d9623f63a8874e91c3024c47048fb8a7606bc0f7854d0ade23e638a87218eba1c8247bc28903de0dac16f88f58d9223ce3ae86b291e31d1c3664657800601a4329874b0cd9195600186570ca923be35688ed8e721c6a475c2b1058d1b4633386d091d31d44377474580060fac32a87450dc5239e273862691cb0c9c31448e387fa13fa470c213042a06640fa48df8cc21aaa46ec60f0c39236e22282ab0bdd1aa63a886a891b3211c428884d11af0e6422d43fb87f6005a25ec4bd0a0a148246ac3a708d9) (ReplayFast.packedGroup 6 0x15c439587290cce1c044f685fd090124d649a8622962314d429c85030866120452783ca961f15f41db83c9161b0e4c2ad4b0b922606b435686630df12c26151832906fd2c1e1768b00960b2bfc2d7875591da1d5430e4b038a1218ea580c2a306460e0a57fc5af155d2bf62a585f908b52bee220849f0a712be618080a505fe0c042cc81130cfa1ba257bc44b097e2bbc30f4af58b0e2892579c7010d752bc640e83290fc512be056845e822304442574aef8ea61bc422d4675854219d2576c143029a1482160c2c1089a19ca575c26b04c60802574c60f12352b9e13186e095cb17e42b84ae38dc614fc32a4ae18ede1f5c49f4adf850e0d341b64add8d2e19b2508c1d914212b6e0d186528e5f0d4c31e43eb8b660fac3974ad98896116a372c7e3065e207226bc6e509ad2b5e0a4830095ab229c43f879b127d2b4e45880150016004c3a3464f9142193a54ec5c115392b462e38a94953b22a42e3801500162a72567c5c1103d2b361ac83570cd92b2e0d082008a0f05ac1b744d98a0e117420384d881af080400d8206818b031406b8742959320740ec88c08e0f0d1443a4659864e0ccc3ea440788ba101c22f44d98cb21c1c26c4ac787160e1c22f4343850e0d0c1b64507889612ac22e44af889612e428384ae828b05140a3863e958b10a4213863a95870e2c1c68918957f1ff455f4ac18ec61b9c2b646878d0e1d8255fc00b002a004c382464f8016193a55ec5a70c4d2a564308a949577162c4234ab792060d1455b47d980161f6253dc1ad14f52ae62e08626956f25741b74ab58dce1ab2559c34d069e196a375c53b0af6153221dc43b0ca21baa558c7170dad21f62e4887c953320cc54c4aaf835e1532556c0bb0e892aae31d892509012aa625c84c50dd12a2e0b681a303622a2a553c1ef0af62a8a552c1ef154714ec2b849f78afe0e644fb4aa18b0217aa438c00b10e1065e10d8543032d2a7e1458053048121f640c85c7001621f254ec0130e252a6e226845c95330054009800b0e7d2a5e1cc857f0aa52a5600a801300161d02547c8750d961aa4489473580d21cd428a4a718a0614d24ccc1c505a922361a088898c2a26aa442c0c505ad22062bf8a8e8b3b1674001c0030d36087a43ec013002a1b4a43cc8f313d921d6144836c90e3005400988448fb3005400987268c9f0054327435186a21f6242dc2190cad20b62af855d102710641d747f7835e08223ecc2b903da0b7a3dcc32705da0b5a3ccc7fb0fea195a3cac31d00ae094a3c8c87b11461e5c32b4789858e1e1e35486b48ee30ad415b8654823b0474183429386220a4c150897300fa045c184475d85620b82345c2b105bd047608e83f88c9f004c39e41bd8c9e195434586e30b5a06f23a8c25704a616e42e28015001607923a5c58b0c0d1d260398998802f1e6400b47478f4a1d223a1c76d0e8d1d063c287428e7f1df43a0473d8f2a21e239cc7a10e7d1c9e3b8873c8e271e7439c47098f521c9a382c7750e251b4e3bc87088d8f1e34382402d805a1b1a1c2c78907090e46216839087ff1e443694015802a0ffa005c00b07fd004e00983fe802f21f400b47499112005a3a3c7b9002d1d0e42d80168e8320b400b473f910a005a39ec7d9002d1ce644080168e4f223400b47138fee005a384c813002d1c1643880168da721d400b46c78f0e005a1fcc3f9002d0e161c2801687df0fbc00b438f871e005a32ec6c70cb91a9636386a48cfb1b1c33e43eb8e120faa034c70900d1000e38480028d071d2c34146538e96194a335c7490cd51a5636986948d431b4c35046878e8e1a1a36cc7470db119ce3a886728cdf1d4433746c18ea21b02380c7130e011b7638986dc8dcf1ce439346db8e721b6a257c75d095d065e3ae81968bff1d042ff46898e8617fa343c73f0bfd19ce39e85fe895f1c1425743eb8dce0faa0cbc687032d19be344819680d319cc034466b8cd601a232dc66f00d1000e32d80028cbb197400143bd89220ef252dca5914b527a603689e894570a8453846e188521b824f2c38d1455266603c899891f715ec47d442189ea10824dcc64513c925de17c8968922f0bd448b45df857226e22eec2f912ed176e21485dc8877108c21d45158852176a022c02f00890ebe1c783ae80a300dc028404d806e0132027c037009d111e215844681db00e407641f5807607d21d8c38f0761144e2178514877310bc289439187220ee209ac4310bbd03c601b80f0815304d40544a938a7615ba338c67100d1272e26989ca8ca7194c0014a918d821d443af4a8f87320f22546c22904a91b0e36986c292df0c0435386bf8eba1afa04cc09912dd24663ae8918854b0a9414a807c951702cc32b4a89844e0c12398c229033d1b861f585db0dc21d2c398441f883a107c12b4a87801a00e4002803701c203fa4ddc9bb0c3d2a163d681b30f89104e209841d0bd92a0e288850f127d1a163428068877b14741de848082df01a40b786858cd61d243424a8180de01b41b149cb8172272a53fc42f085614da399c6090c3d1b1601f810086b70d6c36280688ce31ccc3384a7d8b4e186a53dc1b3103d29e615889ec94ef12cc1834a75909e142442b4a738c120ac44e54a7180da06344f483110705299e304863e94b7296c53343b3871e0eca537c03f07bd29b616486930401115e2fc84570a9d)) (q (ReplayFast.packedGroup 6 0xf24527848696f307dc0c5860710ae2ce425b84db169a0424238802500a201b404b85130a6d2d3620288550c1207bc05680d5104e0ac416386a711be23cc390875313da15cc31a861e967314e4237846d01a610442c083b096232dec1db857d03de101442a8449091e2de4427818b167212dc2698b110a6a1f4c01f81090bba02fc0ae80ec9673181c1db83bb169a2ce25bcc48f08920edc2be81ef0776101442a851716f12dee24584a3109e12744268449080a21542be83bb03de0edc5bcc4c7169a21445bd845b07262dfc37f8b7896ff213c1db857d03de101442a86e70ae217cc2c0855b10ae29d42d386450902186c5bec8fd0df51bf637e851c96f711241db86ed03ce2de653a8480969b151429d8b4d0ae22dde37386f2931302b425b846e81cb0e642bc853b076e25642a78505011215b42b885ad0b5206ec0d5826b01c91d560d9855313861d52498c9310c3d1d3e3a7861e8e1b26243864b758c76268c4e64b73925215ca5b8c449109e131c42b8a750c12187c3a687530eae079c3788b6f8e220ef422d46fd8dfa12025b4c0e3007e2da25b6c4b7099e11bc06787d296d7166c48c4b6982c2041a5b3c5810abd144635d86b70e021d84288487190e2156a377c6ef08b52d7e3088b5e96cb11242404b63878a15b439086d496c3038c0834b5f8c2624fa5aec0cd05ad2d6e24085f90ad92d4e0698471004a04125a8c4df08dd101620287b2964f16042ad84110eff17c42f4827502691bae0d986ea8a23120c2fa89aa880b14444208405108e162c4d489690fe20bcc429882710ae0ac41a589ed16a21ad442886a90b82275c2ae440590a6144442084050efe213424e8b53148a2c9a5a9c5111082101417d8b278fe2213c59388568eff0eec229877f10a226462c088d98b82156c2ae898b10e300ac1d745cd8af214ec2e6477f873215e42a28405109e124c22983bb0efe210c424885714ea0edc2248a51090210d437d88710e2e23644c8895892130ac4484498991d21172288c5110f65173637d86ff0e2e1b6c373854f079207ec2b8451185f217342028a7510a626242884abb957615b24c4c5cd13122ce255dc7290d7a1c043b084810bea2c0a4c4c1ef0b9a15dc202884f0a76162c42383b7092215c439587230e521ac438b8701090217f44c485a70c520c9c48488269313153455781a1036620344c48826854f060c15383828b9b214c55d85cc946f06cc2a745cd96a6211c51b8827080a213c3038a75076e173419687d316ba02e45ad4b5d89161ecc24e884d16af13245aa45cd891618ac31484b716ba2d5c42680b908921f4c24084e30df617344748b4c96bb12dc2458b5516b721345abc49d0f652d56224845d1692120251bc405064e0bb451b848b0c5612dc16b885314ea02b4233884d0892117437681e709021ecc1db84a5108d2d2e1938944969323a437d4abb92ee1eca202cb551696214455d8607093e211c202857910a52aee2bb8b55144e101642988571696214455d884d089210143bf88431092211c2478b490732169c3148627065612dc40688d90b6221c25a5c58116962d562028b5385f21eca55dc40515761eca5a3c8ed13d52aee273849503160be429c86070c4e11b449b84150aaa0f3c58c440590822aec202884d092a139c303862b126e215c42980ad05a20d2c41382b1058e1ecc35382fb11e627b43f8440590a610142d38b47093e211c5aa8b498af22d225a3cabb10ae21041a58607080a2d4c5aa4b2f85122c5255dc4050b4e15dc5a3884d16ae2cbc428885315762d2629d8449091e2d241cc84b716b3152c4b8c97108b52d5e42984050c4a2d1c42685770b4e162c4238b4916ab17044284b49891e0edc224853b0732152c38a871d03ce1b7424083c50a0610cc5a48532968f101424a84e708da24dc2aa84190052162c1d84405880a239c4264405968e1014420415582aa144a438c6f311da1b6c376872103ce14ec1db854b090215b404485950bb22a0a288c58d0fe110162248b550aee2144425877f10862124313885710a612dc27584dd0a76162c5a68871108e1bb437985930732123c1db81e70e421b6c476854b090215b41e280890a1e14442ec8405127d2d564288b4b10ae214c1a58b538f662d4617d82f30fe2209c3c3c1b303de0ac416f878705892d3e48c86a6969b11242298847091e23625a5c6071693128c3d94b47965e239c4268b470fe216242ae81d3039e0cdc2768626968f16042ae855b03422d1c413884105620b1435388f310a626b64d689ec968f00ac2298b2f059e289c4c583ae968b0e9c59e4b4383920b525a0c2f9167f12743034b3d8b82156a59dc3b716252ce62c08850966f0bcc59ac4a312992cce1788b3183a60b62597c62b0c5213742e64b2d89ce18aa595c2f114890fee0e381db07f5173642585bb0b9a21c2594c7210ae12c9e53a8491076e0d2c5894b258b7618a24c9c58513252c8e1a48b1f11ea1a2a58fc349059305941b742ab873215fc4f989710aa500760dd82c88037006c00e8b1e85330aac14c4b2185620d2c1704b1f933e0b221f0c44107c113a627480cf08dd2c760f789ed0ae62c6e37386b8963300a41d849f589ca27d258bc44f08a21d12285c22d033d039649f86e30a16195407289c8962b06bc51e4b138afa2c4c2fd85f913da2bcc2404b1383de) (q (ReplayFast.packedGroup 6 0xb944da8a2f06d216bc148864d0d4a1da224dc0e30f960bcc24d490591a207bc2bd853b092a1ea41c882b103660b1435386ad0e42198c4768571040a153c1db803f0726227422083d887572f6c38483ab10da24145f0c0c30f95241624a847108de0e9c26d87cb05f2062c084810300a203ac04b851312090eae4048709092a2f845f183ab107e0324238855785b2155c30343ab91a207bc15882e30d6a1aa41d58be5815a0b1a1d5c2b1092a22d4238846f0756136c00985810b792f8e07187cb0186040c238810501260e9c0284be1901223440f7809f092a22d43d3888b0c061f2c17980c3107e11c423782b1074e0eac26d889d00260edc2be85930b7a1ab45ef86630362010437c45bd92260b1441281a10b7a15725efc6a711e61c8416f85730ae20d1c2a1865d0e6e176a5edcbdb17bb0bec3e54bdb8b121254303493b818e24ea599c8b5002a004c384494b8a7615e42a6481386ba0c2c0cd822e8c5f0cb427a862e852f0dec1be8297171511a62c4894b03a62ccc5ed855f0aba11a44094bdb8052157a5dacbb50ebd2a8e2bc8aa297b3079c2404bd7887214925eac5790a7628525e9c397073a1d125dbc3990a9d236e2848bb10bea1202337c5790a762ac231dc06f012e2eea298c6090c8a18ea13ec5eb0bde105404d8446809f0aa413e820f0426008c027806f11b6111409a85a10be109f6154827d0a6211141c0827b03ea00240278198843717c45db85ee83e323e42b641a9857214ec0f8821b035215c4337872297a312144dcc7010bfd0ff61f983fc85cf26e41734afd8c421d4c378871915f92f3e238846f082e0ec24f9c5790a760e64378871913e6153c5e6c0ad1797068416c4bc995ca12121a6c34d0bb218f2386c16b09921c3227cc35311110ff61fe84f8978f0c6416b494986360a544468345129129360e88a4c8d0f192430a888d05721a1a5e2c4cf0f552f0e20c83b2978311bc23680c9071d2efe01b803b04252ef619288848a1b2b34336850d0c7d1c3638685209777084c5dcc19903e909f62f885ef04fa2ede2d08134976b23f44c14bb385720d4c17343678f8212343e1425d87da10ac2168bab07ad064e0b6836705fe064c12e8656976319244d549d3857227b44e9861e975f01440834bad820600840834bab804a0eca5d4c7ff091a20025d3c00700220792521c0b90f8124c626789308fbf182452147d98fbe1f625d2cab9096e291a5d1c6ef0a392e8635e87610e521c0424085f50c752aee1db84910a122aec2f985f9155525be159860f12de0b125cfc27704f6067a5cec07900f60d8a5cdc2eb125d2a362dc8a8c922b0cbc48a4ae38c1616a430e49ad8a7a2b8a261c4c313590546084815102092e662738b9788de11b4056839312ea0b325cac0af058d2e4e16285fb0a9d2e460d58654971f06cc2a94b8d89ea171c3164b8b830605d403e4b8995ca12025c3c5f30c412e161d783f3164d16ae30585ab0c39275632389d49707163451a4b8183da07ac32b4989858e262430f4b7b854617142ad855d0be2076c20883ae967f0e4c23649b9963615c24a1c7030dfe199c37382e30bf615c2423c49f08820f5c1ef8025009a024c04a8afb0a6e12c452d48438c7e250c29044058b5206943a24295852a211c2c5840510a51fc62a387590c3d1016202885516f6210442b8b3f0fe20a5442387b3108621245bf882705e6289c4dc4b7f83de0d2c323860905621a2c2a386b50eb21d9c354861d0c3e18f45338909122610342eb84ab07d52df637088df0d9a2b7a2a3c2b10da21ac4333854706d911d6067847496f70a54423858b0f660be414a8969108d2cfe3d982951352211a4dcc857109e101442a884106962cfc4dc884c96f3056c1b14b3985f6289a14ac7b3052a2ce43f84ab18a962ac41e24b718c1a14145be861e81cb079c39086db11da039259ccb3916db0bec5224b4d8342083a59cc857080a215424584a3093a213c426864516e12ca62518a4496270aa41074a758b1a083a4d6c60d0c3d151e16f81f90589146e30482b10a8e0b7c0fc82c50d4e237c49587530a35151e30486b50d6e23f43b0851b8c3e146c53342958f660a5417988270a8e21442c082f3104e151c4288853135a06b440681a1121529c639188e908b526b6179882705620be442082c50d4e23cc4d64547880a21542bf81b312121a9c35687210cc623b453a849d14e22c4c330854710a607bc37c83bf0ae12c4e5388b11872612dc2364a75909a0e64538c54f0a76214a14ac7b310a60a5442b4a4f851e05b41ba4845889212441db874d0ea6079c39086f1090a14142b8845b01ce1e061cd839513c90ce63a685f916510a5614a8a4f10820edc2be81ef080a2154304864714ea128c4a688510a7615c439188fd0c3d0a565278841076e101442a84b7052a213424784c709a6213c3e984a30302215c1a58a7116250a5625b8857080a21545278841093a15f41dd884b0f0218243238a750c0e1604428846f08da14ec58280d50186034c1d88b39019e106c20c880d067221140c482950446095a53ac34b076e213c53a84911625293e1db857d0776101442a8b7b162221345bc884f16da2c444268857076e15f45a683bb0afa0edc5bd8b11109a2de442783b7080a215442b8a750c12191424884710726293c0b08930949f0424081803f01c6) (ReplayFast.packedGroup 6 0x7941588a1f031e0b8c05080190179035e08e88d1015e20240f78053038e0764384883f018e0ac408a8bdb11a624ec238846f118e105c1d384b709c2227459983b70afa12443e5808301ae2f8a08ec7cb023a209446880af101207bc029849d019e13a4238846f022a231c20b83a7096e1384469889d16660edc2be8491025620fc15880831616035c071803f133904ae24e805309d2231c0678471074e227424880af101223442be83b703de0724179870917c60b5c18c88570572020a08ec825034202bc02988cd03c2036c3e582f3093a13a416b846f118e0ccc25b812b11a502be02980af023a0eec3e5849d019e2f3a095c5af15e9047644e84990f960bec3a5411589e61562057cbdb0b122f74303405380a616343e58081893a0bec303407f8b7e18a2029c3ab107e0ac402986b50d522f9402986b50d5201fc46983ab107e20245ed82b1025a244c1628909104a068446685bf1279014e03f88d311a20eac41f880917b607bc15887eb0446231c45987a711161a2c171833f01d2039c3e580af02d60d1c1a08295022a20940d682890102047410380ad016a11bc09684b70c4a014c0ef855d119a242434989de80a7063c3298655045a19b434c830d00a6042c11086810255081e0f782cd0d5a198c10089df0afa23345a2889c823b23443f583ab107e20245ed807f11a607bc345833f0f9602bc1a08295022a20940d68223118e05ac183830502160474116812d015a0b34357862b0cca12dc094412d88e211bc20b84df166504761828bdb0f521c2408e80c308e211bc20b8b330b4618a208ac7a9063e0c14113822b0e12047459980c309de11ba057c7cb10da0be43038081940215dc0f7853b12121a9c390858b0ae20edc44e407f91a20eac41f880917b607bc15887eb0446231c45987a7099e02bc436807f022a1a9c35688df11e6198c34f87530d160b8c3e582f901d202040d6812d06b6183c31085af1402181a096c1ef0506099c10089df047e15dc2be88cd0b4e26cc44e4081875620fc40488d103de045435388f30d160cfc15882e300fe1fac11188c7015e21b45ed8825025a02041a88856825b1f2c17c87a906220c14113822b0e1204740618be3166611c41d18bce822b1fac11188c7075620fc40480af10da23445ed81ef0562242416388cd015a11c43e583a705f222741db84910afa020c0718103020a061c028408385c6250c35c84850dce2b92040c86d056222cc3d386a70d5a23cc33182e301d219ac3e586a305f2181c14885770b02285c100407f8fd6088c46383ab107e2024057886d099e23445ed81ef02d2045435786ad0cca198c3e582f900fe02b409680830102081c2bb860680ff1fac11188c7075620fc40480af10da0ac446881ef022a1a9c47982e30f960be4071807f17b611c4082805107a225a208ac07f0fd6088c46383ab107e2024057886d11a22f6c0f782b112120b1c46680ad08e21f2c1c983a705f2227402883b7092215f4082808901c61acc36a40af899e23440f782b111661e9c445816b0c962c8c3268905068e02bc17180e7022a0a3c1ba89350d96169c3548909058a27c446641158ce2197c336867b12661abc46f86650ea6188c30f84c30b2e0454374840f025524ce16382c5016a2b6a057c6b511e61aa436482c7058a0dd405a80af03460a3c32b490594821a2a326c60f0682274a1d5c6a507561fac11188c70c9a234c198832706362094436885702d6282c4048bdb165519361d587eb0446231c3268825120a16bc466858117b6181a482c7eb0446231c1d5890505b206842678af5119a2f6c4994af591a22bd41c98bdf88e22f6e24e87ca95eb14ec2a88af50e32183c3a982950c460c3c325886c95eb14ec2a8871b8e361882326c4cf11a20c8c18b886d10ae192c57a83410c1e072c4e9880887571a9448282d684470eac111883f0d4a19340e48af585b2241606a87ca8c9b1a9424a87cb01aa1932352c2f30f950f1e18d862a84470eac00887a907220b0c11186a5113a0f1c3e545bd83de20221e3c495116a0f1c2378937096e1da44698af501af164c46883b705621e9c445860305f60be4404886d03de15f42de86a70d5a237c47987210cc61d4c4f682e30ae2039c2f98bdf0c3e0da406b43c78562063c24a88d111661e9c44580ad120a11b41c98af505f60be4079880910da14e421982c70afa07bc1db86a70d5e23cc36e89ed05c60f1c0a5834701ce2e660218b398082195a57ac49512992416056849508d6253415888d10c060bec17c855f101221b40d081c703de15f4412828914d91a9624a83a70b0e11c41ee80df01ee2bd2111c8cd04461f2c4828b391011088e16183ab002212545e7822301bd08a60768106844712545e780ad11a2233444e8579076e14ec15887a9116a0b1c35386ad0e4223b4551856d03d2175435281a10372067c412822304521da423683b10822062429c476989b6139400a46a5916a2e5c2a68b9909b613942d388d3002a16942d782291049126e1ce81bb0a9d0eae24a87090756126c3528be1179d1a965ee8a268c9b289c5e7449b919a1c2424a851711a21ea44048905107e2f0406484b709ce11c45e788d30726126c3d4839103420b6430182f3108d126e0f7857b0a76153c38a871f0e3223cc39086950ea615bc4ef820515d600fc043849b05c6)))) (q (q (ReplayFast.packedGroup 6 0x199c3b085db938a27b22dec57f0fed165e2bd85968b37199c38f45978a7607bc50f8ab50ae1158e2e585b915a5158626480b9089212345234559823612d226cc2f5009203fa1decac709b109b62e18b268297131c32286090c3e1d344958b03091a079c22485090ea61bc422d87570e220ef44d5826d1392052c21480310a42147404684011411136621384d889d319244a44387870e2f4a23cc0331701103e2138a8288130e2c58b43ab8fba2b821d2c7730f310e462c58846857f183457b41118c2e04420cbc2bf032d0da62bc895884bb09744b5435b8b860e921a4c3290ce90a1e324888c84cf01b43a44261892e13a2062c0cd018908f62e48ace840f00f41c840e584ee09fc2d240538cce1a2200dc33112c90066103883f01ca202400c81a1036606b4466890f1049006646880e5101207bc00d823d11a203944048207107e0ac43e58267003215f444e84a50af6233402988bf08921ea41c8803f07ba0f7c1c98441118e123416286af0dea116c25b84c71572234a11ec1ff0d1e1aa411e401b8f96099c072880911a200642be889d094a0984103883f056222cc3d3801b050e0a3c32f82c5069221e4353426190da0be4303401b91a203944048207107e0ac402988bf058a1a9c47989ed04c200642248737003615845b585da8037081c41f82b111a2039440481ef00a622fc16286a711e60b8c07489ed0d5e1bd439080190af6233413384490036150448c85750c160d6c23c88d30ab60e4c55c84b708b5006e103883f05622344072880903de014c45f82c50d4e23cc17180e913da1abc37a8721003215ec466857d113a099c3e584491166222c00d89190aea11e41ad855b0726116c22f84b7155202e446387eb03022bea1adc26111661e9c2e085c511a62094307828905160d6a00dc8d101ca2024103883f0562014c45f82c50d4e23cc4f688df0ea61abc37a81e7003215ec466857d113a099c3e584491166222c2f985630036231c246850515521ba422d83930812156c31085c111a5006e1408a2708820be42f8886d0b4e17041b4861d11a5006646880e5101207bc02988bf040e20fc158844911661e9c44583ab058a1a9c35688f30e42198c4f682e3040a098407480e7010e196c32f8737081e150c2a086550bb600642b984790035103e39089190ade166c2ed42678f96014c45f88d10c02180c2c0858b04cd0eae46880e5101207bc103883f0562088211ec207144220fa110c2010d260b12072c7cb05f6039411e889c81cb163402983bb01ca233411080e5119a014c3e5858d077607940ea81c30e12068445f848f11a20edc17d8207107e112451086a70d5e237c37a81e70ea6121407183ab0726156c2d3840f1652231a207c053117e11242638a290c4202b405c860f01561fac08c82948757014c3e5858d0776039446681e50342081c41f8a210d5e1bd445f848f08920eac50d845a87571f2c1d1c2fb1651079617d81e481cb014c45f839911a215e429d858d0f960bec103883f056222cc3d3888b0c0e128c46380e511a60e8c41281b9138103961cc848f0892131c22d86ed01ca1bca1d1c053117e0e642478207107e11244688291066a0c7c3f588570172267c4814291873218a431585a7096e25c44ac4267919a088c44e420784ce27e446882910342099c10387cb05e6014c45f822314010a46133829114010d1e01f8b608523234402988bf0f960bcc13382d9015a163440481ef0aee27e4138c53b08920edc24783990ae22ddc22f4267840e1f2c1798606845b038c0b081028447123c1db84490a7615e41cc854f0e2a1c740f386dd0dea12141e4845f0423038c01f80ad0209081e3e582f300a622fc4688601094a128c44e88c7076e081c16c80ad019a034407c87eb105a23344fd86ed0e4208442de8aa2842322742348211119a07a4551420791a21f2c252889d076e128c463848b00a622fc22481a1040e20240e988cd0a7615e41cc854f0e2a1c740f386dd0dea27fa103c1a111a2129444e83b700a622fc0f7857d040e233429d839912fa2a8a103c4a5113a23442be81ef0946231c30082f300a622fc45987a70392077438480c105ae088c46984c7108a08b42d38206845b1884311860f0c960a54187886c8447014c46c422191b2234a10ac1dd040f2e142ad41e58abe157420c83af001204b60238677042a09c40fa40af92321c52029cbdb015e2024029812d0f95054615886a7058d04b600380d3008e0bec5a980d782a203b2057c0af119a035c41f88d10a76014c0f7857b03662f6c3e580d308e20e4c1d4854f113a1c541db812b8e422a8a06bc0d700a6037409640d780a600ac06b40af80a60eb405780d7804e2f7a057c053075a157c300847101a61f2a029c8d100a602bc40481ef01ae04ac46681e5107e0ac45ed8207113a0edc2be87cb019e13a4238846f118e105c27084911666020c07185b50aba180c4ce810301260142103c58712f1079606b805301b604b635282d88257035c057880900a623443e5849d019e11c41c9812b107e0bcc16c412b8af614ec15881b31381047635882c481af035c3e5411584560c2a06bc8d1015e202406b88cd0af614ec08e81a103de014c0908453093a033c23883930a9e1c5438f88f30d621a540958115040904ae0e2832f05e622143844115919a20243d3888b107e) (q (ReplayFast.packedGroup 6 0x22b429d858b112215dc2e58afe846700fc2158431046616342f44233886210ac01f85e9115a162c44885ed05021ff411788a9085e09740f78233114a0edc3df8aa309461cac29b86d102c20daa119c7fd086210ac01f85e90b1622444568019069614242488b3a845f00fc21584310b0217a2105c0250099067618d82d680f707bc1724079864e2424419407185721fda01fc20b03ee169c21683f507ee10ac218803f11522a742e286170b02206445681ef116a1824038807910c220cc0d682b10bde0b1414086ad11be198c3a982010c3a15f432288910d4a229203cc58100e22184176860700f222840a58249114901e624e87be80e30a24117403f841606742d383f707da151401f85d300e2178c456807b00f2212c15c8233054e20ca119c81904660a24430832705da0dea03cc58b112222b42bb881900f20d8411983a9051221821b0c8330d3a1baa03dc8ad00f601e419f8361173a0ea4419859b0dd50ea6193862b061602a43dc425d869622d2119cb15103101c640c81af0b4e10ac21885ef050228f4456403f8416172411988ad0b4e15ec29d81ef04ba00fc44883b70f7e15c439187170dd6252c41981a1136d00fe0fb842d0856162c24c807107ae25ac1c9803f0a961c7c34a82e910660dc6179894085d306cc102425d8a8a169c450824d1122162c12e84a50f7d093629d83b713020da2038c42d00e210ac24c83d712d60ea40264245898e25ec1b4423387ea158c2d3824d116a21cc3c7842b0862182411988a50bde15dc2c588ad112214ec1228833062e0c8c4258861068a191c4e6874d0eb21d4c49586d10e320d34533863d06d2152c2eb88a1072e125453f840f02c2091e1478370848b1bac38f823f8d622422119c645139a1d343a9892b0e3222b43758833062e0c8c425828710c1082e3fe820b053e2522105c20b0ff908c6158834b05bd082e40c820b11620fdc1f685d30b0a2964140824510c2169c00c822f8c8e0ffa105c8ad033a169c1fa83f7153a08bc4258231057218ac45a858d0c2a2964119858d0b8210b42158b2b05e2122c16a82d704160744056846711422f0c39d83db07322242118c23f10c222b42d3823110660fb41fa83f706661f6400c858d14b20a043df83a3114a05ac274423f885610c4123422f8b4e01e411f823110660c2c11789db05d202a416b422f845e0c12123c58d129d08fe2d3831b046720cc118c1b914421ab4476894b112226a43df422f80f601e41b0419d87ea01ec1fb8217033a172443e8a9d046208bc0cd85a7047e1ff40d78233115a091c446871f0d2a296414089de911b1ff403d80710dd620cc16a8a5905da0aba119c7fd0b4e15dc456858b1122091c34e8233165e218234ec53b0b971c5439081ef1429091e18a831b10c220cc3758953111908fe2c685a714b20a0411388330372288434e823e844f0c6c08b419d87ee0fb4458819d044e174c40c83f700f608bc12385810b4e172a446c289035a08fa2e5c8610b96296414088b507ff275447f89cc848f169c45a82470c8a22942c082498d661efa123c2450ffa22d44e687590d62091c52e8832848f0c3c1768b42848b16141548a58844f091452c88b10b8a22a41248247033a089c45685a7111a21842c687fd0b960ffc45085770b1622441cc875510661efc17982d487ff1ff447787590d62242441982db019203741ff48ef939a0062446c5a7048e1714124858d0aee22a429d87fd03de162c44882330e2a1c8450a42338dd625620cec8b1042e01ec1fb884b046608c40cd819d048a09244468861115a17144778959940e20ca477c8a90b4e0acc15387fd05ee29d2446c5c51152212c30785a7115a2564419842b086223bc44687fc91df06cc37588ef139d256608b87fd06820ae44f682ff0d821ad24a4c42b086222362c685ee8b97191c45a42a7836626fc375429786260a9c4b9829682370db447f8982822f0bc44b3405d92ba23aa02bc117063a089c02b805d0b96096208bc31d001e089c02b830b022e046c446468d8d1a277a08dc11b0b72005249ec647139924ee46481b31075098e1358263040523663af863c8ba3015c113811b063a174446c405d838a017249ac5fb05bd117e22f8915923a287a2e8c5d10ac5236602e81c504b104f6278813c80af0c7402b8a8884a3081c1ec405d844e0c74182830b02ae015c007811b054a01720dfc31d1512003c0df825102ae0a923cac60913550946113831d061506fe02b88d9044e046c18e805d837e1d4202bc227001e046c18e805d00ae00544b9830b02ae0d845cf827f04a216920dfc227001e0c740df879506162e7c0ab807c8ba317442df80148ea3095c2e5875091b3071448a48d59072229c43f88c916fe219a2cdc2b10b3627b2446c2a504ad22161d480d908e121e61b6885792ba2422423c629083a18aa422c04314611fde1a982de8ee302d43b8479980a2040208dc31d023626ba1aec35d06111d5e2f784150bd51d2624c88d48d270bdc34946b385f2261a352ca2705f20e42351c5af07322bf2349c2a907051a3e235855a8d0b16dc31446818696233233bc5ad127d19d63048ae3139a187c2d684bb127d19ae267816b0a121244421466589a6112424789ba8c4b03345e341a38362068c32a46178b8616d456941718d0a05c2306c53b03de15ec2b8872b0d7a) (ReplayFast.packedGroup 6 0x18a427187fc8f7f2174431878310b2217c090848b10d205bc56d4389894a122c324834b07121efc0668ad1117a1e543b386d110ea206c575c32f05ad2b46568814b11352b461a585090c9217cc4dfcb3b119d1efe2e78ad11069173e1a586490b9e20bc2f9883c8b9f0d2c0a5889b15b6233a1c4c4a500f20d2c24583890863224c2848b3b11750e261a58649091610c41908295050e1d9c3b286d10e0221d41c489be88630d2c2848431091620bc59d883a88630d2c324848b05622a3c2e787bf0c920d2c1588a8f12ca10c2572c03107da279a218c48b103e15fc21845cf869619241588a8f0c32173c1a5864905622a3c2848b3b0a432594410408d8a42023428e4ae19226203a3f8c609098e1fc2200c16d0cbe2d7c554851d0802116a56ec34b10f6228c53c8b7f11e6231436488750f1e20721a7c8750dc905be1ab83590a1207bc1db857d13a21bfc0f386db0dce1c2c422857302de2b3431a85d7069d2b6e1db8a7915e62742491c7f9100a0edc4e889230ec20a1c14a832115af18ac423862909c616dc55f4ad18696192445e85470ece1e524dfc321066a0a544058777102e26fa2f9c509098e25ec3ca443187321124284862b0c5212dc2d3897b08b626ac37985f308612b3e08c80aa95970b7c17080e708f11a461d0854e8bb7207c1cc881486e723cc49585da85b707bc1b986cd0d222b2c16d4ac7979e00ac2384ab78b160f7a4c6c58d13192ad601b81049567295c1d7855a9467033c5194a31856628c24f9c9f30e1d2ab6246892c95471f8429289d095170c7c40549c586de1b24365892b0d5227141624995838a005a4aec64912b9196e0d6899510e90dd632488cf06ea196a544c287104d25761a2895c8cb71d643ef43758d621b443cf888311560ade12481a383460adc5ca424995be09241b7865b06e912f643389b10b050fde1fb84bd127d2a0e29d857b15fd29fe18d82d48c5b0cd43164a378a7615ec51b45838b0626ca4aec2b30da21ac4361895d06dd26fe32482870ece1b4435883f515be0b244df89ce890b11440508484936f191c4db4a758b1a0a641094a5981722d5a4b1c649105e20d43e8850912c5294e0e081d1002d05f61b7836d01160a140b8417382fa05ca520c01f017928f60e081d10e7928e63f488cb0e1a074c05682d88c6f24ac0f38a530c6e226a46dc0d105b105ce0b9807c8c6f0edc46d417d809205f407f456f8be618dc2b749718a760e644b8854e92c70edc0b584c912c6274246cc5410bae19cc46c496989a625a2518cb4f139d28a618f89648c470c84314862b108e16dc27188328b9b0e642e6460b96e2120437e86fb086a23f430f86230c160faa50dc14b119d285e24e87e0942b0a241b686c90d9624ac35489c512250236046816e94270db41b7828f02e10e261c4838b0a121202042c08502e114963f383b70fb510ee1b983f70a4a0a3c21d4a0b8b82160c2ae4a09862e280e1b6836f051205ac3e74a018a1219024ffc4c9017229aa065c0cb0e7d27e656e821e93e3028405e49d382d22f5a32dc28f156509260b181670cb5068e0d18248856b0ad415b8aac869f14841fb84b90d050b261a782c893a314245b249c19256079c1c488da8493092416247d3850e1f4a42ac28710a925764e7890306da06c44ae49bf9516240a0c9c19306d91bbe284844902961fa444d88cb02d613241cc86ef0a4119ae304866a937714244448925139126de3048664933f192445e899f0fd126be32487ff0f9a267e28489489303052c3ff48f18dc22b7c4788aea92fb1d9c3af86b10e2e2e4a4bdc4490ebe1d94474870116dd25ce05f80cb0e8d1c962838725050d24c63048930929311244a4496b8da20db24b4c0b90c12272c2fe89ba92bb02cc0c9495995ae2be24a9c2d903a22f3a4a7c4e109e22a62022c3c9011201124a4c0b90e1923fe27788ad8016005445643ad875a2742477c18702ee01f245ac10908e200945e748b189ea0eba456c0130e8522a60058013002a1c4a452c31f0c51228651c845a88eb13cc23a4891891a1244449419382ca064a446c16b156d21ce57787328ee31dc43ac451f8992147a430c4ef1065212e5a682c49067004c0058015002d2066009801500161ce2409c0150d8d1ff62db8ad08fef23041b488c28fb3226c3dfc9651029173e44d85cf10291e3e19a89648ee31ac44894769866a173a3a8c4e708cd1b7e35587f90af22012355c57f0af622622aaca5f14f61fb214bc5550c4d00fe01f829680af00fc02b46a5807e1d4234ec03f0ed1174601f85d0837f00fc0df45ed807e2e2a14cc03f0531002e01f800a802700fc00945d3807e284a149c03f0525005601f8014813300fc04c42a5807e0a922e5c03f0dbd062601f81888b3700fc4b9407d807e01f22b1c32112711446236802908dd119e236846f13162c62218c8ed0a9510be31485c90fd910b604b809d042510ae35582c48807280c2a743ff847a171441143f78a42100c29243f5868a0dba1f6c5090a210f6e18a8628875307441174361876e1202183c1910cad0976409830684931dc4166423388921424386422f81a20b7203cc33316b900fe218842b007e08cc43085e90b162244456858d0ffa08bc4548249116218a41db81ef00f204ac3534249886210ac01f823310c217a42c687fd045e22a42f682a31032))) (q (ReplayFast.packedGroup 6 0x23c19a841b00c1131604680790a2a131414a834b146617d41da87d101aa0bcc198899705ba24840eb87268beb192414383b50ece1f3c36887068be719240f785090d6d131632485cf0a120d2c2f984c50d920dcc41d45f38b9e0c8448045cf81aa181228ac08d0a2a0a541a586490a8e249228ac5630a291596324892b1355145651482b10c920d2c5478a030d9214241b98820898b141c3e843b58c921c9216dc5150dc21cdc21b865e84c705ac32484cf02dd0596144894705b6054618d8294811b05943f9886302a20cfc1a98841011a191431a886b124621a441482b104c625944a28629101e219c2d388fa811b05940a8835310820cfc431808d135e20a2046c16510c60ed443584c70c1205441ab83590f06217c15889cb0a121234224808d0e16079c495891913a214c42b2886887db21ac40787710c3d0ed60b2815106a6210419f88630fe6248c41482b110d2098c4a2862910ce169c1534263864215843ea415182ca218c03c815110d619142638509091a11243ca85f30ebe1d9442e88e90e021c442c583b482a3059443187f300f2054443483ed1052098c26287d487db112424687f3056229e435a86b90d5223a437389ff0faa0fb4433857b0a761c34318867287db1da4570415182ca1fcc03c83ed02a220a4131c2f310c6181c2c5885d1122098a0a8c50907da059443180b90fe621a41b9815087db05941f687d4898b196443043ed82ca1fcc284886903de1adc42083210ffa18aa18cc3ed0eb9059603c864902ca1ffc1a5831902d601743f784c50ffd10c6264816b0c92210c2fa8430898b0bcc26486490c0e20142c0858b100613143fc431982ca0c644c088068633142418c456f8db2022218cc1650f9a20140b283188ad302cc54d43198ffe0d2c3248ad717520c8422482950d6e0a1c34387650ad21c042404165863205921e1c2950786141a18cc5090696192418c85070d920dcc45d43198696123418c44c593e613120b2c50902ca1f8403c856f0fa20bcc24687e706962cec3a587da8adf1f843eb87dd0ede0d2c32482b10b9e1c3c54787e9052a28a43e74165869619242b78165117a1e541a586490ece1b4443a881b0a8e20d406682f315d5059628481648b9f0d2c32487f082cb15bc1a5864900f205942e788cf098e299c3af88fd0e650ed628e845b13a210cc1da45cf869619240f78373040e1adc376870b052a1fdc41e84c7091a11242e7851d08b6162c2198a608d6f185403889270c7d0596324895d110e1e8c4578165119d117e05d83a108bd173e24685ce82cb12341a58649167629e41b986b70d921bb4385876102c925761a585470ece299a492c767050d21f6190864f8c56211c31484e30b6e193a2b7c50910f9115e0d982b103de29e42bd853b0d6a1ae435487170dce287c2b784570ce521f61a5864910fa0a5415c86150c7e1d9c36886670e0e27b42a3892510c220ea492c333066a202a47ac0cd05e6040a43ec32110fa23d4480cb8d0c5618a427185b7153123d606686049113109421489d1124a190243ec64906962854190862b0c52138c2db887c822b046408a801290c3033417982d68fef03341798bc68e1f192430a863f12ba1d9a386c1ef15251a460e2899a898b1424556405d817201741b7443b836a1a42200c1c903ba1ce21e0c4c50dc1059631f86410bea184430985d9087605942004079893a01e2172c4df10c109260f78bd480f301e424582e51002219445b87e30696129444a83c1106e09241a58647118a230c59d81ef076e15f43198b1d0ae60ae4391884f0e2e0c6c31489450b4e1fda124c4a5112a20041a588b70f2e21ec451870d118a134c0b78733136e059c0b1874d0eb202dc05888f30da22b2c12482bb0ca91c361a588b7078220dc40088c305e6129444a81ef0afa1c344a288c104e202b416b470d86960c6c198884f103a21d41e1c8f500e10f0640088b7017223ac35388f314f2230a172c07909160b943f988630faa129442e8509120220a4131ca1708921324131864510d621a41db89d10df6173447488671362116c2c08b0c84c70bcc28484c90f06216442f85f312f61c3443588891356190437686f70de221040f386950e1e0c6c4e889c90a3a274c16a8aed086a0f041e181a104c62d7a50bc33f06a621044d7c923125b052c435492385e60c6c0ce82d5060a0304068819b0e81240642e88630f7f29641db88688e1b17cc43584490a1213244bd8889108227fc22e8829015a1816179819c85cb01e4245864905ca1ffc3e6834b099205ac25289af0ff21fbc28484490be60bcc4218807086318543868295015a0672172c07905c90e26324848b142e1fa43ed834b0be50b96252848b05ca0d2c21883198c920c6436787110a1224b21a7c0b911d50c660b5864906dd0b96252848b0fb60d2c2848b3b0fcd05be4808732806300c401982e480f31274090860502de2004432834b00f223143238389106e033416b8319069e213c36482b911e627b4461438990f6228c5bf88c280f3129444a88010696122c1c488c316760edc2be8633163a0ac403c4389871201e603c88368713200456e88c282df1294245816f0fe61ffc1a586490ff217cc491880682df1294302812109160e2442f88590f06218c42e87bf10d619142f9816f10d11efe252860507121efc03c88288ffb) (q (ReplayFast.packedGroup 6 0x68c0f38aa2817719241a582b115ca02ea03cc06105f601e40a7c48b148901e61a5806105f601e408b892f03be053c39382018a1210c20efc0d1149901e61a5864900c20bec03c816b00ba29140c9c121094a258c41d407980c20bec522807912021f4205dc50908920c6414388890d0e039c3b3838d0da21ac436189030176064a03cc4a503be0d2c324831901d2039c284888905622b944a282010d4e01e451081b910fd08061a58649063203a4284888908920ac457288f303ce24ac4e0823113a226ac32086110c2609ac2b582db113223241cc83c11745077e4b28449102a25142ed81df0dda22820efc1e713a20edc41041b18c2a15940d1c6a70d9223ac58f80b300f1064e30a83f50326273a00ec0bb0742007448e8462803b02ec00e416d85de259c497873d147a08ba0a7c2ef16b902364e7875b050d01e635386c911d628841b680bb034e0a34142865680d31924284848d129101860348061011a20dc06a807902d90236034845300c22194400834b0f2e21ec451808d118a191c3048b7f12ba151c3ac8767127a1ccc31e8595081a12ac37184d716fa068a046c061056201a443288010696230c53c86b50d721aa4331808d103a172448488c1128a16042ae824b136617ac44a85d50afa0edc58e408d83de0a240d689df040223042be85c10b062252034c06110ca200445b8069011a20dc46182f3118a191c0f7814f046a06c4269864d109e0c5c16b82d5018203444ca41b18fc61b945ae414f918a191c1a5881d10ea1b2436588f311fa01c4399884f09a61fdc3f1408d916e231430488650c8e20041a5887b1146151c5bf82b10eb21d9c547893d0e6618f42ca840d097e194439685b315ce21e2034c061116e2194400834b00f2230c046883705e6006c303881d0b0201a4460408d856229e435a86a9122620743c787e301720b1a034c1af04461d2c44a406180c201a44358645011a1fcc03c8869029e20a406a82f308de11c420b839303be219c2bd853b03621e543af87171796153a0d8c86b0c120cfc1a988410fee13f453b83170361077e06a886908e211bc20b82f3075a0e9c16c81c910ba1d04248857d076e077a116c7650ec607e638086e70271077e28484b701aa07bc43581bf06a621043fb84fd096602ac0718943090d06fe28486450f2a0dcc3b3874d0cce26d44f641b1960a203a0a7c0610fe621a40f7806910d6023403c82b1036206fc2388393029e077a0dfc86b0c8a033c0df84cf0fa9077e433850910d61824322885910be11bc23884b7074e0fb442e8235092215f41db87330672182a0dfc0ad14e506c63228795124e29e2034c08d00c201e4034882901aa05b623882f30aae181c2c5811f958e0b62034c06100f202340b682b10fe621a40f7811f015a06c450f85970d4e23cc034847d05c506c643389b10b021a3c55c411f80c21fcc43481ef00f202340b6835310820cfc15882c308e20e4c08f8867029f06cc2bd853b0a9e1c54479872100d20b8c23e8aa4823f11bc26f84ef152a11c43f9886903de28cc1d683a70b762174248857d076e160404188a50aba038c0ef819b00220c3408f806d029e1e620b6c7f30a1221a410381ef14f21ad435c86bb0d521c5c3738701027221742c5860702da02b407b8a1f07ba0e9c433416d88e212f41c98a36827312442be83b7171101a62bd853b0e42246431c870c80c301a41a58061100e192409c87cd02da141a09cc069069601844038649011a114c03c81210f2a1d9c36886b10cce04e43fb82950bbe0dbc071816111e904e63b987f50fde0ac41628b21046223ac080c19101ce2902034c0610c92023403c806902020d2c09c86c912561e54467850906e504e61a586490362141c3e880d505e61e5409c8767052a199c2ef822d06dd06c6324883d0fd20ed406a82f3052a04e650482d6820301a403086490696040409c816d8d9224ac3ca413980f219240308069011a0d2c0808609024221d40b6829506860db4164828f036204e4179832f141904e615c834b0c921dec4188a890a1219b43b386b70cf21a5c33386c303d6177c17f830101ce04e20d8c34b0be620820b6c6090fee202c3ca875f11fa06fc18e877d019e11bc23884b709e213844a7861b0456169c08a838f00b200ac12c4101907a233c28487f703de1adc14a40698696018403482b1011a114c08086c90d9623cc3548031164208c40f58a79011e0dd40b641018c92141c08087e880d30d2c046812100c2114c03c82b100d21b2436588f30d5200c4590823103d6023c0b6c2b1058a23ac0d889f0811f221c3048ac280d30ac4090864910ea04043d188af011e142414a88550c2a1adc1a183f506da0b243b381eb03f205b435886670d860b34338806916420bfc18080a10cf61a6c09cc11307d2087a080c64906da146c1b7408f811e06fc18e80cf0f4a1424237847109e2138408a838f110a226c24889be811f192443a836d06de146c4114061898a0d2c046807900c21fbc2e78295076a28cc3e640618a120d2c3b987f50ff6192403087cd02d6141c48286c90d961b3c479892b0d521c4459089ab0c82039c07486110c2609ac51088eb0322007c32a83a50dc6133421b852280c30ac41a58649019e11d42798563052a185414387670da2199c36183f516420c040b080e30216040409d8139004a) (ReplayFast.packedGroup 6 0x17c42db8134850b0e6429d86c10e2e0a1417f42718522068418d82d904e20a52143c181019a0422142c3690476153a13cc449091e098a138c0ad0c2a0ae439d426b930616bc3a9871906d1032e2c28b3c817f02fc0654127824e116a131c4d315de246a123c58f12ad059e0b3824684bf1124247836084b301f413f85ee829f06840a742398af209c20e8c53b0af62aba0e0c239039607040e886d284731fb40eb81c50e0905961b280470f860d942298164846f072c4b641d9862e076416a42338c1217bc2f885d50b4e08cc31e41b18b0224320b2c165008e06c2119c9a30c35080613c813482cb011c03487b10f860d2c11787ab06ce05943d682f1040105961b387c3045e1eac0b280ad0c9208ca117c333034505961a587c302ca0ccc18d87ab076a0a520b2c7c30f8e068c3d5816b128a1f141a586490af607bc0b287af0b9222941e14227838207443a141178666077c19981170189077e17882d6837b16344854069808e1ed402387c100d2011c3e181b182961f22030c8eb00c22882034c0470f82011c3e1834b00d2011c0d88335063e1eac3d98649148622320d8c96500d3011c3d780690f5606f419087b30c921dac3db87bd036106f602381a300d21eaa0d1cb8d0c5618a427185b71159018600f875d014201820a2c1dd05b9011e0238018817725d4510408b808611e203cc68d13d901861b6836f0d16022c12f8306808f0184023814500f220dc06a82ef093a02ea03cc145008e01e4462860910ca191c158849d118605ce0b9817d8d4e1d344c441738c12191c1a588f31256068c3ae847b14cd05160238079118a219403082fb02e620dc5228145116d040e0048102828b05b40a281bd11850516304864706961e5c45186c90e9a27541b78733139a134c3f186e50fee05f411c884f028a0ae454889c6837b129444a83b709161124304864706961e5c43d88a311e6079c49585010c7a0d3407480e7037a134c332816f016e059c0f982bb0f2106f61a5879711461f8c37287f702fa213c36582b900e2159c339417380c2011c4328079118a22dc3cb887b114607dc22488c30167191c30482b113960d2c46c81a30d4e1b243a68a2111d605cc49e8733003e02cc25f84d1037a27940c886890cce08c20d1c2b1069623cc49589190462159c31e417386960dbc0be8143028a249c5904113893a291203cc07900c22db4023886500c2122c2528113106e05cc427816d0666068c3f141cd81820b620d1c2b90c2a22dc224889506961e5c43d88a308d223041cc88c3076e15e429d873b0ce6064e5e880b70d6a1b5c074808903e505b617d811702d905ce17d8227063605b60ef812d925e005a089c047116e1124252806109160ac44618113109e185409687e301720b1c5d286a7118214ec48c412d8b1a1e3c40e812d118214ec0dc8a30825b2ae42e084f51565044e15888b70892129444a848b0c461f8c05c82c7174a1abc46086f512c1040e2c482fb025904064888907130502ee4d482d903a6254a023c04700f3018424e8b6c80bb19241a5831901d214240c9404780c226a40238863069601e445e864900c2017441a87950ebe23f40b688930cd61f84197881b130611a445c405d808e218c324834b00f222f443b87930562098c3ca87670d62199c47582c505be0404590404780f224b403089a900f2011c448814b00c220f42248509113622bc443834b0c92017414a88550c2a0ae44dd86870ece25ec07380e90d86132425c89c70602167c089867d1551017622485090c920bec3fb86ef0a8a28e2023c079008e224405d814b133e0a5418e822e808f01e4496848d00c201e411b834b0c9201740a5804680bb05ac02e404780f222bc3d1888700c207341a5864905f61fa405d82950632038c0238823034623cc0f3892b04622744500856b1435011e3d285d112e60414081804702e61d1c11281190615073632481cd02d60d2c02e8237829608da0e6c4a50712052c1a584a50916192417d823701760c64117829501c617444b981cd131a25cc0238258839b17440e68259959e1d1a11bc2fb107a045c0ef892f0e8d08be4118509115e1e8c443834b0c92068c31b8a1a829f02b416e407980c20bec0a7807910c6018417d8259148a0d2c324889f10ee1e4c25288930a1208bc41a833306360cc43f08295103605ac30a82b9050e13a43b38765051a0a143618711138e0c0410e810d07ed08be284834b0c92227c43b879305620c64074822f0c920c8419a829510360a1c3b386d10d860db44e382370119096603c806105f62914431816d106a0d2c324889f10ee1e4c25288930a120c64074864f045f1f840c9c16b0a0e241436486cf12561c445d8864113a6184413583f680f3018417d8a45032601e4030848b094a08bc41486590992112442e8869076e274423486fb10ce23a446b422f8a12217411787bf0fa908be158832110821854224885d0b1a21a41db89d10df619cc29d88671362295c55c88b10ab5064e117848b032508be5b68060832701e4252885d0892251443488670af20a4203cc06105f6053c03082fb00f22914324834b02d6017417d8201032501e603c806105f62914252822f04b20ccc18d87d30eca1c0455142598fa220bc1908a890eca1c044e883b7107508be1a5864905622b9405d829506420c7c3ee87d70f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x26a4512812785e21ec2059c16500260e8c3e280b302ca004c1d187c88167059400983a3024e1ec43de87b70ed607dc28b844901661f1a093c6090c8e0e8c1788a27148a1f1c3dd848b08920e6413582630f5e08dc3d540b1891e2582009c16508a60d94058801300960a1c4c8404b8b0217042ae89450946081c4c884410095004e009816501621eb44018453040e201413c853b0ff21b7c1cc81270fde02ec52f855500860a540a887cd066a10ba0a8c615056202e448186a708922462093c39909460bcc224848f04e2088a021c31f114a049c2df862b09ba2afa009c0b102ca010c24f83650026161c1038441050e25142e08a0b00970f7c2f485f10096092c13a82ae80270594021845305220a1a005c0130016204a093c4eb13dd010e0b280b108a6049c4c88043112e22640a1c34b0f0d010e161851702a21e7c4558883119224ec2bf83991212270c1a582b101761a9c35786ad11be17e429f853d11e61afc37a866311da1b345908231171e07b42d38043043e2082021c399051216f42d8836b0086050c0b8893f01720ad20a8c34b056229e435a86a91212288447589130aaa02e411e82b70fc9049e0588453042a264405881650946054441d889911920bcc1a581e30fce049c41083310a41049e2478449073215fc14481af04da169c2a9871f0e3a1b4437a836b024e2582136c2f30c4e18a425b831b08b60a5437686f7057223cc368869505c20dac5b4820882a318641a5826d105e225c03c87d90662205203cc289035e2c5403c85a705720544314426d82ca09b42be84a310720bcc24783b705820c6c1988295057e207a160c6290c56211c2db84dd11510afe14481ef128e0ae45028161068e020a136c57d03de0d2c0b283990a760afc13685c9114a0a5430a82b900e21ad435c86c10e2e19cc16086e705fe0da42a7843b07162a9438682690b32069401a800284db128c40582f304d9085605884530f620b542c085c1042a157216ac0b10f62006c3d787bb0f8a15fc1cc82bf0f8d0b2618d86290c56211c2db84dd11590afe29d8289035e100c4ef42b789da18b210fc8a5052a0bfc180821f014a1a6432a848f08bd0ad62608460829b242435388f3046207b41a588790c7e18f4147814d0e69060640588a50c56211c2df84dd153103be0d081ad121e208a058c0b10f9202c43d2880702ca114c25182b50302289c2c5844106960ac41488207119e0f7c1ad8a7901ee03bc07d86b515f614dc35484b10a26244c30b8ad302b2208c2ae80ab07f506060b280b1100e0ad42518449115e221c3d185171136123c1a582b1057e232c2c088cf0afa29e40f783b716761ad435c88f3163a020c35488e90db61b2431985d701c60adc48983bd0fd20ffc05681810d8a2c3a15fc0b102ca201c15a889b119e0d2c247845716750ad6251883d05e62cdc51388cb119e226c0f7826d84462f3411c416f87e609b2058c16f016205943fd87f50ee6145c4028189889202ca0b7c16502de110424f858b144e191c143820707be00dc07d818915f614dc3ac84b10da20d2c0a34291840e09e20c4c4410b16273439985a7096e17c42f48afb04ea062213cc441093e162c51383d707be03ec5d58a6315f505be058816f111e21bc5bf889882df191c3048449091e0a4413c834b02de0e3415885470d110a462128429084e2aaa0b7c16f16fe1e7a0b7c647091e25a430481650a2e0b244e6873309a212fc0b783eb0b2a18f42a3876684f3182432381b30dbe0e644be834b0c7a09e41c680ba84f3182432381b3073225f456287550b5216b424782bf16fe23c20b7c65b151e16ac15a40b181621fbc0b286470c121eb41798b37144e200c3fc81e3073209e43e641478882127c2c5836d06de0a040b08a5b15f502c60a3858102ca0d2c148883b0f62128c058816f105d02c60f788310ef61ec4304864702ca145c2be848f1676140c28780b10fa2060429a84b70592187a148c165040e0d2c59b83910c12191c0b285170f8e1dac3de87bb03de15f41db848f1676143c058829105771b244798721046724d42b840b1876e246c13c86650e9a0e6c1ca80b10e4227942b8416f82ca1104418877b0f62191c28b816f0fa20b240c08733096e2bea0b7c6090c8e134c48d82330eb20a044b541478696191c0b2816f10761dec41888390af601ec1b6836f028e0a040b0882f15f6162c22084b70465051e323857b00f6059428b83990c12191c0a3416f82ca05bc51382f3050f081c1c8416f869605bc17982da82df0d2c323816505b6128c303857702de0a540f182870fca2324269864c850f182432381650a2e0aec16f41e389460604066828711ea218416c832f0046078c028801100da03b215dc4d30c9a0b5444c416f82ca0b6c251860705de05bc15d42ef82ca0b6c31284a30c0e15dc323851702de0b7e3f3876f0fba149403d82910c1905be304864702ca134c48d816f0e9a1d640b0892b0da2299c1b688750a060a0429b85e105be0c5c49782d70d2202b406886650d8d0b7e2ed827910290b6e304864702ca145c3e3876b0f7a1f143dd857b00f60e640a3c3b706da0dbc56f82790c1a0a3c0a3817085ab0e6413c42c98e9a1d6449586d10522299a15dc8390fee1f920e0c1c105a90a4656f836f028e284a03dc34b0d9223cc390837300f611fc552428d8bde) (q (ReplayFast.packedGroup 6 0x12840b08984811707ac0d989cf0d4e23cc1a888ab11be1b34356866305662b0c5cb853d02862614104816101162bec44c414385120a3c4fc408b8082022a02ac1b306ca011c22988cf1156220c10a834b0562242447387e70d4e1ab42d385c911e61a7c410875d153e0a24074824100aa2b2a021c0dd00f20174025807b06ca011c030853b0286201c273804311ce18ac2e385c90b6e2afc19b80cf16a1010e27380430aaa239c51085a70d5a23b459f855081bb01741b28047074601e406e880306ca235206ec07900ba012c03d8147100a1e7c45580dc828f01e402e804b00f60326304864706ca0184158817280f70d940308839008e01ec41e84e701920bec06dc15108cd03261b2804700f620f441d8365008e1fbc273806103de081c064882700e21ae43738249105e289c2c584a1088203ec1ef40c982e2239c14485a7162901ee1d1883b0fde0d2c323883110561dec2bd807b06da2b7c1b7828f02c209843e88163019220bc25084db028d03263048249076e1c8c30688fd0a1e1874571867680970d9402e80c9008e004c0a680db117a012c2c4819280970d9402540db80260d9402380db002621dc44f8b7f117505360098365008e22e406d834b0026242435388f314f222ea06ec6090c8e0d2c48485470d4e1d643b388f315c605343ae40c980f2004c41a40618946011a02ec0790f6203243d680dd0f9201842c480130f821ef43db876b02ce1f0c2e089b315721eec279849100ba1eaa0b3c0130f8202362738ab880c301e43d8806101ba1f243e287c70696059c3e186490a1202343d5816b041a27143d981b914521eba0b3c53b00261f04273893708da189c05683930b4e23ac35688ed0aa206e42e487ae823f0ac4304864702f903763d880610562182432380130f8205cc3e340618f62004c3e087bd0f6e1dac245849509321f0c3dd80610f9201743d584f301ba046e55c87c481bb1dac3db87bd0916004c3e084950f8612643dd805d0f560236009821503461ecc19a808d03721eba030c0130f8212543e1848b0f6219243de87b70ed60d2c18c816501d21d9c36886b10cce0182064c7b106ca07dc06480dd0f920bf44a6834b00261f043e2811b09ce13cc3e187ab0c92215c283411b8f8e1f142bd80130f821f140fb8a850a762e5a06ec7b10f7a1edc5bf87c68193004c06487c0818f031c06c874281930a143e340798026032403c40538a76014c4f640c985e61f0406487c901ba16044a285c1059e157206ec2f301ba1f0c32480c90f920d2c17887ad0f8a046c3e3857b00f5046e11785070f55037617980c90f92139c31582d1126d032617982f10f5a032406e87c50f86046c0d887ae8237191c1a588750d9224ac0b240dd81ba1f0a08ac4f109c2045206ec34b0f7a1edc3b581650c8e1d9c3af86d111fa293c58f8adf04d9032632382f306960bc43d680c9050e16043dd87c7076e07bc2be890d0f5e0aec43a40c9892a191c179834b05e21eb43e2811b0f5e032414387c708de2b1c25b8a3f0c9a1eca064c2f305e21eb41a587c502361ebc24a864701ba09d416982d1050e1eec2bf80c900f61f1a064c64706960dbc4ea8161050227d454683b10d3a11b203cc0c900f20d9408bc117008d046e144811a822f127406a8b37144e047a03cc01301920d94023807901b70e8c3ff407986ca011c1a580db117a22ec59b88b900f2006c40d40db9176182432381f706ca011c1a588770f262cdc51388b9112615ec03d81e304920edc3f087230c1a059c47e8adf15c6187c26a840e8193004c3e080c9037e29143d640c9837e1eb41a584950f86036c3e481170f56032410687b2819329fc0ce80c9044d036e24a87c30c9212643dd816503aa1d7c3d588fd01b6077c19787af13062cc43e241bf8f8e06fc3e4834b050a181c2c087c500f2006c3d74285892a0a443e141bf8f8e0a143e1834b052206fc25b84cf08de036c3d542918696122c24c87bb0a122cea142c7c7092a1824323834b03de289c4a686070f761f142bb83b717aa183403d87230a060dbc47e81610c3e12dc29a42798746011a13ac0dd01921d0a138c5ad0a9509b6322867484d7191449842638af225c20eac6450cd5040e0ea810283e712344ff41cf891a2742018c03103e506f60e781bc849b12444bd424789762dc211bc38d135908c62468a588237191c08d421f8af2093210ac56310f908361a283b4831315ec38641818c8a1f7a08ac31d022905963228794824f061c26c40bf819a02fa065c4e705c902ce2e08616810b00bc042401382ca004c1d187c70166004c0b28453040e049c4c980cb03aa0602093c12702ca004c0fb83a302ca145c3e4876b0f6e1ef40c4419385f6261a0c0c16f075e127c513820d048d049e0b280130166049c1d187b0824f0bc40a884688167004c0b280b307461f12059c0b302ca064c00940bb891e23ac48e89608167059405980130b1a0e8c0938453040e02ec3dd858d030102ee1cc85790a7602ec1db848f03721ebc2e4829f131e17ac21985d516c5049e0b28013024e064e1d187c68303127c220824707ae262c5d54171951606020a8c5911449049e29d81650166004c0a88127074629143b587b70f7a1ec43dd848b0592006c1a58117089215e41cc83b7052a1ebc3d5861505720a140c9873a824f0bec09341518b22) (ReplayFast.packedGroup 6 0x6564d483a3116e175445e88bf0c8a28043af88fd117e19142c6889311762aec2bc88b9139a05bc2d3807a82f30be44d48113112622ec52282a90b1a0e8c45f848b177e22dc28483b702f20c54426861503220c9c15c85d5106a190c3b387650ec61ac438086e7090217e42ba81e9109506463ab827d0bde0e04540844682fb2b04321417986f60e0c477827f04f90566195896482270be408941178372070c1658397073a1a9c2048bd881f705f400f83530bbe01c44e3863d014206442ce40f794921882075c7870f8902362d882410816154a041c6150e5d02061db808280430084301808c80c3191408040218f6a00842c680610c0d008607b886910ba0204010858110ce06fc3f98829036615f40f782490f6a03ac39540f78b160232075c2b10d62199c34a8a1d05c6084410240bb887a1dfa055c499093e0ff2046c021010301843da40218f06217c42c86070f6a045c17d88290fe60654436808110ce081c434816f00420234042885d08820f7c2f880fb0b6a14dc29c84b1152902360d081ad121e203a042c3b70afa07bc15882c50d4e1ab447987210cc627b417185710df20d641ab80e70a862e62010c7b5022e20a430382fb0fe60204433886903de06541588281004211042f2885d0aba15f40d0822080430a04040886710d2065410386070f6a0bec3f98117105200843c28085101e243c15281c703b605e43a0853701d60564055408583de0ac40d682c502e21ab42be866310ba29bc0ff40818f6a21b4303811710520ac417d87f312121a9c479872110d207bc4f6853b154e0624171847d0c722462014c53b0af607c43754027812a01bc221821a8043008442e858b004e181c3da80f7040e255c02340278042217425287b480430654056802110ce1ed408b83a310521fcc0b38868804302b42c0802110c60204046801910d215742d380bb076e21ac47586a711be23cc3908753139a1ed41d187f30afa07bc53c86350ae5008601083a30f6900860df87f3091e1124229858107760084056878310be216441482b110d20edc2be81ef010603a400c8991105a21ac0b781a10c1201ec50e8a6d0b8a16d435386af101e2a5448c86f505060a2c254854101090086013802900422d9c4334021804202ee0df88288043008401481b110ca075442e80bb10c6034c3da41d5893e075205dc0ad0175077e16586af0dea02c20eac58b07c1070e4ba82ca837f045c3da41b18a2e065602387b4822f0bcc0ca811710c5009601280d6832b011c59b804705e6219c0ca81a105b202b443483a3144e1fcc42e819b83de08e20cac8690946088c513885c8327015c3d741738a12121a0b8c1ad056207bc110416389be23fa06fc2b31221021e18e85ed044a0d72040c7b50102219c0438163004e030c0678741038e011c046833c810302043f9808702c620a401380ad0a8a07845d3824b049e05cc06f80470be221a4220817082e702040b187f3105202b42c5886902e321740b3c3b70b2d037e0c980de8103163404087b4810f058c414816710ce009c05681a110be21640b887f3174e00640b9886b03261f5416686a70d5a237c39086630ea60654261873315c61354341878310be21a43c3857b13be07bc566808705d1065643487870c6a06220c9c0cf0f6905f61aa82ff04d218f20b9cb2d008e24e406f417184f21ed20b3c02702ce070c3a080c30f69059e3f981631052009c05681a1059a1a9c47987b501861d040cd886d10d229e419f8353060a21020b1c0d50f690546273846c829b15fc57f41498b5e278206bc0d70209051e01c8ab482871c0c3958b5a825704ac36a40038b3206541328002828325fc4838902825306ec5c8412384f607d208fc2b901dd03ce2db8a9c81df27b458d8aa681bb0d0442740db899204a2064c0b11692097a052c2990b1a17c204ec42516c9025e0218018810b101c49f407980f208dc2a784050a9501ee438855c80f312fc56c404d801a00143a140238932161c10383a707ba0f5c04b804d004625e202ec5a30615015640084950ea1012e2888bc0805700ac1c7404386ca017413c8043009601e402e807b100a0d9402a804700c2098444187e7010a023446740858696191c304895d023e151c28788f312561d64345863d127a187c0f6859509aa1b8203dc05d0096010c1b28047011a01e402e804b0086015403d880706960ac453c86b50d5203bc162407b80f2017402580430192015641d8365008e0154046883c80ab0d9402387ef00c2191c304894d0b020d2c0f7816f00aa136c54c85b50aba26cc417857d076e01ec2ea85eb0b4a17a404e826f04860aba03dcb730c7901560f7874908de20bc079857d076e14d42818a670ece1d8c33386e70465010e025836500ba018402380dd0086232c02a880305f6022a02ac043119201e402e804b00f6010c1b2804701ba232c15886810a2e018453c86b50d521b0402a82950c2a0c0417f80850b92239a042ca790d72198c35a86a903de0ac4453881f14f60a2447b8219059a07fc0a081230109015616088e7063e16dc53d8a9d059a02b45a8404380ba0154021408b89ce036a02ac36504f1010e03c805d009601ec06e8043100a0d9403081b306ca011c02a82950696185415989cf0d4e237c47986bf0d9a279c18082ff119e139c345875d014a052404586ab03fa))) (q (ReplayFast.packedGroup 6 0x57c0ad85370bba0f54067418f8b5e19845178912830709fc09a407f865601fa097c4c712fd048e0978086822b0e0c1be82a10b35044618a862a8133025c4348183011a20ec04c804f100a06cc08a8853056604443f382c50d5e1bd404b886913fa1f1c00d835311a1044604b88690222233c196818f024618aa088c09710d204440c1c899029a1f1a088c08d1076026402788050366045442982b3058a237c3a986ad11da025c434811110420a8c19487c7029305fc17c83828223026402788050afe023441d81b30222052208ac09710d21e8408a817305f21f1a0b9c31302fa060c2f6859b02e505f61be817d0705063e2e3862e82fb0ab42cd414d85f228ea08ac08d107602640278805012e21a43f38115062a233c4688181047e1d6208ac17d029a025c43487a10b960d7c14d811506f905f604b88690f42053404487c6829b1f1c04b82f910d104ee17a8088824718a4271814c8127163c154837b0706024c0cc81230425024e0a9809307a60962089c2a90b1a0bdc303869306f6044c0a9859b00fa09ec13f8a750bde0f4c0c8404f812e21a42c682f70c0e1f1c4d4804e822b23bc3e3411380de2382087c115027504362f68087044a04c412b4099919204343f3810f013222ea088c64511a1026604b88690222026446741118b820cb4314410f819a2322086c8c9011a20ec06680951175033604b88690b022d043e340a98656251204ac2b10ac10236046809710d10236176809511861f1c046830f10a60c9c467860f0646208419287e7166e28ec35988c9113223442bb83530036134c24786a2812b1f1c046830f10a60c9c46783231042025424e88bb0133052c46840958c0e00642c08353008a232202ec19d14fe0d7c054805d04b902363d0817d0f8e2e6c0868113012a230c0878821100a06bc19f8a3b0036226436f8493011a02640bf80890fce214c26488d10c2a1a8c46782d70c5202b42d382aa811b043c5cd811314761b7c44c87a102fa043404a88c3104220140d7833f11060e0c14085cb055a23441af815b10a60ae430a80cf0a1211240c780ff015a033405887e70dda1bdc37981110d7e24ac48c86a111da0bfc04686430a7a0864370418f80a203e4525409583161acc251838304e6025403e815f0bce14da04ac06d012a08a2089c96707521ce2087c8c91736044a086cb9b13320434087417d8f8e0df43d088ef02e70a6c1bd414d8b6e2062089c4011686043e16e80d10e7104360eb81c50e71039602188d0809f1e8400c804300420aa402788c301ca1f1c24e804901fa22ec1c0859b02960644467827f051a04d41f9844681cb0aa40cc821303ea26f413d827d0701013e359804e81870acc30a891881130e0c1bd81870b35015630a8301138e0434087885a80370be408980150ffe28ec449801b1172160445d86b3003222dc0b781ef0a1201ec11685c102ca22f200dc7ff00aa20d445d80c305f222ec45f8a3b1126092439186bd0e2e1d84044818b116e059445e8327003618a440d85a703a1030e151881b0ffe015441a88bf05f228ec449857f0a76030c19388bd0c122c140188645096e22dc25186b30bce2762061c2ad053625540bb813f00e60a8c40d82810ffe22fc17c8a3b11260df42cd815b109a030c067cbad175d030e30a81ef0a7606bc2bf879310ee227c24584a3116e05e428483b704922ecc0be81a90e561ca407385d90d2a1b741018845167102261c18b07064e206c54188bc80ab1ffc15882f91476224c45d83b701dd01163228bb502c9005617c849d0c0e16042c5802501aa0052018c14d0b5e1c6a00ac2f9093a181c2c0858b004a030c06980ad019e00640ca846d096e00c446488050e7220ec50f82b10d4e237c47986bf0ea61a2c3ae81e901c601140ac84ef09be078400a819f0a16085c4e38294808b232417c88cf037e18242ee862100a216bc515882080630be424e80190c0e16042c580cf004a065423680c301a602b42bb81d50a7600c439f882f0fde0edc12487230e521c5c3808045038e20f40c5869d15fe202c51582a30b7201441c183810bba0c440728b78808b063c418877b09ce056427784df106e202c00a8491035e164c0b9850501ce0e1c2a740318a760ac401881c702b213bc26f87870ee61fec02a8abf0e0a1fe43f683b7092214242c9818f022d00c625b875109ca136c018889b02ce201a018c609056214ec3c387730ff61fd455f87050ff20edc2c9818f008a07a401880890df6078c39181c30ada0e5c1ce840903b5078e0d087310aa9076e304891f0c661222044c7170ce6126c04441d5900620e453c82b10f11065606980ad076211ac4c5841113b206fc0e388cb0fca065446041c7838e226c40381671079071e0ea81c70f9a059c3ed41d5906e20bc3f78249125205920e3c787032a20020dfc8c3119e06543f34025979e11c40038024832b05943af88fd030105e628486b903f21aea067c0cf02fe22d2089c17902260652044c451089e10241c3827080630ac429d83b701d2039c47586a70d5e1ab4479872112321b74476856d08ee113c24d85d700620e1c0444045856214ec1db8bd505ce1c8c39486bd01ce1c5c33986dd0ec2126c23b844f08f6194c32186690bae0e1c022419585f226a4154858d074606543ab85ef088e01bc2168049177106c65ea88f91295) (q (ReplayFast.packedGroup 6 0x134c35140f586a6231a03fc07f01972194054c043118d01fe02787c30152230429d807f106e2314193816d100215ec17689410f7218a445b80ad0b4e28b406540e582be0df2061c177007102a6462807f106e0c9c1758b9b1686005c0a2807f106e0344096407f80fe22dc0548013118d02a603f88c5118e219445b80a90f8623040618111052a0acc0a688950c560cac196881d0fc606e405c81de8187030c065c14d1129030e46084b70196207417c832b01ae0a542248399091e116c37680c30a76013a065c4490372053444a848f04c6013a054c86501520a5418a894481532ae443287c3116e03fc02782b3096e1e5c45180cb112a03d416580e50152207207fc0ad01721f8c196842109c62c9441940f5891e112430a82b30d4e1abc0f389190dea097c22d85690a1e1e02072c1a1035a20042c481e48197161c4bb87c280ff2314463807f01962ae403f80cb1182039440087c3093a26a423340e58086219403f80cb02220a54159804f157a0a9a03fc07f0086219424c804f01ea230407288010b2228d207ac5bb0b05039602188650f0e0d4c3428315052901fe021886500fe20743cb887b1146225402787c3093a0be45228801035a0212070c1e70e422f2206bc0d7011205dc0394005800a048a06bc0050229034e0028172819b00140be40bf800a04ea049c005012502ee0028112814b00140864087800a021a015c005005502260028088811b0014052404b800a012a03ec00511dd00fe002803e80eb00142f64073800a174a035c00507f101360028292807b00141f7403b800a0a9201cc0050b9500de002859a801f001403e400d89a602e400682cb0d5e237c37a875314461882006c5f70bfa2862002c03b000a003c006807300861d0401b86c7029a02fa01bc00f001a0014384800f001a00140268747007a1c1401b803900861d043a1849d16820be40278581020a283c1db8713015a165c39f404d801a003c002803d00d601cc3a1800f001a00140218741009a005c28480370072127417c899d020e1c9c0b0826a80e7003400780050e1101ae0078005001a01342488016807b003c002800d0e8600f417c80e0807b03940078005001a013400b806b00ea01cc4aa874314761b1c3828037007200f4027808d0e7e0ac405d80cd01fe05fc2b08726819b034c0f780ad01ea03341c140bb806e001401c800d020e02ec082408d801e0014006804d002e0b0c046872709920edc0078005001a013400b849300320b5c28480ad16a90266124804e807b0264007800d000a1d0c01e87048133003c002800d05620ae439f830f052900f6035807500e625540078005001a013400b809902fe0de439384c9007a158439f403d809a01ac01e83bb088e003c002800d002e124c069830f064e0c8c14a87470da6183c3518005001e003438980750b0217c42f785b5026902660078005001a013400b806b00ea01cc4aa849301321cfc19387470296006204cc06b00ea01cc4aa800f001a001401b8039089203fc056804d002e0b0c5238a87098e0cb43a3404d801e001400680e5007200dc2ee8742807b0264007803d0946013204cc07307e200f404c8415083a144c299403d8eda003c002800d002e035c39e803d0f1a02642d387a90b8e170c3d2879d009e18243228244807b026420a8419007a00dc25283d881cb003c002800d01c31d04021870881af026420c841d093a11b205dc17f01c1026600780bb00761dd4069878d087a0264252804c8077003c002800d00761d0402187a881a715f43d040bb80ea01cc0358037001a1ea4021878501a6255405d878d01ca1df4176876d093a035406b40e5809e1ea4021878500761dd40068037017e2d0417c849d0b02035c3ce80ad02cd034e3d087a900861e141f98075026a02ec3c680d30efa051c056876d05f203920a3c03b0eea07bc0b380cd15421e72069c7a9008602ec3c68785028e034c01d819b0ee902ee1f9858b0175051e05687a900861e14176800f009a03963d480430f0a00ec3ba800d001e001401b80390bba051c00b848b076e073c2e680d382de1e72066c2b105020a8c3bc81ad14d902fe007804c8077163401d803705ee254204cc03d006e2ada046c17f006e003c01c877d017e0bac07f404f809e208404c88c30f8e0394434818b0f42128c359819506560ca446787e7033e023425b84d30a7222ec06680d308da10441e783b0811b067c464808d10760394434804f10421e8404c88c30f8e128c0ca831110a60acc19487e70d6615dc17c818b148a0534151880511320e0449d833f003602e41cc8a5503861abc2fc86f508c1013e07288690f8e02644618199011a20ec46481b9037e071c45d82350132230c3e380e510d2074446785af0d6615dc02788051212063c3568459168d0746046883b037e071c45d80b90fce026446180e510d213b44d241c7837e02b4066c7c70132230c24b80e510d2062c17c86b3019a042423883d1004906fe11a809911861f1c07288690316023441d819f119206e425186b30aee06fc45d82b105961ab447681c7119e16bc3308b1113d5071e27381510ea20f3c29c41bf8f8e039443482f90132230c251819f119229140a68805113202c40cf88c9011a245441d419f81ca21a43e38099118606662c086b2832b0be40c5837d07061acc14e85d30542) (ReplayFast.packedGroup 6 0x5ae2138425091a2d9205bc04f02d6229c2bc857b111e02dc3fd416b809e109c21280e502e6227c24684490902079c385801310620f9c1f283e300ce01940318423128a2d2c199885f075605ac28f4173809e004c4188173114e15e42bd888f12b61fea0b9c04f002620c4034c019169601a2072c0e5012e217c027801310620c9c17687bd01de048c30380030bce0e0a087c7fb08d22b52072c8b3009e004c418804310be0c9c176862b024e043c072851282db04442f841178052045a0b3c4e10ab1057e28b84f682a3145c25341498a2e111a0a3c5170771051628b84fa800714dc00141418a66000a09dc539000504d60c68002825b05ec001412789ba000a092c52d0005048e0c58002823f14a4001411d8a5e000a08ac52b0005044e222800282231104001410f8a4e000a086c43f0005040e272800281f713ac00140f989da000a07ac4e7000503be251800281bb125400140cb830a000a05fc315055202fa057c6451165022e24f80028053013c009c4270852004c3de80290ff60bec05788a70b12032c42f86b3000622cc2988a3b1682022c3b340af8f7a00a43fd82fb00261634057885f0197032c30340af8746000c2c682fb14762d044478891015e227a014c7bd002610a4212809d111e22cc021885f05f2037445380a9005206cc39585af0d62205c4e780e380120a5206ec7bd1166010c42f82f900260274447857d0852109406e87630dce01fa06ec427085214c459a800281af02bc45340cb884e1094211848b093a128c44f8003098e112432586fc80271ef4065801300321acc0344013819602744478013091622bc06b848f113d035e2738151052e119a065c09d111e004c2488002813b1ef42c5801912ee01a6021885e802701a444f80130ff6027405bc9a90f790276034889f111e02bc453809d0f7902be2148425084614ec2bc839916c50276034889f00261fec213809d0e06022e358808a815314ec2bc804681171624081882d0562275a009c42708521094211809d0e061bfc35886db0dce004c447857d079615cc02381fb0bf60b12009c427013a1bfc373801310be1ef4214842512ee15dc03fc1ef0ae5004e009801880d322cc45780690006005c03f849d0f7901fe5c187fb03de01fc45385c107b621242c1807102f2223a03fc2b10852109401480ef0b4e0d4c1ed829480d3109c214849509ce22cc021885f0222212430a83530c861d9c3338a790ff628d417b85890115011e21284290ad9005e04b802080130c4406b4003809e000c2c080170032010c06e88648007000c40088c1008e22540048837009b06cc1588249023a1caa023c0170032162c24c80430c0e219417c87c2803b0c440268252802f1f0c00e80470fc6005c11a82a315e2052200ec069116e1f0c03f834f0d5e1bd405c84d30006200405b804705f205343038895009e16040b388c08007000c46081bd002d000e0048837118e02bc3f1807f0196213c30780a910ca005c11a887b0f2e0ae41a9858d05ee181c06e848b116e0154269834f089a007435388df11e61afc3a9868b05fe000c4af40dd96821f0a065c7c30152219400b8311053a02fa05ec3110d2502ee08c810e815f02a44328017065202ea051c2b30c1e25fc0a0842b0e9a23cc35f892b01f5005e00b8069801220da01fc53b015e252a00bc81d002e01fc01f880114ba1ab447680cb00d216040278a83118101a603f87c305620be45a08607116e122c22480550fc6034c07a884e80ab02e42698a46807f1f0c2c682fb0c0e127445b844909160ac403f8055148e134c01f40558f86163417d8607093a22dc05c803f8fc6163417d8607093a0064034835301a6213a00bc0a9103a0ac400b868b007e1ab4476807f10ca015446085af0372028c027894b112a26a43e140a380fe207400b805511820ac4345803f0d5a23b44008a83009d01561588055100227b4027405585620b8434581e901c6162417b86070552084c0b787c3029a2d0407c812701fa01ec22383810b6a060c2f7403f83d224441628913118206844008589012e219417b8b12802f032c00b884f0562207435a86a91226200417b803f0fc60d3c00d87c2802f01fc40e82b10d6a1aa416382c5034e06dc47e86c1114621ec3cb860f05fe0c0411d821d0146188432e84ad024a1ba426880bc80230e6439d40098f8600440b6880105e624bc02a80170012013a02ac7c300220bcc06882d68023013c02a80110f860bcc06e880114a60b642c6860701f2268402340dd8012015205bc48b14d500263e182f31476002405b88b68013002417980d5093a0b640e48bce816f1f0c1798a3b112a002403f879710f6228c22980b7118216040e4882c816f123c0f783b70afa14ec12485cd043e08e41cc87230b5a12144748717087601e202ac7c305e601540e688db002d015602a88c10f860bcc03f8a3b009e22541db80b70b5e20740e58323062e2004432829501ba047a05bc7c305e6013c51d8895076e15e429d81a10a9a06c438a87210ada17543e182f3009e28ec0f788010b1a011c18782a9032101560d087c305e601fc3cb887b114615140e98ac91002013c0f78019008e18241878325052a1f8c15c83530036160451d801502de1124269860700f6122c2d3862114321d343ac80b70d7e065c3508a9f00a90416069829481ff)))) (q (q (ReplayFast.packedGroup 6 0x10c3da8115170618a41ed804f0f5a0c9c3d987b106a629e435a86a9069d00ae09380fb115900762e2801e800b015c0998075010e0014112811902620074015847281470644465406b939e028c25d806a808b0d4c022409b8c1216bc3104073856202f2035c8df0ea61a9c35f88f305621914304835312fe23742ef84cb01ad00f60a587c10c8a0bdc2c682a9009e2e0c24c87bb007a1ec423487c50af22aec2ea805f8bde1d5c01f403d85ee052c3e08509170612643dd858d009e0aa43048645056200f43e2816f007e17c42f785a70baa2dd201fc63b029100f62c686450af2040455d801f0baa026a007c2ed06462c1c035817d14ca00f40a2800f025a04d40c5811d024a0a54039837b009e006413b8a0714220b5c30a841f0342072c0eb80f10766017c12882570b4e1f143dd8449057200fa01ec3231332032c5de813705ba075c01e406b85da0c8c1b8899904ea0bb419182d6807b00f4035815e81c7038c027412b82562202071c7b1037a16343f7883f037220e40db816b01c612742458835037f0edc2e681ce837b06e441c853b036e15e441f804310521ec40b580e31682122c41a8509076e0e6422481cf14a21bfc2e684330dce1fbc2b682a914d106e60dc883f008620a42c081b707761ec45a08991106a052c41e41b9907e010c41485810372181c17c87b0837303bc3d841b58e9e14720bbc2a3003d05ae07780e282bb01b40bb815d019d038e41f804f008620a417c8b830c0e1fbc071883d036a0d4c14a831507b6178c04440e39072010c41481b704921c8c38b82f9150605ac00f835301c506d641c81b7008620a417c804f1706056400d87ef003e06bc111416b809e0064304853b05f2181c2bb81b710561dec5c1801b0fde0e6424784490446092402981b50e460af40b5403b80761a920dbc1b7012e20a20dbc82f029a1ec20b5c8e90e2e05aa0d8c44d0896043a0d2c1a502e2218a0d2c9a7004105ae13880788253032c1c140bf86fa0dec096803880ff24bc0e04063825201fa00fc7af003e013c0b5881b017e1fb40f788250086203c0a681b1102a169c10f823c803f1ebc00f84a5102a208c0b5881b01de131c24580bf0fda20443bb804f03de0edc2be806301420e4c1cd8395034a1d340db8581104a182453e855a836f191441241a583ce1c8407085050ae2039c03440a18afa0edc0f7844908b61bb437981e70e42038436d85050ae2039c1e283c90a86150421a8041021d018e2248815103e176c5388248803f208c0b5881b0f5e02fc3f68063009e07bc408877705f2053430388150b02006424783b7103e173411c821f0446097c280801f014216b42d481a50a1e043a0b5c7af017e1fb424e816b009e162c2c08815103e06dc40782f9004a03541db80ad0b2e202a0d8c2f907b606c4406416b9682018a05fc58d009e0bec0b581b9104a010c4d48607101e205424e80bf076e206c2248991101a073c40f82b90c2a1c0429d85fe8373208c17d816b0032010c4078b410296206a0dbc043104906c651d82b903ee2094021861506a6203c00d8015089206c4411899100a6207a0d8ca3b102a0d4c021880f0036112430a82b900a6207c2c0860701de131c32284f90a12093207fc57901fd069e2f785f10b42060a0cfc7eb02961fa20cdc3970b622ac20ccc53b0af22eda0cac9fd0fd1064e22880e70905031e3d987ab0326031a0c8c3150c560f6c53b80f2831f0c543e083db0c56058e2db8162831b048c1c0400f86220514096813500e600dc0078225083e0c2425984fe826704cc0434175834206cc0d7883f104a0c8c50341738222022c09d416d8b1605b20a9c17506be0dfa048c25b04aa02440a9817282fb05c40be8862831704b409a800e82fb010c45f417182e20be43e0417b879a1dfa013c11107ae0f7c013820a82e3013c0bd88bf0f82006c19f817d0ffe0ac41a9884d01a600243f0881b035a05c41bd8381062a048c45e80bd8c8a02f20b8c7c1003622fc1a9884d0012206c0a6889302fa1ffc2be817b050205c20bec01b067e0534154858d13ba245c1c0860702d6003c07e89bd0eae05242f7417b906a0bb445f817d02f6061618780cd06f6099c01c417b909a0d4c0bd417d867e05ee00d87c082e709dc007416b81de181a05ec4cf0855026e14e82f70bde1d5c0a4809b017a27a20a0c449091e1172042c7bb0ed61edc009c013010901e60098078821f004c3a2410380262aa2072c0130a19035e0098958816f004c20440af802624fa054c0130cbd0276009866c80ff004c371406980262792033c3770275019603887b280c7025c4074013813a004c447402981161d2a009c04f0026227c2138429084a123c12f80290dfe1fec373857d00fd00a61dd80291062004c44f804f08d2035a009c013115e01a40578029106201a41f383e507c6019c0328063084e10a421280b7111e0064027849117422aec054857d021d035606a849d05e6009205bc013115e00a441887bd01aa126403484270852006423786090a6212dc4f1406980d2037405b80291062162c3de82f301aa009205bc029016e20c2034c0dd005200642c088310c0e010c176885e808f043408181408027013c009883100d2011a05bc60705e61ef2023c04f01ca02dc453853b008e1ca4380816b113e004c41887bd05e6127406a874b0049) (q (ReplayFast.packedGroup 6 0x26f2001c0030b1a0bec00c8043004205345c182a901de0024025807d05522eec016804902920fcc0c187568013000c5c180ef055205342c682fb00120e0407e89bd00bd00260018b8301de0aa40a6858d05f609fc02f40038006053400b40078b5a0e7c2688b870aa1000e0018017000e002414a800d008a002c44d880711a60d4c00d8033009d002e17c802f01c6002c0bb838306f605fc19f801500361e9c445889d004a1faa017c02f001d00360048295000e005c001800d008b233446583530296006a006c009052a001c00b82f900060034071800f009e1b7c017889b100e234c0488353003500be0228018801b002414a8007002e000c006800b01b2005400c40258732124c03c401586a6191400d812f0eb21d4c35886f112121fe44fe87cc801b226c403804d009d002e15c806100310026003801705f2000c0698009001605c4012830f002a038c466889d1012234c0ba800d0fd5009605b8089055a00da00ac30f01c60ac452f801511961914263842a802b00543fc88070f9a003624985af0019005615889090d5e1bd403081951135002e00b82f90012001c24e8b41009e00642bb80d5004a038c05682b114be0b2c35386ad011e23b4005853b0a9a16bc44d804d100d002e44b879b0026200a003c01705f2001c00a8019067e0d4c14a8315016d001e00b82f9009e000c0b88891000e233444b879b10fe200c2be81ef0a120edc0bc825f0dfe1b6c37388450ae215cc2a185410bb2002c0178bb301d2039c04e80a90ca6040c1cd80a0805f038c193800f0c320d9414a80a3078e01741ed400b919a14241188071020a1f92003c01702e20be402780030dbe001c07182b1001600bc44e844900a20a5406985610fb501461a9861500a500be17c80b080171b7c17c88090ff214241db807f0462297c3e680d9085d001e17c804f0dbe05c4193800710121fe428480c9029e01fa003c327001e05c417c804f0a76224401781ef035e001c44e886f0a1211244ed8629108e12dc2d385b70016153447d8b5909521c5438e85d707420e7c0f386f50326117408780ad032e067414a4007801e0be4048804e8007005c07782f90246181c05f818d07060cfc00a800702262a04001813b01a60c5425888e309fe060c209400785f203bc30380bf031a048c06080cf01da001c02880a6818301b40ad80ce817f048c01c85e702ba000a05bc37d0186022201ac5d7028500ce24881be805f00d4017803302561e2a058c1b300fd02662d78176812306bc03f408d8d4e079c390813880ff066438e86dd0e2a079c1cc83b70446123c224825f01de0f1428c826280f302e405b404b85f20232016c1a70701003e048801705da035c098804b01a203040078a3b0d8d003e03c817d001e024402580c1002e0bb406b8131018a034439384c9091a00b41c280990732013c050807e80970264048801705da035c09880c500f205f4056800f0f56012c0d080b10f7627ec37988ed0332013a058c01705da035c098804b01d61eb40d0807902fa003c04880c50f56132404c80ad091a112422e86ed0de61c84476804f0a7615ec0c4854d0baa169c0bb858b0bd5026600b82ed01ae04c4048804b020e03c43e280c10e25024600b82ed01ae0b5a03cc07901e203d400b82ed01ae0dc4490874280f3025c010804b81ae281a020cbc50f91007e2bf839903de09241db821f04721c8c09585cd0b5a12144748717008201e2007c099003e1d2c00f801701ae0b5c05680b1009e04c405f811d001e012c04887ba8133007c00b80d705ae0374077808b01321eea025c0dd009502c604b802101621f1405fc123021102c600f81068133025c01080190132049a048c17d01621bcc47680d706d206642d381a102ee044404880be824f035c3d680eb140d026600f80d7026205f405680110f9203143d584d302821bb437887210ea602643e2804f024e15f40f780bd15d20a5200fc09705da0082002c005003d003e007801e807700ec00f40918122007a004c009003d02ee05d801e8263266400f405d846a0172052c0a5003d04b60ac801e824f076400f4125921e007a08ec965003d015e02b801e82332dec00f41179612007a088cb01003d0426583801e820f284400f41018692007a07dc22b003d016602c801e81f308d419d40f5838a007a078c1d7003d03ae0e5801e81b30ca400f40d78646007a05ec3b703ce1c8412f86330ae5016e06c805b027902de30784d308c61bdc37886b10ea6295405b854912bd02de37887530dda06ac0dd860f0566257c48c85a90b5a06c205ac71f0dee02e44fb40a7820e029c08440a390ce028c428408d80fa0e02043c32713b6058c3144077815a02e43dc87b080eb0cb40d14001800202da033c4350335000600080b5022d018e4dc8480805717e422a844d0896018c0e140118f96010c3da802b13b61ec403a83150f66004417b87ad06a6013c3c3811a80231f2c02187b5005601d403387bb13b61ec418a87b30566185419687ab009e01dc24580dd0f82290c4c880110f8901de0278b830c0e1eb42c0835301d5019e088808b00ce1d2a03ac62b005701d401585b701ea03e43d587cb00861ed431483db02b20c9c3d9801f0f62290c02780870f5a02342c682a900ee0a32043c1ad14aa1a9c479835314f101d601585b701ea1f0407c87ab0f96) (ReplayFast.packedGroup 5 0x10d421c8247015d003e00180150f5a000400c860900120eec00f87c101ba013c30385810f8a006c29d804d096e038c018800e803f000c00a87ad0f6e1dac00080190c1200241dd80970042114c02783b70afa007c3e28581023205bc0f7807b0b4e16d445684a9004a0e4c1ca839b0abe068400980e303ba07243a1809f177a01a43d5857109a603da012c1ef0afa112424787b70ed600a437684af004900a61db8449091e1c8405e80e10ae215cc43989cd01d215042ec84d10ea615bc05740258d4e1bb452e845b01c6134c16b83250f55007e24787b70ed6007a00ac04f012e00840018001003200f45c180dd02e2112401287ab055204a419280e301960e0419f80d3052a0054245858d00120eec1db802d0866043408f811500521f1403d85b5115a12d4085815712de0d8c0d0827b041d00a61cc85af0cdd009604b80210002000c00c803d170603740b8848b0c1200241dd802501c6003c027846901fe1f12012c48b0562015200dc46d0a220ec41f8810d008e055409d40098032025c01080090e9612640b880290296000200ac097004205dc06c81288013000c3dd40018016000c00880030002002400587c5012e00842c08991157225142e08607065a156c055817a8017000c3e4400980061f2400080030012181c2c087c480130004001811b0002000c26f846501e618042ad87c48003002400c80970042000c3e487ad00ea013c5c1812d0f56122c0008453099201dc224815108ba024c37b8327062a1ac407180df05290006284848b0a76000c03a87ab025a1dac3e0818f0932021c14a87bb01c6185415c8579076e037c03181a900ce1ac401a80008013006404b802100061f24027812d035e00243dd80330f82021c04280e28013013c2bd853b0006025c01080750f5604b43a5848b09321f0422480770992117437b86f30d6223b450f8aaf01c6169c4724003802e000c2c0814d05f22d040b8804f0c0e264424580ef003205bc03d85b50012002c01c813f002a201c44d87a3110e2b4c2be81ef0a120edc254825f0dfe1b6c37388450ae617642eb80a9015e040c1ca80a0802b000c2c082f90c0e03bc5a08019001b052c0b8400b80060be42c08b41029a05bc03d80190c0e03bc4c8817100160524037806d030e012c0a38363019a034c1818145096a052c059400b800616040a682f9009e181c077816f00122d0403d85b5023200644c88171005a17bc0b0817f0baa060c100837b033e002c0718185052a003432281810e9a24ac041400d8c2a201c44d81ef06a61424116864280170b0c05c80f9061a042c06d867f0de207ca004c2a9007e00b42f7807d01fa))) (q (ReplayFast.packedGroup 4 0x1eb400387c1009e00243e280230f7600440d680128023000c00387c1009e00043e5804300420bdc00487c500461eec3d682ed01c61edc3b581250342004a004c003009e00043e5804300420bb407182b105ee1eb400887c9054e026400180010f96010c01082f70f5a013c2bd853b05da038c0d981ef0562242415386a70d5a169c390866311da05b42b882e90a9e0efc3dd40078006002400387c4801f22b407d803a8013000c3e58043004200240bb84530b0200740b68118800f000c3e580430042002400082ed01c60bdc3d680070f56032c08b833f0f0e013a003c00300221f2400087cb0086008417680e305ee1eb448488df0ea606cc35688ed000e1abc37a86b1001205dc15886090f6e1dac26980b912be169c2d4816d0f760e642bf80b500561182004c00300221f2400087cb0086008417680e305ee1eb43048a5d11be1d4c00787c50b5e00244af80cb0f55003e00180010f96010c01082f70f5a0bb407181ad0f6e1dac2c0804f040e004c3dd808b004d002600180110f9200043e5804300420bb407182f70f5a297446f87530d5a23b40d685af013612dc0b98a970f7500060278019000600040078645001200543d6857d1576175c2ec83b7092214243db876b0c12186404b802103de08b40b284f906b20a540698041036a) (q (ReplayFast.packedGroup 3 0x2400387cb0ed61edc3dd804f03de05e40328013035a007400a401180061eac008800d00020bdc001802308a6002417680e3000e1f2c02787bb092214243db876b056215f40f78081011a05e411680e70d1601941ab818f0f921824322826b126605a40724011801a114c004800105da038c17b80070006004402780190f8a2a1400d818f052a0d4c3c3401b8f9601cc3e4401180061eaa006c003002200343d54015862606840d6810102ee00dc052837e801b001c00187cb002a00343e44015800601d2008c00105da038c0b88095000d002600082f700061eb2003c00100061f2c3b587b70086008417682f701c6) (ReplayFast.packedGroup 2 0x5c00c800b0022004c06c81770006000400382f705da038c0068009024219143b587b7150a01ac14a80c700ae00140a980bb028e1d0c0b3805900b6003a009c0030002001c17680e300120ac400580610f89002e008800d08a60d940d2800a8013003400082f70006008c00882ed01c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h27 h28 h30 h43 h58 h120 h122 h123 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z992 u28 28),(R u37 Z1906 37),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R (R u43 Z2191 43) u59 59),Z3455⟩,⟨Z594,(R Z1470 u30 30),Z2381,Z3722⟩,⟨Z797,(R Z1657 u128 128),(R u124 (R u120 Z2684 120) 124),Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),(R u101 Z1941 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u1 Z389 1),Z4115,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2267,Z3534⟩,⟨Z652,Z1536,Z2458,Z3784⟩,⟨Z864,Z1732,(R u101 Z2729 101),(R Z3930 u115 115)⟩⟩,⟨⟨⟨Z157,Z4050,Z157,Z157⟩,(R Z1102 u30 30),(R u120 Z2054 120),(R Z3236 u59 59)⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R u57 Z1254 57),Z2336,Z3591⟩,⟨(R u7 Z707 7),(R u27 Z1554 27),(R u57 Z2499 57),Z3840⟩,⟨Z892,Z1824,(R u120 Z2790 120),(R Z3951 u12 12)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4069,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),(R Z2142 u58 58),Z3333⟩,⟨Z491,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2362,Z3663⟩,⟨Z758,(R (R Z1604 u91 91) u127 127),Z2595,Z3883⟩,⟨Z912,Z1870,(R u120 Z2897 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3998 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z996 u28 28),(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R (R u43 Z2196 43) u59 59),Z3479⟩,⟨Z598,(R Z1497 u125 125),(R u43 Z2388 43),Z3756⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),(R u124 Z2688 124),Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4019,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4121,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1226 120),Z2276,Z3564⟩,⟨(R Z675 u30 30),Z1540,Z2466,Z3791⟩,⟨Z871,Z1753,Z2758,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z1111,(R u57 (R u43 Z2067 43) 57),Z3274⟩,⟨⟨Z476,(R Z4153 u115 115),Z476,Z476⟩,(R (R Z1312 u28 28) u58 58),Z2342,Z3614⟩,⟨(R u7 Z716 7),(R u27 Z1559 27),Z2548,Z3866⟩,⟨Z899,Z1842,(R u120 Z2794 120),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4074 u115 115),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),Z2158,Z3352⟩,⟨(R u43 (R u27 Z512 27) 43),Z1431,Z2368,Z3670⟩,⟨Z773,Z1615,Z2610,Z3892⟩,⟨Z917,(R u37 Z1885 37),(R (R u120 Z2906 120) u128 128),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u101 Z1932 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1206 u56 56),(R u43 Z2228 43),Z3510⟩,⟨Z609,Z1528,(R u43 Z2401 43),Z3762⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R u124 Z2693 124),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),Z3213⟩,⟨⟨Z447,Z4129,Z447,Z447⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),Z3570⟩,⟨Z680,Z1544,Z2479,Z3820⟩,⟨Z878,Z1761,Z2772,(R Z3942 u12 12)⟩⟩,⟨⟨⟨Z190,Z4059,Z190,Z190⟩,Z1121,(R u57 (R u43 Z2080 43) 57),Z3318⟩,⟨⟨Z480,(R (R Z4161 u115 115) u127 127),Z480,Z480⟩,Z1326,Z2346,Z3619⟩,⟨(R u71 Z736 71),(R u27 Z1564 27),(R Z2566 u58 58),Z3875⟩,⟨Z904,Z1860,Z2799,Z3962⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4080,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨Z583,(R u124 Z1435 124),Z2373,Z3710⟩,⟨(R Z780 u12 12),(R Z1630 u30 30),(R Z2618 u59 59),Z3898⟩,⟨(R u27 Z932 27),(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,(R u101 Z1937 101),Z3158⟩,⟨⟨(R u71 Z368 71),(R Z4109 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1215 120),(R u124 Z2263 124),Z3521⟩,⟨Z631,Z1532,Z2437,Z3778⟩,⟨(R u65 Z840 65),Z1726,(R u37 Z2710 37),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4028,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,Z2029,Z3226⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u57 (R u27 Z1248 27) 57),Z2330,Z3577⟩,⟨Z700,Z1549,(R Z2487 u128 128),Z3830⟩,⟨Z882,(R (R Z1817 u107 107) u115 115),(R u120 Z2783 120),(R Z3947 u12 12)⟩⟩,⟨⟨⟨Z290,Z4065,Z290,Z290⟩,Z1127,Z2135,Z3324⟩,⟨Z484,(R (R Z1338 u89 89) u122 122),Z2353,Z3654⟩,⟨(R u71 Z746 71),(R u27 Z1572 27),Z2586,Z3879⟩,⟨Z908,Z1866,Z2824,Z3967⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4086,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u43 Z2179 43),Z3443⟩,⟨Z587,(R u124 Z1439 124),Z2377,Z3716⟩,⟨Z791,Z1646,Z2650,Z3902⟩,⟨Z971,(R u101 Z1898 101),(R u57 Z2926 57),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z993,(R u37 Z1907 37),(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u7 Z337 7),(R Z4093 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1183,(R (R u43 Z2193 43) u59 59),Z3456⟩,⟨Z595,Z1476,Z2382,Z3724⟩,⟨Z798,(R Z1658 u128 128),(R u120 Z2685 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1223 120),(R u124 Z2268 124),Z3545⟩,⟨Z653,Z1537,Z2459,Z3786⟩,⟨Z866,Z1749,(R u101 Z2736 101),Z3935⟩⟩,⟨⟨⟨Z160,Z4051,Z160,Z160⟩,Z1103,(R u120 Z2056 120),(R Z3237 u59 59)⟩,⟨⟨Z470,(R Z4148 u115 115),Z470,Z470⟩,Z1288,Z2339,Z3596⟩,⟨(R u7 Z710 7),Z1555,(R u57 Z2503 57),Z3841⟩,⟨Z894,Z1825,(R u120 Z2791 120),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4070,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R Z2143 u58 58),Z3335⟩,⟨Z493,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2365,Z3665⟩,⟨Z761,(R (R Z1605 u91 91) u127 127),Z2597,Z3884⟩,⟨Z913,(R u37 Z1873 37),(R u120 Z2898 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1008,(R u37 Z1912 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z342 7),(R Z4101 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2223,Z3488⟩,⟨Z599,(R (R Z1498 u89 89) u125 125),(R u43 Z2389 43),Z3758⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),(R u124 (R u120 Z2690 120) 124),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4122 u115 115),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u120 Z1227 120),(R u37 Z2278 37),Z3566⟩,⟨(R Z676 u30 30),Z1541,Z2472,Z3792⟩,⟨Z873,Z1755,Z2762,(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z1113,(R u57 Z2070 57),Z3280⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,(R (R Z1313 u30 30) u58 58),Z2343,Z3615⟩,⟨(R u7 Z722 7),(R u27 Z1560 27),(R Z2562 u58 58),Z3868⟩,⟨Z901,Z1843,(R u120 Z2795 120),(R (R Z3959 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4077,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),Z2161,Z3382⟩,⟨Z520,Z1432,Z2369,Z3689⟩,⟨Z774,(R (R Z1627 u28 28) u30 30),Z2613,(R Z3895 u12 12)⟩,⟨(R u27 Z919 27),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2907 120) u128 128),(R Z3979 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z365 71),Z4105,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2234,Z3512⟩,⟨(R Z621 u5 5),Z1529,(R (R Z2433 u107 107) u127 127),Z3763⟩,⟨(R u1 Z817 1),Z1712,Z2700,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),Z2011,Z3219⟩,⟨⟨Z450,(R Z4130 u127 127),Z450,Z450⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3572⟩,⟨Z682,Z1545,(R Z2482 u128 128),Z3823⟩,⟨Z879,Z1763,(R Z2776 u56 56),(R Z3944 u12 12)⟩⟩,⟨⟨⟨Z261,(R Z4060 u115 115),Z261,Z261⟩,Z1123,Z2117,Z3319⟩,⟨⟨Z481,(R Z4167 u127 127),Z481,Z481⟩,Z1328,Z2348,Z3620⟩,⟨(R u71 Z739 71),(R u27 Z1566 27),(R Z2567 u58 58),Z3876⟩,⟨Z905,Z1862,Z2804,Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4082,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨Z584,(R u124 Z1436 124),Z2374,Z3712⟩,⟨Z785,(R Z1631 u28 28),(R Z2619 u59 59),Z3899⟩,⟨(R u27 Z935 27),(R u101 Z1892 101),(R u57 Z2923 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u101 Z1938 101),(R Z3179 u58 58)⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1217 120),Z2264,Z3524⟩,⟨Z635,Z1533,Z2439,Z3780⟩,⟨(R u65 Z843 65),Z1727,(R u37 Z2714 37),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4029 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1083,(R Z2034 u56 56),(R Z3232 u59 59)⟩,⟨⟨Z460,(R Z4135 u115 115),Z460,Z460⟩,(R u57 (R u27 Z1250 27) 57),Z2332,Z3578⟩,⟨Z701,Z1551,(R u57 Z2490 57),Z3833⟩,⟨Z884,Z1818,Z2784,(R Z3948 u12 12)⟩⟩,⟨⟨⟨Z291,Z4066,Z291,Z291⟩,Z1128,(R Z2138 u58 58),Z3325⟩,⟨Z485,(R (R Z1339 u89 89) u122 122),Z2356,Z3656⟩,⟨(R u71 Z748 71),Z1577,(R (R Z2588 u113 113) u122 122),Z3880⟩,⟨Z909,Z1867,(R Z2829 u56 56),Z3968⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R u43 Z2183 43),Z3446⟩,⟨Z589,(R u124 Z1440 124),Z2378,Z3718⟩,⟨Z794,(R Z1654 u128 128),Z2651,Z3903⟩,⟨Z973,(R u101 Z1899 101),(R u57 Z2927 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z994 u28 28),(R u37 Z1908 37),(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R u7 Z339 7),(R Z4094 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R (R u43 Z2194 43) u59 59),Z3469⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),(R u43 Z2383 43),Z3733⟩,⟨Z800,Z1659,(R u120 Z2686 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z3204⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1224 120),(R u124 Z2269 124),Z3551⟩,⟨Z659,Z1538,Z2460,Z3787⟩,⟨Z868,Z1750,(R (R Z2748 u113 113) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4052,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1106,(R u120 Z2057 120),Z3267⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2340,Z3610⟩,⟨(R u7 Z713 7),Z1557,Z2541,Z3854⟩,⟨Z895,Z1839,(R u120 Z2792 120),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1141 7),Z2154,Z3337⟩,⟨(R u43 Z506 43),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2366,Z3666⟩,⟨Z768,Z1606,Z2606,Z3885⟩,⟨Z914,(R u37 Z1879 37),(R u120 Z2901 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1010,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z343 7),(R Z4102 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,(R u43 Z2224 43),Z3508⟩,⟨Z602,(R (R Z1499 u89 89) u125 125),Z2392,Z3759⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),(R u124 (R u120 Z2691 120) 124),Z3916⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z440,(R Z4123 u115 115),Z440,Z440⟩,(R u120 Z1228 120),(R u37 Z2285 37),Z3568⟩,⟨(R Z678 u30 30),Z1542,Z2474,Z3810⟩,⟨Z875,Z1758,Z2770,(R Z3940 u12 12)⟩⟩,⟨⟨⟨Z188,Z4056,Z188,Z188⟩,Z1117,(R u57 Z2074 57),(R (R Z3289 u56 56) u60 60)⟩,⟨⟨Z478,(R Z4157 u127 127),Z478,Z478⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2344,Z3616⟩,⟨(R u7 Z723 7),Z1562,(R Z2563 u58 58),Z3873⟩,⟨Z902,Z1855,Z2796,Z3960⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4078 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R (R Z2164 u105 105) u122 122),Z3384⟩,⟨(R (R Z545 u91 91) u107 107),(R u124 Z1433 124),Z2371,Z3707⟩,⟨Z778,(R (R Z1628 u28 28) u30 30),(R Z2615 u59 59),(R Z3896 u12 12)⟩,⟨(R u27 Z922 27),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1212 120),(R u124 Z2261 124),Z3515⟩,⟨(R Z625 u5 5),Z1530,(R (R Z2434 u107 107) u127 127),Z3775⟩,⟨(R u1 Z823 1),Z1723,(R u37 Z2703 37),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,Z2022,Z3220⟩,⟨⟨Z457,(R Z4131 u127 127),Z457,Z457⟩,(R u57 Z1244 57),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z685,Z1546,(R Z2484 u128 128),Z3824⟩,⟨Z880,Z1765,(R u120 Z2780 120),(R Z3945 u12 12)⟩⟩,⟨⟨⟨Z264,Z4063,Z264,Z264⟩,Z1124,Z2119,Z3321⟩,⟨Z482,(R (R Z1336 u89 89) u122 122),Z2349,Z3652⟩,⟨(R u71 Z740 71),Z1568,Z2579,Z3877⟩,⟨Z906,Z1863,Z2806,Z3965⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R Z2169 u122 122),Z3390⟩,⟨Z585,Z1437,Z2375,Z3713⟩,⟨Z787,(R (R Z1632 u28 28) u30 30),(R Z2620 u59 59),Z3900⟩,⟨(R (R Z969 u91 91) u115 115),(R u101 Z1895 101),(R u57 Z2924 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u101 Z1939 101),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u71 Z370 71),(R Z4113 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R u124 Z2265 124),Z3530⟩,⟨Z644,Z1534,Z2456,Z3782⟩,⟨(R u65 Z849 65),Z1728,(R u37 Z2716 37),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1097 u30 30),(R u120 Z2049 120),(R Z3233 u59 59)⟩,⟨⟨(R Z462 u12 12),Z4138,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u57 (R u27 Z1251 27) 57),Z2333,Z3579⟩,⟨Z704,Z1552,(R u57 Z2493 57),Z3835⟩,⟨Z887,Z1819,Z2786,(R Z3949 u12 12)⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,(R u7 Z1132 7),(R Z2140 u58 58),Z3327⟩,⟨Z486,(R Z1340 u122 122),Z2358,Z3658⟩,⟨(R u71 Z749 71),Z1581,(R (R Z2589 u113 113) u122 122),Z3881⟩,⟨Z910,Z1868,(R Z2830 u56 56),Z3969⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R u43 Z2185 43),Z3449⟩,⟨Z590,(R Z1441 u91 91),Z2379,Z3719⟩,⟨Z795,(R Z1655 u128 128),Z2657,Z3904⟩,⟨Z977,(R u101 Z1901 101),(R u57 Z2928 57),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z995 u28 28),(R u37 Z1910 37),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R (R u43 Z2195 43) u59 59),Z3477⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),Z2385,Z3746⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),(R u124 Z2687 124),Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4120,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1225,(R Z2271 u107 107),Z3563⟩,⟨Z665,Z1539,Z2465,Z3789⟩,⟨Z869,Z1752,Z2753,(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,Z1109,Z2059,Z3268⟩,⟨⟨Z473,(R Z4152 u127 127),Z473,Z473⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2341,Z3613⟩,⟨(R u7 Z714 7),(R u27 Z1558 27),Z2547,Z3861⟩,⟨Z897,Z1841,(R u120 Z2793 120),(R (R Z3955 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4073,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),Z2156,Z3339⟩,⟨(R u43 (R u27 Z509 27) 43),(R (R u27 Z1367 27) u59 59),Z2367,Z3668⟩,⟨Z772,Z1614,Z2607,Z3886⟩,⟨Z916,(R u37 Z1880 37),(R u120 Z2904 120),(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u37 Z1915 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),Z4103,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,(R u43 Z2225 43),Z3509⟩,⟨Z605,Z1527,(R u43 Z2394 43),Z3760⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z446,Z4128,Z446,Z446⟩,Z1229,Z2299,Z3569⟩,⟨Z679,Z1543,Z2476,Z3816⟩,⟨Z877,Z1760,Z2771,(R Z3941 u12 12)⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,Z1120,(R u57 (R u43 Z2076 43) 57),Z3317⟩,⟨⟨Z479,(R Z4160 u115 115),Z479,Z479⟩,Z1325,Z2345,Z3618⟩,⟨(R u71 Z733 71),Z1563,(R Z2565 u58 58),Z3874⟩,⟨Z903,Z1856,Z2797,Z3961⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨Z580,Z1434,Z2372,Z3708⟩,⟨(R Z779 u12 12),(R (R Z1629 u28 28) u30 30),(R Z2616 u59 59),Z3897⟩,⟨(R u27 Z926 27),(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R u101 Z1936 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2262,Z3519⟩,⟨Z628,Z1531,Z2435,Z3776⟩,⟨Z833,Z1724,(R u37 Z2708 37),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4027,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,Z2026,Z3225⟩,⟨⟨Z458,Z4133,Z458,Z458⟩,(R u57 Z1245 57),Z2329,Z3575⟩,⟨Z691,Z1547,(R Z2486 u128 128),Z3825⟩,⟨Z881,(R u43 Z1773 43),(R u120 Z2781 120),(R Z3946 u12 12)⟩⟩,⟨⟨⟨Z287,(R Z4064 u127 127),Z287,Z287⟩,Z1126,Z2126,Z3322⟩,⟨Z483,(R (R Z1337 u89 89) u122 122),Z2351,Z3653⟩,⟨(R u71 Z745 71),(R u27 Z1571 27),Z2583,Z3878⟩,⟨Z907,Z1865,Z2817,Z3966⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4085,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u43 Z2174 43),Z3412⟩,⟨Z586,(R u124 Z1438 124),Z2376,Z3715⟩,⟨Z790,Z1644,Z2647,Z3901⟩,⟨Z970,(R u101 Z1896 101),(R u57 Z2925 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4011,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R u101 Z1940 101),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R u120 Z1221 120),(R u124 Z2266 124),Z3531⟩,⟨(R Z647 u69 69),Z1535,Z2457,Z3783⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,(R u37 Z2719 37),(R Z3929 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z4033 u127 127),Z141,Z141⟩,(R Z1098 u30 30),(R u120 Z2051 120),(R Z3234 u59 59)⟩,⟨⟨Z467,(R Z4139 u127 127),Z467,Z467⟩,(R u57 Z1253 57),Z2335,Z3589⟩,⟨Z705,Z1553,(R u57 Z2497 57),Z3837⟩,⟨Z891,Z1822,Z2788,(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4068,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),(R Z2141 u58 58),Z3328⟩,⟨Z487,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2361,Z3661⟩,⟨(R u71 Z751 71),Z1582,(R (R Z2591 u113 113) u122 122),Z3882⟩,⟨Z911,Z1869,(R (R Z2858 u115 115) u127 127),Z3970⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,(R u71 Z1175 71),(R u43 Z2188 43),Z3454⟩,⟨Z593,(R Z1469 u30 30),Z2380,Z3721⟩,⟨Z796,(R Z1656 u128 128),Z2663,Z3907⟩,⟨(R Z991 u28 28),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
