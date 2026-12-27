import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 98530627489893313900199942) (lf 57731273498697)) (node (node (lf 2214731785) (lf 123155503644696) (lf 2214731785) (lf 2214731785)) (lf 4058562945784431853606) (lf 53331750363153) (lf 1067481769849749676)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 12349489300) (lf 123159866687640) (lf 17114783959)) (node (node (lf 2214846489) (lf 123159530176596) (lf 2214846489) (lf 2214846489)) (lf 106115691405495) (lf 140202699579551) (lf 3211529))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 647245) (lf 62129453998121)) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 5839151123) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 14967070875) (lf 17114816731)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 123710025179345) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 1105992) (lf 22541666230281) (lf 22541666230281)) (lf 129204227498147) (lf 1679437) (lf 16040943787)) (node (node (lf 46730922074117) (lf 117659287601196) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849709) (lf 50583239688212) (lf 508967238281003056)) (node (node (lf 6241394715) (lf 16107044931) (lf 6241394715) (lf 6241394715)) (lf 549473243359494186) (lf 8389402717) (lf 69827176415294)) (node (lf 6644097059) (lf 141300197744817) (lf 6778806307) (lf 3277119))) (node (node (node (lf 13691617421) (lf 1015815) (lf 13691617421) (lf 13691617421)) (lf 216197523944275980) (lf 15906480269) (lf 68726792429645)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 51682885648406) (lf 1153054011597390000)) (node (node (lf 4228112411) (lf 14228774996) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 53332690001951) (lf 141304291786976)) (node (lf 1368103) (lf 55530505183301) (lf 15839568068) (lf 3260747)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 5436088337) (lf 10201563160) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 13745371906056) (lf 12885450816) (lf 13745371906056) (lf 13745371906056)) (lf 34638307581975) (lf 8255152219) (lf 16577650871)) (node (node (lf 53330676293663) (lf 14228095060) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1843297) (lf 3195149))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (lf 96768366002312) (lf 876635) (lf 7315742819)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 14295916691) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 1597519) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639145) (lf 1810525) (lf 68727732019293)) (node (node (lf 123708011454617) (lf 139653278580836) (lf 123708011454617) (lf 123708011454617)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3326245))) (node (node (node (lf 79790579942186610048679940) (lf 14227767303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053937981860438178) (lf 6241755205) (lf 62129722712165)) (node (node (lf 14295408787) (lf 131952938975276) (lf 14295408787) (lf 14295408787)) (lf 106114751766697) (lf 119311307415701) (lf 508966138500743216)) (node (node (lf 6241394709) (lf 17046683715) (lf 6241394709) (lf 6241394709)) (lf 4501284809600976371738) (lf 8389369933) (lf 140204310257855)) (node (lf 12013854883) (lf 17248559281) (lf 106993846205060452603936802) (lf 3178821))) (node (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 11879686315) (lf 778319) (lf 110016382146554406048989228)) (node (node (lf 118207768879251) (lf 12214829110) (lf 118207768879251) (lf 118207768879251)) (lf 11289668611578869858322) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 6375858207) (lf 15034081376) (lf 6375858207) (lf 6375858207)) (lf 69823350956079) (lf 69825364451359) (lf 141303352131776)) (node (lf 56628003282983) (lf 55530236715013) (lf 495453140528414790) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 44535120453641) (lf 7584161893)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 132506252353681) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 13893107776) (lf 84122774184073) (lf 84122774184073)) (lf 34088551759894) (lf 6107586587) (lf 8389615707)) (node (node (lf 4362346513) (lf 126458199326806) (lf 4362346513) (lf 4362346513)) (lf 140200686117023) (lf 436900847076114464) (lf 3244303))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 1794253) (lf 8255299691)) (node (node (lf 12013756563) (lf 102266124582956) (lf 12013756563) (lf 12013756563)) (lf 62125695672337) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 6107389979) (lf 14362001475) (lf 6107389979) (lf 6107389979)) (lf 101717107875993) (lf 68725718605909) (lf 68727664902236)) (node (node (lf 1008911880453079184) (lf 16107143280) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4362584112) (lf 9445746397716005191888) (lf 3326247))) (node (node (node (lf 83572548509830) (lf 15033171975) (lf 83572548509830) (lf 83572548509830)) (lf 26941055131685) (lf 3984911095072614285324) (lf 59930565189677)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 972894631594852500) (lf 141303419363505)) (node (node (lf 50579279872012) (lf 14362001480) (lf 50579279872012) (lf 50579279872012)) (lf 12953542829) (lf 123160135155916) (lf 9445881521099733975230)) (node (lf 55528357404707) (lf 581699) (lf 486445941139456068) (lf 3342661))) (node (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1827023) (lf 132507057873069)) (node (node (lf 100615985488019) (lf 13087752250) (lf 100615985488019) (lf 100615985488019)) (lf 1466515) (lf 9076798002144061472918) (lf 2056439)) (node (node (lf 10671579287) (lf 15436734566) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 88858040197222780681601030) (lf 97926681079912863791333380) (lf 135805726941351) (lf 3277139)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 468418346611163204) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 11274879016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 119307280507017) (lf 125357211287616) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 16846135515) (lf 8523833403)) (node (node (lf 53328528744465) (lf 125359358771296) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 123710025212121) (lf 3211543))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 1794243) (lf 16040960235)) (node (node (lf 46730922074131) (lf 11543314476) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446929) (lf 50583239802948) (lf 62129856946257)) (node (node (lf 119857371898002) (lf 15301640259) (lf 119857371898002) (lf 119857371898002)) (lf 106115288604825) (lf 68725987057749) (lf 69827243532351)) (node (lf 2885984291) (lf 12953575609) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 3020005381) (lf 15435874311) (lf 3020005381) (lf 3020005381)) (lf 26941055082509) (lf 14832738501) (lf 62129722662957)) (node (node (lf 47832447000599) (lf 12214460470) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 52232641470487) (lf 1153054011731837104)) (node (node (lf 2214846487) (lf 16107044936) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 53332690034775) (lf 141304358904033)) (node (lf 55528357404677) (lf 1630403) (lf 15839568068) (lf 3342663))) (node (node (node (lf 1433759) (lf 10201194520) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 7895918115861830975622) (lf 116560715481146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 123709622509721) (lf 2056371)) (node (node (lf 14966579351) (lf 1695868) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 140202833862871) (lf 3293443)) (node (lf 100616656707747) (lf 125358017388738) (lf 135255433986214) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 98531217785703672605851654) (lf 57731273498665)) (node (node (lf 3288473609) (lf 125354526933016) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 62127843385361) (lf 1080994217999302828)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 1794139) (lf 17114783927)) (node (node (lf 4362346527) (lf 125358553464916) (lf 4362346527) (lf 4362346527)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3227913))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 876621) (lf 7047028777)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 132507192090799)) (node (node (lf 7969714099905612644488) (lf 589891) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651826838) (lf 14698569883) (lf 17114816699)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751548590) (lf 123710025179297) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 1695751) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649251) (lf 5436448837) (lf 16846250155)) (node (node (lf 5704425477) (lf 123156845821996) (lf 5704425477) (lf 5704425477)) (lf 106114751783081) (lf 121510330785941) (lf 4169459615997977296944)) (node (node (lf 6241345557) (lf 16107724912) (lf 6241345557) (lf 6241345557)) (lf 549473243359494170) (lf 68725718556749) (lf 69826371108926)) (node (lf 3422904355) (lf 12953526449) (lf 7181492323) (lf 3309887))) (node (node (node (lf 385041) (lf 1106044) (lf 385041) (lf 385041)) (lf 486415151055323148) (lf 1695823) (lf 68726792429613)) (node (node (lf 84023517546408279781031942) (lf 125356540198966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 47834259308566) (lf 1007715)) (node (node (lf 6375596059) (lf 14362001487) (lf 6375596059) (lf 6375596059)) (lf 35738356211759) (lf 69825498701855) (lf 141304291786944)) (node (lf 30239321546787) (lf 42336097181701) (lf 1892455) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (lf 8486322024707362447494) (lf 8486466157489704943750) (lf 7047274569)) (node (node (lf 5436219409) (lf 139648178307096) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 101553901350691461298487312) (lf 69826572574823)) (node (node (lf 17593863946248) (lf 13087801408) (lf 17593863946248) (lf 17593863946248)) (lf 34088551858214) (lf 6241869851) (lf 2056315)) (node (node (lf 2214797329) (lf 139652204838996) (lf 2214797329) (lf 2214797329)) (lf 106115691372703) (lf 53332690051153) (lf 3326221))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 101166412513416) (lf 12175328519692063703106) (lf 8255283307)) (node (node (lf 12013707411) (lf 11275305000) (lf 12013707411) (lf 12013707411)) (lf 62125695672361) (lf 14698602707) (lf 140203773485287)) (node (node (lf 7969822190145161560200) (lf 1695939) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639129) (lf 53332555817045) (lf 68727664902236)) (node (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 141302345474257) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064430763) (lf 7315497029) (lf 68727060930667)) (node (node (lf 14295441557) (lf 11543740460) (lf 14295441557) (lf 14295441557)) (lf 97318390276241) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 17593931038732) (lf 17047249022) (lf 17593931038732) (lf 17593931038732)) (lf 12819325099) (lf 123709890978005) (lf 140203773386943)) (node (lf 97867944738979) (lf 9445602264933327044768) (lf 1876069) (lf 3195205))) (node (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 909391) (lf 110016824881924623630434348)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 1499315) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 69825364418591) (lf 3162371)) (node (lf 56628540153895) (lf 55531042086981) (lf 495453140528414758) (lf 3244369)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 57729796874309) (lf 62129454227529)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 1008921229322190992) (lf 61030076833839)) (node (node (lf 119307280507029) (lf 116561118134336) (lf 119307280507029) (lf 119307280507029)) (lf 279253416822489110) (lf 4501428942933745877018) (lf 8389615675)) (node (node (lf 6509830161) (lf 131955757547606) (lf 6509830161) (lf 6509830161)) (lf 105015911309487) (lf 53332622934048) (lf 3260687))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 1925325) (lf 7449960491)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953526441) (lf 6241869909) (lf 8389492828)) (node (node (lf 1008911880453030032) (lf 139654083887216) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 4362584096) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 92368641532038) (lf 15033491552) (lf 92368641532038) (lf 92368641532038)) (lf 59926672416811) (lf 14027432133) (lf 68726792478765)) (node (node (lf 47830433718291) (lf 12214362166) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 990909030104334484) (lf 132507191877809)) (node (node (lf 50579682525196) (lf 15033172040) (lf 50579682525196) (lf 50579682525196)) (lf 1532077) (lf 121510666338508) (lf 9445881521099197104318)) (node (lf 24741763391493) (lf 680003) (lf 486445941139456036) (lf 3211591))) (node (node (node (lf 1695889) (lf 10201096216) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 1958095) (lf 130307900350637)) (node (node (lf 118209782145171) (lf 12482838586) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 9076798001593970114710) (lf 2023635)) (node (node (lf 12819095707) (lf 16107044943) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 123710025195735) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 97926681115943859833552900) (lf 135255904018630) (lf 3342675)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 468414498119122952) (lf 57731139051561)) (node (node (lf 1204243) (lf 11274936360) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 7010591510958326464662) (lf 14832853147) (lf 8255266875)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 123710025212113) (lf 3227927))) (node (node (node (lf 22541666164741) (lf 1105987) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 1925315) (lf 16846266603)) (node (node (lf 5704425491) (lf 11543371820) (lf 5704425491) (lf 5704425491)) (lf 91882494582086001678942224) (lf 50583239802900) (lf 62129856946225)) (node (node (lf 119859250970779) (lf 15302418532) (lf 119859250970779) (lf 119859250970779)) (lf 864792845495894168) (lf 6510321749) (lf 69826438225983)) (node (lf 6644080675) (lf 12953575601) (lf 9445746396616225063072) (lf 3309873))) (node (node (node (lf 5167751181) (lf 15436144742) (lf 5167751181) (lf 5167751181)) (lf 59926672416805) (lf 15906480325) (lf 68727060930637)) (node (node (lf 47832446984211) (lf 13893025846) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 47834326425623) (lf 1085498367919390896)) (node (node (lf 4228128799) (lf 1015880) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 69825498701915) (lf 141304358904001)) (node (lf 10773096719422698307588) (lf 1728707) (lf 1933541) (lf 3162443))) (node (node (node (lf 1695919) (lf 13892780056) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 7896026205551489900678) (lf 117660227125306) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824083) (lf 123709622493337) (lf 1728691)) (node (node (lf 14966841503) (lf 17046683727) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608856825886) (lf 123710025162911) (lf 3326211)) (node (lf 127004935774371) (lf 1026937276964839618) (lf 1108016365720617126) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 7584161895)) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 62128917192721) (lf 1957999)) (node (node (lf 18143619751945) (lf 12483264570) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680279) (lf 6376104027) (lf 16577781975)) (node (node (lf 6509830175) (lf 126458065109076) (lf 6509830175) (lf 6509830175)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3326217))) (node (node (node (lf 2508919334607006007301) (lf 11275395112) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 828759099802173576) (lf 745551) (lf 1925227)) (node (node (lf 5570256915) (lf 125355600674856) (lf 5570256915) (lf 5570256915)) (lf 62126769446959) (lf 14430150867) (lf 140203907735783)) (node (node (lf 7969822190145161576596) (lf 1597512) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653868811560468630) (lf 16846119067) (lf 16846250171)) (node (node (lf 106113677861009) (lf 131956697071716) (lf 106113677861009) (lf 106113677861009)) (lf 9371810785588751548574) (lf 123710025113761) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 1105999) (lf 40134926016521) (lf 40134926016521)) (lf 129205167022243) (lf 6241787981) (lf 1126030764565946538)) (node (node (lf 10268876947) (lf 125355869110316) (lf 10268876947) (lf 10268876947)) (lf 132503030849705) (lf 117112149942421) (lf 508967238280806448)) (node (node (lf 6241345549) (lf 1015875) (lf 6241345549) (lf 6241345549)) (lf 549473243359428634) (lf 6241820749) (lf 141304358756543)) (node (lf 3615787041520735256611) (lf 12953526433) (lf 6913024035) (lf 3326271))) (node (node (node (lf 647185) (lf 17046683655) (lf 647185) (lf 647185)) (lf 486413501586505740) (lf 663631) (lf 59930162339885)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 51682885550102) (lf 1007699)) (node (node (lf 4228112407) (lf 14362992726) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 69825364451415) (lf 141304291655872)) (node (lf 56627600613411) (lf 55531042054213) (lf 61029808365639) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 44535120453701) (lf 7047274537)) (node (node (lf 10805715081) (lf 94569274638376) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 17593863929864) (lf 12885491776) (lf 17593863929864) (lf 17593863929864)) (lf 34088551858198) (lf 6376087635) (lf 8523849851)) (node (node (lf 4362346521) (lf 123159664394326) (lf 4362346521) (lf 4362346521)) (lf 140200686117047) (lf 53332690051105) (lf 3162383))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 828759099802173576) (lf 1695949) (lf 7315742763)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 14430134419) (lf 140203773485231)) (node (node (lf 3959676955) (lf 14227767363) (lf 3959676955) (lf 3959676955)) (lf 106115288719529) (lf 68725987057755) (lf 8389607532)) (node (node (lf 864779649745617040) (lf 15436054630) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738356162593) (lf 123709890896033) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 14362001415) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064422562) (lf 7315628109) (lf 62129722712109)) (node (node (lf 116558434312338) (lf 139649520484396) (lf 116558434312338) (lf 116558434312338)) (lf 132503030833321) (lf 990910679573217476) (lf 132507192107217)) (node (node (lf 50579682574356) (lf 647240) (lf 50579682574356) (lf 50579682574356)) (lf 9224227823600260169882) (lf 123709890928845) (lf 9445881521099734106334)) (node (lf 24741763391523) (lf 1597507) (lf 55531981545509) (lf 3227973))) (node (node (node (lf 1187975) (lf 100065759117336) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 1712335) (lf 110016824868412175078228012)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 1532083) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 56628540137507) (lf 55531042021381) (lf 468430992672604198) (lf 3342673)))) (node (node (node (node (lf 106663500726406) (lf 3309935) (lf 106663500726406) (lf 106663500726406)) (lf 26940786663433) (lf 44535120437257) (lf 62129454227497)) (node (node (lf 14027071633) (lf 11274838056) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1080978823360118928) (lf 69826438324271)) (node (node (lf 88520954929289) (lf 117660629778496) (lf 88520954929289) (lf 88520954929289)) (lf 105015777091751) (lf 14967087323) (lf 8523833451)) (node (node (lf 6510092321) (lf 14362312790) (lf 6510092321) (lf 6510092321)) (lf 105015911309471) (lf 53332622835744) (lf 3293455))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 58827026571307) (lf 1794255) (lf 7181459499)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 15033172035) (lf 120407194820755) (lf 120407194820755)) (lf 12953526425) (lf 8389369947) (lf 2089087)) (node (node (lf 1335331) (lf 17046683772) (lf 1335331) (lf 1335331)) (lf 35738289045536) (lf 9445746397716005191840) (lf 3309867))) (node (node (node (lf 92369178402950) (lf 15301640199) (lf 92369178402950) (lf 92369178402950)) (lf 24741897609229) (lf 14832771277) (lf 68727060930661)) (node (node (lf 30238650343447) (lf 13087719478) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 1302559) (lf 15301640264) (lf 1302559) (lf 1302559)) (lf 1581229) (lf 123160135106764) (lf 9445881518900173848766)) (node (lf 55528357437477) (lf 811075) (lf 468429893160960036) (lf 3227975))) (node (node (node (lf 1302663) (lf 13087473688) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1712209) (lf 132507057823949)) (node (node (lf 118209782210711) (lf 12482895930) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 123709622509781) (lf 2023603)) (node (node (lf 14966579355) (lf 16107823216) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 140202833862875) (lf 3260675)) (node (lf 88859811120685952352403462) (lf 125908377247941) (lf 135255904018598) (lf 3211615)))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (lf 468400752277372936) (lf 468418346611163144) (lf 7584161865)) (node (node (lf 1543675923) (lf 13892911144) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651925158) (lf 14967070931) (lf 8255135803)) (node (node (lf 53330676293649) (lf 131956428636256) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 1597575) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609451) (lf 1925339) (lf 15906726059)) (node (node (lf 1677893637) (lf 13892943916) (lf 1677893637) (lf 1677893637)) (lf 91882494649641645491191824) (lf 46734747664404) (lf 62129722499121)) (node (node (lf 2214813717) (lf 15435874371) (lf 2214813717) (lf 2214813717)) (lf 1531963) (lf 68725987057741) (lf 69827176546398)) (node (lf 2886000675) (lf 12953575585) (lf 6913040483) (lf 3326257))) (node (node (node (lf 9887797121270329483268) (lf 16107044871) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416781) (lf 13758931085) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 52232641372183) (lf 9445818464107209818288)) (node (node (lf 6375612447) (lf 17046683720) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 53332690034719) (lf 141304358772929)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 15839568068) (lf 3195211))) (node (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 53331750395921) (lf 1080994218402152620)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466517) (lf 123159866687700) (lf 137455463973042)) (node (node (lf 8191210140627843104918) (lf 17047347326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96114251527134608588390430) (lf 140202833862815) (lf 3350935)) (node (lf 100617059377319) (lf 1630279) (lf 62129454243941) (lf 3342687))))) (node (node (node (node (node (lf 548899) (lf 3309933) (lf 548899) (lf 548899)) (lf 6715398561535624495238) (lf 963883583311200390) (lf 62129454243913)) (node (node (lf 3288604689) (lf 131951596797976) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 101553310987325458780586000) (lf 62129856929895)) (node (node (lf 17593863946260) (lf 139650460008506) (lf 17593863946260) (lf 17593863946260)) (lf 30239992635415) (lf 6241869907) (lf 16577781943)) (node (node (lf 35736342749209) (lf 131955623329876) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3178765))) (node (node (node (lf 1105927) (lf 11543085063) (lf 1105927) (lf 1105927)) (lf 101166882300070) (lf 876623) (lf 7449976939)) (node (node (lf 3025491222364862709779) (lf 126455112319016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605737) (lf 14698586323) (lf 132507192058031)) (node (node (lf 7969822186296669536392) (lf 1695811) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953526455) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 123705863905425) (lf 15301836900) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588751483038) (lf 123709890961617) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 1695879) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 7315529805) (lf 1941613)) (node (node (lf 117108257235091) (lf 126455380754476) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 121510599237781) (lf 508967238012370992)) (node (node (lf 2214764557) (lf 1597564) (lf 2214764557) (lf 2214764557)) (lf 549471593488007194) (lf 8389369941) (lf 140204578693311)) (node (lf 11476983971) (lf 12953460897) (lf 7181459491) (lf 3350935))) (node (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (lf 486415151055273996) (lf 647239) (lf 68726792233005)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 122610110881991) (lf 1007667)) (node (node (lf 6375596055) (lf 15033172047) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 52232909938719) (lf 1157564758318907584)) (node (lf 30239724216359) (lf 46734143692805) (lf 61029808136231) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 88520954929301) (lf 12885549120) (lf 88520954929301) (lf 88520954929301)) (lf 30239925518358) (lf 8255168603) (lf 8389615723)) (node (node (lf 6509830169) (lf 125358687682646) (lf 6509830169) (lf 6509830169)) (lf 140200686117039) (lf 53332622934096) (lf 3211535))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 101166882300040) (lf 1679555) (lf 7449960547)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 14698569875) (lf 140203773452463)) (node (node (lf 3959644179) (lf 14228676692) (lf 3959644179) (lf 3959644179)) (lf 106115288719513) (lf 6510321755) (lf 8389607516)) (node (node (lf 1008911880453079192) (lf 139653412798566) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738289045536) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 14362402902) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 6241755149) (lf 68726792478821)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 990910679573217428) (lf 132507192107185)) (node (node (lf 50579682574348) (lf 14227767368) (lf 50579682574348) (lf 50579682574348)) (lf 1581243) (lf 123160135155924) (lf 9445881521099734106302)) (node (lf 55528088969251) (lf 565315) (lf 59930162274341) (lf 3293509))) (node (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 1695943) (lf 132507057873125)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 1466531) (lf 9076770979996205891734) (lf 67076786634802)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 56628540203047) (lf 97926090784102505085681668) (lf 495453140528185382) (lf 3227987)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 57729796874249) (lf 7047258185)) (node (node (lf 14027202705) (lf 13087604776) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 1728595) (lf 69826438291503)) (node (node (lf 101715631349911) (lf 123158187999296) (lf 101715631349911) (lf 101715631349911)) (lf 135802505339063) (lf 14832853203) (lf 8523833435)) (node (node (lf 35736342700049) (lf 139652339056726) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 53332488618016) (lf 3326223))) (node (node (node (lf 1630343) (lf 548871) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 1677893651) (lf 13087637548) (lf 1677893651) (lf 1677893651)) (lf 62125695639569) (lf 51132995510293) (lf 1974385)) (node (node (lf 120409073868947) (lf 15033983072) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 53332555767885) (lf 69827243663423)) (node (lf 2617548835) (lf 4362469408) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 3020038157) (lf 15301927012) (lf 3020038157) (lf 3020038157)) (lf 59926403964965) (lf 15906513101) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 12214403126) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 1761367) (lf 1153054011731837136)) (node (node (lf 2214846491) (lf 15435874376) (lf 2214846491) (lf 2214846491)) (lf 12886425772) (lf 1826911) (lf 9408965512754617893054)) (node (lf 55528088969221) (lf 1614019) (lf 486445941139210276) (lf 3260743))) (node (node (node (lf 1433735) (lf 10201137176) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 53331750395977) (lf 132507057823917)) (node (node (lf 6715326495144419672198) (lf 13893058618) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 119311441764505) (lf 2056403)) (node (node (lf 12819095703) (lf 1015887) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 123710025195679) (lf 3285391)) (node (lf 96218610196643) (lf 116561924366530) (lf 130857387475110) (lf 3244383)))) (node (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 468400752277356552) (lf 468418346611146760) (lf 7584161833)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 62125695688749) (lf 6107619411) (lf 132507192090855)) (node (node (lf 101715631349897) (lf 12885917760) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651925142) (lf 16846151899) (lf 17114816747)) (node (node (lf 106113677910169) (lf 15033401440) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 40134925950981) (lf 589831) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318601250) (lf 1053962173398220994) (lf 16846282987)) (node (node (lf 5704458261) (lf 116559775957036) (lf 5704458261) (lf 5704458261)) (lf 97318524526761) (lf 414377900465750036) (lf 508967238281003088)) (node (node (lf 2214813709) (lf 15436636262) (lf 2214813709) (lf 2214813709)) (lf 279255615845777434) (lf 6510321741) (lf 69827176546366)) (node (lf 3422871587) (lf 17248559295) (lf 7181475939) (lf 3195187))) (node (node (node (lf 13691388045) (lf 16107233392) (lf 13691388045) (lf 13691388045)) (lf 59926403915789) (lf 15906611405) (lf 62129722466349)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 51682885648454) (lf 1153054011731607728)) (node (node (lf 2080595991) (lf 14227767375) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 69825498701911) (lf 141303419248833)) (node (lf 10773348923200854310916) (lf 46734412161093) (lf 1876164) (lf 3244363))) (node (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 62128917192777) (lf 1080994218401956012)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 1515669) (lf 119311374647448) (lf 17114783975)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3178761)) (node (lf 127005875314855) (lf 56630687899719) (lf 7047274597) (lf 3195235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x164a4dbc2af0761 0x165a4dcc52f0ab2 0xc324ddc47b0a7e 0xd944dec4e10dda) (w 0x17aa4dfc0dd0ac2 0x138a4e0c1ef0d1a 0x1bac18549c381b2 0x271e0f585eb138b)) (q (w 0x8b24e4c3e50971 0x206c3db49cb83fe 0x273603582bb0f1a 0x1dea4e7c7130e59) (w 0x176a4e8c0090efa 0x191c39649d38c8e 0x275616b87130db2 0x1f7a4ebc3370601))) (q (q (w 0x2421587711032 0x1bc03883a093b3 0x27760ca83b293b7 0x11642ec49df86b2) (w 0x243b9877093c3 0x1dbc40e878e8ee3 0xc023b9c00900d6 0x24437049e38656)) (q (w 0x174a4f2c2d5045e 0x27a62de89e783aa 0x8ba4f5c2eb0df9 0xd6c4ee49ed809e) (w 0x27c6065830093df 0x27d617589f38656 0xeca4fbc4910b6d 0x19dc2ed49f98336)))) (q (q (q (w 0x68c0d5807c93f7 0x27fe2a0859293fb 0x1df6035877d0f2d 0x14a439947978fb2) (w 0xc3a501c6471403 0x41a502c5eb0dd6 0x206c3bf4a07831a 0x1dfe035804d0f1a)) (q (w 0x12ea504c18d076d 0x176a505c4990a8e 0x18344ab4a0d8d9e 0x28460d3807c941f) (w 0x133a509c5470e5d 0x13a250ac0c70952 0x7ac2f54a17894a 0x286e0ff85f89433))) (q (q (w 0x287617882ef0029 0x282250fc5570e79 0x2b407b4a21854e 0x6542c94a2382e2) (w 0xc02513c53b144b 0x28ae2678a298df6 0x13ba50eca1d0601 0x19cc2ed4a2d894a)) (q (w 0xc840bb80f8945f 0x20743ee4a31863a 0x1ac215878f1467 0x28de1b88740946b) (w 0x1b7a51cc1750271 0xcdc4494a3b85a6 0x6a44514a3d866a 0xb4c36c4a3f9126))))) (q (q (q (q (w 0x23c441880149483 0x290e25480b291e3 0x2916425896100f9 0x1eca497c92f0029) (w 0xb4c46447b3903a 0xb3448e4a479166 0x290a523ca470592 0x14ec2604a438192)) (q (w 0x292e38084ec9493 0x133a526c4990979 0xb0c03e4a4f894e 0xb0c0fe822c94a3) (w 0x29561c4831a94a7 0xa1c52bc16d00f9 0x7e417a831a850f 0x296e37a832294b3))) (q (q (w 0x29560fe8a550712 0x17521c2c38500f9 0x89252ec5bd0bfe 0x7dc1124a5f83f2) (w 0x7e417a832094c3 0x2996389872e94c7 0x1c34533c6630e59 0x29ae391834c94d3)) (q (w 0x1f5a536c33713e1 0x1aa403e47d79026 0x29c60ff822a94df 0x1f2539c2cd045d) (w 0xb4c1174a7583fa 0xe3c1c8807c94ef 0x29ee1cb831e94f3 0xe1253ec55f0e81)))) (q (q (q (w 0xdc449043838706 0x15e43808750870b 0x2a06381831e94ff 0xc7a541c7dd0855) (w 0x1b9c3974a858e12 0x2a261b8830c950f 0xd02545c6e70e81 0x21420c4a8d8e32)) (q (w 0x12642704a8f8836 0x5d429085849523 0x189c31785d09527 0x6bc03781b2952b) (w 0x6ce386872c835f 0xae454bc4850d91 0x2a6e40e876e9533 0x1d0a54ec5bd0ba5))) (q (q (w 0x10aa54fc68b0abe 0x1f23b6c76d0fb6 0x17d23edc2d7058e 0x2a8e3528aa183fe) (w 0x1f2552c66f0bb1 0xd9c1d842c5858a 0x2aa60bf83b2954f 0x17ca555c0eb00f9)) (q (w 0x6ac5374aad8d3e 0xfd42664a6f8346 0x2ac632a872c955f 0x1f063c988130f81) (w 0xf2a1bfc06b06fe 0x2ace0d282d10672 0x2ad60f5860f0435 0x2ade30181eb0431)))))) (q (q (q (q (q (w 0x2ae62e986e30e59 0xc3a55dc4c507ed 0x273a55ec02b005a 0x7ac1854abf8cba) (w 0x2b0e07783209583 0x2b16310847f0839 0xc82508c1a11421 0x1b8c2e94ac785d6)) (q (w 0x41a565c7311593 0x14d451a4acd819e 0x2572568c64f159f 0x11c0844ad3808e) (w 0x2b5e2ed89a895ab 0x93614581c70499 0x1f82569cad30219 0x25723bbc42b0eee))) (q (q (w 0x74c10f47e187ca 0x2b6e0fc831c95b3 0x1b8208ac1150449 0xcc418f4add85a6) (w 0x11c0864adf81de 0xc72571c18f15c3 0x3bc18f4ae586b2 0x2ba615783b695cf)) (q (w 0x2932575c3e50981 0x155c2c84aed87ca 0x175437484bc95df 0x2bce29d8aea95e3) (w 0x86257ac19b020d 0x184c2eb4af783c2 0x3bc2774af987ca 0x2bf62de85d095f7)))) (q (q (q (w 0xeca57fc4990971 0x1f7c2154b01831a 0x2c0e07983208fbf 0x2b02582c47f0b2d) (w 0x2b8a583c2df06b6 0x11742f04b09817e 0x2c3624c84ba9617 0xc72587c195076d)) (q (w 0x3a40594b1183fe 0x2c561ee841a9627 0xc0258bc2a7076d 0x16f42f44b198df2) (w 0x2c761578b0e9637 0x177a3c7c78f00d5 0x63c2cb4b1f8992 0x2c8e1ff85ec9643))) (q (q (w 0x28c2592c0d90619 0x78410e4b2783f2 0xf7432385e09653 0x2cb623f841e9657) (w 0x1dca57ec3e515f9 0x12ea597c0d501a2 0x17144ec4b318dca 0x1bc418e4b338b86)) (q (w 0xc0437d84d0966b 0xc7c1488a56966f 0x120420e4a578642 0x2cee37984cc9673) (w 0x1cba3f2c7e50855 0x2cfe3898b3d8a82 0x2d06046886700a1 0x28725a1c6410db9))))) (q (q (q (q (w 0x46c08f88671296 0x46c028411f9682 0x12ac2c2411b811a 0x295250ec4ef09e2) (w 0x1a942f94a55865a 0x20643c14b418dfe 0x2d1606881088f07 0x1f325a3c0d90211)) (q (w 0x1ba426f47cd9032 0x206c3b580089693 0x2d2e38687408ed7 0x2d3624f855909bd) (w 0x9225a7c3190459 0x20c403e4b518c82 0x2d4e386872e9063 0x153e2aa84310a9d))) (q (q (w 0x155637f86a50be9 0x26925aac47f0d91 0x138a5abc6630cba 0x1b9425c4b598932) (w 0x1b7a5aec72f16b7 0x1d4a5afc47308da 0x2623a9c7550de2 0xe7c03e4755809e)) (q (w 0x7fc3584b61873a 0x11cc37c863f063a 0x18fe38187530ea2 0x2262528c2d114a1) (w 0x182c4534a0f941e 0x1d32507ca0f0c46 0x1f6c36e4b638dee 0x2d963ae859b0afa)))) (q (q (q (w 0x2d9e1c5838900f9 0x2da628b851509d1 0x29d25b5c1fd0639 0x29d618f831d01d6) (w 0x17525b6c0e909d9 0x177225ac6e9096a 0x33c1874b6f87ba 0x29e4354875296e3)) (q (w 0x2dce2cf81ab13fa 0x1b721fdc3d707f5 0x13742f64b758cf2 0x2de618484e296ef) (w 0x1aa3c9c8130f25 0x4923e0c37b0f82 0x20743d14b7b819e 0x13ac37984f08f47))) (q (q (w 0x11c423685b889d7 0x2df6355874e89e3 0x17725bfc6850db1 0x185c44c4b818cee) (w 0x8b60f0822c9707 0x12e25c2c6f50ead 0x159451a4b87896a 0xe1c3a94b898ad6)) (q (w 0x7260e486fc9717 0x2e3616b84910db9 0x2e3e22a845f0db9 0x1d3a5c8c70d0e61) (w 0x1bdc3224b938d42 0x20c647b8830972b 0x1b725cbc0ef09d5 0x1be418e4b998d52))))))) (q (q (q (q (q (q (w 0x18fe31f875103fa 0xc7a5cdc6f90ea1 0x20325cec70901ea 0x10ac34c87dd103a) (w 0xe9403c83a28fbb 0xe9612081ca8747 0x39607284af0165 0x17243bd87c71005)) (q (w 0xb0403e477b8012 0x1b4c3a942c1859e 0xc7a5d0c5b7173f 0x24c1434ba381e6) (w 0xa1e29c872a8127 0x225d2c1eb0435 0x36447d476f8ede 0x10ac51987f4974f))) (q (q (w 0x1c0c39187569467 0x2454d87989753 0x1e4e3c9806a9537 0x1cba5d5c5790b69) (w 0x16f42f54bad9662 0xf2a5d8c68b175f 0x288a5d9c38d0eb6 0x11c45494a238066)) (q (w 0x46e018811a9527 0x1525a8c28f16a1 0xf6420440558062 0x1ad623986b48813) (w 0x102a203c3d9080d 0x11c42c1440b87b2 0x161e23885868b07 0xfe2359c4730d65)))) (q (q (q (w 0x11c42c243f987ae 0x83601a820c8b0b 0x1ac2103c035040d 0xd410446b188e6) (w 0x82e01a820a8413 0x3da07dc03301f5 0xcc07e40f78066 0x3e601980f881fb)) (q (w 0x1252249c46d0925 0xc4028449588da 0x14e018805280a3 0x2ea21fbc3d707ed) (w 0xac0704ba9872e 0x38e01580e281c3 0x121a245c4650915 0xbc200448788ca))) (q (q (w 0x100e01784028803 0x122202c02f0809 0xa402540498052 0x136014804c8097) (w 0xfca1f7c3cf07dd 0x11a42b743f3879e 0x15b6234856c8adf 0x1a722b8c4690ae1)) (q (w 0x11ac34c469d88d6 0xfc61e783f08d33 0x1a6a244c4650911 0xf542e4469b88d6) (w 0x128e1e984a28b93 0x37a0f9c02d03e5 0xb40f840df8056 0x7d601681f483e3))))) (q (q (q (q (w 0x2a22529c32d14a5 0x17fc54e4a8985be 0x2aee1eb8aba953b 0x27a23bfc0290efd) (w 0xf5459949e98c06 0x1f7623587dc9667 0x2cba5b9c75f16e5 0xcc453a4b2f8056)) (q (w 0x2d962388b6494eb 0x223bac7750011 0x1e4403540098ef2 0x1e363c6806a8ef3) (w 0xba2035c79500d5 0x1f8c21542e98f7e 0x1e463f884a28857 0x128a3cac7f30945))) (q (q (w 0x1ffc2e444a38fde 0x1f8e40185c88f7f 0x202a2e4c8010b91 0x206c3c647ef9036) (w 0x1e2640e87888f1b 0x20123e5c81d0f95 0x20743b747f1903a 0x1fce40e8a828edf)) (q (w 0xba23dfc81d0f7d 0x20643ea42e9903a 0x1e6e40c879a8fab 0x1eb23d2c8190f49) (w 0x206425147ad9032 0x1ffe40988108947 0x1f3a3bac8130ee9 0x1fec00447cf8ff6)))) (q (q (q (w 0x1ae3fd806a8013 0x1e12215c7fb0855 0x1f1c3c547858f8e 0x1ea63e387a88f17) (w 0x1ef23d8c7c70f61 0x1f1c3e247bd8f8e 0xf5e1eb80148f8b 0x52217c42f0029)) (q (w 0x10ec00a43db87b6 0xf361e680148877 0x521ecc3d90029 0x20e400a44398872) (w 0x1fee49480148f8f 0x52400c92b0029 0x22dc00a4803924a 0x202e44b8014900b))) (q (q (w 0x52408c94b0029 0x24fc00a48139276 0x206e49980149033 0x5240ec90b0029) (w 0x21d400a483991aa 0x225e4a3801490eb 0x5245bc9370029 0x4421f40159286)) (q (w 0x4e009843e8023 0x100221fc83d087d 0xf44201440187a2 0x10161e884048807) (w 0x100a200c4670801 0x119c202440388ce 0x20064238800880b 0x101a204c46f0811)))))) (q (q (q (q (q (w 0x11bc205440788de 0xf3641d83cc8817 0x1f1a1ecc03707b1 0x21143fd47c7804e) (w 0x10fe423843e8ff7 0x2012401c8411005 0x209440548059052 0x204643388109017)) (q (w 0x2062409c8571025 0x213c40d481990b6 0x20f6425892e9037 0x20e240ec8351039) (w 0x208443a4839905a 0x215e4318896908f 0x52429c853116d 0x1c1c50d401590be))) (q (q (w 0x225e008881c90eb 0x1e843ef866103b9 0x134a0eec76b0ee2 0x1bec17c88b787ae) (w 0x242e2af8b4a91ab 0x10e2492c0111079 0x13dc07e4137826e 0x1342494c12b0242)) (q (w 0x1c3c3ef492b8dee 0x1ccc39685350a92 0x24ce2e086ee925f 0x24de22f845b09a5) (w 0x24ee17d82f90871 0x24fe179839714d5 0x13ac27687050811 0x21c3be87fc9287)))) (q (q (q (w 0x1cbc0ae85050ada 0x1c345a583b30762 0x48c1118124928f 0x12443ac86e08447) (w 0xa943258a349297 0x29ae37b84ce9437 0x2a0e2a081950299 0x2ed637f86ab0be5)) (q (w 0x2ede16f81e70615 0xb6a5dcc1d5043d 0x116c1fb4bbb80de 0x1b225dec5df0bb6) (w 0x1e5c2024bbf855e 0x73410d440588ce 0xa6c10e479783c6 0x1b225e0cb2f03ce))) (q (q (w 0xf9c2604bc38556 0x2f1e0f18b2e978b 0x1d425dbc36d176d 0x1fe42b64bc98aae) (w 0x2f1e0f38bc69797 0xf9c01f81d30049 0x24921f3c0c300b2 0x11c56249258026)) (q (w 0x2f365e3830a958b 0x2f3e009801111e1 0x2a225e8cae112b5 0x2f4e1b882df179a) (w 0x1bf25eac2a70761 0x1a142fa4bd785de 0x44009880497b3 0x2f7623d8a3497b7))))) (q (q (q (q (w 0x215a5efc479083d 0x205434c4be185de 0x9e43198be380d6 0x2f9638c873f0692) (w 0x225a57cc65915f1 0x12ea44bc9110026 0x15c1334be7893a 0x3440534be98552)) (q (w 0x17140e240a7893a 0x1045974beb846e 0x1bf25f6c10d020e 0x6640864bef8956) (w 0x158c51a4bf18082 0x36456a4bf38ab6 0x2fde1f28af097eb 0x16f42f64bf98c36))) (q (q (w 0x2ff60f5860317f7 0x2ffe3bc87d50805 0x1fca600c68b0e7d 0x14dc3f24c038d12) (w 0xa243584c058a56 0x302638c8c00980f 0x302e05f853b0975 0x236c00980111071)) (q (w 0x303e1f2841e981b 0x5dc608c0a901f1 0x422609c31d0642 0xc0419080b5019e) (w 0x3056175821d03c2 0x305e38c836114f9 0x3066244876d0fcd 0x306e1b4836b0ef1)))) (q (q (q (w 0x307601580290211 0x307e00880130029 0x30860f080cf0649 0x2c02611c12f068d) (w 0xdd43a04c2586c2 0x126c29584ba984f 0x19242df85d29853 0x30b6345873c9857)) (q (w 0x232a617c62116a9 0xc02618c2ab06aa 0x8442ea4c33816a 0x30de1b08c08986b) (w 0x30e600980111015 0x30e261dc3610e81 0xfac3f94c39913a 0x1bbc2e684bc987b))) (q (q (w 0x73c0eb876f093a 0x30ac61e8af08b9b 0xfb43b74c3d8b9a 0xb941738c3f897a) (w 0x1cfa61ecc3d0dda 0x310638c83730d1e 0x1b24360847b1805 0x193432f87f29807)) (q (w 0x1c642b18c269887 0xf4c1ea86ee988b 0x11ac234873c988f 0x56c0ae87409893) (w 0x12f422483f09897 0x1f243b7849d0976 0x309a626c78d0f1e 0x38a613c71902ce)))))))) (q (q (q (q (q (q (q (w 0x126424e8a9b9536 0x14ac2ad8512989f 0x30a461e4c518936 0x1bbc2de8be4987b) (w 0xb9c24e80a3189a 0x1e4c3ce80e30006 0xed435b803b0542 0x2bd43b38ae1021a)) (q (w 0x1cd42c4819b182e 0xd841d587191892 0x126c28284ba8ecf 0xacc0cb83b497cb) (w 0x312c613810698a7 0x1fd42b64c558e32 0xa841ae83b098af 0x61c1af83b298b3))) (q (q (w 0xf4c1e784bc98b7 0x317e5f2856c98bb 0x1c641b88b250e82 0x151431a87f298c3) (w 0x12ec37783470a66 0x18d662e849d025e 0x1bbc2a285c70fe5 0x144a2e3cc5d0976)) (q (w 0x126c098853317ca 0xb94173876e97cb 0xfac2df87f298c7 0x127462684bd0dde) (w 0x31963c78c5d0006 0x1bbc39e85e50805 0x38c24c855f09be 0x1e4c3ce8c2918ca)))) (q (q (q (w 0x318c62487790faa 0x317438c8c490f1e 0x173c3df87aa8bcb 0x34425e86ef03ea) (w 0x7d23dfc1b7093a 0x318e3d587f518c2 0x74c260844d0cd9 0x1fc42e6876f0046)) (q (w 0x317438c87bf18c6 0x1dbc3d5466d836e 0xb9c25e81f50046 0x6dc33686ed05be) (w 0x1b1c10f86270d16 0x307430f86c9043a 0x2fc40318c5d18aa 0x43404480870212))) (q (q (w 0xec5e9466d8082 0x31240cd8767021a 0x317462a8c1d0e32 0x12f23b3c36118a6) (w 0x163a3dfc4bb0892 0x29223f8c47b0a6e 0x432629cb0907e2 0x1fc4629803b031e)) (q (w 0x30a460584990ae2 0x307462e861f187a 0x1fe43c7878d0f92 0x1fca3f8cc1d0f26) (w 0x1fc4372871b0f7e 0x30746148c5d0f1e 0xec011821e8fe3 0x87413e86c6987b))))) (q (q (q (q (w 0x314e151804708fe 0xeda632c44b0981 0xb943b84c67856a 0x16fc2b886ef01a6) (w 0x1fcc24483f10b2a 0x30a462e84bd0f7e 0x38c1ad8bcc98d3 0x2f363768499093a)) (q (w 0x1efc634871b0fe5 0x1f9c3fc879d179a 0x1e3c3c987790f92 0x66c6148c5d0f1a) (w 0x1194234859498d3 0x31b61ae83b498d7 0xf6c37e4c6f8542 0x31ce15a83b498e3))) (q (q (w 0x319a63ac8150d39 0x110c2604c77831a 0x31ee3648c79888a 0x42a63ec1970219) (w 0x17b263fc02b0052 0xb7c4694c818b8a 0x11c10d4c83988e 0x321e1b08bd4990b)) (q (w 0x322610c80190439 0xec2645c2b5161d 0x323e1b08c8d856a 0x1b2460184850f1d) (w 0x64e0c985969807 0x174a63ec04118f9 0xddc3c74c91839e 0xad4459437986f2)))) (q (q (q (w 0x66c1db4c938556 0x1a245f287f2992b 0x1c6436486c118f2 0x325e60e878f18ba) (w 0x7842f54c439886 0x307e4ba8c1e9933 0xa6c39f827d0431 0x43264dc71906e6)) (q (w 0x87a64ec0410316 0x25844924c9f8552 0x3286311894e924b 0x215a651c5570e81) (w 0x32964bc80130022 0xc7a653c2e70ee1 0x32a61758327071a 0xbac193838d0639))) (q (q (w 0x203434e4cab8e06 0x23a43808ca8995b 0x33c06b80d5132a 0x32be1b7830c9953) (w 0x256a3f8cbf10fe1 0x1fc64bb87f118a6 0xbc45f04c538e6a 0x1d74629899e9963)) (q (w 0x197c63d4c53923e 0x19345f287e498f7 0x3104336877d192e 0x31ec62989b50e32) (w 0x21844a289770556 0x325e01d8c6898a7 0x17360e78ca70b99 0x872659c04712b5)))))) (q (q (q (q (q (w 0x66c6364cb583ea 0x32de16f834298db 0x1d9c5708c970219 0x2fc40cd8af50542) (w 0x247c61289b48ecf 0x325e4cf875f0eb2 0x87265cccb30215 0x314a65dc21f036e)) (q (w 0x247c1aa88cb017e 0x1d644da4c5398ee 0xec40cd8361133e 0x1d9c64b4cbd876e) (w 0x2fc4d8897710c2 0x1d9e62989b1197a 0x179462781cd1935 0x43401d8bd30bcb))) (q (q (w 0x32746058b09020e 0x26d4465818f017e 0x1d7c3ad8355133e 0x314c4d88767123e) (w 0x1d9e4bb894510c2 0x31540838ca91369 0xeca5e9c0bf0302 0x316c48f4c53830e)) (q (w 0x2624482876717a6 0x188c4ad47679112 0x1f923b3c767192f 0x1b9438d871d0f7e) (w 0x32f663b89b09953 0xa846364cbf9112 0x2b84086803b18d2 0x31a663e819b15ea)))) (q (q (q (w 0x32a42e68bf912b5 0x21843be87790f1e 0x303a2e6c977128a 0x2fe623a895b008e) (w 0x29341f68c590b99 0x2fe42db8579132a 0x31a44cf89b518fa 0x21844bb89050d6e)) (q (w 0xec0c6810c8b9b 0x2f3417285c697f3 0x2f945708107189a 0x1e4c3ce878f031a) (w 0x218463e877d1952 0x22245fc894512ee 0x32fc2e68c591312 0x262444489050ece))) (q (q (w 0x17364448905184a 0x22242e6818717a1 0x173405f88888b9b 0xc9c1e545cd9312) (w 0x16ec2bc84fe979b 0x193436484750b6e 0x1df46548be50fe6 0x26525e8cc7b0f1e)) (q (w 0x16dc2ab85791522 0xc7c16d8097019e 0x1c0c19382eb179a 0x2edc4744bf9871a) (w 0x32745e8826d17f2 0x21844c483551196 0x247c4448977128a 0x26d43f8899f1362))))) (q (q (q (q (w 0x1fc64c488891362 0x26c43f88c31123d 0x2624444891f17a6 0x1fc64448989017e) (w 0x232c5f282ab1885 0x2184336878f06aa 0x1c6448f8977128a 0x1e840ef466d9882)) (q (w 0x19b605f866c97a3 0x19b46138c4b1971 0x26244d887f10e32 0x2f1c186466d9112) (w 0x78c10c47f18616 0x2b544ad4bd3839a 0xbac18f80cf17f3 0x303e1c68703064e))) (q (q (w 0x1dc456cc03b15b1 0x1e5c5974c2797a6 0x256c0238ad507ce 0x327460788e9176e) (w 0x25dc4a283551196 0x222405f89b5123e 0x4340c78c60981f 0x2cbc3c9803b0ff2)) (q (w 0xc2c0f381e31512 0x256a618c2df06e2 0x2243b78c3d083e 0x2fc40868c63010e) (w 0x78c0f38c310082 0x2a24560830b01a2 0x251443082df06e2 0x1642f24c3192ee)))) (q (q (q (w 0x63c5848153020e 0x179664e8c0b0a76 0x126409f80e3020d 0x8dc2e38261068e) (w 0x2f9431a8771039a 0x32743bc879b0f1e 0x171e1728ca6827f 0x4fe64e8779027e)) (q (w 0x1bb417387bf13b1 0x1cfc0e683410d2a 0x1c641b98c9b0466 0x1d042ab89f68c6b) (w 0x4fa34ac35916ce 0x26545268c3d0c6a 0x2f3414c87db173a 0x2f942f2899f0d2a))) (q (q (w 0xc9c17583551196 0x25144308c3111d2 0x1c64431897912ee 0x303c48f80bf18aa) (w 0x262448285cd0cda 0x4fe64b87671112 0x17a22e6c2b9076d 0x10c08645e58d0e)) (q (w 0x19b60c68ae88c6b 0x22aa34ac61d1131 0x215451a413f827e 0x28d23b3c96b1272) (w 0x2c2645d8827116a 0x2f3660e8c5d1469 0x1afa607c5c11921 0xc2a60ec46508d6))))))) (q (q (q (q (q (q (w 0x2af44154c3186e2 0x5940af8348987b 0xf4c1e784b882bf 0x1194234858e8693) (w 0x313604486c89887 0x284a630cb6f0971 0xe345404c638e26 0x327462a877c9503)) (q (w 0x19741aa88be98d3 0x31ee1b0873e98db 0x26944cc87591351 0x326e0cb83b69923) (w 0x24d451a4ca78566 0x252451a4ca990a2 0x126c25c4cb990ca 0x3306043810c997f))) (q (q (w 0x2042661c3e51219 0x10ac4034cc585de 0xaf2664c669198f 0xdc439f47bb8f76) (w 0xb9411b83469997 0x434023894e999b 0x33461778846999f 0x2bc2669c53916a5)) (q (w 0x21f266ac3ed03ae 0x80c2fa4cd798c6 0xbc417788f099b3 0x33663838cd899b7) (w 0xec266ec7b30f1d 0x325266fc2a106d2 0xc2410e4ce1854e 0x3396172834699c7)))) (q (q (q (w 0x339e3ef85c10ee1 0x4fa3b3c5db0ecd 0x1c7c3a64ce98a8e 0x33a43974ceb8d42) (w 0x2f42674c13f0e26 0x1ba42f64bd18ed6 0x2b540ac8ae099db 0xb7c06a8cae99df)) (q (w 0x33c62df85d0995f 0xd0a679c2750fb9 0x77c10d415782ae 0x9f413a821899eb) (w 0xb9c24e86ee99ef 0x24ce172893299f3 0x257c226892d15a1 0x6346674ad19092))) (q (q (w 0x50c6728770999f 0x18b466780bd016e 0x11343bc892d0cd2 0x329c62c806b100e) (w 0x244c62d884912be 0x1cb43978ad11442 0x316c6538c590e26 0x4fc4898c771226)) (q (w 0x31b44e7466999d2 0x1a643ff87f8900f 0x212456747ff8ada 0x2edc657895f125a) (w 0x1dc40e68260959f 0xd1c56c812f028a 0x2eca0a2c2330536 0x1df44c581550fb6))))) (q (q (q (q (w 0x212c4b0884918d2 0x171a425cc9d12be 0x212c14d814515b2 0x1f943ef88dd064e) (w 0x327429a8653159e 0xd5439788bf089a 0x257c49688490e26 0x27420a2c9cf130e)) (q (w 0x50c32987e5199a 0x113405e80b70a6a 0x5141aa872f117e 0x24b44248713139e) (w 0x33a4334880712be 0x55c1d94145827e 0x2dfc39f415786be 0x4fc0a28cd68b8f))) (q (q (w 0x19a635186dc828b 0x4fa403c5bf13cd 0x212e0a288f91426 0x12ea567c5470e65) (w 0x1b945678729017e 0x21bc47c813f1096 0x151c5d64145828a 0x1cba425c0bf0e53)) (q (w 0x32a2568c7130a72 0x274c3964bb392ce 0x1c4c311861912aa 0x2552634c13f028a) (w 0x2d4a636c6190c46 0xbc437e4ca98a8e 0x31a44794ccd895e 0x1de20a2c1450c46)))) (q (q (q (w 0x1bba634c36f06da 0xbac1804ccf8c5e 0x33960c68ae099af 0x1ba425c4ce9817e) (w 0x198c4f34cfb8ba2 0x74c1548b2e99fb 0x2ad43cb830f043a 0x33fe023860f03d6)) (q (w 0x183c1ff8b6f0835 0x34061b3874096df 0x7ac10e4d038e1a 0xe5c3818b929a0b) (w 0x285a683c7250eb2 0x123c5ba4d098af2 0x36418842cf859e 0xfbc3e58780891f))) (q (q (w 0xb84171876e96eb 0x7541558ab69a17 0x35c0698772956f 0x1f7c2b387789a1b) (w 0x344612281ca9a1f 0x139425087711a1d 0x8dc0af4d1389c6 0x127c25089d882bf)) (q (w 0xbac19583209a2b 0x201e32888069a2f 0xc7418f82051555 0x1cfa555c32f16ce) (w 0x2f40864d198dce 0x11645354d1b8076 0x15d42da492b9256 0xfe42664d1d8a96)))))) (q (q (q (q (q (w 0x34860b580f69a3f 0x1e3a572c1e115c9 0x54c0b0805d0f12 0x10443634789829a) (w 0xb1616a82c49a47 0x349614581c70491 0x349e3b787d30801 0x34a614882930e9d)) (q (w 0x1dd40b2879d01c1 0xeca3bac30f0616 0x34b61b28d2b8312 0x34be467871311d1) (w 0x250a698c6fb099d 0xf5a699c0cf0aae 0xc0459b82f105de 0x133c22c83f89a6b))) (q (q (w 0x34e60c781069a6f 0x34ee1778329164d 0x2a9a69ec0c911e1 0x111c51a4d3f856a) (w 0x350e2588bbc9a83 0x133a6a2c4850b2d 0x19643604d478196 0x11fc31086c69a93)) (q (w 0x35361ff85e89a97 0x1b8436b82890d69 0x2f762428bdc8513 0x13aa6a7c6e90bd1) (w 0xe420e4d51819e 0x355638b8a349aa7 0x14a46abc4a50999 0xda415283b49ab3)))) (q (q (q (w 0x357624c84de9ab7 0x2b1a6aac7151aa9 0x5ec5ce4ac783fe 0x13ac2778a1d0df6) (w 0x2f74226858e943b 0x1a2438b8a351806 0x29f40c4819d0d1e 0x17a2601c3b50e86)) (q (w 0xfea6afcc010dc6 0x2a407b43fb88b2 0x358e23f85949ac3 0x359637f86a50bf5) (w 0x2cda5cdcb9b063d 0x15841bf4d678196 0x1b8c3984d698abe 0x35b6294872e9ad7))) (q (q (w 0x2ec26b7c0b5099d 0x1a2c58d4bb18bfa 0x1d1418f45fd8bfa 0x3bc57d84eb0df6) (w 0x35c61ff841c8e8b 0x27406f4d738c0e 0x35d60f085ee81bf 0x28d26bbc18f13fd)) (q (w 0x1cb26bcc68f0d12 0x286c51a8d7b8e1e 0x192c6bd4d7d854a 0xda41b58a348c97) (w 0x35fe1f9841e9af7 0x32626c0c5651859 0x35ac2e84c998d0a 0x5ac0b78b9a9b07))))) (q (q (q (q (w 0x2e6e1ff84e282df 0x28d26c2c6e30ba1 0xeda2acc5610ab2 0x2dc26c3c2b3033a) (w 0x67451a4d899a16 0xec41db8d2d06c6 0x113429687de9b17 0x1cba6c6c72f0e5a)) (q (w 0x36462968d8f8e22 0x362a6c9c1e1044d 0x342c1874d959b1e 0xacc597878f1b2f) (w 0x86c10e81d7039e 0x1dc26ccc36506c6 0x338c0854d9b816e 0x2e4060876e99c7))) (q (q (w 0x193c0e789d89b3b 0x368637684e29b3f 0x12b407b81770ea1 0x15e427484eb0dee) (w 0x138c376830e9b47 0x13ba6d2c0d907fe 0xc3c2f680cf07fa 0x36a60bc80f69b4f)) (q (w 0x1dca109c2130211 0x1fca3b9c1e703c6 0x15ba6d5c52d0a7a 0xffc2724dad8fea) (w 0x286e32d8a1a9b5f 0x1c40284db18572 0x22c433188fe9b67 0x2e9e5d3810a9b6b)))) (q (q (q (w 0x36de1ac817f0795 0xaea6dcc4150ba1 0x1c4450d8a350cce 0x1edc39787330e1e) (w 0x194c3964a1b8f1a 0x1f9415d8dbb8e1e 0x286c296853d1afa 0xd943be878d0f6e)) (q (w 0xb3436c47b786c6 0x36f604880509437 0x29be1e58a6f0ea5 0x1b7a6dfc6e50e61) (w 0x16945cc4dc188ea 0x29be1e58a6f13fa 0x1aa436e85a50ea5 0x33b426f4b9993fa))) (q (q (w 0x21404085949b87 0x1d340bd874e9b8b 0x362a6e3c6a50dfe 0x36526e4c52d0a7a) (w 0x1cbc399870f0cce 0x1d326cacdbb1b92 0x1cb26e4c5790eb2 0x2143644d859b0a)) (q (w 0x1a7c2fa4dcb8106 0xb4c19982269b9b 0x9d413885ea9b9f 0x15e438084e89ba3) (w 0x37563d687789ba7 0x375e19880eb0251 0x29c26ecc1e10451 0xe3c3a74a718662))))))))) (q (q (q (q (q (q (q (q (w 0x1f241f74ddb8d5e 0x1c1c5554ddd8ed6 0x14bc2ad858e9557 0x363e29a8d8e9bbf) (w 0x28b26edc6ff1bb5 0x3786077870909ee 0x2d9c03e80eb0645 0xc8e19c82d10586)) (q (w 0x164a673c5bf19cd 0x174a6f1c52f0ab6 0x1ba42e84de58dd6 0x193c3964de7897a) (w 0x2cc43954de98e1e 0x84e109830e9bd7 0xcee18083550675 0x13ca585c4611615))) (q (q (w 0x11c4239870116c6 0x1c045f74b6388de 0xa440e54bef8e42 0x1c9c6524ded851a) (w 0x17a4371873c9bdf 0xc6a6f8c3ff0abe 0xe5c1ab431b94b6 0x37ce08c8a7094b7)) (q (w 0x2cf2581c2f71605 0x23c1154df58e1a 0xbd41ec4df7844e 0x14e02981289bf3) (w 0x37ee17a82030641 0x1d426fec69f0bf5 0x3e26ffc5750e42 0x66c5704e0182e2)))) (q (q (q (w 0x1f4078831e9c07 0x3816178881081e3 0x3c617b8b6701e1 0xde43c785630e81) (w 0x133406483d69c0f 0xdc46044e09899e 0x382e1f6877e9813 0x22fa3dec7bd0fc9)) (q (w 0x1222706c913055e 0x2d4449f4e0f8fce 0x384e17788389c23 0x300270ac6550365) (w 0x1a5c39f4e178e1a 0x6f40f84e1986d2 0x38060568e009c37 0xc8270ec65d0365))) (q (q (w 0x33b42714e1f83fe 0x2b6e17a8ada99db 0xc02593c2f5164d 0xe7418e4e218192) (w 0x15042cb4e2383fa 0xbc47094e25831e 0xcc01a83209c27 0x34de69b84d09c4f)) (q (w 0x1cc2714c47f1c49 0x8e431b4e2b8a8e 0x1d3a717c6871c5b 0xf2a718c723072e) (w 0x1c3439e4e338e96 0x38de048822e9c6b 0x38e619081770639 0x137a71dc0510455))))) (q (q (q (q (w 0x38f62af8a7d0dca 0x38fe1f083e913b1 0x6ca720ca691111 0x16f45914e4393a6) (w 0x6742cb4b238c02 0x3cc2794e458902 0x37dc71d4e47895a 0x2064724c1f91c77)) (q (w 0x17dc36882269c97 0x3c5934e4d83fe 0x2fee3008bfa964f 0x37c2727c0bf15e5) (w 0x13a26f8c6070d16 0xe4c18e4e518df6 0x1f2729c2f303fa 0x294a72acb67173a))) (q (q (w 0x101a529c07100a2 0x389c5184407806e 0x196414f86c09463 0x395e3848e00853f) (w 0xffc6a7cd4f09c5 0x18042e94e598c0e 0x444084e5b8b7a 0x4a72ec97d0026)) (q (w 0x4a272fc54b0a9a 0x3986037804f01fa 0x34da731c1eb1b49 0x181c20c4e658196) (w 0x36469c4e6788fe 0x39a633785da9a73 0x2b5a735c5df1351 0x2042736c6470cc6)))) (q (q (q (w 0x2d40934e6f818a 0x1f9420085e49ce3 0x126c24e89d10fb2 0xa3414a86448bcb) (w 0xdc2044e738de2 0x102e01b840a8813 0x336a02fc45d00bd 0x1c946f7445d85da)) (q (w 0x2f3e47b8bce99b7 0x391a5edc8bd17b5 0x1c245814def8e12 0x101601784049607) (w 0x3442628c71718a1 0x1c2457d4d1185f2 0x37263808dc895f7 0x2bf2711c7031c45))) (q (q (w 0xbec46a4afd8c02 0x29e17180a685f7 0x57a46ac2e517d5 0xe7c0b7415f85ca) (w 0x2c9e0068b2682df 0x32e252bce2714ad 0xac6274beb92f6 0x32e61e98d14989f)) (q (w 0x360268ac00f1a75 0xf3c6ee4d3b8e2e 0x3c600580f09b03 0x2f925f9c46917e5) (w 0x11a45c44be58e3a 0x343e2348d0e9713 0x1dca686c02b1a19 0x11a42ac4773805a)))))) (q (q (q (q (q (w 0x2f762328bdc8ab3 0x35a26bcc46b1af1 0xf3c71f4d6988d2 0x2e663af8b989bbb) (w 0x35f2537c75f14dd 0x157c6014d7d8572 0x19f421986829807 0x11bc23985f68cfb)) (q (w 0x1c7c3908bce88df 0x2e405346838e46 0x5be381816e814f 0x3452627c3d3189d) (w 0xbac7094d15801a 0xce402781209c27 0x1c9431e834c9c7f 0x19e43388ca49c8f))) (q (q (w 0x2f660f08bd89ceb 0x75c15982a1165d 0xc4455a821d05c2 0x39de0f580471582) (w 0x39da73cc92b19b5 0x36660f580471b32 0x2b025dcc61b1771 0x2ef44d34e779516)) (q (w 0x39f6197831e9cf7 0x39fe33a866f1949 0xc740e5828d074d 0x11c0854e819c72) (w 0x3a1629e87329d07 0x1e740714e878cc2 0x12b45b64e898f26 0x2e4e38f8b9296db)))) (q (q (q (w 0x171a745c6630e61 0x1ac40a45c78c8e 0x3a3e020810a9d1b 0x9fc39e41998332) (w 0x1a843a94e918e82 0xf946f34e938eb6 0x1b7274ac6171bcf 0x13ca74bc66f0d42)) (q (w 0x3a6637b86f10812 0x3a6e36f84570db1 0x12ea74ec45309a9 0x2e45f34e9f892e) (w 0x33560608cd497cf 0x4a750c0451671 0x41a751c6730cf6 0x394c03e4ea582ca))) (q (q (w 0xb7c6184ea79c72 0xb8c068830e9863 0x11c42398b8a9d53 0x3aae0d9897c9717) (w 0x2d7a756c6470eb6 0x15043994eaf85a6 0x3ace0658bbc9d63 0x6cc1ac875312f9)) (q (w 0xa6423884730762 0x3abc5af89111d6b 0xab43c74eaf8c8e 0x365475bc7f3053a) (w 0x259446d89bf0a7a 0x1d64380870312d2 0x1cb46dd897d0e22 0x210c23187330366))))) (q (q (q (q (w 0x3ae67578647124e 0x3abc75c8ead1221 0x25a44fc887a9d5b 0xd6c34187569d5f) (w 0x25f43ac8eaf06b2 0xca419b88db0366 0x10b423986d5044e 0x2d7a36ac64708e2)) (q (w 0x191c36a8eaf9d6a 0x22f46e789111d5a 0xec236ac97512f2 0x172c3404ead86b6) (w 0x39fa75ac437085a 0x10d475a896d1d5e 0x2442757c9750c8e 0x11b42398eaf1476))) (q (q (w 0x3aac4bc4a3b92ea 0x28d2757c6470eb6 0x362c1b18eb5855a 0x14f446d830b1a5a) (w 0x1d645e789691752 0x25f437387130e22 0x6cc3968dbb0e66 0x10dc238842d08e6)) (q (w 0x249c4218463086a 0x25e448888bd0c8e 0x1b5451d8eaf03c2 0xc3a36ac89d12ea) (w 0x273c47b4a3b813a 0x191c75cc3531d5f 0x25d436a84351cea 0x3aee1c687528dab)))) (q (q (q (w 0x1c345e78ba912f9 0x11c421684730e26 0x13c275ec435086e 0x2e2c75744f18352) (w 0x3abe0d9897d0eb6 0x1cb475e8d9511b5 0x210c231875912d2 0x2d7c75582a7124e)) (q (w 0x25e4757891105b2 0x1ec0398677117a 0x1b54107864712ea 0x25c457b846e80f7) (w 0x22f40ea82a7153a 0x24444b686190c8e 0x11be1a98bce85b3 0x10d416c8eb91ce9))) (q (q (w 0x1b5403d864712ea 0x1b560f58c3085b3 0x1ec16c83550d01 0x3aea03dc437085a) (w 0x368a16cc47108e6 0xf942eb4af78e02 0x365627b8a1696bf 0x368e1aa8a691179)) (q (w 0x2d72755c1eb0621 0x3ae629c8eaf87ca 0x2b9a75dc19d0ef9 0xa645874ae78e12) (w 0x7a410e4ebf9222 0x25a41e48ebe9d83 0x3b0e1e489109d7f 0x25d436b8ebf0db5))))))) (q (q (q (q (q (q (w 0x3afe239846d00f6 0x16ca762c2eb13c5 0x2d4c1db852902fe 0x244414c846d08e2) (w 0x25f22d9c97912fa 0x25d436b87591952 0x2584239846d00f6 0x1d7c3ac85b309f6)) (q (w 0x25d436b86db1d7e 0x25e4239846d00f6 0x21ec14c8a088b67 0x1b5c3af89110b66) (w 0x25d423684730db6 0xa6464a4ebf80f6 0x3afc4b4887b1d86 0x1ec4ba86d70db6))) (q (q (w 0x1ee2d9847308da 0x1392236c4cb0bb9 0xffc26f45b3819e 0x3afe0e3820692eb) (w 0x289a761c5c10389 0x1b946164ec78abe 0x37566ea81f49d93 0xc6a765c55f1521)) (q (w 0x37aa72bc31d1cae 0x19743964deb8a8e 0x3b3e3b9830e9d9b 0x1cca768c0db0edd) (w 0x3b5632d8ed38a92 0x25b276bc67f0bb5 0x1cb432386550bb6 0x3b664bc807b1d7a)))) (q (q (q (w 0xd5447b8abf1179 0x3b6e4bc807b069e 0x111404487111469 0x192c396836306ca) (w 0xec439986c9076e 0x249c42184630cba 0x25e476c88db0c3e 0x1ec76d8911056a)) (q (w 0xec41ad846e9dbb 0x236c21a8437085a 0x3b6c48882b51db2 0x11be76e88bd00f6) (w 0x36c276cc65b0e65 0x142e1a183b10a16 0xc8413481110449 0xd5c40081f90396))) (q (q (w 0x22741948301018a 0x89276dc2eb08de 0x20040e5826900a2 0x11bc44e832900e6) (w 0x2a41d5835705d6 0x227419483010642 0xeac76d82eb08de 0x324509896080e7)) (q (w 0x1cc0fc88011d7a 0x11bc44e83290602 0x25f2039c33d05d6 0x1c1c3818971186e) (w 0x22f2039c07b00e6 0x25f403d83531c3a 0x10b40398bcf1752 0x11cc2388437086a))))) (q (q (q (q (w 0xa942248a3480e7 0x361439981590572 0x184418683b10766 0x236c493884308c6) (w 0x10d603d865500e6 0x55c396850b0e5d 0x118c38982df06b6 0x236c03d89271086)) (q (w 0x3b5c1a988f700e6 0x1ec35b8437085a 0x28d462683b6885b 0x11241b183651afa) (w 0x1c442e884350e66 0x1cb437386e30e1e 0x249c42184630c22 0x10b44b6807b0caa))) (q (q (w 0x23da039c07311b6 0x368c4b6407b869e 0x10b603989111c86 0x1ea21ac70913d5) (w 0x10de039891118c6 0xc344b280cf16c5 0x11cc3a98359164a 0xb6446d82df08e2)) (q (w 0x1cc4888b8b11ee 0x13c216cc42d12fa 0x1d7416c887b09f6 0x10b44be80731222) (w 0x1ea16cc43712c2 0x25a40398911167e 0x1f62039c97905b2 0x33c18d407b93a2)))) (q (q (q (w 0x64a216c1e105b3 0x6742e64193890a 0x112604286c6886f 0x2b7a231c7d50801) (w 0xc82237c70905e6 0x11142ca447185e6 0x19dc4d844738b26 0x18542e944f19196)) (q (w 0x147e28f86fc8a17 0x1f2400c52d0fe5 0x1cc1c1407d80e6 0x210e03989fc8707) (w 0x1f6a43dc0731421 0x1cc52b47db80e6 0xb0603982c0913b 0x2dca45ec07314e9))) (q (q (w 0x1cc53c48db80e6 0x24460398b6091ef 0x2d9a049c0730125 0x1cc009492780e6) (w 0x4603980108027 0x2aaa162c0730589 0x1cc50e496180e6 0x25a60398b9892cb)) (q (w 0x39524b6c07314dd 0x1cc078497180e6 0xc8e039832281e3 0x3a8a4bcc0731cbd) (w 0x1cc528497d80e6 0x1ce0398ea693d7 0x15c2321c6430395 0x15c24fec5970a0a)))))) (q (q (q (q (q (w 0x36a42744a119386 0x294629484d4943b 0x78452bc3590635 0x29461ee8a5094df) (w 0x42a53ac0b5020d 0xd418d4a7982ca 0x1aa403e4aab8066 0x24443a8874f0b02)) (q (w 0xcc01b84ee95bf 0x188c30f895896c3 0x2d9e17986fc96c7 0x2d9a5b9c0131005) (w 0x80c5184b678e46 0x2e663ac89b09717 0x177253dc2f314f5 0x2062626c3f50cf6))) (q (q (w 0xf5a6d1c0110026 0xfd421f80110026 0x395674e85ba9b53 0x25e400883d9142d) (w 0x37e272fc54d09ea 0x36a42ef4df985ee 0x3a8e0fe807c9d3b 0x3a9e0ff8df90bf1)) (q (w 0x3af630e861112a9 0x3b6e1cb82f30649 0x3af44d2861712b1 0x3b7e38f86fc9dbb) (w 0x17ea770c39714fd 0x152c72f4ee38d56 0x3b960ff8e3a9cbf 0x33ca773cda90bb1)))) (q (q (q (w 0xad46a54ee98c4e 0x3bae2c187569a97 0xd6434285570ea5 0x3bbe0fc822a9ddb) (w 0x3bc671389111179 0x3bce03e89111739 0x2d0277ac7211b51 0x25c36c4ef7880e)) (q (w 0xb144e54ef98dae 0x4400988129397 0xd8c15283b09df7 0x3b4027807c9dfb) (w 0x211a77fc1250256 0x15fc3a64f018022 0x11d420f4f038e42 0x6940cf807c9e0b))) (q (q (w 0x2df638f8b7c833f 0x2b1a191c1ff0645 0x11d420c4ac78662 0x37560168dd49e0f) (w 0x13ba780c0131e01 0x31c2784c2250222 0x3c5c54f0b8192 0x7fc1758e809717)) (q (w 0x2a4c6f74f0d8652 0x2a4e25680f30166 0x3a4674887dd0e79 0x44c42982031a2d) (w 0x2332787c707018a 0x334c48f4f1186a6 0x7fc6f98d169e27 0xf945c38aea9be7))))) (q (q (q (q (w 0x37ee3838dfa970f 0x3c564ca8c171209 0x2c5a78bc2a70431 0x2d644264f19832a) (w 0x24c278dc02b005e 0x2ffa71ec3d11c7a 0x157c6ae4bff88ce 0x34ae1b58d2a9abb)) (q (w 0x3c760c181910ef1 0x8ea78fc2b31835 0xd1c2df835d19ba 0xc7a66ec6ef0686) (w 0xcac17589df93be 0x3c8e6fa88aa9e43 0x3b12790c0ef1e41 0x1c1c7908f0f9e1e))) (q (q (w 0x265476589889e43 0x3c644654ecb9bea 0x3c52792c3531bea 0x3c847918f251bea) (w 0x3c9e08983009e4b 0xacc150870f1a81 0x1cbc39985970ac2 0x26d42a089ff076e)) (q (w 0x25ec4a488651372 0x3c944568997032a 0x6443be49b99e42 0x36ec58b87e50306) (w 0x26e47874d419b1e 0x3c3e062881c9373 0x2484790cdf5123d 0x17d24dcc9b9122e)))) (q (q (q (w 0x1c1c6f94f25852a 0x1e6c60d49b99372 0x2a442c980df033a 0x310c1b5855f161a) (w 0xad430f8c029887 0x16541598c189807 0x37a6f9c3b508e6 0x35543c987bf0f3a)) (q (w 0x1f72794c189033a 0x11cc6f982a107fe 0x1a5c7948467076a 0x29f43a187150e2e) (w 0xf4424c855f153e 0xbc2724a9f88ce 0x1a5c6aa4df38056 0x1d043a1818908ee))) (q (q (w 0x3ca672285930b1e 0x3cae38480ef13bd 0xcac1758cd3132a 0x242c54f89ac9e5b) (w 0x2a7c29d8c42953f 0x3fc6ae8f1b1522 0x3cb42af84d70606 0x16341d94a9f9372)) (q (w 0xd645a98b4b0b1b 0x3bc27b831f1312 0x310e19582eb0e12 0x2a7c6218df51329) (w 0x232c1a98f14953f 0x135c0ca8b1713fe 0x22aa54fca9f0abe 0x2a7c7914c4399a6)))))))) (q (q (q (q (q (q (q (w 0x337c4a3899e953f 0x1c24077831f06b2 0x259c19582eb131a 0x251e54f88a310a2) (w 0x3c5626b84b109f9 0x251c78a89f11301 0x251e54f832b05d6 0x2a7e4a38f13122d)) (q (w 0x2a7c78ac9f11225 0x251e4a3832b05d6 0x2a7e19582eb1e55 0x13f44a389211342) (w 0xa846b44f238962 0x3cb64f8898a9e57 0x251c19582eb1e46 0x30ee38c8c3a928f))) (q (q (w 0x125c3728ca309e5 0x2aac751831a9e47 0x2a4e17b8a929d47 0x106a45bc3db116d) (w 0x138447d4f2f87fe 0x1d0453785ec9e63 0x29be26f86e50dd2 0x21844ad853b1e51)) (q (w 0x1d0c2358b4b128a 0x1d0438689ac9e67 0x15044c44f339e66 0x24b4424895f1e52) (w 0xd647998985129e 0x13cc6f783da9e53 0xc7c2048f290aae 0x1c2427b8a631c4e)))) (q (q (q (w 0xbac4a383311372 0x3cce4f884fc9e53 0xbac4a38f358662 0xcc41804f299e52) (w 0x3ce60658f3785d6 0x251c79481131e6d 0x3c8c61984ba9e53 0x244c20483590a76)) (q (w 0xcc438484f7063e 0x3cde4dc82eb128e 0x3cdc79ac2eb1e69 0xbac7938f29128e) (w 0x7c2794c9470662 0x214a79bc76f0f56 0x3144294a939526 0xcc43848a631526))) (q (q (w 0xbac19884091e66 0x3c9c79489b9128e 0x2a4e4a3833105d6 0x2042793cdf10029) (w 0x102451385571bde 0x3bc27b8a631316 0x3ca64d083310e12 0x89415f82cb00f9)) (q (w 0x3cce0db85ec857f 0x3cee250809d09c5 0x3cd279ec80d0d35 0x26e44a389211e52) (w 0x37e457d49479526 0x22c2ca49b98df6 0x28d40ce83b71527 0x386471a8d2b0d22))))) (q (q (q (q (w 0x157c5a9853d0a5a 0x23444e4df98e1a 0x1c240778127024a 0x38d66698994811b) (w 0x2622794c3ff12b5 0x2124496897f1bf2 0x10244b24df992be 0x178c79ac70901de)) (q (w 0x38d67638e349e7f 0xcac4a38f3f1bf2 0x178c4a38f349bf3 0x180c67e4f3f8656) (w 0x32c66b4f418b7a 0x2c326fcc32b1bf2 0x2d406589130a76 0x37e47628f3f122a))) (q (q (w 0xecc78f83b69bf3 0x3cd278fccdf1e3a 0x278a79fc5e30656 0x15245d94f4385e6) (w 0x1a444cf82b316a6 0x1cfc1d885650ad6 0x1c641b08e190e82 0x3cfc4c68f4311fa)) (q (w 0x3cd44c64f3f9146 0x151c4cf4f438bc6 0x32c4c08f43161a 0x245c79f80b50656) (w 0x267a6fcc9471bf2 0x232a79fc98118c6 0x37ec1ec4f4386a6 0x3d1638380ef12ca)))) (q (q (q (w 0x3d1e4c28cd31359 0x3d1476580cf13bd 0x3140658f470e0e 0x37e44a382eb0656) (w 0x8c40e549df9d8a 0x3b2e06283d89bf3 0x3bc04689651bf6 0x3d1619582eb0e0e)) (q (w 0xbac1958f131e29 0x32a44cf49df93be 0x27c47a3c9811e2b 0x277e4ef82eb0656) (w 0x29ba4b2c0ef12c9 0x11c41d345b38b66 0xd403a80771556 0x157c2d944718066))) (q (q (w 0xffc4a74a6f87fe 0x182c5374f4989ca 0x3d2e018812694df 0x182c2d9c3ff0b65) (w 0x3b2676484e09e9b 0x20627a4ca911e91 0x3c9e40d88031e4e 0x3d3e4c78a6f12a9)) (q (w 0x25fc4a88c3315e5 0x3d46175833115e7 0x2a4452680cf1ce1 0x22746eb4e7187ca) (w 0xcc416282d501d6 0x31407381269ea7 0xbac7a9822e824f 0xd2c0e54f538662)))))) (q (q (q (q (q (w 0x3c9c0fc8adb1d02 0x49c7a982eb0662 0xcc4204896508e2 0x214a1a5c94713be) (w 0xffc5ac80cf14c6 0x266c4c08953131a 0xcc409389650696 0xd2e204894713be)) (q (w 0x1c247a88bbd131d 0x157c19885b29d03 0x157c513894e8b67 0x3d3c2ff85b31e4f) (w 0x39c44ab45b38662 0x2ef42d989a3130a 0x1c241988e810abe 0x251c4ef834b1e8e))) (q (q (w 0x16ce1988f348697 0x39c62f586e31859 0x3d14740c40710e9 0x251c4f8834b1e6b) (w 0xd2e17589df0662 0x206c53181110601 0x268a7a2c2eb0662 0x3d344a74f4f9e9e)) (q (w 0x157c1988ec7130a 0xf9420d4f459e8a 0x26344cc85ff07fe 0x3d464cd898112a6) (w 0x259401c8bbd1e8a 0x277c198834b0812 0x22740924965928e 0x251c4b280c501ce)))) (q (q (q (w 0xd2c02782eb0662 0x3d34793489d93be 0x3b1c4c249658abe 0x3d3c1758af312ca) (w 0xe45de8f510662 0x277c1a5889d0e12 0x38e4792807c913b 0x227438381ff117a)) (q (w 0xd2c018804f13e2 0xd2e17589df0662 0x24542af8f4d1219 0xd2c48d89170b66) (w 0x3cd44a389df0662 0x20421a5c9df128e 0x2d474f45b381ce 0x1c24077808d09da))) (q (q (w 0x2c3c79583b2913b 0x265c4da8b3f1b0e 0x14ec5138557113a 0x22b44328303032a) (w 0x251c19582eb1342 0x16ca45ec34b1242 0x7fc0398d171e1a 0x2042039c9af0e0e)) (q (w 0x251c19881271dde 0x2dea093c34b117a 0xffc25d8b59016a 0x155c44e89970932) (w 0x47c4ae80730b26 0x65429d8127009e 0x251c45e833105d6 0xd2c49089a110ce))))) (q (q (q (q (w 0x1e3a039c34b1316 0x47e6dd872f1b56 0x3c5a039c9f500e5 0xacc644412783d6) (w 0x1e74685834b8f26 0xf442b180e10f32 0x2a2c015846b0d2e 0x271c4e285ed05c6)) (q (w 0x158e0f58ac11d56 0x233a2d9c3e514b9 0x23a244ec36706c2 0x158a45ec8dd19a6) (w 0x22e22b1c60d06ce 0xfb42ea494787ca 0x30f42358be292cb 0x340454587430e2a))) (q (q (w 0xc3406d877293bf 0x21c5494af38616 0x1e741a5876e9527 0x59c34b80e10f32) (w 0x3aac4e382e105c6 0xd9c0f58ac11cee 0x3aac4e28b768697 0x2dde0f5860d1cee)) (q (w 0xfac57f844d0bad 0x1ee03d840296f7 0x340a5f1c19d13bd 0x223c45088ab0abe) (w 0xac01683109b57 0x3c5e1b389dc9d3f 0x1cc4ee83671179 0x3aee0c48eba917b)))) (q (q (q (w 0x244a792c3670765 0xed245ec8bd1e26 0x3d1a789c2b30322 0x27fc4744f27917a) (w 0x3c5c0ca88df0abe 0x1cc79384f71e57 0x3d160f58b229e6b 0x2f7a79acf351e41)) (q (w 0x277c5d9803f07c6 0x1c5c1858af304fa 0x2a2c3a180dd0e2a 0x24d44b389bd0e82) (w 0x2384311836716ee 0x189c15a8cf287c7 0x1cfc5a983b1089a 0x15944cf870d0366))) (q (q (w 0xd9c5bb8f1307c6 0x228c48b898d12a6 0x13dc79a893511c2 0x39421f1c0731e4e) (w 0x331c33549df8dea 0x2bce54e8a5d07d6 0x12a5efc27d0615 0x189c6ee4cc79912)) (q (w 0xb8c6f2873f0baa 0x394637386eb05c2 0xed24b2c1d712c9 0x3d1e0ce8f35855a) (w 0x9d47a7cd190615 0x3a44a14f5184e2 0x7ac5d74f53895a 0x28141fe8d509eab))))))) (q (q (q (q (q (q (w 0x35460f5860d0bde 0x3827abc0ed09d5 0x35e27acc499093a 0x35e63a187410e2e) (w 0x2d4a738c68b1ce1 0x3d762678f5b8a52 0xd9c5a9858d1a01 0x2ddc2b1458d8e1a)) (q (w 0xbbc409456386ce 0x32c7ae4f5f85e2 0x34da7aec4a511d2 0x8447284f61894a) (w 0x1cc78b8f5c9ca3 0x1df21f1c8bd07c6 0x1a643ee881708fa 0x165413e85e717ba))) (q (q (w 0xc2c4df84df0e86 0x1b9c37287150e2e 0x11f62af83671a02 0x265238acdf511d1) (w 0x300c5f1458d8b1a 0x25dc4df81e708fa 0x1c3471e830b157a 0xd9c2af8d010dce)) (q (w 0x1c5407f85630b1a 0xf8e03983e31b56 0x11f64a2870d188d 0x1d022b1c2ed0601) (w 0x163638c8a891a66 0x370a1f1c3e31e41 0xd2a38ac60f07fe 0xd2e1b3860d16ee)))) (q (q (q (w 0x33ca55ec36717a9 0xec45a98de9089a 0x266439f8d8f0e5a 0x230c69f899d13f6) (w 0x228c1a5870d06ce 0x3fc4b3893510a2 0x267c451836717aa 0x1cc1f188e1122e)) (q (w 0x11ac234874287c7 0x2f8e045859697bb 0x2efa58dc5ff1635 0x2efe309865908fe) (w 0x355a601c3d913bd 0x2c7a943f987f2 0x29b41778c029a67 0x11642a885151a66))) (q (q (w 0x13dc25284d1099e 0x1cc7958c038196 0x1e52699c8bd07c6 0x185c54a479593a2) (w 0xdc42b188ec9b57 0x245419b80cb1216 0x34cc468891f1806 0x22f61f18073117a)) (q (w 0x300e17880c50601 0x214a699c68b1abd 0x27c46afc2f105de 0x266271ec3371b87) (w 0x357c1804f178bb6 0x22f471e8f269abf 0x1f4c20143e387c6 0x38f615683b6917b))))) (q (q (q (q (w 0x2faa790c0450ee5 0x3ad46c54f278542 0xa74795cd2d1b76 0xd4c46686671b16) (w 0x1c4c3878711120e 0x2524432872f0e66 0x1cc47589a112f6 0x15041f18921136a)) (q (w 0x1ce1f189a1136a 0x3c9a1f1ceb71b15 0x34b41f14eb78566 0x2a863838aa087c7) (w 0x38a793c4990ddd 0x161e880051aba 0xfba6aec0570295 0xec0864f538f9a))) (q (q (w 0x8a601c82289ebb 0x1fb275acdbb1d69 0x9ec2f547858f0a 0x41c00b877e9ec7) (w 0x306c3cd80e30216 0x2f9c582855f090a 0x66c6ad85930b2e 0x107a7b2c36b06ce)) (q (w 0x11c3118e03096e 0x3da61538bb89ecf 0x12227b5c61b170d 0x1df43f689cd008e) (w 0x66c6338f649edb 0x1bb437481c49ecb 0x108c221823d0972 0x3d944e68f6d042a)))) (q (q (q (w 0x2bd408583b71b3a 0x1e3c3cd87b501c6 0xd841b38c1b00d6 0x2f9c1a4836906d6) (w 0x164c2af859718d6 0x22c1db44238336 0x108e0cd85970846 0x367431781bf0ddd)) (q (w 0x42c10d8005146a 0x12247b6873d0c46 0x1e3c29585370b16 0x12cc635877d0fda) (w 0x12ce1788804800b 0x23f22c5c1ff0811 0x334c444462f984a 0x3d96223859695eb))) (q (q (w 0x1cc7b6c9f915e9 0x3dc66c38d549edf 0x14dc0028ae10911 0x147b3895a800b) (w 0x306c3be879b0fda 0x3dc46c383b718ce 0x25144bb84230a6e 0x31fc1b4836b06ce)) (q (w 0x2242002ccd30336 0xd84002888d06a6 0x11c311821e800b 0x146708c428847) (w 0x160398f6f15ea 0x2bd6435835310dd 0x310e46583531209 0x338656d80f310ad)))))) (q (q (q (q (q (w 0xbac3848f67863e 0x3b1c4ca4f6f8652 0x334c763c8e91ede 0x147b6835906ce) (w 0x3cc276400580e6 0x3047ae4f6d895a 0x3a260158e889ebb 0x127b7c2a71e85)) (q (w 0x12e2002c7350756 0xeda7b8c30b0dda 0x66c0858f73842e 0xc7c3848e349eeb) (w 0x22247ba88e9019e 0xd841ac890505da 0x3b1c4554e3586ce 0x38d61b383591c6a))) (q (q (w 0x3b1e1d580731111 0x2fc0cd8f730219 0x1cd40028cd31d8e 0x23a419488aa9d8f) (w 0x38d41b38ec71ee7 0x1cd4039800519a6 0x1cfa002c9dd0756 0x1e3a5eccc3117b2)) (q (w 0xa7475a4cd3832e 0x160028f149c6b 0x3ad6288849d0265 0x17ba588c7071621) (w 0x3d3430583ff0e76 0x120c2e18a349d8f 0x1b1c36085e9088e 0xffc34586071a76)))) (q (q (q (w 0x3c56298872e9a77 0x17a27bac49912e9 0x25527bbc3d107aa 0x2bb44d34f798bfe) (w 0xbac4ca8301016a 0x298c06283da9ef7 0x3bc0468afb08e2 0x11c617584f90e12)) (q (w 0x12e279ac1911e69 0x3b2a7bec54507d6 0x3bc046847114c6 0x11c617584f90e12) (w 0x3522765cc331499 0x13c0954d49855e 0x3a0627c8e809eff 0x927c0c1f9044d))) (q (q (w 0x9602c81d9007a 0x3e0e014802d0439 0x17427c2c0470439 0x23127c3c3cf07aa) (w 0x6f40f94f8986a6 0x1aec1d84f8b8682 0x33a6674895a9f1b 0x231a65accbb1969)) (q (w 0x445b94f8f86a6 0x334e0c38cd296e7 0x2b0a7c8c2df1649 0x3e2447f4ac38e12) (w 0x150c330872a9f13 0x265427c85b89f27 0x28d461685650aae 0x6440bf8cdf1aaa))))) (q (q (q (q (w 0x232c58b864d0306 0x241423a844706a6 0x1a2c61b86c70d82 0x26c44448609056a) (w 0x22ac430894512ee 0xeac3b180051952 0x32f44554f958e6a 0x24027cacf951952)) (q (w 0x30840854f979f1e 0x1cec6918bfe9843 0x8745488b590102 0x33c07781e1132a) (w 0x1c1c18f831d076e 0x241447482ed0656 0xd841b3836906d6 0xad44d6886106b2))) (q (q (w 0x3e5444483b10c3e 0x32a445589b1056a 0x1eb46598cb49a47 0x25dc4308ca71836) (w 0xd9c1b4861f056a 0x26c415a8d230762 0x32ce7ca8ca91156 0x1c3439f8f8d0e59)) (q (w 0x65c15c83b4996b 0xabc69d895a9a47 0x25dc4a288611e86 0x2c444d6846f132a) (w 0x3b22237c2f30662 0x1b8c39c85eb085a 0x23a2216c68b06b2 0xda41b5890508de)))) (q (q (q (w 0x22241ac836106ce 0x1a2c55089ac88df 0x1c6462147398d0a 0xec415787390e7e) (w 0x31442b473988de 0x7cc0e086ee9a77 0x2a2461882df1eb2 0x83c7a189050e32)) (q (w 0xc3426e856c9d93 0x1d0c69986e70e2e 0x3b2434586051802 0x1e4c3cd87ad0ff2) (w 0xabc15c81831e3a 0x16241d883b31dfa 0x11bc4bb8861000a 0x32a44d8873911d2))) (q (q (w 0x367462f446f9966 0x1e4c3c785c50ff2 0x78403f85eb1ce2 0x2e74729831d00fa) (w 0x251443089950e12 0x26b4345886312ee 0x2ccc2f447399622 0x1efc06984dd0036)) (q (w 0x2fc5268107021a 0x1cf42b28499031a 0x1a2c3028739085a 0x3dcc1768b11135a) (w 0xda41b5890511d2 0x16241ac836106ce 0x25dc430820f000a 0xec41578f42885b)))))))))) (q (q (q (q (q (q (w 0x63405f81068e73 0x30dc39c89049ca7 0x32a44d8846f085a 0x33c72947399966) (w 0x26b40ff87070642 0x11bc17583290e72 0x2cc239cccb31952 0x317c3a08d790a8a)) (q (w 0x36406a87930ff2 0x63405f8e531ab6 0x30de69180050b12 0x30da691cd0b0619) (w 0x21844a28977085a 0x26c4659873911d2 0xeda216cca908de 0x30de15c87398322))) (q (q (w 0x32ce01980f500f9 0x2d6465d840f0095 0x52406f877115fe 0x1e6c3c180c30176) (w 0x1a5630f869481bf 0xad46adc61f0439 0x35e6014802d1046 0x3afa25fc6e9097d)) (q (w 0x1bfc771428b8516 0x2df637f8b7c9d7f 0x3b6a53dc70314f5 0x1c047814ec98e06) (w 0x3b8e3848f6c9db7 0x38fa5c6c75f1719 0x1c0c5b34e3f834a 0x3a9e37a8ea696cf)))) (q (q (q (w 0x39525ffc02f17fd 0xbd45c54e558a9a 0xc8e38383229717 0xafa778c3311de1) (w 0x180c7aa42bf801a 0x51610781449e07 0x38ba3a2c7090e89 0x1c0c56f4e2f8e36)) (q (w 0x3c363838f0c95bf 0x11c2673c3d519cd 0xfa401244718656 0x366630d8d98804b) (w 0x3bc25c5c7071715 0x19347174ef18e06 0x2b1e3838ac68c9b 0x92717c61716bd))) (q (q (w 0x12642f24025817a 0x10b635b842c8bcb 0x3c7634781e71e9d 0xb7c38c8f8b1861) (w 0x312c373830c9e9f 0x4c6384f5582b2 0x346668c8b249edb 0x387a542c3291509)) (q (w 0x2c4270fc3290e0e 0x1c646414f8b8652 0x3bc4444f8d91de 0x19842e84f95932a) (w 0x3e6e3d888169f33 0x1cfc34c86331519 0x364e6c98c309f3b 0x12a7cfcca91111))))) (q (q (q (q (w 0x2c5c2d9821f0322 0x16f44b281d5054e 0x126c5794fa18c1a 0x1dc43488933039e) (w 0x24141b08cf90e7e 0x1e0c4b28fa11e86 0x21844d38f1f0b7a 0x10b46248a13128a)) (q (w 0x3e847a14af38c1a 0x25dc4d38f1f0f06 0x1c64386890510c2 0xb42f64af395e6) (w 0x3ca42f44cf9805e 0x14cc51a85c30d22 0x126406f87bf161a 0xdac0c88ae7132a))) (q (q (w 0xa9c5ea8b1706b2 0x21844a28c490c1a 0x13c42ed4f299426 0x284c4308f1f1e52) (w 0x337c175842d1892 0x37c58644f195e6 0x2b9c6aa89950a8a 0x2c5c1ac836b0322)) (q (w 0xd4c46582a717aa 0x33e448289771e3e 0x1b8c38c870d08fa 0x183417584f10dce) (w 0x3dec4ad40df99be 0x1439a83ab08e2 0x12c45de8ca91156 0x2bce3058f7889e3)))) (q (q (q (w 0x37e7cf80df09e1 0xa9c5ea8ae50431 0x18647a184f183aa 0x215a572c70705d6) (w 0xc7c18e80e70406 0x27ec4658bd506b2 0x1dc2794c70705d6 0x1bac17282e712ca)) (q (w 0x60c03588151f3a 0x316478983b31e3e 0x2b9448283610e32 0x10b479489a70c32) (w 0x26b44bb8861128a 0x2b967cf846f1952 0xc0478fc0c9108d 0x3de64fd88829e53))) (q (q (w 0xc047bdc6fb1a6d 0x34d27d0c0cb1f3b 0x3dec5364fa390b6 0x3e9626e8bfc9ef7) (w 0x344432282930415 0x39a46d44fa7848a 0x3ea626784d5094e 0xd045918e191c35)) (q (w 0x3c8601f8f209c37 0x4a27d5c5490fb9 0x21ec03e804f169e 0xcc41ca8393058a) (w 0x21ee15987388727 0x106a5a7c2010635 0x7845914fad87d2 0x141424f84de9f5f)))))) (q (q (q (q (w 0x3ece3308d7a9f63 0x20627dac0c90029 0x36845924fb78192 0x3ee65c4873c9b43) (w 0x3eee01780290839 0x36827dec4a91a6d 0x182444c4da181b2 0x170c2f44fbf8c0e)) (q (w 0x36a27e1c6271f83 0x1c9c37e4fc58e4e 0x3f2606488529f8f 0xc022ecc6750bb1) (w 0x1f9c2454b1f963e 0x1c9437e4fcb8f1a 0x199c32987e49f9b 0x3ba27e8c52d1f9f))) (q (q (w 0x6cc5a9844d0a0a 0x13cc51185269dd3 0x3f4e0238f689447 0x22a25d9c6611765) (w 0x383c2ca4fd5855e 0x150c664447388e6 0x7bc0f68b2e9c1f 0x39027ebc30b061a)) (q (w 0x2b9a7ecc0df0656 0x26227edc2eb0656 0x3e2c4554fdd94d2 0xcac5728a69135a) (w 0xd9c1ac82eb1fb2 0x3f7e53488e89fb3 0xd9c7ee8e411fb2 0x3f661b08af49c83)))) (q (w 0x22427f0cca91e85 0x2b947f089011f16 0xd647ec832b01be 0x3f66175836706c2) (w 0x3f6447c8353117d 0x720ce4106c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123153825833025),(4,14942159955973048942596),(8,128657491853459),(9,128657491853475),(10,131952268165232),(18,454903697558937605),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(40,10201727113),(41,65288783417701809146478736),(42,11275534473),(47,13221625997),(53,14942214005766452543494),(57,139653010686105),(61,252561531298705554139634515972),(62,95668115996806),(70,65289927187904619238072468),(73,105015240040582),(83,382836206641291283),(111,455617247499204222665072492568),(112,10256777031044749778962),(113,10256777044239291965458),(114,66195256380948201331654803),(120,74356059178275094559613072),(123,819742003801809042),(124,963857191877664914),(125,963870386419859607),(126,963870386419851410),(138,55617081717386495095152791),(141,10805747849),(143,20771662128294900127937373534419025926),(147,31435871632023758079074340),(155,986391133604241542),(159,66498742336053757865033852),(162,8117522257818525302825),(171,549474892626935839),(175,4501271291104506142743),(183,9445881484811621900447),(201,62128917282833),(204,436871705521209361),(207,869290396399902854),(215,123158188531864),(217,8523849836),(228,1126035160867070115),(238,11419197076555677939049360733958707010131013451780),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109418018),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531660455),(262,1035927981531652258),(265,16624574878776449472577556),(273,65288230010875998232559764),(276,96768366002185),(278,828759099801927719),(294,128655344099495),(323,563017030879158357),(324,77380624486822979907141840),(325,100067035119783),(335,4169459613798752444461),(351,55616971036922052972101768),(352,1085464828586475654),(354,1085464828318040198),(359,9445818464105129156753),(364,855785096552431639),(372,14499402080404331839506),(381,8117526761969183522950),(397,855785096552431766),(401,69822587350213336656715910),(413,6715416578682980073620),(420,6174711875),(421,2576121058888343677645143801004038),(444,118479416146543790589607942),(447,2555776747748960717202868393869318),(449,869299743993495686),(450,9371810715761507786807),(457,4888617852786772750994871623557254),(465,1144019871287689398),(466,1058443780578132131),(486,10872832067),(491,108312768168070),(492,13355991186),(493,116009349562502),(497,17614238560734473457059873699915997190),(499,382846103521140741),(503,11953868503918762827780),(504,11953940561512800755716),(505,11953940565911115702276),(507,14228750533),(508,8412706208291262996684),(509,125359158362309),(512,179226167279687),(513,179227241021511),(514,3763523139640452431888),(515,1753287),(516,1884359),(517,15436792007),(529,328789163828871193),(533,14942340130748496445506),(534,69826572361793),(535,112710814679174),(538,137453383598263),(539,62128917061649),(540,120407396073606),(541,129203489095814),(543,128657491853447),(548,4169459613795195428873),(558,1466426),(561,218258830065735),(566,1062975420973621397),(567,1080933735262068760),(568,76775091548741607175299225),(569,117269937010192386619605008),(574,8523374642),(579,12396644407632368042000),(580,12396716465226405969936),(581,12396716473473078755344),(583,391847256132993049),(585,123159329734800),(586,131955422757008),(593,14647120165776485146642),(601,98417834737708),(602,3837377677628765667349),(607,445906946349367316),(629,999917878962077846),(632,4989928379747691700921602983436329),(645,4169450604950028886052),(655,1108008118578200754),(679,15034196180),(682,140203907670182),(684,2150175607069896720337866078683142),(689,12550865044),(694,12913153249393756520478),(695,12913288357932669026334),(696,12913288357382577635358),(705,1008928926708973726),(706,1144037465621479582),(707,1144036915530088606),(709,109413689270439),(710,534855084482324628205791043639),(729,463926292661215268),(739,77380144578683156778819646),(740,14905446649199623692322),(742,62126769307665),(748,132506520756420),(754,10323015092612445390802234088533407480576980598788),(766,572019281996062790),(791,8264979084378001383449),(794,328780366661976081),(799,5192928282312656515829352942198953),(801,1130532711032996003),(805,8389533803),(806,4169446102449913290797),(820,77380144848958513820860591),(822,62126769414169),(830,131957302001836),(833,140204578537530),(842,11275214953),(844,13503521126143666995246),(845,13503584177088541573166),(846,13503584176538450182190),(856,1080995317913796782),(857,1144046262788374702),(858,1144045712696983726),(874,572013781484757033),(906,3800452665382795550758),(916,8389304340),(924,4362469393),(930,636378257183647716534449004697),(937,1153061708313116862),(938,62870636635070971071570060),(947,584339738766673457918419124240),(949,14351864145614343290884),(950,14352044320389790793794),(951,14499438098204019703812),(952,14647012050793696116740),(953,1582191373794258791636246970105860),(954,14290539729910203940206604704790134788),(955,14794766178158820032578),(956,14610172612439680614406),(957,2150187987981889525463080228667396),(958,15089787958356128956422),(959,193140408490553001469529890820),(961,3252489),(962,2760969),(964,125236872541483381711029960961263038152708),(965,3350797),(966,14351918195407746891782),(967,14462598659850004201478),(968,14757800630218742456338),(969,14794640053176776130566),(970,1825629815405912092242252031639556),(971,3837170490052855488520),(973,3252503),(977,3219749),(978,3252517),(980,3350821),(982,3252519),(984,3350823),(985,3219755),(987,170157301932109500654031331856594006835206),(989,122105640140007374858846224),(990,11252991316006586122306),(991,46734747738132),(992,2555776748051376657561661292544006),(994,3350847),(995,10872832007),(997,3219781),(998,3252549),(999,3318085),(1002,3252551),(1003,3285319),(1005,1085473624947933318),(1006,277332120402588647808542720046),(1007,14610298737421724516418),(1008,1143983581363347525),(1009,15053020601789300105250),(1010,15053020595190753755202),(1015,3187055),(1016,1582191375910395534341555578077188),(1017,14499618272979467206722),(1021,10872832079),(1023,18611443550928947035173901912016011294),(1024,973058653721318497155226894402),(1025,10872832072),(1026,94568872820780),(1027,481942341511651369),(1029,92369849565224),(1032,139648849559678),(1033,125355198398564),(1036,126454710026342),(1037,117658617004118),(1038,105563989098560),(1048,837765198806908986),(1052,100066430959670),(1054,116559105376340),(1057,1013416030708703366),(1059,89070643593240),(1061,8389304345),(1065,123156175143008),(1067,10872832124),(1082,127006882062505),(1085,4362412049),(1099,1053962173263904832),(1102,837769594772398143),(1115,8117526748223207784582),(1118,215511124738119),(1130,3800295016303744548899),(1133,77077913344507563037958278),(1144,102265454215226),(1147,1148524020670529670),(1157,572025878663061566),(1160,1148522920622030982),(1170,1053962173800874068),(1171,869299743725060230),(1172,4320608862524291282464005604655240),(1173,1130522268021661844),(1175,1783494179163848770),(1177,549494685379813411),(1179,1067470223769706644),(1181,120409074065542),(1183,1148520721598988442),(1185,8191327264458147020934),(1187,774674666949746732),(1189,9408924974859540627601),(1200,69822587350213885338714246),(1202,3837377684775725506565),(1204,5172611207365036772794534561325190),(1206,5172611207365036772794535098318982),(1208,532372554352735999789439778950),(1210,463922444504809545),(1212,1053966022695624867),(1214,1067479020399337635),(1243,62126769553453),(1244,972895729294401689),(1245,62128917159968),(1246,423386197889835030),(1247,436896996973273119),(1248,4169432591651031146543),(1249,391858252256043033),(1250,54429986775078),(1251,4058752127206357917737),(1252,454914145604223049),(1253,596756921190862108112477814918),(1254,2271823009066154195719340926566406),(1255,8389492795),(1256,15089733908562725355524),(1257,1876077),(1258,77380144857942619103141947),(1259,97867877523604),(1260,2150158270771006118228631549427716),(1261,864796144299327633),(1262,6510092350),(1263,999917878962077875),(1264,129757741818061),(1265,100617260572820),(1266,9445818463004208210065),(1267,3984965149814423920681),(1268,486445391383207977),(1269,869292046204256390),(1270,828759099802067089),(1271,53330676506679),(1272,117110337847449),(1273,117110270738585),(1274,14295687321),(1275,77380144799411771899379857),(1276,53330676531225),(1277,16175112365),(1278,866596112242180292797012377630),(1279,68725987065888),(1280,14832083052),(1281,15906611325),(1282,4058752127205888016406),(1283,35735805804564),(1284,4362469401),(1285,68725315903508),(1286,132507192041649),(1287,15436415081),(1288,7099155350883293563325179190558745),(1289,8389607509),(1290,990910679572750483),(1291,9076798002144061595846),(1292,4058752127208773836841),(1293,9445818464107209531561),(1294,4990007617582793537179848369430674),(1295,122604070322286),(1296,35737148137497),(1297,41543364890752995782598201984075350168),(1298,53332622934081),(1299,53332622876737),(1300,14161477780),(1301,990910679573004436),(1302,9076770979996407218326),(1303,15772459181),(1304,609131183648982553635815882898),(1305,12950091770787864870978),(1306,2150158270771006118235229424582662),(1307,572024229194063927),(1308,122610177499282),(1309,247725469846380563),(1310,101715093749800),(1311,6198831172425498492968),(1312,9445818464107209695401),(1313,959364587500781715),(1314,954858789118541908),(1315,797230050293841964),(1316,53332018757652),(1317,9408839395470833500310),(1318,47834460618772),(1319,990912329042010260),(1320,972894627433259077),(1321,869295345141883032),(1322,869295345141883030),(1323,828762947891413055),(1324,7010591510957722460310),(1325,1148523470915035308),(1326,56631627382820),(1327,6789226074625289773192),(1328,6789194548878142365832),(1329,9076626847213192241302),(1330,8389361723),(1331,68727664844845),(1332,69827377799213),(1333,1130524467246309524),(1334,117109935120537),(1335,55617339782617703767531593),(1336,1040432130579177608),(1337,1085468676877262984),(1338,81915763957782),(1339,1085473625417785480),(1340,283744370790965256),(1341,1148520721666203798),(1342,572024229395619902),(1343,9445881521098324631742),(1344,9408708773487305965718),(1345,563003284097548308),(1346,7932955736241568293014),(1347,8389361715),(1348,69822948237334),(1349,69825297104947),(1350,571991241496346666),(1351,468414498119122961),(1352,51682885672982),(1353,53332622581777),(1354,499958389490360388),(1355,4169450606599229276177),(1356,4169450606599229415441),(1357,1744450650320982405170890815881220),(1358,59380540940324),(1359,968374535467049025),(1360,130857387352233),(1361,9408947495606859260073),(1362,132506923606212),(1363,69823350890544),(1364,10805059646),(1365,104465954168967),(1366,1108018015256764614),(1367,8449599696438547857613),(1368,68727664943205),(1369,9445602264932320223377),(1370,3800358072196287201288),(1371,4169428086949006385193),(1372,563009334029361188),(1373,116012168552597),(1374,571992890495311913),(1375,68727060521005),(1376,463904850171019305),(1377,7932928714643804045465),(1378,4169401049959085973529),(1379,1040432130579177622),(1380,554002134774620196),(1381,4612172464368527310884),(1382,83015275585556),(1383,8389492821),(1384,68725986992187),(1385,9371513465539636961300),(1386,328785314464317460),(1387,139653815451748),(1388,3837138964855463813125),(1389,9076653869361651851427),(1390,9445818463005819019433),(1391,633902378359572655932993306758),(1392,328785314934104084),(1393,436889298781020180),(1394,455617247499199719065445015576),(1395,7932955736791659724953),(1396,62126769414176),(1397,454914145604149268),(1398,454911396825079828),(1399,1004356049392238624),(1400,3837377677627759034388),(1401,15301681255),(1402,83566776385560),(1403,633902377437122862257838407832),(1404,4169419070954866581540),(1405,7969961829224420925593),(1406,486445391383535689),(1407,50583374045252),(1408,4362584089),(1409,968375087236694163),(1410,508960090381426720),(1411,463906499706937385),(1412,425883413369146834369548369936),(1413,15369609357),(1414,50583374045204),(1415,6510092336),(1416,8523251547150365376681),(1417,64987511238522682488291475),(1418,887266306096152584),(1419,35737148137504),(1420,16845832340),(1421,60480052568134),(1422,62128917061677),(1423,1031443625975152818),(1424,53332488618009),(1425,463926292795432998),(1426,391847256133091353),(1427,74356833941526190025367704),(1428,752158315597078536),(1429,15368822853),(1430,4169432588350818648072),(1431,1582191373794443236556237485244420),(1432,67626139820052),(1433,255045572327589054522597621764),(1434,9261121310098747441318),(1435,972894630655230100),(1436,3837359656632313847816),(1437,1112510068736827588),(1438,8389607521),(1439,8389402683),(1440,140203907670214),(1441,77380144848958513820860587),(1442,247711724743057416),(1443,391843405828882440),(1444,54432134520902),(1445,69827377741886),(1446,53332421566534),(1447,7010591510958125113494),(1448,131403183644834),(1449,8523849820),(1450,4169450606599229481008),(1451,1080989263283986477),(1452,47834460635158),(1453,67626139820100),(1454,68725651447876),(1455,3984965149813551734820),(1456,1108004270019068039),(1457,16106987561),(1458,5172611207969905655104803796689030),(1459,140201826934967),(1460,9076793500193768792262),(1461,74355948497810652570968233),(1462,9076798002144061104275),(1463,71335072429967475556556808),(1464,83016819294246),(1465,128657491853384),(1466,9777152703221035737092),(1467,4685936913316762279977),(1468,3210102802482041643047),(1469,3837377678728411848740),(1470,1153061708111863998),(1471,1153054011597127791),(1472,132506520682669),(1473,92366023991336),(1474,9408965508355497377971),(1475,3837377681477190885412),(1476,2576128491667288936085706539925510),(1477,8523359633541422145688),(1478,8892402629996791210129),(1479,9445818464106203160752),(1480,69827377856604),(1481,9445881518900375281854),(1482,1071986469458567338),(1483,8191327264457341984921),(1484,1157565307067269232),(1485,463918595878494230),(1486,7932955736791659724959),(1487,77380661380303429066801329),(1488,5192928280800945839005348264288416),(1489,74356870862036485904154771),(1490,3837386668332527419400),(1491,64684393799417097904922632),(1492,1148548761762881719),(1493,77380661308244735987212448),(1494,68725651447828),(1495,495453140528439334),(1496,572019281996062758),(1497,37220919453081069725216976630066692112),(1498,140203505017030),(1499,32439284391977),(1500,3726571092053426774024),(1501,8855234388183685071007),(1502,1876180),(1503,4169419077551936512045),(1504,1159744929389318345341210996211433194479747076),(1505,4169450606598088400937),(1506,414377899861377029),(1507,1582191373794258791633498526580740),(1508,9445881521099733712991),(1509,14757827656764711682078),(1510,17614096571487847502423012084151386128),(1511,1053962173263855674),(1512,247607956756579826726766428164),(1513,3837170491702391414819),(1514,35738289020969),(1515,137455463973027),(1516,74357460874085975103856695),(1517,1053962173263740972),(1518,8523472958),(1519,499933647189983279),(1520,12013682812),(1521,436899744678412305),(1522,50033483800596),(1523,50583239335955),(1524,486413501519396881),(1525,628911625031406149845175746576),(1526,12961311734124079252163651856108781572),(1527,140202431144114),(1528,436871705521192977),(1529,2576128492272046993798200480104454),(1530,3210062261837581459476),(1531,3837377677628094578708),(1532,558468895460212756),(1533,463926291855884326),(1534,463926291654434857),(1535,3763460089245669244944),(1536,572024230469492798),(1537,12349284499),(1538,123314344747336099095494722),(1539,1080995317913796785),(1540,572019281995718711),(1541,53332018872345),(1542,1053962173263822902),(1543,486445941138989091),(1544,963857191877664917),(1545,609131183648982553635815882901),(1546,609122116668086099922378760200),(1547,572010484829003835),(1548,2271892346101135253292025345753104),(1549,119688341966159519812812806),(1550,62129655578703),(1551,1080992568060772464),(1552,609123930057148783290159931400),(1553,549471593488007187),(1554,69823350923289),(1555,65965048824849939653355528919397318662),(1556,53332421550100),(1557,508965588745101348),(1558,572024230469492830),(1559,4169450602749327966249),(1560,69822948237350),(1561,12349489173),(1562,31435797993673398038110247),(1563,7583834129),(1564,1053962173263708200),(1565,69825297129531),(1566,12214222855),(1567,7971237063815741353522026153918470),(1568,69826572148783),(1569,8321974316),(1570,69825498406943),(1571,8187830322),(1572,8523825231),(1573,69827175915551),(1574,125908377247917),(1575,25692736069540179337207812),(1576,572010485097603098),(1577,35738288906265),(1578,571989590349651988),(1579,14462679751585358856222),(1580,35738087710761),(1581,35738087579673),(1582,5704802324),(1583,105784551419031454325391380),(1584,1062975412315529298),(1585,8389304379),(1586,490942942623146004),(1587,62126769381408),(1588,119686534117683002794442758),(1589,6510207008),(1590,15301681193),(1591,292766414526554144),(1592,9224480020230516654214),(1593,508942496181854240),(1594,14905536726140376105006),(1595,62126769381401),(1596,46734680629268),(1597,572024230267854907),(1598,292756517445337105),(1599,2147688455),(1600,468430990793293859),(1601,100063745957947),(1602,3837251552646923583513),(1603,571992890763747369),(1604,468400752277372933),(1605,62128917061673),(1606,62126769553449),(1607,572019279445581865),(1608,9482653343878499565664),(1609,864785694038827049),(1610,53330676416537),(1611,8322359337),(1612,1076452127142633570),(1613,35737349333009),(1614,22541666254865),(1615,3837125451857222836232),(1616,116555279663145),(1617,122604070322238),(1618,128657491853436),(1619,35736879570961),(1620,8523849813),(1621,140200686051494),(1622,14462814868371346866222),(1623,32439284260889),(1624,1466492),(1625,968374536876777616),(1626,572025879736623166),(1627,549473243359535130),(1628,262469585527588075253608267780),(1629,468400752277348360),(1630,1080932084652253209),(1631,50583642480708),(1632,220690126978818056),(1633,864746659497156672),(1634,139649990410366),(1635,5354813648654648176182131672875017),(1636,2271899778577775274351287710793772),(1637,572024230267805751),(1638,137455464046739),(1639,549500184615862322),(1640,98416492429336),(1641,118477608307068424572575750),(1642,3837377677625947004933),(1643,12349530260),(1644,130857387352227),(1645,138002401026172),(1646,11145076283906238189301179624172574352832548962310),(1647,69823350825001),(1648,609131486101802892526231937148),(1649,257510570782376071020819980296),(1650,328798509677617172),(1651,250093812170447533423001124868),(1652,558493087400534041),(1653,9445881518900375281886),(1654,3837386685926659637270),(1655,328785314866995220),(1656,486447590608248900),(1657,277332120402588647808542720049),(1658,5922721126019228111402469926436868),(1659,499956736397221924),(1660,57181517660167),(1661,3984965149814021595204),(1662,4612154448320548675625),(1663,17115392654439071734985798684571410457),(1664,572024229194113079),(1665,572025878461554743),(1666,3837386668332997222408),(1667,9408924974309784903863),(1668,77078097811945552831226054),(1669,14499438109751106387972),(1670,1764762774112797123438590556241924),(1671,8032096675049588280127517135863814),(1672,129205166981283),(1673,1182057926747326108451040083808557375556730884),(1674,9076761955202013356184),(1675,1107986124788408470),(1676,4685968438514153873433),(1677,22542136057861),(1678,77380661308244186231382176),(1679,8412706208291128754380),(1680,819743653069250706),(1681,118779397026608461018873860),(1682,128654404575399),(1683,212947450041573385342862540804),(1684,9445881521099733590183),(1685,69825498456095),(1686,53330676473887),(1687,102266796204086),(1688,990910679572963476),(1689,4685981958661636407358),(1690,972894629849628806),(1691,1026939476592181396),(1692,436896996301938708),(1693,89070710726780),(1694,959368986084155450),(1695,572019279445549097),(1696,2535494342074613157971242221117446),(1697,1876053),(1698,508960090381090833),(1699,990910679573217433),(1700,4169459613798752591917),(1701,4169459609948582846505),(1702,4058752127208774099017),(1703,4058752127208035762198),(1704,67103352950386161659338793),(1705,617050328923709510),(1706,2576170576490284032236265043787782),(1707,990910679707459780),(1708,972895731307806813),(1709,508933148923707400),(1710,202679577162711057),(1711,123157651554400),(1712,819742003801809045),(1713,508960090515644448),(1714,1148550411634393254),(1715,972894630655230105),(1716,1967628966458137380985054450286598),(1717,68726725304412),(1718,14832083066),(1719,990910679573217301),(1720,3837386685927331012616),(1721,4169428079254102941704),(1722,752161617890566214),(1723,68725987065881),(1724,92366560567303),(1725,21103644591356310488466182758950109190),(1726,20771479569277307081933198623699615750),(1727,6571758233337557480155957537341444),(1728,207996898847158477818741964804),(1729,4612172464368527310916),(1730,563009334029361220),(1731,53330676359185),(1732,118782532991115391225872388),(1733,17614238560734473457059873699916021766),(1734,119688268377364150849486914),(1735,1024091),(1736,8389402715),(1737,6789194545576788058167),(1738,9076798001594171441305),(1739,118779396995073917778444292),(1740,17115859162241472142339606384952418310),(1741,119988322720105807885680644),(1742,118780098020886115820675078),(1743,1393944954803470532306562123364968728857985028),(1744,391851654649405465),(1745,1053968771273293926),(1746,3800421132487614578713),(1747,40878142403238241188233617921160921126),(1748,1053968221517553861),(1749,499958389288804420),(1750,14462814860124271362078),(1751,463922444504735766),(1752,20771479616322655426023469252228661254),(1753,11745296521),(1754,8412553061708635938874),(1755,9445602261634254364705),(1756,32644834507279763174400009),(1757,8389484589),(1758,14026997897),(1759,68726725247059),(1760,1153054011731345489),(1761,1008923426868633696),(1762,53332622319625),(1763,9445881521099398504607),(1764,9408965510005838848215),(1765,508966138500227081),(1766,1108018015256764582),(1767,132504104542374),(1768,468430992672432175),(1769,9408852906269715611846),(1770,252563344060155608334577418256),(1771,65288746528717261757423752),(1772,96768365756455),(1773,9445881521098727104687),(1774,2150185509078721673959301611405318),(1775,69825498669136),(1776,968391031162069145),(1777,69825498669088),(1778,486445941139071012),(1779,3984965149813551734804),(1780,8389484645),(1781,68726725189652),(1782,105015307264163),(1783,999917328065290387),(1784,4685981958111478079561),(1785,6308945927),(1786,8523849825),(1787,101166412513425),(1788,97867676278827),(1789,1040432681274597526),(1790,9076883580983415718054),(1791,9445881518899301408958),(1792,117658147291287),(1793,3578997148809330630676),(1794,139649990541438),(1795,7951019038277249810684646955024390),(1796,8117540287063797284998),(1797,16783227644741282626526855608829870089),(1798,7822284272946888998961),(1799,170159794863455340866845523977397321875500),(1800,77077839386373590229467290),(1801,1466422),(1802,69827377897573),(1803,572025879736934462),(1804,572024229798092847),(1805,26856508849350358733164690882211391538423008739368),(1806,69827377897517),(1807,1040432131183288470),(1808,117110337847443),(1809,9408668240540568248489),(1810,68725986951193),(1811,1107986675685277831),(1812,563012082338439193),(1813,68727664902229),(1814,36876296268389996135145517),(1815,486444290798067748),(1816,9445881518900173562039),(1817,633902377953663209423529967776),(1818,20771013044145257318815120054573842438),(1819,941353489002733713),(1820,9076626847213796245663),(1821,101166412513432),(1822,35737148063761),(1823,7121204404911619604625),(1824,64079820519919006331166744),(1825,15368970365),(1826,436899746289295377),(1827,8744815141316914987162),(1828,828762948092846232),(1829,69520023853911953403691110),(1830,77682376281323830402015401),(1831,454916894383218713),(1832,11601829022553397138865534830754717588582700474374),(1833,46733606461462),(1834,77379554463064067738435732),(1835,57430765657770610398552216),(1836,4169459613248057319446),(1837,486445391383437348),(1838,1144042962843959422),(1839,74357571995958167096451285),(1840,4381530368342878032642343640907921),(1841,3800421132487614603289),(1842,1026939476592181401),(1843,4169428084751191294020),(1844,16175161573),(1845,139651131097188),(1846,1143983582974156845),(1847,1144003376062832766),(1848,4685981958661636603942),(1849,1112518866104737967),(1850,1085497816955330684),(1851,4685936917165052977193),(1852,9261238419632245866620),(1853,14228095076),(1854,74356059205296692592320662),(1855,1085497817693896828),(1856,8523409191279265128601),(1857,328785314934104086),(1858,68726725288013),(1859,68726255525965),(1860,212949262803023434589264822288),(1861,563017030409355309),(1862,13540261456164526620678),(1863,184665178586136593),(1864,2576168110887181895000464695066690),(1865,9408924974309583626430),(1866,486444290798067732),(1867,77380661380310577234706608),(1868,1130529965207117974),(1869,1153054011731583152),(1870,128658230165717),(1871,4161200135),(1872,3837359656632314044433),(1873,57430765657765662059315344),(1874,283744370790965268),(1875,127005875396777),(1876,30239120105491),(1877,463904850170945558),(1878,35738087776304),(1879,563005484933226569),(1880,8389492833),(1881,15369183381),(1882,10404346509174138716187),(1883,5152044032257279179542126351687710),(1884,563005485268770889),(1885,123616244075262640916799494),(1886,15301746793),(1887,1148547113099509926),(1888,3837386664484639416328),(1889,3726467505962992566307),(1890,12282175636),(1891,455617247499204223765121064998),(1892,1148520721598955670),(1893,828760193810210884),(1894,68727664943149),(1895,12961311734125288177965246588746072068),(1896,973047167450103448657668915204),(1897,8389492813),(1898,8389533773),(1899,1080992568798970028),(1900,68727060791373),(1901,1153061708313092311),(1902,16107995241),(1903,1148553160681996466),(1904,77380661420837475383206071),(1905,999917878961954963),(1906,1040432681274646680),(1907,1062978170289602773),(1908,314474553042920175137133707313),(1909,5172633493308538213648956292317342),(1910,1153061699789250623),(1911,828762948092846216),(1912,9408663734191557648528),(1913,631414406587574302241830600838),(1914,9408970009756571443397),(1915,140203907670230),(1916,1153054011731837073),(1917,1053967671761666148),(1918,62126769496111),(1919,4381532844222661455497714086346886),(1920,1053962173263577112),(1921,495452590638030889),(1922,941309501624582152),(1923,941309501624598596),(1924,334873742567327700226755282837327702073493),(1925,75566940483363176556175494),(1926,76775312806084401725513891),(1927,864780199165861952),(1928,139650527117356),(1929,35738288988177),(1930,68727664762965),(1931,129757405282400),(1932,53330676391977),(1933,14361993223),(1934,4685981935568670810153),(1935,959355791273533464),(1936,1582208708279871308746537518120969),(1937,74356870898046587466571838),(1938,69823350890528),(1939,549493036448129074),(1940,7859141735599112912920),(1941,170157302175528129783450955514526300479494),(1942,9371774749642691952724),(1943,3837386685926861209608),(1944,7896044184760928911382),(1945,3837386691973973581859),(1946,35738289020945),(1947,1338772745269375909803418336673796),(1948,117110270664857),(1949,47833453600787),(1950,14462814868921438257198),(1951,123159530176571),(1952,563006585048506409),(1953,12550373420),(1954,3800484190580187258921),(1955,436884902143959057),(1956,954819752160321558),(1957,7969822186296669536391),(1958,55617339782617703566205001),(1959,727947130257991412769911849000),(1960,571991241227903023),(1961,14647093138680357363716),(1962,571991241227771935),(1963,8191327264457341788313),(1964,10256772556582583205911),(1965,14832099453),(1966,382828510462550021),(1967,15302287460),(1968,1026939476726423700),(1969,4058752127208773902383),(1970,490945691871977504),(1971,609131486101802892526836064380),(1972,3726571101399275610120),(1973,3726656680789190975524),(1974,619044377214654560520776073350),(1975,842241304401682473),(1976,3394583752918440534054),(1977,101713147510824),(1978,463922444504834121),(1979,60480119693379),(1980,1085462628153458712),(1981,8412688192240398573716),(1982,55531042127949),(1983,65288783422205408773832849),(1984,828762948562657443),(1985,57177826205703),(1986,3837251556495415623705),(1987,59380608049219),(1988,125351036928044),(1989,1040435979809603753),(1990,102266796236867),(1991,126456387387436),(1992,391847256401567769),(1993,563017030409297997),(1994,824241753258901528),(1995,126450682773548),(1996,4612154448320548937796),(1997,3006759),(1998,1026939476591968404),(1999,83571407233048),(2000,1026939476591968409),(2001,8486475168536243372134),(2002,31133566525269387625439255),(2003,619041354937053045945206636707),(2004,8892362088803448037524),(2005,2535578532576861391642865160437806),(2006,3837377671030823256069),(2007,752157769398411337),(2008,51133398310982),(2009,1416267479403036666797807287573689943197876230),(2010,1080981019430133872),(2011,1035945023156428902),(2012,21103969159436033373218885481657401350),(2013,57179973951495),(2014,1026939476591673491),(2015,92366560895079),(2016,495454789863006278),(2017,490951190235635782),(2018,9261319493223376789691),(2019,1108005918950777010),(2020,1008923425392205920),(2021,2271867584580155762065474714730502),(2022,1108014715043799218),(2023,123315045777652445849600045),(2024,1010196855010560369844457848877),(2025,3726571101399275610137),(2026,8855193795855399624744),(2027,2089281327771814240621441486815236),(2029,118210252169369),(2030,954832946769592365),(2031,819724957948231725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23747eccca911d1 0x3a42720c3671c82 0x315e62487f318ae 0x269c7f0cca91305) (w 0x2b92720ce411fc7 0x21f2572c32b01be 0x1cd41d58073000a 0x3f960058846800b)) (q (w 0x26b474083931f15 0x37c65488631156 0x11bc181832b15ca 0x39c42b439385e6) (w 0x22ac70f8f0d08df 0x2b9406f8ca9135a 0x1cd41d582eb0656 0x3e7c00283930606))) (q (q (w 0x2bf412d85b281bf 0x2bb40a48afe8727 0x39441884ae587ca 0x1df40b38569061a) (w 0x1d0454a8699102e 0x15a630c8bdd0e7e 0x1b9c3718c350615 0xf941d882a10ad2)) (q (w 0x256c30c8f13085a 0x251443088e90696 0x32fa1a5cbdd1952 0x37c7ec45698a62) (w 0x32fe1c9895a986b 0xfb424c8d0b0ddd 0x10a42df8a950ada 0x16243a08cbf0d32)))) (q (q (q (w 0x19942e84699928a 0x32fe3718d5507d6 0x205465f86990e7d 0x1e4c035878f0ff2) (w 0xec41d9829d0306 0x2f7474f842d1e6a 0x273234ccca9128a 0xecc0c881831ea2)) (q (w 0x2f765ee8e9f0762 0x256a34cc42d0d32 0x1a6430b8cbf9952 0x394630b895a8d33) (w 0x37c1a586990009 0x269a06fcc351c82 0x37e06f834b9952 0x363c33081831469))) (q (q (w 0x1cb46f483b319be 0x39044c48f130e1a 0x260c496884912be 0x29a44c1469981be) (w 0x7c2740c989186b 0x386470d8b2305ca 0x39367268a1a9c37 0x261470d835311f1)) (q (w 0x23744a784071c9a 0x1cfc342897f113e 0x193c29a87e50f62 0x1cb45a986470cc2) (w 0x261c386892d12be 0x2f7446e8471196a 0x227c39a83ab066e 0x262474088bf196a))))) (q (q (q (q (w 0x94c72d44719306 0x1a642384bdd84a2 0x37c43e8e41000a 0x174206fcbbd000b) (w 0x15a467385d51b3e 0x1a660fb81ca88e3 0x32d604183931c15 0x367e17282371519)) (q (w 0x14cc0a580a30265 0x1e4c3cf878900ba 0x532051c78d0f0e 0x4ce2a287bf1d6a) (w 0x394c58b8f5d0145 0x20c3c9879f0266 0x25dc1b483b7021a 0xecc1b58c7f1952))) (q (q (w 0xfc2051c18d017e 0x2934763801b196a 0xc6c4d6899503c2 0x3dcc4e68f8b150a) (w 0x1e7c09980a31156 0x23a460d87930f9a 0xd9c1b583690106 0x4344bb80cf06b2)) (q (w 0x394c1d983b718fe 0x10b40c680bf1952 0x4ce67385d48147 0x1e1e624870d12ed) (w 0x28e19e82ed0145 0x28c1b08ca91209 0xaec41b87bc8147 0x28c58042bb939a)))) (q (q (q (w 0x1e263888f148147 0x29fa3cfc5431db1 0x198439947bd8eb2 0xeda526c543106f) (w 0x1ef44a04c4984e6 0x1ef649a89491262 0x1cca0e0c1c1061d 0x104c2434cb58cce)) (q (w 0x18c13f86c50d82 0x104e3208d2480c7 0x32d2362cb510e9d 0x213451a4e0b8a86) (w 0x1c443774e1b9262 0x1dc4685856f0382 0x1e4c3bc878f0ff2 0x28e62908a388383))) (q (q (w 0x39064b3819b18d5 0x28d2726c0f31509 0x396e6be8c9b9936 0x326e6dd8e351935) (w 0x3a62740cb631151 0x299c4524e998af2 0x3b6663189029d6b 0x396a70dc9631c35)) (q (w 0x3a9272dc7110e1e 0x1a943ab4ea582b6 0x5d429085829e1b 0x3c4e391890482eb) (w 0x3c4c5cc8a7f1329 0x10c473f85da9e2b 0x2fbc6524f5d934e 0x269c1768e691096)))))) (q (q (q (q (q (w 0x379a7aec84b1eba 0x15c42ca8489082e 0x27343fc87e70ca2 0x20c3c9878d146a) (w 0x28c1db810d1852 0xfac26044178336 0x267c7ae84170a6e 0x83c1b283631096)) (q (w 0x22ac7b783b6882f 0x212c4cf819b1096 0x212c4748c5d082e 0xd644258f15120a) (w 0x21440cd8c7e882f 0x390405f841698bb 0x212c4ca8f1518ba 0x105e42589b106b2))) (q (q (w 0xdfa5fcc16517f1 0x66c63e8bf91892 0x3d9a5fcc97710c2 0x2fe4624c8ab1ee6) (w 0xbcc38183031096 0x212c4cf83590146 0x212c4ca8905017e 0xd644258f15082e)) (q (w 0x212c3368f42882f 0x319c4514417882e 0x212c20b890497f3 0x2a141948ce0882f) (w 0x312262ec2eb0e02 0x23a4175870118ce 0x267c53f8b99031a 0x3126425899506b2)))) (q (q (q (w 0x4fe0d7854f027d 0x12c41d580ff18ba 0x212c474899506b2 0xcf41ad8c490b12) (w 0x2e6437041af882e 0x1c8438f8ca5091a 0x232c73a813f1362 0x3fc1db8299054e)) (q (w 0x26c439084b10756 0x31740c6884b1156 0xcf41ad88e906b2 0x2d4503413f9096) (w 0x2a1419480cf0602 0x31dc4554a0785d6 0x23a40d7813f140e 0xd6c4258359132a))) (q (q (w 0x79446a413f882e 0x75410c41af839a 0x447b644178c2a 0x2e66731895a940f) (w 0x212c47480d91ca5 0xc7c6748f729893 0xc0c4258359019e 0x31243818e5305d6)) (q (w 0x17360cb85cc9893 0x281a09fcc49027d 0xa3c3584a07887e 0xd6c474428f8c82) (w 0x31760ec85d29893 0x238263ec5db1149 0x1dfa670c8fd06b6 0x2c323bfc083054e))))) (q (q (q (q (w 0x212c4da4ce9817e 0x2092051c13f0146 0x4fe1758e270652 0xb5411780910dbd) (w 0x191c3318f1685ab 0x394e2ed8b569c83 0x30fa78ac61d12b5 0xe5c18e4c3f9b3a)) (q (w 0x3d760b3856e9b3b 0x170c3978e0f0e59 0x383e3c486e30b7a 0x106c20e83df1f95) (w 0xbac19483009ecf 0x3f6622b84949edf 0x12ae255857f1445 0x28e0c680a30765))) (q (q (w 0x256a511cd651359 0x2bf44ad4fe78c16 0x2fc5054fe9934e 0x4e609c893e9fd7) (w 0x3aaa788cf11120d 0x25f42f04fed81b2 0x14ac25b81329fdf 0x14342b744b78a6e)) (q (w 0x34227f8c4e309ca 0x6e411f4d0989ea 0x396c227826304ce 0x36ec32e87330e5a) (w 0x325421b87b6847f 0x99e3a589f684c7 0x10de3ef87111b19 0xf3c4918e671279)))) (q (q (q (w 0x198c4c1444f87a2 0xbb437e4d8d9312 0x6b2733c7231cb7 0x38047084ff3812a) (w 0x3fd60ff8d649c23 0x42a2eccda90bb1 0x13d45d542298452 0x3fde32a89829757)) (q (w 0x3b4a5d1c2f71745 0x3644ca4ff99b62 0x3ff61ac8b009ff7 0x27e27ffc72314fe) (w 0x66c1db82ad0f6e 0xffc3058d4ea003 0x101c0f08d65130a 0x342c40b830f0d36))) (q (q (w 0x5c3c7877d0efe 0x42c156829d06ca 0x1cd41db83b3020e 0x261c496884912be) (w 0x634051897f01b2 0x262445f8fff1b76 0x205e051898111ba 0x205c47c835b1601)) (q (w 0x8fa40bc0a311ba 0x26dc1b18cd30f66 0x383455f8ae9030e 0x23748008817047f) (w 0x24b4424895f0756 0x205e0518989117e 0x334e1ab87231dc1 0x9266838249127d))))))) (q (q (q (q (q (q (w 0x96c1ff88d51a25 0x316c396877f0cce 0x5c12488f90e26 0x26140f081070216) (w 0x3e2c18e80cf1c02 0xa741d98359063e 0x21244af83b7055a 0xbac1948e23125a)) (q (w 0x36ec38180ff1a2a 0x63405188bf12fe 0x28c4c483ab19a6 0x15fc20981388493) (w 0x1d443a78ba3063a 0xbac3818723072e 0x261c32389e48273 0x23e4389872d0cba))) (q (q (w 0x388c779806f0272 0x22fc1758329027e 0x205c38180a31312 0x4fe33a86e08273) (w 0x1c0c39186c5127d 0x47e62d811e8d8b 0x380436288f90e26 0xd6413982ad063e)) (q (w 0x257c07f89f9192a 0x28c45f892d1092 0x384447c46c58e06 0x1c2c389831f0e9e) (w 0x19744db872d06b2 0x1b144c08249130e 0x3fc17583291a2a 0x4e440b8703117e)))) (q (q (q (w 0x261a09cc0a31312 0x40044c08759047e 0x24b4424895f0756 0x282211fc0a3117e) (w 0xeac3ac89871c1a 0x2b6c41e42498146 0xca438183971746 0x191c2ed8d8c8d8b)) (q (w 0x1b1447c87130e5a 0x3d22362c0a31312 0x199c40048179ad2 0x316c396872f0f1e) (w 0x261406788170e26 0x27e41ac8f8b063e 0x25fc1db82ad053a 0xbac19486c51b76))) (q (q (w 0x1c0c12489810336 0x262409c823f11ba 0x257c424892d117e 0x1c0473341398146) (w 0x16c40b58ff2847f 0x15e42528a4b1756 0xa5403e424989ea 0x29fc3a689db02ee)) (q (w 0x8fc1248e5f0e3e 0x1294525870116c2 0x3fc11fc4f50af2 0x2dc0e042498756) (w 0x13841e88467002e 0x36427181070216 0x1c4461e85491c36 0x1cb439986e70dca))))) (q (q (q (q (w 0x199c6c787668383 0x1cd40e086470cc6 0xd8c1b28dbb0b12 0x7120e0ce3d0766) (w 0x96c1298cb91bb2 0x1ba4397872d0a92 0x5c01c86ed0dca 0x5a4752810b09c2)) (q (w 0xa741d9837f02ca 0x237c1db8299055a 0x1cd40e0882b11b2 0xa741d841c19b76) (w 0x15bc27046c586c6 0x13823b3c6e50e22 0x3f3c400c49f0a0a 0x1fe43b3872f0e5a))) (q (q (w 0x36440bc7930efa 0x7060c681c0936f 0x3b9a4edc35b0765 0x3f3c47185031cd2) (w 0x1cb43be86470cc6 0xedc156829d18b6 0x276c469882b11b2 0x7060e0818d0e26)) (q (w 0x20c1b183651399 0x279608583b70766 0x2e8e16f835b1649 0x230406c818d13c9) (w 0x70441388bb115e 0x26dc4c941c18d6e 0xd9442e894112e6 0xedc1d982af055a)))) (q (q (q (w 0x2ba447349b78d8a 0x162439a818d136e 0x1cb46c78db0936f 0xd943c987f90ece) (w 0x22d441383b70766 0x17340c68efd1176 0x22bc46488c101b2 0x162439a81c1136e)) (q (w 0x13920e0c1390492 0x92640b846708d2 0x7b427184a10ee1 0x7846b289ad07fe) (w 0x1dfc685830f080e 0x5c1b287790f1e 0xecc4d882ad053a 0x2ba41db810b020e))) (q (q (w 0x364430894512ee 0x3fc11f818d132a 0x23a446581390756 0x7b451141c18382) (w 0x23d4800423f83c2 0x1bba3bfc8fd11de 0x399c3bf48178142 0x31fc1d9835b0eff)) (q (w 0x23d60c684a50e02 0x22c454987231791 0x32541ac835b0f6e 0x22ec45a882713f2) (w 0x4e438088f51186 0x65c71e48f58382 0x263406c82489447 0x24c24c6c93510a2)))))) (q (q (q (q (q (w 0x40041e883d31386 0x2eae0cd8c6b18fe 0x26325e4c36518a5 0x2f243628a231756) (w 0x3640cd89e4931b 0x209c45d88c11186 0x98c4fc4bab931a 0x209c45a88bb1186)) (q (w 0x23d4131c98d1756 0x27fa47ac1c10e6a 0xcf41bf8bab82d2 0x314e46c882b0e6a) (w 0x314c4678d2f023d 0x66c46c882b11a6 0x27e464a829d055a 0x23d4457811f91c2))) (q (q (w 0x3c4c72d48f58382 0x1294380835b120a 0x101c11f4c538766 0x342c05b830f0ede) (w 0x42c083878f002e 0x288c1db829d137e 0x26c4430894512ee 0x314c4ca80d915d2)) (q (w 0x232c474899f0336 0x70609c81c111ea 0x6f40db805b04c9 0x1dbc64d8fcf061e) (w 0x1e3c3be8d8f1a16 0x25044b98017016e 0x31fc574810b020e 0x6345e486c51446)))) (q (q (q (w 0x12942bc8a4b019e 0x1a6a0dec75909ea 0x102211fc46b1d1a 0x99638084e71e1a) (w 0x12943808c7f0efd 0x2c040c6835b037a 0x2c220dec1390382 0x6346c783b71ff2)) (q (w 0x173445d88b5104e 0x23245e48efd0c96 0x994279477f8eb2 0x2a4c39185571496) (w 0xd6c3db80cf1162 0xedc4fc89e506b2 0x1da446186b70336 0x209c45a88bb0efe))) (q (q (w 0x1c040e083ab037a 0x26da0dec139094a 0x70439a898d0eb2 0x20045844265837a) (w 0x1d9c396872f0cb6 0x3bf432587930ff2 0x16243ac88c90b9a 0x209c39a82631792)) (q (w 0x99446080d91176 0x239a0dec1c1037a 0x22bc08f87590cda 0x342208fc1c1037a) (w 0x29d2131c7010812 0x56c53c4265819e 0xbac193831c8b9b 0xffc30585ec8ecf))))) (q (q (q (q (w 0x32c27d812a8eff 0x9bc12989cc8f6f 0x1cb41a081570762 0x198c4e741578e26) (w 0x9be0b580f884a7 0x1cbc39987131b69 0x37a46dd88c49003 0x23d60ea84229177)) (q (w 0x2ae24c6c2a71fa9 0x27960ea89b78cc6 0x3bd437e49f98c32 0x2f5253cc4d31dbe) (w 0x7544494a9386b6 0x3d2a584c9191166 0x3ecc3964c538066 0x334e386887b1b1e))) (q (q (w 0x432683c2eb1c99 0x1fe45084d09816e 0x28d43c9837f07a2 0x1b9438781690116) (w 0x35dc2cb8c6b088e 0x2cfc6c787330e5e 0x2d4c64a827318fe 0x2a8a508c19b0a82)) (q (w 0x7e415f4aa38e06 0x31ae30d8cfc857f 0x1cf43a182731aa9 0x105e155841699fb) (w 0x344e218843d0d01 0xdcc1a082790e7d 0x9161228b5084f3 0x35f25a8c0bf1a71)))) (q (q (q (w 0x363c1d883b30306 0x35963438fc09aab 0xdd41a181630e81 0xd040f08df89ad3) (w 0x33226bbc2df0616 0x1cb4397844d1f86 0x36763818d9c9b1b 0x3ba26dacf9f10f9)) (q (w 0x1cfc1d881b30d76 0xd846ecc70d1696 0x38063e687ea9bf3 0x3836387864f0e55) (w 0x28d2708c65d0e65 0x2c2271ec2b70546 0x1c947e24b0986a6 0x353c77684e49c9b))) (q (q (w 0x3e1272dc0d91b42 0x3045e24e5f8c1e 0xb7c6578ece978b 0x139e27384069ccf) (w 0x1bba746c5571b5d 0xa343224ee18e26 0x19ec33988969dcf 0x332e38c8cca9dd3)) (q (w 0x8722c6c3710b19 0x3bd60228eed856e 0x3c3634681e90bdd 0x441eb83db0999) (w 0x348221fc43f0026 0x1ce2087c10f0152 0x363c76a8a351afa 0xd946aa47398c96)))))))) (q (q (q (q (q (q (q (w 0x348677e8ed50e72 0x2e32710c2f11c41 0x99e3ae88f704ce 0xc3c185816501c1) (w 0x32e46ee8f9881c3 0xf2a5c6c4a1093e 0xfc20e4f138fb6 0x28d43c784770ede)) (q (w 0x1504708403f9d42 0x12b407484ee9d43 0xa8c15b87929e97 0x7340e989d89f0b) (w 0x3ece37f8ede9f3f 0xc3c13f80db007d 0x1bac2e285c3138a 0x1dfc5a685ef0ac2))) (q (q (w 0x188c0f583ff0e2a 0x1c5633185d6807f 0x3f0620281eb1d11 0x396e30583ff1cb5) (w 0x138426f80d300f5 0x195430985d080f7 0x10fc35086d88c27 0xa642948e551a3a)) (q (w 0xec4397875902fe 0x376432389af0766 0x1c4c065893d0e5a 0x316c1af888509f6) (w 0x31643968661146a 0x25bc49e88590e26 0x240221fc9a31bd2 0x363c21f8d1d86a6)))) (q (q (q (w 0x347221fc9ab10f6 0x347272ac72f0e26 0x319c21f899b167e 0x28d40b0814e9f87) (w 0xecc4b2827300ba 0x1f943c5887b076e 0x284c39986e30cc2 0x21647e189850a8e)) (q (w 0x93c30c896f127a 0x3f0e4d18d8f1bd2 0x1b0268ecc631a39 0x10fc51a865504fe) (w 0x21641d88e550a92 0x37a430c896f127a 0x26140ca899b1b1e 0x268c0c881831a3a))) (q (q (w 0xad421f4e559f86 0x266c68e89851caa 0x231a21fcfc3032a 0x268c30c843f13ca) (w 0x1cbc7e8872c887f 0x12a47f783da9a3b 0x2f063cb8bc09cab 0x3f0e390871f1b45)) (q (w 0xd0c1d981410e5d 0x3f16389835b05be 0x14e418080b51759 0x221419582eb135a) (w 0x27727e8c91b0146 0x32c4428a119422 0x26b27eac9ad0602 0x3f527f7c8851422))))) (q (q (q (q (w 0xcac7f74fd585d6 0x246c7e889851faa 0x2b6c15f8a5a9fa3 0xcac3818c031032) (w 0xbac778804f00de 0xdac64d8f8e857f 0x363c0d9844d04e6 0x6345a983b70766)) (q (w 0x24f442c8df91202 0x26b448d89af12de 0x296c4f1888494b7 0x2c5c7cb49e385d6) (w 0x395252dc18d184a 0x229a72ac4a7098a 0x32c44289af14b6 0x392252dc91b13c6))) (q (q (w 0x206452d8f8f8652 0x37a4f1c9e30196 0x278c4c28a5b8146 0x3b124f1c9af1236) (w 0x278c4428f97818a 0xd4c51088c69fab 0x246c49e8df91202 0x3247b789ad114e)) (q (w 0x278c7ea80a3130a 0x36a24f1c91b135e 0x3b7c26784d10a96 0x3b7c6ff8da29fab) (w 0xd643ac8c4d1caa 0x2c5c1d989ab118e 0x32c442818d18ee 0x3f444cd82eb10b6)))) (q (q (q (w 0x246c45389e30e06 0xa4c5c784d29cab 0x6d46d48da30412 0x33c6868dff064a) (w 0xa6415083590eb2 0xedc1d989ab0216 0x63463b8d1b008e 0x13d444289571322)) (q (w 0x24f476f8fd509f6 0x229c43d870312de 0x17843508da89a1b 0xd643ac86770e9e) (w 0x2c5c1d989ab118e 0xcac442818d18ee 0x343437b84a70602 0x266c17588a71caa))) (q (q (w 0x246c4f187031fa2 0xafc5938fb69a1b 0x34341948f6f04c6 0x278c3818fd11336) (w 0x32c0648e4a84c7 0x10fc45383290602 0x246c1758263135a 0x2614631890084c7)) (q (w 0x2c3215fc9ad04c6 0xe5c7ed89911866 0x278c1758547057e 0x261405188850656) (w 0x98e48d89ad04c6 0x268a15fc32719ad 0x231c32386630bb6 0x1c4c13183550e5a)))))) (q (q (q (q (q (w 0xd3c480443f935a 0x98e131843f13c7 0x164a21fc53b1641 0x8dc0e24185830a) (w 0x26ba11bc5c103c6 0x1c4c3868901070e 0x9c613884049643 0x1c4c1aa8a67118d)) (q (w 0x10161a78901135a 0x3a5a57bc4f515ed 0x169c6d18e930776 0x1d7c2a6854b0b32) (w 0x19bc2ba8da29867 0x23dc13389f70cea 0x99e3af885b077a 0x1d7c2d1857d1e25))) (q (q (w 0xf2c36985b693ef 0x27dc3a986a91086 0x216c619884384ce 0x1b344b44c338ebe) (w 0x16d42d88753078e 0x19bc6d149698ebe 0x15f43ed896d0cea 0x216c13389690aea)) (q (w 0x132c552897884cf 0x3e8c064881904ce 0x191c39848199866 0xf2a4b6c54712d3) (w 0x16e424888f7173e 0x1f6c71949798ebe 0x25b44bc857d16ca 0x1d7c42d826711b6)))) (q (q (q (w 0x236e50683ca84cf 0x261413385a90ebe 0x1c4c20289a31032 0x16a64d6834f1202) (w 0x16a41dd89690dc1 0x99c2d385470ebe 0x10144d18819130a 0xd3c48087131336)) (q (w 0x3f0c6e445a9935a 0xeec7c88b8f1322 0x16642d4875306b2 0x99c3af826311ca) (w 0x10144d18819130a 0xd3c48087131336 0x26141338843135a 0x26b4389885b1032))) (q (q (w 0x268c3af834f1202 0x315a133c99b080a 0x14d45928caf1b76 0x1c4c16f8b530a92) (w 0x24f413389af06e2 0xd3c480826311ca 0x1adc1aa88c7135a 0x24044d68713167a)) (q (w 0x2cfc4804267869e 0x2d4a202c9ad069e 0x9e411c87dd0a92 0x1594389873f151a) (w 0xb7c35b893d1696 0x26b41aa88c706e2 0x98c472834f1202 0x1d2c24886de8b53))))) (q (q (q (q (w 0x15f43ed83cb11ee 0x266c3af81a912f2 0x216c1338885080a 0x23dc4b4894a9033) (w 0x6a438983cb10b6 0x1d4a421c5470ebe 0x2e824a5c599141a 0x3a2c4d1894b13ee)) (q (w 0x26142a388430776 0x16a44d7881909f6 0x1c4c1aa88c710b6 0x6a41a78901135a) (w 0x266c3af8267110a 0x15e44bc45a9880a 0x8e409887fe9033 0x9e41a18b4b0e7e))) (q (q (w 0xdc43898a8d1ad2 0x264427c8819135e 0x10144cd81a90b52 0x216c35b8267110a) (w 0x239416f8355118e 0xd3c48089ad04c6 0xd3c4e7890084cf 0x26b413389ab0cba)) (q (w 0x29fa133c355118e 0x1c3459089af0eba 0x35bc64e45a98e16 0x28d429484a509ea) (w 0x3b546c7872f130a 0x32bc5db8c630c96 0x22144b7893d10b2 0x239419988a7066a)))) (q (q (q (w 0x1ffe2d4826704c6 0x206606a8181020d 0x365a3ffc7ff13c5 0x100c5ff87d303ce) (w 0x1bb42508ece8807 0x42401d840309c6 0x36464e881915aa 0x210e0c58e8e8807)) (q (w 0x2f44218e6713c5 0x264406c8403016e 0x25bc49e88590ffe 0xccc4538335110a) (w 0x100e133826311ca 0x41c752815d1379 0x3a643a847ff81aa 0x252e380875d0af2))) (q (q (w 0x363c39786331f55 0x30c40f38a8d0e7e 0xccc453893d05be 0x100c133826311ca) (w 0x3d9a2d4c9010b52 0x252c47b807f1f82 0xc3418580cf01a2 0x11c4c28caf176e)) (q (w 0x10244ab8a0f15ee 0x216c42c85a9135e 0x229c19a888512de 0x1d7c13385890666) (w 0xb7c26b84031356 0x16a613188e51202 0x11c4c280bf0211 0x10244ab80cf15ee))))))) (q (q (q (q (q (q (w 0xd641b889af1296 0xcd444289010b52 0x98c4728333114e 0x100c4d5875f04ce) (w 0x191c5c84403869e 0x3fc242dc5290b53 0x252e3c98bff0ff2 0x264406c8843114d)) (q (w 0xccc19a88850806 0x255e13188e504ce 0x42405b80bd1ccd 0xdbc4ab894b008e) (w 0x24f442c8f9106da 0x162419988a712de 0x2214201899101b2 0x98c4728267066a))) (q (q (w 0x2a244f1436d93c6 0x100c4c880d906da 0x23941338335110a 0x4bc053426784c6) (w 0x99e13389ac814f 0x99e13384051335 0x3c721b6c719146d 0xaac56c440386ee)) (q (w 0x252e32e8bc2880b 0x255e388852d0e55 0x26b24b4c2f11485 0x98c47289011f8a) (w 0x1cca480c2671236 0xd4c0de496d8a72 0x6341d98367135e 0xbb44728a6d110a)))) (q (q (q (w 0x99c48d82631202 0x158c48041bd841e 0x221419b8bad016a 0x6f44c280a30a8e) (w 0x35020dec2671236 0x216433388858d8a 0x98c472896f127a 0x229c4808353118e)) (q (w 0x25e6133891b037a 0x25e439985491109 0x24f442c8353118e 0x98c48088e512de) (w 0x99c48d81bd114e 0x12644e441bd935a 0x129427b84ce84c7 0x61629d818484cf))) (q (q (w 0x1ccc29e87f31959 0x21664ab864b0366 0x892453c0810839 0xa5435a48c78072) (w 0x24067cd869c91cb 0x246e555832b1041 0x24f658b83531009 0x2094006800b031a)) (q (w 0x34005881d0652 0x2aac193891b1556 0x1d403680771062 0x296c41e491b905a) (w 0x314a4b7c00d0016 0x3f924bcc4fb0196 0x264600689859602 0x264407f897901bd))))) (q (q (q (q (w 0x37c485885281bf 0xe0418b881d10c6 0x1c24427891b06b2 0x3b24433800d0016) (w 0x1d403680771062 0x37e4168033006a 0xe0440e83591321 0x3400582f3064a)) (q (w 0xd468b8033006a 0xd468b43178066 0x37c18b490b8066 0x1dc03a806d1062) (w 0x242c41640df905a 0x384c7fe8324862f 0x3401983171fca 0x389a18bc82d006a))) (q (q (w 0x20d44168e13064e 0xc9c4164317862e 0xeec2e3872c9217 0x1c0c4338719077e) (w 0xd418d835901be 0x242c18b882d0066 0x300442f45c790c6 0x1c6438381bd0b8e)) (q (w 0x37c18b870310ce 0xd4485831b06b2 0x26122e3c82d0066 0x2c40e83610656) (w 0xe9c5558867001a 0xc5c38180750b8e 0x20b403b80df067a 0x32c19b8c5281bf)))) (q (q (q (w 0xe9e32a86be862f 0xd3c4788b3f10c5 0x2c429800d0016 0x8c2e845c7801a) (w 0x9c410d482d953a 0x9c60238423156a 0x218a485c0471749 0x20747f288531422)) (q (w 0x246e2e3800d0016 0x4824bcc70109e5 0x1b401880330362 0x20c24c2c0cb00ea) (w 0x2c5c1ad880506a6 0x1b4006800b0766 0x264606f807700ea 0x261419b8825032a))) (q (q (w 0x2c429881d1236 0x213a4c2c5c7001a 0xcc24b849912f2 0x26444124979806e) (w 0x12ec05a8121066e 0x654513855712f2 0xcc40e80730362 0x246c03a806d0062)) (q (w 0x261441e88530a76 0x6c62e3800d0016 0x332444289d71049 0x2bfc39983e507be) (w 0x151c22e870f016a 0x318c6908a131416 0x1e2441d8845004e 0x28c41088631082)))))) (q (q (q (q (q (w 0x318c43145c781be 0x20d4420c34f11e2 0x171e006800b0b8e 0x210248dc34f1061) (w 0x210641a800d0016 0x13ac2bc896f10cd 0x2104051882109f2 0xcc25885c7109e)) (q (w 0x218a2e3c1b1006e 0x155c06f8d010e1a 0x219c01b803309d6 0x13d42528b610e02) (w 0x1dc03a85c7148a 0x246a420c1b100da 0x210441a891b86da 0x13ac380855710ce))) (q (q (w 0xcc25284f516c2 0x29140d880df006e 0x1b403b80750b8e 0x37c48d8866806f) (w 0x2106036807700ea 0x1ede0d483350f6d 0x217c4218dcf1049 0x20a46578ecd0492)) (q (w 0x9ec1a7835511e2 0x26f437686e5061e 0x2c420873509c2 0x162401a883b004e) (w 0x29143db8fe501b2 0x1b403b80750b8e 0x37c00680310362 0x28ca01ac037109e)))) (q (q (q (w 0x363c397856f0a92 0x2a243898caf1b76 0xd3c1aa88f11052 0x20ec422800d0016) (w 0x3642c4803501be 0x291441a87b71fca 0x1b403b80750b8e 0x37c00680310362)) (q (w 0xd64318037109e 0x288c1d983670491 0x2f24414818d0d8a 0x2e8c418886306a6) (w 0x162441d802701b2 0x1b403b80750362 0x37c01a8037109e 0x48c0bf893c804f))) (q (q (w 0x209401a80310066 0x340d884fb062e 0x9c41080cb0016 0x1dc03a85c7148a) (w 0x276c478403780da 0x32c091817f006e 0xd4013882109f6 0xcc00585c7148a)) (q (w 0x1d40368031001a 0x2e0d880df00ee 0x2722006c0cb09a9 0x178c20440278a72) (w 0xce2f186b48063 0x6f201ac5e30815 0x1a940de40378be2 0x1d62f981bc80db))))) (q (q (q (q (w 0x6f203bc5f90379 0x17dc0de40df8bea 0x9262fd81bc8363 0x1ac2106c5e30419) (w 0x178c104427b8bc6 0x82e2f1820a8413 0x6f218bc7070379 0x1bfc0de44098e0a)) (q (w 0x7fe0ff81bc8817 0x6f22e3c69f0379 0x1abc0de45f18d56 0x17d635381bc8be7) (w 0x6f2101c2030379 0x8140de41fb83f6 0x17de5a081bc840b 0x6f22fcc5e3141d))) (q (q (w 0x33640de45fb976a 0x1a964b081bc8d3f 0x6f2353cdc70379 0x37340de46ab94e2) (w 0xa262f182888d5f 0x6f2358cddb0379 0x2b1c0de46b59bfa 0x1c1677b81bc8dff)) (q (w 0x6f2383cebf0379 0x272c0de47b796fa 0x209675381bc9043 0x6f2414cee50379) (w 0xc8c0de48319716 0x20d66fd81bc8647 0x6f241dc8750379 0x3e2c0de48419622)))) (q (q (q (w 0x213e70f81bc908b 0x3e9a42fcaa10379 0x2ab40de48638bc6 0x21d65ec81bc90cf) (w 0x113a478cff50379 0x15540de444f8bc6 0x246e55181bc8aab 0xa3a0decfb30379)) (q (w 0x178c603428f8bc6 0x178e2f188e4927b 0x14e432a8dbf004d 0x1aa41c78752804f) (w 0x14a45a9885691cb 0x13d46e988111c12 0x258600583d907b6 0x34ca277ca1d09dd))) (q (q (w 0x1a2c72c80cf14ae 0x1b024b7c3ff0c16 0x2e8c40d49798556 0x261638187011072) (w 0x20e440d80d9020d 0x6347858b670e02 0x10e421d8bcf0d06 0x2d440883db085e)) (q (w 0x211c051883d05fa 0x261442349918016 0x200c02389cc930b 0x35c0418c9b0e72) (w 0x41c08683b304e6 0x2d40c68a091b1e 0x6cc294844d116e 0x1fec3e383cd16a6))))))))) (q (q (q (q (q (q (q (q (w 0x1f1e00580a3107a 0x20f44b08a1110a5 0x215c3e3881b0146 0x202c1a9811e8f8f) (w 0x364543830f03d6 0x3db4380840b1036 0x14a4341885708ba 0x20e4051883d116e)) (q (w 0x10e45e783db16ce 0x2044005843b085e 0x1a0e2948a6488bb 0x28c41e88b708ba) (w 0xc7a22ec00b0f8e 0x26141ad883905fe 0xd6406782fd1322 0x2d40c683b3020e))) (q (q (w 0x1f1c40880ff08ba 0x1834093445d90ae 0x1f1e0158a9a824f 0x422405cff7130d) (w 0x20e664e80471782 0x38ba429c4011901 0x2c03e496183aa 0xe0e005838280fb)) (q (w 0xb023edc00b0fb5 0x2c47b42c18016 0x2446005891091ef 0x249a049c00b0125) (w 0x2c4a149278016 0x10be005842e9287 0x10ea1edc00b07b5 0x2c21c443b8016)))) (q (q (q (w 0xf5e00583d68873 0x24ea17dc00b05f5 0x2c09b493b8016 0x26160058c70826f) (w 0xb124c8c00b1a69 0x2c35242c58016 0x25c600589708d4b 0x27aa4cdc00b1c11)) (q (w 0x2c78549a38016 0x26b60058ade9357 0x3bfa410c00b1041 0x2c0cf49af8016) (w 0x272e0058ef2833f 0x22da191c00b0645 0x2c2c648b78016 0x129420486fc8017))) (q (q (w 0x275e127867c8b1b 0x90e17c82430d31 0x2ce217cc34f1205 0x32c13346998086) (w 0x276e069810884cf 0x1f24f1c0d91511 0xcc442049eb81d6 0xffc6ba896e93ef)) (q (w 0xc6a505c68b0c0a 0xf044d18a0f81d6 0x249c1e543c18672 0xd7c0c183b2943b) (w 0x28ce3818e309447 0x378203bc40700ed 0xbd437e4a378062 0x4240c58b2e9487))))) (q (q (q (q (w 0x13c0944a45821a 0x29c60ff822694af 0x78453fc5e70361 0x346418883fd0d0a) (w 0x2a6e06c83671b42 0x2a860fc8df71de1 0x228a551c06d0e99 0x13dc0464aa59442)) (q (w 0x2ab61fe82489557 0x2b1e5f781bd1b51 0x3a2a56fcfc90601 0x3ac0294af78a8e) (w 0x102c036874e9623 0x2ce613f869a9643 0x26025a0c257068d 0xc044cf80cb1426))) (q (q (w 0x23f25b0c2eb0656 0x267c5b08713069e 0x104c21e8eea96c3 0x3d0478b44139a4a) (w 0x228a5b2c8c3133e 0x1b403e8b6513da 0x1da436586d10d52 0x24fc0ba87510eae)) (q (w 0x36747ed80eb0826 0x23f4381839714f6 0x267c385871300e6 0x1ce5b082eb0656) (w 0x3904039872d133d 0x29b2039c8c3133e 0x152465a417585da 0x24d442888850827)))) (q (q (q (w 0x228c461899f12ce 0x357a039c07311c2 0x1ce0398917066a 0x23943a9819f11b5) (w 0x22160d28f7e8da3 0x357a46dc2df1dc1 0x254a039c073066e 0x26042a380b515d6)) (q (w 0x254e4cf80730196 0x1cc4a98eb31331 0x254e30889e480e7 0x24bc01185471ea5) (w 0x17442e987331daa 0x24be308872d0dc6 0x2bae1a789cf11f9 0x1cc440866d122e))) (q (q (w 0x26744cf88c30cba 0x2d96342824896c3 0x7fc4228df7124d 0xfbc700848696fb) (w 0x2bac4cf4b8b8886 0x1d4c018806c95d7 0xccc1804b9f89d2 0x373a5d2c2ef1743)) (q (w 0x39044614bb583f6 0xc72575caeb133e 0x1043bc4bc18412 0x37625eccc27043a) (w 0x29a44614bef86ce 0x7e408f4bff933e 0x230c7e48a211146 0x1cc44080a31302)))))) (q (q (q (q (q (w 0x301e4cf8aeb122e 0x30ce4518f6f023d 0x1cc4408a211185 0x301c6198aeb122e) (w 0x22045758917133e 0x390c4cc4c0780e6 0x301c4d08a691867 0x267a603c8c3133e)) (q (w 0xca471d4c538366 0x245c4cf811f18af 0x301c039888115d6 0xcc77c4c71841e) (w 0xa241fa849300e2 0x1d9462986470bba 0x2d847348c711342 0x2bac48b80a31302))) (q (q (w 0x3672144c0731102 0x47c47e82eb0652 0x29a439689a10e26 0x83c14489990cc6) (w 0x245c03988811186 0x2a94603899f15d6 0x220457589171186 0x2ffc619428980e6)) (q (w 0xca418e4765933e 0x102c08f839716c3 0x267c10787651342 0x245c1768289180e) (w 0x2a94039888115d6 0x245c03988811186 0x1ce575835715d6 0x1ca144cce11601)))) (q (q (q (w 0x3ff456d476586a6 0xca43818adf1187 0x26043b2828905d6 0xd4c31742898146) (w 0xa2614489a100e6 0x26041448dc31101 0xcdc47e899f18c6 0xa263b282891102)) (q (w 0xd040f08231052d 0x1ca118c2df0616 0x18be48b829786aa 0xb2c4f642898512) (w 0x2952165c2eb1de2 0x4560cf81fd022a 0x1d9679f876511f9 0x259c49a88511a41))) (q (q (w 0x27d44704851933e 0x2fe23b2c76510a2 0xa243b28881031a 0x13dc7b0462f8c5e) (w 0x26744fd80728ecb 0xdc46bb462f8c5e 0x288c5d9872c90a3 0xd4c47e871318b2)) (q (w 0x228c0398d8f10f6 0x18bc4cc8de90512 0x1ce14b8917133e 0x165a144c37110e9) (w 0x156214bc4770a7a 0x18be2cb85930116 0x21d6233846b0bd1 0x228e26f88818dd2))))) (q (q (q (q (w 0x25ea470c3e50831 0x11c20e48fd8f0e 0x443fd49178c46 0x117c4f049358026) (w 0x1d763ae807292cf 0x1ca27dc4fb00e5 0x1664039475f8ebe 0x1d663ac80728b33)) (q (w 0x1ca2a6c54d00e5 0x1674039448d891a 0x15e62bc80728b3b 0x1ca2bac57500e5) (w 0x15f403945778aee 0x15ee2bd80728afb 0x1ca2cdc59b00e5 0x1694039459f8b3e))) (q (q (w 0x124624880728b4b 0x1ca2d7c5af00e5 0x16b403945a78b4e 0x16862d080728b5b) (w 0x1ca2d5c5ab00e5 0x13d403944f989f2 0x168e2d1807289eb 0x1ca0d4c1a900e5)) (q (w 0x15cc039454b8a96 0x68e0d180728ae7 0x1ca0d0c1a100e5 0x69c03941ab8356) (w 0x16ee2dd8072834f 0x1ca2d8c5b100e5 0x16dc03945b58b6a 0x1ce2dc80728b6f)))) (q (q (q (w 0x160a2a7c5890a9d 0x16242c245838b12 0x124e2c484928b0b 0x14022dcc5890ed1) (w 0x16242a845018b12 0x13f62c484fc8aa3 0x23922c4c5890ec1 0xce444247618eb6)) (q (w 0x22163108ef48ed3 0x452472c6091e19 0x10c42ec41158672 0x26060168f368bb3) (w 0x242a11bc1d1046d 0x56c7aa490b8c1e 0x47e107811e9333 0x18a13cc71904f1))) (q (q (w 0xdc47a7406384e6 0x24be32a892e933b 0x1f43ed85f50dbd 0x26862bc8b96933f) (w 0x119c232861711c1 0x11a4440897491c3 0x27864b188818c16 0x228e23484671145)) (q (w 0x2a96380857919d5 0x2562da80950b61 0x1fec49a82ef0379 0x1334064854d0a96) (w 0x18744a641bd89a2 0x25cc32a8c1d15bf 0x6f2575c96b12ee 0x274c35f41bd87ba))))))) (q (q (q (q (q (q (w 0x274e56f846b08ca 0x23f256fc97315d6 0x228a440c8810bee 0x101c4404aeb8c2e) (w 0x2b7c27a8963129a 0x125c0de897a9767 0x119426f87870832 0x185c0dec46908ce)) (q (w 0x15342d84bf99766 0x33ac47e4bff891a 0x10241fc854b126a 0x19c0328bf91c36) (w 0x109c212842100d2 0x25ac5d98adf17fe 0x16f443a4065929a 0x25ac03280678bfe))) (q (q (w 0x32c3798d3680cb 0x1086311894c80d3 0x129c2a582ff099d 0x102c38089e0884b) (w 0x25ec212893519d6 0x2b7c5d98bff0f0e 0x39a456f4425929a 0x7ec115406580ca)) (q (w 0x1064210860b1136 0x133426783dd0236 0x129c2a585b51336 0x25342128065126a) (w 0x119456f8bb317fe 0x182c2f7406588ce 0x38ec3fd81e103f6 0x119c4c880cb0192)))) (q (q (q (w 0x36a45c0422b88d6 0x1e1c4bd85750382 0xccc19b890f10f2 0x39a410780650652) (w 0x139c44089628383 0x704115442189ea 0x245a0e0c0650842 0x17da115c46708ca)) (q (w 0x15e44b184071146 0x226c311878712f6 0x7064a680650382 0x7060e089d312e5) (w 0x25ac2358465074d 0x6f21d3c9770382 0x7044b5894d00ce 0x23c446c406792c6))) (q (q (w 0x13943c380d912f6 0x2534575822b1136 0x19c27d84e710f2 0x25ac234846712c6) (w 0xe9c4b980650382 0x19c2bc88fc80cf 0x185c4a6406580ca 0x1960e0896b00ca)) (q (w 0x1e1c4bd875915bd 0x1294563406580ca 0x11942a0858e80cf 0x1964bb806508d2) (w 0x2ef20dec2eb16f9 0x15f43a941c180ca 0x194470895e8457 0x1964a681c112d6))))) (q (q (q (q (w 0x45e08b810f0601 0x233a0e0cd0710ad 0x2cfc48143a7869e 0x37ac59584c08843) (w 0x28c45944258a8e 0x149437e442790d6 0x147428f44658a46 0x11a639089ac88cf)) (q (w 0x11ae37583070efd 0xc1e37583070bd9 0x1d9a28ec0791775 0x6a42da451f83c2) (w 0x149624685ba8a47 0x2cba1bfc06506fd 0x194599478780ca 0x21d60328db08ff7))) (q (q (w 0x2fb20eec06503b9 0x1943bc487980ca 0x1f7e03287de8ef3 0x1e32440c065178d) (w 0x194035478d80ca 0x1e3e032878e80d7 0x1df23c9c0650f25 0x1943f2477d80ca)) (q (w 0x1fce03287f28fcb 0x1db23bbc0650eed 0x194215476d80ca 0x226e0328bcc8857) (w 0x28d2451c0651991 0x1941bc48d980ca 0x23860328c1a86f3 0x31a23f8c0650fe1)))) (q (q (q (w 0x19467f48f180ca 0x1f0603287c091fb 0x362a487c0651971 0x1943b9493580ca) (w 0x25360328d7c8ee7 0x30124afc0651c0d 0x1946ee496380ca 0x25ce0328d9892d7)) (q (w 0x33722f2c0650bc9 0x19475d497780ca 0x26b60328ce692f7 0x3a224e9c0651a81) (w 0x19479549e180ca 0xf8e03283e2946b 0x38d24e6c0651399 0x1947904ac780ca))) (q (q (w 0x2bae0328d7a95bf 0x4ca595c0651fad 0x1947e5413380ca 0xaee03282ba965f) (w 0x3f3a4ecc06513b1 0x1942384b3380ca 0x12de03284b688e3 0x3e7a5bec0651c1d)) (q (w 0x1946694bb380ca 0x2f1e0328d549777 0x55a39cc0650e71 0x19460c415780ca) (w 0x2fb60328cfc979b 0x38f25fcc0651b19 0x1947c24c0580ca 0x30660328dd4980f)))))) (q (q (q (q (q (w 0xfa5c6c0651719 0x19441c403f80ca 0x216603288589073 0x347260dc0651a41) (w 0x1945224c1d80ca 0x24be032892e948b 0x10da5ecc06517b1 0x1a1403a406580ca)) (q (w 0x30ce3b88778886f 0x139401e84a10ac2 0xffc23f8d7309c6 0x15342a58c0c98a7) (w 0x1b0413f873898d3 0x31c61db815b0cba 0x1f7a5bacb750099 0x326e1f78c818f9a))) (q (q (w 0x2a8a656c7011dbd 0x1f5c3fc4aa38816 0xbac18b86fc8faf 0x4bc05b814c9973) (w 0x15342a58e5c9993 0x335e7348e9c99a7 0x68c4cf4cd98a96 0x16124cfc75f0356)) (q (w 0xcd409245858a42 0x1bc5884cdd8196 0x2eee6f48bba9623 0x261c4968e171bb1) (w 0x113431388a299c3 0x27642e4881699cf 0xb1436f45c98856 0x1c042bc8750902f)))) (q (q (q (w 0x7846a9822499fb 0x249267fc3ff1646 0x1d3467582cf0e42 0x34063a987031222) (w 0x3ab41d9808702ad 0xa6c154878682af 0x242c72f879703a6 0x1ca683c1eb008e)) (q (w 0x198c54e4d0d8922 0x34761b188d89a33 0x195439586e30a15 0x68c0d5807c9a43) (w 0x34d616086dc9a67 0x7ac30680d91409 0x3f141aa89129a83 0x35564e788f89aa7))) (q (q (w 0x354c47c4d5f86a6 0x1c4c5584d5386a6 0x357e6af89889ad3 0x13a26bac4910dc1) (w 0x176c4054d7b8af2 0x354e6a988dc9017 0x288c39c835d178d 0x357c424892d0cb6)) (q (w 0x2e025e3c35311f2 0x3bc44c5800507ee 0x21f4175848d0922 0x5bc0bc85b49afb) (w 0x272c18f807d09fe 0x262c1ac87031c46 0x35f407f8c251602 0xbac1a988f90652))))) (q (q (q (q (w 0x11a44c5416f8922 0xffc4bf856d0e7a 0x37a4313892517f2 0x1e4c46c87f90c4a) (w 0x5bc44f8c5910f6 0x2124496848d0922 0x2f1c4c38d53049e 0x14a46c78a23167e)) (q (w 0x253c305872f089a 0x357c1a988f90e26 0x85468d8d7e82df 0x5fc27c83b710fa) (w 0x262c2bc85b70b62 0xffc4bf856d0e7a 0x189c3148bf90bd6 0x23643fc87c91bd2))) (q (q (w 0x21ec3c9878d165e 0x288c424892d18b2 0x1cbc22685291b1e 0xb3437044698e26) (w 0x2cfc0b78469113e 0x23e4127894f0c16 0x261c6af864706a6 0xb34113416f978e)) (q (w 0x262a234c32903fe 0x1eda3e4c92d1bf2 0x124424689251222 0x2cf42ba857d1a6a) (w 0x191c3e4806d1a02 0xd4c47c87131abe 0x191c405816f1aa6 0x26241aa89131abe)))) (q (q (q (w 0x6c20a8b8a82df 0x87c2eb86c91b96 0x184432c81d50556 0x4bc09889d88f93) (w 0x272e22a84949017 0x260c4c38d691311 0x33c11683129717 0xd641de83bb0252)) (q (w 0x24fc0568a38845b 0x1c0c53d863f051e 0x211470a898b1466 0x2b619482ed130e) (w 0xd641cb8ce11315 0x244c4a9889f015a 0x5bc45f834f1312 0x2e2c47c89871306))) (q (q (w 0xfbc3e5895e815b 0x11ec242801b0dc6 0x87c4f385d708fe 0x19643e484030d92) (w 0xa3e15581d50c22 0x1a741f787cf1029 0x175c23f847b0036 0x1b0410f8cf7100e)) (q (w 0x184432c87c90d92 0xc4e55b82ab03aa 0x306c489428f851e 0x2124496834f1312) (w 0x2e2c47c80ad11ba 0x15644ba40ad930e 0x244a201c5bd171a 0x784556447b869e)))))))) (q (q (q (q (q (q (q (w 0x18fe5918982890b 0x25ac34ec0db09c5 0x1cb46f486e50e22 0x17fc2de86630ba2) (w 0xfa42ea47cb87fe 0x1f2c4c447cf83b2 0x22fc424863f03da 0x18fe4c188dd02de)) (q (w 0x260c0b78fdd117d 0x227c7e9887c927f 0x8fa4a9c3290656 0xd0c1a081630472) (w 0x1fc13e86ed0dca 0x24442f48f4909c6 0xc7447c80cf06b2 0x2c8c0f08d9d0642))) (q (q (w 0xffc2ff85bd1092 0x22fc4a9898b0e06 0x260c05686b702de 0x58e31f893f05d6) (w 0xe343b381e10efd 0x262c38181631226 0x260c2de863f127e 0x155c512857882c7)) (q (w 0xe5c2a08cfc8c7f 0x262c385871311f2 0x198c534872d0e66 0x260c0b788bf1312) (w 0x262a488c16312fe 0x24fe45f8a69023e 0x1ca093c1d5024d 0x13ac492811708aa)))) (q (q (q (w 0x15e45b48ceb13be 0x2b42a7870109f2 0x153e07f80051316 0x255c2e883e11469) (w 0x24b44c486630d8a 0x24962ff85bd1092 0x277c27581170b69 0x153c49284f90af2)) (q (w 0x2374018816f117e 0x144c589831222 0x45e0b1897f01fe 0x45c43e893f1311) (w 0x5bc45f8127113e 0x45e48888dd1306 0x2624331834f1aa9 0x45c489816f117e))) (q (q (w 0x1ca08bc94f1306 0x217a0b1c1a30af6 0xeec11544eb8b8e 0x299c45f422b8fb6) (w 0x27e444f454f9306 0x23e4389854e9223 0x153e4c4816f069e 0xe6416289ed00f9)) (q (w 0x1c4c59086a711f2 0x227c19b872d0e16 0x30d44c5866313f2 0x26240b788bf015a) (w 0x4e2056c1171306 0x21f44888117841e 0x244c61a898b015a 0x22fc4c189890a9e))))) (q (q (q (q (w 0x2a8a056cbbd02de 0x328c2db41398aea 0x1cbc59e85290922 0x2834115416f8e1a) (w 0x1e3c7688a048a9f 0x36ec1b28081047e 0x1b1410e8c8917a6 0x18340f583b717aa)) (q (w 0x2ccc7424911854e 0x24fe63883b0924b 0x300a4a9c60b1a99 0x3314180495f866e) (w 0x257c19b80cb13bf 0x28346a1898a941b 0x28ce27d8d36944b 0x3cf24efcc0313bd))) (q (q (w 0xbbc1804a678fe6 0x30c05d89ac955b 0x7444ec4b698ba2 0x127406184b51717) (w 0x2e3625c84c10936 0x97c0e8880b029d 0xf942a38b5c978f 0x28344c58a251352)) (q (w 0x14cc2a287e4941b 0x7c05d84b913a2 0x175c67886e90b82 0x185c1f285d11bce) (w 0x283650689b48a8b 0x289633286511715 0xbac0ff8e391041 0x2836506895c9043)))) (q (q (q (w 0x9f454a86b9047d 0x2bf4547841902ce 0x3dd45ac8b230bd2 0x1ae61ff85bd07ca) (w 0x2a5626085471369 0x1f84506888b017e 0x109621289b48fc3 0x283444589a9017e)) (q (w 0x3b4c5f547e18fc2 0x25246dd8d8f1666 0x1b1415688650efa 0x222c0c683b71792) (w 0x26d45c5c8eb141a 0x222a651c353119a 0x2332662c35b1602 0x241a5c5c3531716))) (q (q (w 0x28344908cc51946 0xf746ac4ca391d6 0x17fc2de85d10e62 0xcc16a4ce18cc6) (w 0x8bc0fb8e6900a2 0x2ed416983331b9e 0xc346db810683ef 0x26a4670899701b2)) (q (w 0xb7c1aa88cd03ee 0x2d41a789070e26 0x23ac506888b0666 0x3244088bb505a6) (w 0x7de65187e11316 0x33fc06c8db90211 0x2cfc27a895d132e 0x39ac33185ff0b7a)))))) (q (q (q (q (q (w 0xb4c5da81f70992 0xd3c4838355119a 0x3244088333016a 0x23ac506888b1946) (w 0x26ca0fbc7e11316 0xd5446681f7157e 0x7de651834f120e 0x2e941998e050601)) (q (w 0x7de4da8ca303ee 0xd3c4668abf120d 0x198c39942d586aa 0x33145c589068fc3) (w 0x2e2e4da88eb141a 0x2afc59f875f1365 0xd541a788cd120e 0x7dc4da8b8b1242))) (q (q (w 0xd5455f88cc83ef 0x92c31e8b429717 0x72c02880710922 0x32440881f9044a) (w 0xbac1948a0d1ede 0xb4c715898b03ee 0x1d7c4668e6d0e26 0x241c5c589b3167e)) (q (w 0x249c5b589709687 0xd545a14b6b8e12 0x24844da834f1242 0x3247c7845c9687) (w 0x222c051898b1ede 0x7de0fb8b43141a 0x2836397870f0c5d 0x2d0e314862712a5)))) (q (q (q (w 0x13be37d82f109dd 0x1f25c5c0411dd9 0x1dcc10d4ca38132 0x53c05e81050302) (w 0xfac4ec410582a2 0x1cac37185d112ca 0x712662ce0d181e 0x26b40e782e103c6)) (q (w 0x12fc4b241c58ee2 0xc2a170c0c307da 0x70c0f1823d04ee 0x1f7c4ec87b5038a) (w 0x383466286610856 0x42c0c087728387 0x78c5228881016e 0x75432c85d2838b))) (q (q (w 0x214a11ec6090b7a 0x3543bc87870faa 0x12341fb44bf81b2 0x214e3af8a408c13) (w 0x1a24440c7770ff1 0xdb46658b250ada 0x15b616f8caf06e2 0x25960b387771795)) (q (w 0xf2a4d6c2b31a09 0x163a520c75f0352 0xff453f4bcb8112 0x1a1418584df03c2) (w 0x29f43a18a8b0dca 0xd3c4824a7d8abe 0x1c64545c91f14ff 0xc142704cc58e1a))))) (q (q (q (q (w 0x2f2c2c943058dda 0x21c419988689797 0xb0c0cf4ce1947a 0xdc41b38a8a8587) (w 0x138253ecdf514fa 0x1f2545c4a101b6 0x2543a6816d0d5a 0x5b638085790b6a)) (q (w 0x1f2356c4a907b5 0x10620d0c1a70342 0x35ea67fc44b088e 0x340627a84a50e02) (w 0x101c02782951965 0x217c37f88251082 0x2872355c83b0d56 0xcc41128115009e))) (q (q (w 0x13c17586a48dff 0xcc40ff8323044a 0xc8e5058994844b 0x20964d889b512b6) (w 0x25fc3868ec71801 0x262c4c4894f130e 0xc6c2c481e109f6 0x204242fcae71502)) (q (w 0x32ce40d880314de 0x25644aa8bb112b9 0x13f4520885e9a0b 0x2b9c1e4822513ea) (w 0x217e1758331077e 0xf2442f8119045d 0x1fd47ae485f8662 0x1e7c32587f316b2)))) (q (q (q (w 0x26cc4a48f7507fe 0x20946548789132e 0x1e7e1988ae7044a 0x29043cf8cbf12b9) (w 0x217c25884fd0eba 0xcc41df8ae70792 0x2ec44c743c985d6 0x8ba3cfc993132e)) (q (w 0xf0411348259346 0x27ac09243c18662 0x1da60cf83310ed2 0x331442b8a131079) (w 0x7e41d58f970196 0xf040fe83c90ed2 0x3ac088882490bf 0xffc3058cec8223))) (q (q (w 0x33c5408e6e904b 0x7841758331104a 0xf040fe876903f2 0x27ae42f82250792) (w 0x4441988a8112b9 0x1da4175833113d6 0x217c1e483c103fa 0x1d14073881a8223)) (q (w 0x2daa3a2c3311502 0x1da619880ef14ae 0x217c0888745132d 0x67c3b4803503f2) (w 0xbac1e483c103fa 0xe345594035844a 0x44601a82eb1de2 0x39c208ac2c30229))))))) (q (q (q (q (w 0xb0e3028e6f0abe 0xc6c0f082210242 0x268c1dd80eb14b2 0x45408882250662) (w 0xc641618e3e8783 0xf2c0f081f9124e 0x89419883c10dfe 0xb0e08a8111006a)) (q (w 0x28721e0c11103ed 0x256407382d31c7e 0x8941988a6f1966 0xf0408a8111006a) (w 0x1f2161c4d70586 0xc6607583191566 0xb0e0fc80cb0585 0x1bfc4d183bb141d))) (q (q (w 0xc621e4c0350662 0xc661e481fd006a 0x375a161c2c30791 0xf2c751822109fa) (w 0x45401a83311566 0x27b22afc3190792 0xb0c2af89270776 0x2872161c4d70662)) (q (w 0xd4198804f0442 0x2692110c3c9022a 0x34122afc9591646 0x282c4d446ff9646) (w 0x2ef42af86ff12aa 0x157e0f083cb05a6 0x8ba37fc6e30bd5 0xb0c27d855f0776)))) (q (q (w 0xf2401a8111044a 0xc6419882210252 0x3c8c25d42c3822a 0x29da3a2c53b0abf) (w 0x1d123b4c3310442 0x2b9c1ac80ad0062 0xbac51b870909f2 0x48405a8129006a)) (w 0x45418c83310442 0x1ac2250782 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026937271796375576),(4,14942159955973048942596),(5,7969961829219655180343),(6,990910679573102745),(8,128657491853459),(9,128657491853475),(10,131952268165232),(18,454903697558937605),(19,4612194980717128228937),(24,1630311),(25,1144045712696524903),(26,968380035039043737),(27,135805726416998),(31,255044967753976259272541282310),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(40,10201727113),(41,65288783417701809146478736),(42,11275534473),(47,13221625997),(49,831929862539108765277960527919),(50,14610384314612012646466),(51,77077470577609399957078118),(52,1112514466783338649),(53,1823983139865886726),(54,140203907735654),(57,9445732883617782431840),(58,135255903748198),(59,135254292873318),(61,16949563708186773108130061673681698820),(62,11678236816),(70,65289927187904619238072468),(73,12819243169),(74,9445732885817342435424),(81,5704785945),(83,382838407610703891),(86,17181605972),(111,135255903486054),(112,84023517550922875531362322),(113,10256777044239291965458),(114,66195256380948201331654803),(120,74356059178275094559613072),(123,819742003801809042),(124,963857191877664914),(125,963870386419859607),(126,963870386419851410),(130,141572752099837146971451804014157831995404),(135,100066363891861),(136,1148524020133863577),(138,869295344739164313),(139,9408794335282215788569),(141,10805747849),(143,77075736389987493193719833),(147,3800484178484351311913),(153,2109620689871344523598971118075908),(155,120409073926299),(156,77380661420846271743967328),(159,9445818459157528420528),(162,8117522257818525302825),(171,2535578518672590958920465828347910),(175,4501271291104506142743),(177,77379222417164391754752096),(182,5192928283521397859010341498249312),(183,77380144506635458681217086),(186,117110539100313),(194,53332622876703),(201,62128917282833),(204,436871705521209361),(207,106114550341785),(208,95668317397088),(209,106113677910112),(211,88520954880096),(212,106113677860960),(213,106113677795424),(215,463903200232415267),(216,130855172620390),(217,8523849836),(222,869295895434567782),(224,7932955736240964255868),(225,93545605676133309026366648069593665270386980148002820),(226,1338775221149491374047167617499140),(228,1126035160867070115),(238,1393944955634237999951901235275096629882961924),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109418018),(251,17047036030),(253,92919941062758),(255,100616656707686),(257,100616522457190),(258,100617059360870),(259,819750800968704162),(260,783718705347706983),(261,819750800968704103),(262,819750800901554279),(265,16624574878776449472577556),(272,869295344739098761),(273,65288230010875998232559764),(274,869295344739098726),(276,6494015113544400576534),(277,77380661380312224085975136),(278,4381478376976922017968844339339314),(280,589316889170314816692704206903),(283,30527553908795554704728099),(286,508963389520060457),(287,311994743918519630106273644550),(289,102816082632867),(290,1076489516108578987),(292,1108016363505762406),(294,128655344099495),(297,68726255214637),(305,454914145738465353),(306,83023127379993),(307,120960709206169),(311,963858841145106578),(312,17281708413190526589696146536373886992),(316,69822948196399),(317,1080995317913337959),(323,563017030879158357),(324,9076370108494830329911),(325,100067035119783),(327,34155881024748771803996166),(331,563003284903239712),(335,4169459613798752444461),(349,18611342099258987767647473687058432016),(351,12953510036),(352,132503030833310),(353,869295344739098711),(354,132503030800542),(357,9408668240540232655001),(359,9445818464105129156753),(362,1144020416680927345),(364,855785096552431639),(368,3837377681477190623237),(372,14499402080404331839506),(380,131954348261434),(381,990909028560691348),(386,423386197956943923),(387,3837386676579804274711),(393,38085332736931222906052649),(395,16577388646),(396,869295344739098775),(397,855785096552431766),(401,529893954153925386906538664009),(413,6715416578682980073620),(420,6174711875),(421,125352849211477),(438,69825297080375),(444,14462819345579271913478),(447,311979932621640291905047756806),(449,106115691405456),(450,9371810715761507786807),(457,3800484189480675581997),(465,1144019871287689398),(466,1058443780578132131),(467,106115086368822),(484,869295344739205273),(486,10872832067),(491,13221773458),(492,13355991186),(493,14161297554),(497,2150175605558333572413412574863366),(499,382846103521140741),(503,11953868503918762827780),(504,11953940561512800755716),(505,11953940565911115702276),(507,14228750533),(508,8412706208291262996684),(509,125359158362309),(512,179226167279687),(513,766327098550714920461138449639992085228683463467408080900),(514,4169432559761368489989),(515,1753287),(516,16577650790),(517,17114783846),(521,8389238829),(523,508962286250303526),(528,1080966173539827809),(529,328789163828871193),(530,1144040207889899540),(531,864785696656367660),(533,1824016129241743426),(534,69826572361793),(535,13758644370),(538,137453383598263),(539,135253218680934),(540,14698168466),(541,15771910290),(543,53332018855961),(548,4169459613795195428873),(551,62129319977027),(558,89070240276505),(561,218258830065735),(562,135254628515995),(563,135254897287346),(564,1085468127121449062),(565,3800421132487614685207),(566,1062975420973621397),(567,824247802519543932),(568,170158465473148278385631907805168402481156),(569,117269937010192386619605008),(573,116560782590016),(574,8523374642),(578,1108016357062533159),(579,12396644407632368042000),(580,12396716465226405969936),(581,12396716473473078755344),(582,132505178579040),(583,391847256132993049),(584,132505178087520),(585,114912656490593),(586,131955422757008),(593,14647120165776485146642),(597,5172633493307874108342654270357656),(601,98417834737708),(602,3837377677628765667349),(603,17282012708762353449240757578055598084),(607,1159778958623154567292196497280771460402561028),(627,14967054535),(629,1085496715094859878),(631,74356907868122320521814168),(632,4989928379747691700921602983436329),(634,119311441764448),(636,119311441272928),(637,119311307055200),(638,119311374647393),(640,119311374155873),(645,4169450604950028886052),(654,1080961228892078239),(655,1107991623957405735),(657,77379443800615672452685920),(658,77380144776890474221011040),(674,3984951630217771237382),(677,121510733455456),(678,121510330736736),(679,77380661380307276283650144),(680,121510666272865),(682,140203907137638),(684,2150175607069896720337866078683142),(687,4990005136562566303963223368908820),(689,12550865044),(692,68725584339012),(694,2576145823130181066777655551385625),(695,12913288357932669026334),(696,12913288357382577635358),(697,122610245099616),(698,140202699612256),(699,122610244640864),(700,140202699579488),(701,122609976205408),(702,140202699120736),(705,1004422578033639521),(706,1144036911503073377),(707,1144036915530088606),(708,141304291786849),(709,109413689270439),(710,1126018118638256230),(716,122610379333728),(717,122610379268192),(718,141302211256416),(719,122610378874976),(720,122610110832736),(721,122610110439520),(722,122609573568608),(723,121510599204960),(724,130300651741276),(725,141302076940384),(726,121510061940832),(727,119311038685280),(728,9445732885817342951520),(729,463926292661215268),(730,9445732885817342558304),(731,9445732885816805687392),(732,141303351869537),(733,9445723876418527690848),(739,132507192090726),(740,1360489753783627899612408929167579705587580932),(742,34636696854536),(748,1085496168426414285),(753,1144045712696664167),(754,1260133678297417650244413267080431723813584900),(760,140203773485158),(761,140203772993638),(762,132507191599206),(763,140203907399782),(764,11275149415),(765,140203504746598),(766,572019281996062790),(772,1085484072456200288),(777,4612194980717195239492),(791,17614238565688953697295518918458474502),(794,328780366661976081),(799,1148540514955132993),(801,1130532711032996003),(805,8389533803),(806,4169446102449913290797),(820,77380144848958513820860591),(822,62126769414169),(830,131957302001836),(833,14832083003),(842,11275214953),(844,3837359656632313913361),(845,13503584177088541573166),(846,391858252256043027),(847,130854165962854),(850,7121267469050499432550),(851,9445881521099397914726),(853,828762948092764262),(854,14295916706),(855,1108018015256232038),(856,9445881521096176820326),(857,1144046262788374702),(858,9076883580981200863334),(860,311992325771710000214114377734),(866,35737819275309),(872,5192928280801093412943094533783705),(874,572013781484757033),(895,554003234286264358),(898,140203907530854),(899,1148547110884655206),(906,4612154448318535409700),(916,8389304340),(924,37783101124391132689842182),(937,1153061708313116862),(938,62870636635070971071570060),(940,141304358903904),(942,141304358510688),(943,141303418986592),(944,1148550411030372527),(946,1026938926835900564),(947,1107991623957405862),(948,1085473625350676633),(949,14351864145614343290884),(950,1751958535203815490),(951,14499438098204019703812),(952,14647012050793696116740),(953,163424709428498568361369796612),(954,14290539729910203940206604704790134788),(955,1806001730732261442),(956,1783450743219552262),(957,2150187987981889525463080228667396),(958,1841997538375368710),(959,463924643527991334),(961,3252489),(962,2760969),(963,163424709612943488351884935172),(964,8389353557),(965,3350797),(966,1751925545827958790),(967,1765436344710070278),(968,14757800630218742456338),(969,1805968741356404742),(970,1825629815405912092242252031639556),(971,3837170490052855488520),(973,3252503),(975,76775645009622702876180518),(977,3219749),(978,3252517),(980,3350821),(982,3252519),(984,3350823),(985,3219755),(987,1153061708111528038),(989,122105640140007374858846224),(990,75564874056177465191743555),(991,46734747738132),(992,311980235037580650697946431494),(994,3350847),(995,212945636025510547506212257796),(996,4169419077002918731817),(997,2535556246633138598861260141641734),(998,3252549),(999,3837377684774920232965),(1002,3252551),(1003,2875719),(1005,132504104607902),(1006,277332120402588647808542720046),(1007,1783483732595408962),(1008,68726255484973),(1009,15053020601789300105250),(1010,1837526928123854914),(1015,3187055),(1016,163426825565241273669977767940),(1017,1769972933713297474),(1021,31133492715769044853112836),(1023,391843406231576596),(1024,1026922981165604956),(1025,10872832072),(1026,94568872820780),(1027,481942341511651369),(1029,262466260354309245034119086084),(1032,139648849559678),(1033,125355198398564),(1035,9445818464105330450590),(1036,30238650343444),(1037,117658617004118),(1038,105563989098560),(1040,74357830065706170340933734),(1042,463918595274227734),(1044,828762948092756070),(1046,3984965150914137309189),(1048,7896035226495378194534),(1050,828762947690086502),(1051,68726255485005),(1052,2109551357974814757784663737139204),(1053,108863933456486),(1054,116559105376340),(1056,7010591510958326489190),(1057,22541666271249),(1058,855784546461098086),(1059,89070643593240),(1061,8389304345),(1063,824256599686299750),(1064,6567775046807037894711),(1065,8892402629994643529824),(1067,10872832124),(1068,309519166071412811203846094894),(1069,130306959990909),(1073,619041354936859388411511070823),(1075,1108018015256494182),(1082,2535581007851886594640759165796358),(1084,1338775221149491351533018375421956),(1085,4362412049),(1088,1580821749363736642),(1090,508946892819054609),(1099,1053962173263904832),(1101,2150158272886626212480041504374800),(1102,837769594772398143),(1105,277331515939669833294700625964),(1107,3837283095438648680465),(1115,990909026882715794),(1117,125355869315179),(1118,215511124738119),(1121,74355727132370470840049689),(1123,828759099802173449),(1130,3800295016303744548899),(1132,262470491963644309505084358662),(1133,563003834994483255),(1136,14610393299268996825094),(1138,508963387439702057),(1144,14610105065593773359110),(1146,3726571092053426774041),(1147,140200686117008),(1150,2089268948371163109881464744124441),(1152,10884146518071693852718),(1157,3800358072196287201305),(1159,32039744327097051387052036),(1160,171523084387472042449706639549779002335238),(1163,360328107062009881),(1165,1148550408412930150),(1170,123315045723609250254045229),(1171,106115691372688),(1172,4320608862524291282464005604655240),(1173,1130522268021661844),(1175,563012082606866498),(1177,549494685379813411),(1178,2150175605558333572413412574887942),(1179,1067470223769706644),(1181,14698373299),(1182,1080995317913362535),(1183,309519165812969222643309191174),(1185,999917878962176150),(1187,774674666949746732),(1189,4612194982365254492201),(1190,2535581002108972442637206718496774),(1193,495452590436966473),(1195,68726725288027),(1199,11342651539),(1200,3984951630217771065385),(1201,15053020599040051159106),(1202,262472306053458114634186244119),(1203,15369740493),(1204,117108324352147),(1205,262473817026188621641226010630),(1206,68726725288021),(1207,455617248938158362201187606601),(1208,64986884076261718724296848),(1209,2089338275129389171431023705268230),(1210,463922444504809545),(1211,1360482944812509530284580905701204096400359430),(1212,4169459615997977010217),(1213,15089873537195483340806),(1214,1067479020399337635),(1216,163424407381515613989675089924),(1218,1126035158719545490),(1222,1080956273908129837),(1224,118761551495316),(1228,69822679621663),(1229,990910679573217442),(1230,88860733674069567843188776),(1231,8892267498364174385248),(1232,77076990962255236231798880),(1233,106114751733918),(1237,9224480039473044013205),(1238,31435871632023757810442248),(1239,534855083523274103454310801556),(1243,563007134804320292),(1244,972895729294401689),(1245,62128917159968),(1246,423386197889835030),(1247,436896996973273119),(1248,4169432591651031146543),(1249,391858252256043033),(1250,54429986775078),(1251,4058752127206357917737),(1252,454914145604223049),(1253,131956228104336),(1254,277313379838514095941922979846),(1255,8389492795),(1256,15089733908562725355524),(1257,309507981847180723676328042502),(1258,77380144857942619103141947),(1259,131957302001709),(1260,262470491963644302907209203716),(1261,391826912818913288),(1262,6510092350),(1263,1144015470690730110),(1264,25993897577256564964868112),(1265,572004985391734809),(1266,563007134804320297),(1267,3984965149814423920681),(1268,486445391383207977),(1270,828759099802067089),(1271,53330676506679),(1272,117110337847449),(1273,117110270738585),(1274,14295687321),(1275,7010587004609315938406),(1276,68726255099945),(1277,16175112365),(1278,866596112242180292797012377630),(1279,68725987065888),(1280,14832083052),(1281,15906611325),(1282,4058752127205888016406),(1283,9224480051020600803506),(1284,4362469401),(1285,55617339782623201728323657),(1286,20771155055678128895442060686624292870),(1287,7010591510957521100953),(1288,68725986828313),(1289,8389607509),(1290,990910679572750483),(1291,9076798002144061595846),(1292,4058752127208773836841),(1293,9445818464107209531561),(1295,122604070322286),(1296,35737148137497),(1297,4362559519),(1298,2211032737889233837254991509766148),(1299,53332622876737),(1300,14161477780),(1301,990910679573004436),(1302,9076770979996407218326),(1303,15772459181),(1304,609131183648982553635815882898),(1305,8412674679791175237728),(1306,20771155050723043823357217581513940998),(1308,14966546578),(1309,247725469846380563),(1310,101715093749800),(1311,6198831172425498492968),(1312,72844901930778955745534048),(1313,1126035160867201187),(1314,163424709612943488351683543044),(1315,797230050293841964),(1316,53332018757652),(1317,9408839395470833500310),(1318,68726255427661),(1319,990912329042010260),(1320,972894627433259077),(1321,869295345141883032),(1322,869295345141883030),(1324,7010591510957722460310),(1325,116556756066369),(1326,56631627382820),(1327,6789226074625289773192),(1328,6789194548878142365832),(1329,9076626847213192241302),(1330,8389361723),(1331,311994743918519654298616873006),(1332,69827377799213),(1333,1130524467246309524),(1334,117109935120537),(1335,55617339782617703767531593),(1336,828762948562657382),(1337,1085468676877262984),(1338,81915763957782),(1340,631423777423049934681876611220),(1341,1148520721666203798),(1342,69825498636343),(1343,12953026618),(1344,9408708773487305965718),(1345,563003284097548308),(1346,7932955736241568293014),(1347,8389361715),(1348,69822948237334),(1349,51682885427219),(1350,571991241496346666),(1351,468414498119122961),(1352,51682885672982),(1353,292766415063457833),(1354,1143983580289466388),(1355,4169450606599229276177),(1356,4169450606599229415441),(1357,572004985794387993),(1358,59380540940324),(1359,968374535467049025),(1360,77075810226508334688919705),(1361,9445881521099398430822),(1362,9445881516151193395296),(1363,69823350890544),(1364,10805059646),(1365,64987621946024667106189460),(1366,12349366420),(1367,8449599696438547857613),(1368,68727664943205),(1369,9445602264932320223377),(1370,3800358072196287201288),(1371,4169428086949006385193),(1372,563009334029361188),(1373,116012168552597),(1374,571992890495311913),(1375,68727060521005),(1376,463904850171019305),(1377,7932928714643804045465),(1378,4169401049959085973529),(1379,2535524052635556007099489067450374),(1380,554002134774620196),(1381,4612172464368527310884),(1382,83015275585556),(1383,8389492821),(1384,68725986992187),(1385,9371513465539636961300),(1386,328785314464317460),(1387,139653815451748),(1388,3837138964855463813125),(1389,9076653869361651851427),(1390,9445818463005819019433),(1391,180759195041015678651917811721),(1392,328785314934104084),(1393,436889298781020180),(1394,454911396825079841),(1395,7932955736791659724953),(1396,62126769414176),(1397,2576128490155725788161253572739078),(1398,454911396825079828),(1399,1004356049392238624),(1400,3837377677627759034388),(1401,15301681255),(1402,83566776385560),(1403,563017030409297965),(1404,4169419070954866581540),(1405,7969961829224420925593),(1406,486445391383535689),(1407,50583374045252),(1408,4362584089),(1409,968375087236694163),(1410,508960090381426720),(1411,463906499706937385),(1412,8412580091555622682661),(1413,15369609357),(1414,50583374045204),(1415,6510092336),(1416,65288783485260202073383065),(1417,64987511238522682488291475),(1418,887266306096152584),(1419,35737148137504),(1420,16845832340),(1421,60480052568134),(1422,62128917061677),(1423,1031443625975152818),(1424,9445881521099398168678),(1425,463926292795432998),(1426,391847256133091353),(1427,74356833941526190025367704),(1428,752158315597078536),(1429,255035597656455968619560566788),(1430,4169432588350818648072),(1431,277327586008310771481005129734),(1432,67626139820052),(1433,15053106174029839482925),(1434,9261121310098747441318),(1435,972894630655230100),(1436,13503584177088541573183),(1437,1112510068736827588),(1438,8389607521),(1439,8389402683),(1440,36876259154194127336546330),(1441,490951190168395849),(1442,247711724743057416),(1443,391843405828882440),(1444,54432134520902),(1445,69827377741886),(1446,53332421566534),(1447,7010591510958125113494),(1448,436896998315450393),(1449,8523849820),(1450,4169450606599229481008),(1451,1080989263283986477),(1452,47834460635158),(1453,67626139820100),(1454,68725651447876),(1455,3984965149813551734820),(1456,9076653868811560493222),(1457,16106987561),(1458,1107994371125272678),(1459,140201826934967),(1460,2190757759251249506933890869272582),(1461,64986884076261718724255888),(1462,9076798002144061104275),(1463,71335072429967475556556808),(1464,83016819294246),(1465,128657491853384),(1466,207996898847158481117142654980),(1467,4685936913316762279977),(1468,3210102802482041643047),(1469,3837377678728411848740),(1470,37783064397554865798660140),(1471,1153054011597127791),(1472,132506520682669),(1473,92366023991336),(1474,9408965508355497377971),(1475,3837377681477190885412),(1476,2576128491667288936085706539925510),(1477,4169432557562143907857),(1478,17614380564840611455486289553618477062),(1479,9445818464106203160752),(1480,69827377856604),(1481,9445881518900375281854),(1482,1071986469458567338),(1483,8191327264457341984921),(1484,4575256448874035093529),(1485,463918595878494230),(1486,7932955736791659724959),(1487,5192928282312693409331796093059262),(1488,106114818842772),(1489,391848905669009433),(1490,106114214813844),(1491,64684393799417097904922632),(1492,1148548761762881719),(1493,563003283963379743),(1494,68725651447828),(1495,495453140528439334),(1497,2150158270166174178968100162125830),(1498,1085473624411103334),(1499,32439284391977),(1500,3726571092053426774024),(1501,314474552636889123189179097094),(1502,1876180),(1503,4169419077551936512045),(1504,4989943235330579381135807675121767),(1505,4169450606598088400937),(1506,414377899861417989),(1507,1215534909826863055777139390102380245076197380),(1508,35737819144217),(1509,53332622934033),(1510,277330608654923735874344075280),(1511,1053962173263855674),(1512,247607956756579826726766428164),(1513,3837170491702391414819),(1514,35738289020969),(1515,137455463973027),(1516,1159728594007875671700569129997916985918373894),(1517,1053962173263740972),(1518,3800484182881995169835),(1519,499933647189983279),(1520,12013682812),(1521,436899744678412305),(1522,50033483800596),(1523,50583239335955),(1524,486413501519396881),(1525,628911625031406149845175746576),(1526,2576138394884965890809283632824326),(1527,4686036000755170156599),(1528,436871705521192977),(1529,2576128492272046993798200480104454),(1530,3210062261837581459476),(1531,3837377677628094578708),(1532,20771662165440960689628557447109558316),(1533,463926291855884326),(1534,463926291654434857),(1535,77380144785897674012991584),(1536,572024230469492798),(1537,12349284499),(1538,2292174755704602402217194485432326),(1539,14794797680813739851782),(1540,572019281995718711),(1541,53332018872345),(1542,1053962173263822902),(1543,486445941138989091),(1544,963857191877664917),(1545,609131183648982553635815882901),(1546,609122116668086099922378760200),(1547,572010484829003835),(1548,30829600855720030204313616),(1549,4612194961473527013382),(1550,15053106181177134825517),(1551,1080992568060772464),(1552,609123930057148783290159931400),(1553,549471593488007187),(1554,69823350923289),(1555,65965048824849939653355528919397318662),(1556,53332421550100),(1557,508965588745101348),(1558,572024230469492830),(1559,4169450602749327966249),(1560,69822948237350),(1561,163421989087109479419942584324),(1562,8412670130559935741997),(1563,7583834129),(1564,1053962173263708200),(1565,69825297129531),(1566,12214222855),(1567,7971237063815741353522026489462790),(1568,69826572148783),(1569,8321974316),(1570,69825498406943),(1571,8187830322),(1572,819723306264944699),(1573,69827175915551),(1574,125908377247917),(1575,25692736069540179337207812),(1576,572010485097603098),(1577,1260132316170805833430532355971190760988082182),(1578,571989590349651988),(1579,100616656699544),(1580,35738087710761),(1581,35738087579673),(1582,3984965149814423920645),(1583,105784551419031454325391380),(1584,1062975412315529298),(1585,8389304379),(1586,490942942623146004),(1587,62126769381408),(1588,8634071639123921993782),(1589,4612140935870721400873),(1590,15301681193),(1591,292766414526554144),(1592,2535581006339843871902235432951814),(1593,508942496181854240),(1594,14905536726140376105006),(1595,62126769381401),(1596,46734680629268),(1597,572024230267854907),(1598,129753647185960),(1599,2147688455),(1600,1463728159052103746),(1601,100063745957947),(1602,3837251552646923583513),(1603,571992890763747369),(1604,468400752277372933),(1605,62128917061673),(1606,62126769553449),(1607,572019279445581865),(1608,9482653343878499565664),(1609,864785694038827049),(1610,53330676416537),(1611,8322359337),(1612,1076452127142633570),(1613,262470492258837264976979705860),(1614,22541666254865),(1615,3837125451857222836232),(1616,116555279663145),(1617,62870636657588969543925896),(1618,128657491853436),(1619,35736879570961),(1620,8523849813),(1621,140200686051494),(1622,1148547112025866418),(1623,32439284260889),(1624,1466492),(1626,68725651382317),(1627,549473243359535130),(1628,137453047832678),(1629,468400752277348360),(1630,1080932084652253209),(1632,220690126978818056),(1633,864746659497156672),(1635,5354813648654648176182131672875017),(1636,414363603458793491),(1637,69826370822199),(1638,137455464046739),(1639,549500184615862322),(1640,98416492429336),(1641,9371999953267587006560),(1642,3837377677625947004933),(1643,132506520862933),(1644,1085493419110473824),(1645,138002401026172),(1646,7969952812676766965910),(1647,69823350825001),(1648,101709120864280),(1649,257510570782376071020819980296),(1650,328798509677617172),(1651,277332120513260106701752254508),(1652,50583374045209),(1653,9445881518900375281886),(1654,3837386685926659637270),(1655,328785314866995220),(1656,486447590608248900),(1657,277332120402588647808542720049),(1658,5922721126019228111402469926436868),(1659,499956736397221924),(1660,57181517660167),(1661,3984965149814021595204),(1662,9445881521097653338208),(1663,490949539156009030),(1664,1148536116775272544),(1665,572025878461554743),(1667,2109625636493197938334576721207319),(1668,17593863921672),(1669,14499438109751106387972),(1670,77380144785897670455730272),(1671,8032096675049588280127517135863814),(1672,129205166981283),(1673,130307430506668),(1674,9076761955202013356184),(1675,1107986124788408470),(1676,563006585048506404),(1677,22542136057861),(1678,17614096549201299612075528564729053190),(1679,8412706208291128754380),(1680,4612194980716792324132),(1681,118779397026608461018873860),(1682,128654404575399),(1683,212947450041573385342862540804),(1684,9445881521099733590183),(1685,69825498456095),(1686,53330676473887),(1687,102266796204086),(1688,990910679572963476),(1689,106114550341728),(1690,77380144857966262831390878),(1691,1026939476592181396),(1692,436896996301938708),(1693,89070710726780),(1694,959368986084155450),(1695,572019279445549097),(1696,4058747614810167648281),(1697,1876053),(1698,508960090381090833),(1699,990910679573217433),(1700,4169459613798752591917),(1701,4169459609948582846505),(1702,4058752127208774099017),(1703,4058752127208035762198),(1704,67103352950386161659338793),(1707,990910679707459780),(1709,508933148923707400),(1710,202679577162711057),(1712,819742003801809045),(1713,508960090515644448),(1714,508965588745117766),(1715,972894630655230105),(1716,68727060865083),(1717,68726725304412),(1718,14832083066),(1719,990910679573217301),(1720,3837386685927331012616),(1721,4169428079254102941704),(1722,9445818463003671142496),(1723,6567775044054232293431),(1724,92366560567303),(1728,207996898847158477818741964804),(1729,4612172464368527310916),(1730,563009334029361220),(1731,53330676359185),(1732,118782532991115391225872388),(1735,1024091),(1736,8389402715),(1737,6789194545576788058167),(1738,9076798001594171441305),(1741,119988322720105807885680644),(1743,571991241496305699),(1744,391851654649405465),(1746,3800421132487614578713),(1747,40878142403238241188233617921160921126),(1748,1053968221517553861),(1749,499958389288804420),(1750,14462814860124271362078),(1751,463922444504735766),(1753,11745296521),(1754,116558434131992),(1757,8389484589),(1758,14026997897),(1760,1153054011731345489),(1762,53332622319625),(1765,508966138500227081),(1767,132504104542374),(1768,468430992672432175),(1772,4686036000755170156606),(1775,69825498669136),(1776,968391031162069145),(1777,69825498669088),(1778,486445941139071012),(1780,8389484645),(1781,68726725189652),(1782,105015307264163),(1783,999917328065290387),(1784,4685981958111478079561),(1785,6308945927),(1786,8523849825),(1793,3578997148809330630676),(1797,68725181620269),(1798,68726658211932),(1800,68727060791341),(1802,69827377897573),(1804,572024229798092847),(1805,529870376669163829950157144080),(1806,69827377897517),(1808,14295695507),(1810,68725986951193),(1812,563012082338439193),(1813,68727664902229),(1814,36876296268389996135145517),(1815,486444290798067748),(1819,941353489002733713),(1821,101166412513432),(1825,15368970365),(1826,436899746289295377),(1827,8744815141316914987162),(1828,828762948092846232),(1830,1130529414847176891),(1831,454916894383218713),(1832,8322359397),(1833,1080993661330497581),(1835,57430765657770610398552216),(1836,4169459613248057319446),(1837,77380660758732454326886425),(1838,1144042962843959422),(1839,3800358068347996520473),(1840,4381530368342878032642343640907921),(1841,3800421132487614603289),(1842,1026939476592181401),(1844,16175161573),(1849,1112518866104737967),(1850,1085497816955330684),(1851,4685936917165052977193),(1852,9261238419632245866620),(1853,14228095076),(1854,74356059205296692592320662),(1855,1085497817693896828),(1856,131952670539881),(1857,328785314934104086),(1859,68726255525965),(1862,1004359347591520278),(1864,2576168110887181895000464695066690),(1865,9408924974309583626430),(1866,486444290798067732),(1867,77380661380310577234706608),(1869,1153054011731583152),(1871,4161200135),(1872,68727060832301),(1876,30239120105491),(1877,463904850170945558),(1878,35738087776304),(1879,563005484933226569),(1880,8389492833),(1882,8412471971076618166312),(1883,5152044032257279179542126351687710),(1884,563005485268770889),(1886,15301746793),(1888,3837386664484639416328),(1889,3726467505962992566307),(1890,12282175636),(1892,1148520721598955670),(1893,828760193810210884),(1897,8389492813),(1898,8389533773),(1899,1080992568798970028),(1900,1080966173539827797),(1901,1153061708313092311),(1902,16107995241),(1905,999917878961954963),(1907,9224444023324234211503),(1908,8744788135112649056320),(1911,828762948092846216),(1912,9408663734191557648528),(1917,1053967671761666148),(1918,62126769496111),(1920,1053962173263577112),(1921,495452590638030889),(1922,941309501624582152),(1923,941309501624598596),(1924,334873742567327700226755282837327702073493),(1927,864780199165861952),(1928,139646432919596),(1930,8322424937),(1932,53330676391977),(1933,14361993223),(1935,959355791273533464),(1938,69823350890528),(1939,549493036448129074),(1940,7859141735599112912920),(1942,9371774749642691952724),(1943,3837386685926861209608),(1944,7896044184760928911382),(1945,3837386691973973581859),(1946,35738289020945),(1948,117110270664857),(1949,47833453600787),(1950,14462814868921438257198),(1952,563006585048506409),(1953,12550373420),(1954,3800484190580187258921),(1955,436884902143959057),(1957,9076770979995400216723),(1958,55617339782617703566205001),(1960,571991241227903023),(1963,8191327264457341788313),(1964,10256772556582583205911),(1965,14832099453),(1967,15302287460),(1969,4058752127208773902383),(1970,490945691871977504),(1972,3726571101399275610120),(1973,3726656680789190975524),(1975,12282306708),(1976,3394583752918440534054),(1977,101713147510824),(1978,463922444504834121),(1979,60480119693379),(1980,1085462628153458712),(1981,8412688192240398573716),(1982,55531042127949),(1984,828762948562657443),(1985,57177826205703),(1987,59380608049219),(1988,125351036928044),(1990,102266796236867),(1992,391847256401567769),(1993,563017030409297997),(1994,824241753258901528),(1996,4612154448320548937796),(1998,1026939476591968404),(2000,1026939476591968409),(2002,31133566525269387625439255),(2004,8892362088803448037524),(2006,3837377671030823256069),(2007,752157769398411337),(2008,51133398310982),(2010,1080981019430133872),(2012,21103969159436033373218885481657401350),(2013,57179973951495),(2014,1026939476591673491),(2015,92366560895079),(2018,68723839295543),(2019,1108005918950777010),(2022,1108014715043799218),(2028,131957301846160),(2029,118210252169369),(2031,819724957948231725),(2032,1026937271796867172),(2033,125358553686116),(2035,8322359399),(2036,1026888892009996373),(2037,68725315903513),(2038,3800421126440300650521),(2045,963838493669400599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7a063c0c71035 0x44401a80c7177a 0x4841e481f903c2 0xcc418c81150442) (w 0xd611287690586 0x283a063c27d0d35 0x12442dd41118716 0xe54734824a822b)) (q (w 0xb1416680eb0636 0x7e40e58f810506 0x200a090c33105ea 0x200a090c12112be) (w 0x12110c3311dde 0x484778895d13e2 0x3fc1758221009e 0x48601a890d0662))) (q (q (w 0x253c19882f513e1 0x200c01a890d085a 0x3bc2090c12112b2 0x884027880305ea) (w 0x4864af812112ba 0x25fa110c4f91341 0x13c03e422594b6 0x3dbc06582248507)) (q (w 0x8964cb8035122a 0x2a82161c95f1035 0x89419882c305ea 0x2662488098844b) (w 0x14842c28a7b0275 0x12b40598def02e6 0xcc404684f901de 0x3c3c018881d0587)))) (q (q (q (w 0xd4175884f150a 0xcc438480ef14c6 0x3f6c1124319844a 0x13c0d38128872b) (w 0xf260188b968783 0x7fc1e0807d02f6 0x13e44dc8ac303fa 0xe5411280ef0662)) (q (w 0x10b64dc82248783 0xcc4216858b1585 0x3d2c1ed442d844a 0x3bc531842d15f6) (w 0x10b619882250e12 0x1bec37b84ad1309 0xcc438480ef14c6 0x18fc0fb4521844a))) (q (q (w 0x3bc384852109e6 0x89421684f714b6 0xc661e0853b0632 0x20f2290c2eb109d) (w 0x13dc1988a630632 0x8940778709085a 0xbdc06282c28633 0xb0e11283950632)) (q (w 0xb0c01881ff1a2d 0x89611280ef0e12 0xb0e19f86e70689 0x4b6098812d11b1) (w 0x36b218cc68501bd 0xf74783433f8fe6 0xc847d78834868b 0x300c18088110226))))) (q (q (q (q (w 0x13f2089c32b05d6 0x44a190c4b1153e 0x13e44cb86b9062e 0x1864432895d0642) (w 0xcac1758eca8227 0x23405a8a948643 0xbac1f28321132e 0x22b4089895d0656)) (q (w 0xc0405a84248227 0xcac17581131352 0xc8633088d88227 0xcac17581131e59) (w 0xe5620382488227 0x1da212c6951d01 0x119429340779606 0x5c60b88526885b))) (q (q (w 0x178a27ec6430df9 0x124436f86e10c72 0x34cc1e545858ebe 0x162a2f1c75f0b17) (w 0x35c6d6458b8eba 0x3ec427189750fe6 0xbbc402463f87fe 0x2c342a388ca8c87)) (q (w 0x88234ac301016a 0x20d41ac803113ba 0x1a5446080ef15ce 0xcac1758c03100a) (w 0x12c452d88cd084e 0x1d6459042219166 0x1a563ac8cfc884f 0xc040658b271355)))) (q (q (q (w 0x129437982eb0652 0x1da66fa84fa8e8b 0x1e7e11089f5117d 0x11c15985cd06fd) (w 0x2b6c4d5480384e6 0x204617583291ede 0x22341db88031601 0xcf41cb87231022)) (q (w 0x2334381818d06ae 0x88445f8303104e 0x22e43cf886b1166 0x278426e89169023) (w 0x339c05b8b2f17da 0xedc570810b0a92 0x31dc5a981b3194e 0x209c0c68a111b1e))) (q (q (w 0xda41b58047116a 0x22d44138bbb1602 0x22cc4088b010606 0x22e43cf886b1196) (w 0xf7451484d2907b 0x22c086841f016a 0xedc30589cd0086 0xda40c68739108a)) (q (w 0x209c580835906d6 0xca45a98529116a 0x204441e82eb111a 0x22e4465879f10d6) (w 0x8864598221117e 0x20ec0bc827b1751 0x3b24252840701f2 0x7e46888b670486)))))) (q (q (q (q (q (w 0x9f40f84243801e 0xec23cfc5e90bda 0x109a408c27f04ea 0x13d46ab483b8e46) (w 0x174420686be907b 0x17f62de868b0bfa 0x33fa408c8110d35 0x34cc2db484f87fe)) (q (w 0x26863ad876110bf 0x23244608c411711 0x16dc04a849109ea 0x2cfc3138529089a) (w 0xefc46581b30e5e 0x1fc45a8827077a 0x1c643a085570e7e 0x22c449388bf06b2))) (q (q (w 0x8841c688cd0702 0x26ae52985e28703 0x1bc02849b9864e 0x296452f87091822) (w 0x3dbc064880515b6 0x22fc01a8381064e 0x25bc46649eb8442 0x2b6c0fc88b90e06)) (q (w 0x23047b780c9100a 0x27ac4d18a47173a 0xc9c17583ab108a 0x25be1c088bf0442) (w 0x11c0678b290635 0x2d4065886b15aa 0x22fc1108327057e 0x25bc446861f0702)))) (q (q (q (w 0x22e24f5c2991172 0x2d418d80cf15aa 0x32c435896f111a 0x22fc1938381057e) (w 0x397c45c4a0f8442 0x20144188a0f03c2 0xafc06580c910d6 0x27ac46487db173a)) (q (w 0x22fc19382eb0532 0x25bc44683810442 0x32740b388d893d7 0x30b46208ad51b1e) (w 0x23244668ed50c96 0x80459e85e30b16 0x32443588050406 0x22e415f80b50196))) (q (q (w 0x22fc19388b5104e 0x27ac4b7888d0702 0x232c1a788b10e26 0x310446c458b8442) (w 0x14d40c588c90c4a 0x41c3af824b089a 0x72c0d98b3f16a6 0x201403c81550796)) (q (w 0x3044458886b04de 0x232c05a80cb0192 0x1c2406782bf069e 0x32ac3b3831b119a) (w 0xc9c1c089eb0b16 0x22d441388bf05d6 0x22c43898a130442 0x55611088cb069e))))) (q (q (q (q (w 0x3212110c0b5057d 0x150c63243818c46 0x25be2ff8bae8b17 0x28624a3c9471145) (w 0x273c45849eb8c1a 0xc045d284b2941f 0x12ce1998729016a 0x251a50ec617170d)) (q (w 0x1ccc5ae870f0896 0x306c2a38a131b1e 0x22d441384b31166 0x70a259c155115e) (w 0x1c3c22588a30c32 0x318c6c7873316ba 0x30c05d85471426 0x1ca445a88271836))) (q (q (w 0x22344598155115e 0xb8c51d44b38966 0x5c00f821a928f 0x12747cc8470946f) (w 0x1c443ef4a3b8dd2 0xd3c4584a578e1e 0x284c52fc71314b3 0x32041f844b38966)) (q (w 0x230472d886a87e3 0x55445784f509f6 0x29de72d88c094c7 0x1b45ff8edb17b5) (w 0x1c042bc875919d6 0x2a162a58bda94f7 0x13ec7d44a958a9a 0x32c0aa88af14fa)))) (q (q (q (w 0x2f6c3378862953f 0x293c536880507ea 0x32c0aa8a1509aa 0xfc4464aa185da) (w 0x22bc45a8827066e 0x13ec1808afb82aa 0x32c39182ed1542 0x230454f88cd0bee)) (q (w 0x2fe2550c267080e 0x182c2e588b5169a 0x155c4ba4b0387fe 0xfd45ed8ceb1653) (w 0x135452784970de6 0x2c0c27d8759099e 0x17dc55088b10e26 0x23040658a9f119a))) (q (q (w 0x232c35b8267080e 0x68408a807c953f 0x3d1435385551a52 0x1bec3798a6d111a) (w 0x13ec3ac8a6b099e 0x99c4608155115e 0x6420141158196 0x106c5478dab0cc2)) (q (w 0x134c1ee85d50ba2 0x7bc0f685e91452 0x16f459183ff15f6 0x22d441381150e0a) (w 0x99c4608155115e 0x2a7c46286171196 0x32c51540198196 0x2fbc459411589f6))))))) (q (q (q (q (q (q (w 0x22347a28115066a 0x13ec26786fb14da 0x32c00c88cd14fa 0x23040aa88af116a) (w 0x2a7c46288cb04ce 0x35cc6e585588033 0x14f413a885912ea 0x191c3998b550d7e)) (q (w 0x13ec24b847f0bc2 0x22d441384d509a6 0x192c06582671182 0x232c00c88c90c3a) (w 0x59c22288d8822b 0x25d420c8a8f09c6 0x1c442fd89c107fe 0x1cb446686e30dca))) (q (q (w 0x209c32381b30e66 0x22bc30e864b116a 0x4542ed83dd02aa 0x101c00c88c91196) (w 0x22c2201c2671182 0x102c53c82fb167e 0x11fc466841907fe 0x129c52784fb14fa)) (q (w 0x4541ee84031b52 0x187406582671182 0x644648155115e 0x150427d41159196) (w 0x1b8c30983dd09aa 0x231432a8ab10e66 0x232446580cb022a 0x2c432140198032)))) (q (q (q (w 0x149c255803100ce 0x64280857f0e02 0x19e39084a702aa 0x29e208ac2ef14f1) (w 0x149c08a88050162 0x2c639084a70aea 0x1d74459811f1195 0x102c731888d14c6)) (q (w 0x19c27a88c10162 0x22bc00c886b149e 0xf4619406782aa 0x138c0848a8f0942) (w 0x36940f681ef0ffe 0x182c46080d907fe 0x22d4413840b0e02 0x190a058c155115e))) (q (q (w 0x2d405886fd0156 0x64435872100ce 0x1bf2033c4a707ba 0x1adc76b40ab9c9a) (w 0x233472188ca8163 0x19e2ef8da900ce 0x232c3ac81b31199 0xbee1b38b00822b)) (q (w 0x26f2201c155115e 0x2a8c590855706b2 0x6cc46687231cb6 0x55445788c101b2) (w 0x116c465883d141e 0x191c33e81150d02 0x45600c886b00ce 0x2c9427081690add))))) (q (q (q (q (w 0x1fcc46087f501b2 0x17441ee83e1107a 0x1b9c37186e50e22 0x22d445d81b30e5a) (w 0x21ac03388c50c2e 0x232c0aa88af0032 0xf402187868957 0x41c086826d0ab3)) (q (w 0x1d7c2dd817f1a66 0x363c31a88d88adf 0x22cc5808363031a 0x6d405a88190ade) (w 0x266c26783f908a6 0x209c25284f5107a 0x22bc00c886b116a 0x2324330864f02aa))) (q (q (w 0x19c46284ab0caa 0x2e6c5da44539196 0x6340da88b3121e 0x2d40648107100a) (w 0x55445780d9104e 0xf6023888d007a 0xd642b7cf911161 0x55445783cb069e)) (q (w 0x1a143868fb88bf7 0x9b43b086dd119a 0x17ec69985a30b5e 0xccc5d28a291336) (w 0x209c4598a470ebe 0x23322d7c8c9116a 0xf42d78a9b023e 0x21ac0238043111a)))) (q (q (q (w 0x4540aa88af0032 0x195446486610c9e 0x232c03388c50956 0x71201ec4531182) (w 0xb7c5db830f017a 0x223452c81c58212 0x198408a88b50b5e 0x42405a818d1166)) (q (w 0x230406c803d0216 0x193c2298155115e 0x12ac32a801910d6 0x62c4658067118a) (w 0x230406c803d0216 0x22bc00c886b08a6 0x2cfc465403d82aa 0xc8208ac03d14b2))) (q (q (w 0x21ec3998de91b1e 0x114e05180048643 0x22fa255c0671171 0x17ee46585af8966) (w 0x5544578fc51195 0x24e04980728c27 0xfbc010801b0219 0x18d66638d5a87df)) (q (w 0x2712321c19d1a89 0x19f64e081ef06c6 0x1a9e0c483650769 0x333a37dc36317bd) (w 0x10c405846318c62 0x12cc46540b1887a 0x22fc2a584aa8e0b 0x228a255c43d0e0a)))))) (q (q (q (q (q (w 0x1ccc3878195052e 0x22e403385290e5e 0x10f42e588cb116a 0x22fc25580b10a06) (w 0x213a058c8cb0966 0x11042a844ab8c16 0x1cbc31587111146 0x2c42e588b50e66)) (q (w 0x1c1635b85291196 0x232443a865b1269 0x1cbc382862b0e22 0x209c2948d2d0e66) (w 0x55445788cb116a 0x64508886a8c57 0x12cc45f88b90c56 0x12ac2fb44b39196))) (q (q (w 0x1d6455288c1080e 0x306c39988c91146 0x2f6c3878711119a 0x14a42a6872f16a6) (w 0x22d441388b90032 0x172c4658155115e 0x2a92058c4b30162 0x2c42d744ab8eb2)) (q (w 0x13d426740b19196 0x29dc590462b894a 0x1c8c3ac8cfd0e0b 0x23241ac8367119a) (w 0x21ac45c8c1b1602 0x22d441384b30162 0x184c4588155115e 0x29b443540b19196)))) (q (q (q (w 0x2c847a28e5b111a 0x12ce0aa88af0eb2 0x2d4c43585290031 0xc82201c8cb0806) (w 0x29b4294888d0542 0xecc43581830032 0x12cc1ac83b11602 0x22c41768c1b1192)) (q (w 0x22d420188cd0c26 0x22bc05888c5104e 0x2832201c8cb02aa 0x2c3c4ee829706c6) (w 0x209c2018541032a 0x232c0aa88af116a 0xc8619089cc852f 0xa5e46082971171))) (q (q (w 0x29f42a6803d1171 0x1c8c39388cd17b6 0x55445782970e4a 0x16bc46086131162) (w 0x2a142d8403d9196 0x1d642bc84ab17fe 0x100e0458bcc852f 0x15045878e450641)) (q (w 0xd641b283630d2a 0xc450b43219836 0x277427a8a7b0af2 0x1c8c38088b90642) (w 0x306c46486131162 0x209c05888c5116a 0x22bc46585fb007a 0x60c46c403d82aa))))) (q (q (q (q (w 0xecc70c8549010e 0x1c345538b531bb2 0x22ec01e88cd06ce 0x22bc45a88271b1e) (w 0xf605888cb02aa 0x2c632a86111b09 0x15ba190c6470e65 0xf44598359070e)) (q (w 0x21e2259c155115e 0xc14187456f9a36 0x13ec4c845af891e 0x1ffe19a86138196) (w 0x3a5a402c03d1166 0x2f6c466857d0fb6 0x14a42a6854b16a6 0xf4459875f1196))) (q (q (w 0x19bc3ed86689033 0x16ec03381a31a66 0x22cc3af88b91032 0x396c3584067807a) (w 0x1b7446085870c76 0x10cc21e86a307f2 0x1f6c0aa88af1172 0x167c08a803d1166)) (q (w 0x22cc3af81a31a66 0x201443588b9007a 0x20662598b208d63 0xa5c38f88c11cb6) (w 0x232c5ed8b53119a 0x16ec294854d0a96 0x1d7c45c80670d62 0x2014435803d1166)))) (q (q (q (w 0x2962033c155115e 0x22bc38388cd06e2 0x45401e88b302aa 0xc141ff830f03c2) (w 0x55445789bd09ca 0x23042ab803d1166 0x166427388c101b2 0x21ac45c806709ea)) (q (w 0x19e0aa88af100a 0x233414bca8914b1 0x22cc0aa88af1342 0x298c40c4305807a) (w 0x14a45a988cd0e3e 0x22bc06c8067060a 0x22cc3af88cb02aa 0x21ac27a88c1007a))) (q (q (w 0x452182c8b9100a 0xf44598115952a 0x1d845a988cc89cf 0x1cc2d88d330a52) (w 0x232c03384e7060a 0x22e401e88b30ebe 0x233447b8e9280cf 0x232c294859b16a6)) (q (w 0x19c248803d1166 0x1c7c47b8704860b 0x22e40aa88af0956 0x12ae01e88b30ebe) (w 0x22cc46680d9052d 0xa5e0aa88af007a 0x129427a800b14b1 0x22cc46682971182)))))))) (q (q (q (q (q (q (q (w 0x22bc00c886b007a 0x21ac25588b902aa 0x124445c83050032 0xf4459811500ce) (w 0x14142b640679172 0x22c432d811586da 0x1c94397872d119a 0x22bc45a870b0e3e)) (q (w 0x45452c429782aa 0x22d45a981b30cb6 0x644358155115e 0x232401e88b31196) (w 0x29da08ac8b900ce 0x55445787b719fa 0x55601e88b30eba 0x12cc46084f502d9))) (q (q (w 0x454466875d02aa 0x232c00c886b052e 0x22e403388c909ce 0x1cba00cc03d1166) (w 0x232c00c852914be 0x296200cc03d1166 0x6401e88b3167e 0x140200cc5fb1196)) (q (w 0x30a44ec403d894a 0x45624186c880cf 0x13520aac7190511 0x16da01ec4d3007a) (w 0x197c35f416d8aae 0xa5e1588a968513 0xac610183170729 0x382182c71910a1)))) (q (q (q (w 0x12b4656436d8f32 0x126c29984b88907 0x12ce27a800a8957 0x185c1f283491719) (w 0xeda273c6650ca2 0x185c2e885d504b6 0x9fc7b1456d8b7a 0x127424d89d88bf7)) (q (w 0x6542b646b18972 0x138c0b389748adb 0x1ebc250806b0e0b 0x9f467c879f1302) (w 0x18c2383c3ff0bd2 0x1e3c3b78d0b0942 0x33e438389bf07c6 0xffc2f4827d169a))) (q (q (w 0x6240ce878e8e4b 0x1654206879e8313 0x16520cec16906ca 0x391424087618a0a) (w 0x203c470869a8f6f 0x1bbc0df8bfa900b 0x16542848507081a 0x16f42ae819d0b26)) (q (w 0x6fc3cf419d8c2e 0x141c20686ef17f6 0x1cdc1b385930b2a 0x1eb40ce823f0e76) (w 0x10a42de8cf9100a 0xecc0cec6170f6e 0x7c2214c56d177e 0x165a0dfc1bf1a16))))) (q (q (q (q (w 0x10342f445098ec2 0x165439d85708e6f 0x2c8c2f5840d0852 0x65458b856d17f6) (w 0xab414e877d0ffa 0x16f430b8cf9161e 0x284052814a8853 0x165420685e90c62)) (q (w 0x1dc439283670ae2 0x2a740e8825903e2 0x1ff41f088d90ca2 0x2c5c21481bf0efa) (w 0x1de43d6878f032a 0xfa4587829d055a 0x185c67c856d079e 0x67439b40a58b7a))) (q (q (w 0x67630b85bd0a12 0x27c05086310fe5 0x7c44c0814b0f56 0x2ce204fc1d104b2) (w 0x2a7432887f3101a 0x10345fd85e9013e 0x34b40b481610b2a 0x16f40ce80a51a56)) (q (w 0xfa41f083cf177e 0x65430b8b170ada 0x27e4ee8b0f053a 0x1fca052c6170f9d) (w 0x3c7a0cec6510cca 0x28ca0dfcf6f1c92 0x21fa12cc4a50196 0x227a206c87d09ea)))) (q (q (q (w 0x10a645088691bc2 0xca41758adb1e51 0xf0443e887f0e12 0x2e7a1e0c3590852) (w 0x222c38085790eb2 0x10344438367094a 0xd64436887d10fe 0x15b61b381f68853)) (q (w 0x1c962b68fdf11d5 0x13a44c386f70d29 0x13e43808579142e 0xd6c0ba88fa8e6f) (w 0x1c9439b897f11be 0xc41e0842906b2 0x1cdc1b388ac82eb 0x10a40ba88a1111e))) (q (q (w 0x5d61ac80310782 0xf064568a691155 0x391c1a682450db9 0x15342cd8ca51472) (w 0x3cc08380b5099e 0x285c5168573019e 0x93c474870905e6 0x28b2122c4a509ea)) (q (w 0x9963788e7904ca 0x16740678a75099d 0x23a43848a17145a 0x13d413284a5048a) (w 0x262448280311362 0xd6404f8a6906c2 0xa641e0856d03ee 0x13d450b4245855e)))))) (q (q (q (q (q (w 0x99408b889e84cb 0x93c12287010af2 0x265208bc09f0062 0x91639188fb04a6) (w 0x265408f82eb16c1 0x1a142f581e1049e 0xf063ac85bd0e9e 0xf04381811f1329)) (q (w 0x27c30b824f048a 0x29a44ca424586b2 0x264c4508245132e 0xecc1578175022e) (w 0x45e04f8b17076e 0x45e08b8393076d 0x33e42588a5b0d71 0x1f2c38341758b7a))) (q (q (w 0x25043318ab903a2 0xedc57482ad1362 0x16f40528b2319f2 0x91608b8b170c2e) (w 0x23a47b9873b1e99 0x9145bf8759136a 0x27c54e8d190c8e 0x2c5c2de83ff0bd2)) (q (w 0xedc14c83b3022e 0x3e1c38342458c2e 0xab412281d104b6 0x2c5c5918617076e) (w 0x45e2de8117014a 0x159c38b836b0e81 0x2cbc328819d0d36 0x185c67c85e9153a)))) (q (q (q (w 0xf3c14e83ff0b7a 0x122c3f387ef0fd2 0x91604f82af07c2 0xe4e2de86170ba9) (w 0x674687849f12e9 0xf841e787810f06 0x35c46c43c18ca2 0xffc4ba84e5093e)) (q (w 0x20342b3819c81af 0x35c5c48811047e 0x107432883c10092 0x185c67c85e9153a) (w 0xabc15383ff0b7a 0xfa41f083cf053a 0x138a06bc393048a 0x1e0c3b8804901a6))) (q (q (w 0x343c4ba42458052 0xf3c1ff890f048a 0x1de2122c02907c2 0x128406ec77101ba) (w 0xe4e1ff897509ca 0x1dc418683650ef1 0xf0637684a109b2 0xf04318846b09c5)) (q (w 0x17a401482450726 0xf3c591870707fe 0x1fa2014c6170b7a 0x122c0b481671a46) (w 0xa420e8b2f0726 0xffc1e783e10e0e 0x16f430b8cf91646 0x7640e8825b0ba2))))) (q (q (q (q (w 0xa9c157829d01ae 0xa604f85bd0c2e 0x19944878705165d 0x17a42e884191b56) (w 0xffc2de861719f2 0x35c32c85d081af 0x17a413e81d1013e 0x2c8c1ff86170b7a)) (q (w 0x17541ff8617151e 0x16f405285bd0c2e 0x1bbc2878974814b 0x22408540d7893e) (w 0x2412122c043083a 0x1294259435186a2 0xf941f585e48727 0x118c3bc43c18b7a))) (q (q (w 0x10a63ea87788833 0x17602e878b0fc9 0x2362231cb810031 0x7bc62944b39bd2) (w 0x1a646d280d903da 0x17143c3450f87fe 0x159e0f58a19140a 0xf9466a8a3b0971)) (q (w 0x15ac3a0456d8c36 0xb7c1b88a8c8c37 0xf742948d828d33 0x32d2378c4d1099e) (w 0x36443628a350a7a 0x194c6c883e28e0b 0x2b1a383c96d0cce 0xecc62586670a0a)))) (q (q (q (w 0x6cc5a58aa716a6 0x2b1a38bc3670e1a 0x1c961d983b706ca 0x1b8c3728b790efd) (w 0x224453473787fe 0x2ccc76987e48ec3 0xab46dd877d1b1e 0x5644de478b8762)) (q (w 0x1d741e5415982ba 0x18745aa415d8352 0x19362e1864c8c3b 0x623cfc65d0d81) (w 0x38dc24947ab86a6 0x24d2249c6df1d36 0x36ec60e8711124a 0x1f2e4fd80188f6f))) (q (q (w 0x266a3e7c0a31105 0x441ec47d58d5a 0x188444347e78026 0x15dc3ed462190ee) (w 0x1d7c4cf86e10b6e 0x15dc02a8ca28fdf 0x34cc2dd85b709f6 0x1842fa86cf0d9a)) (q (w 0x24ec2c684070362 0x152c393875f0862 0x201628a80728863 0x18da408c34f11e5) (w 0xfc211ac693046a 0x2eb4387844b0042 0x1e24397873316ba 0x1b2413a86be87e3))))))) (q (q (q (q (q (q (w 0x18de1a7886e8897 0x1b8433bc6770031 0x206638482648d27 0x6fa18cc3190e7d) (w 0x274a0dfcdb50652 0x6cc3338873103e 0x6fc434888919be 0xecc0c1878a837f)) (q (w 0x1c5c43648278d8a 0x222440f8873037e 0x221c3278f78837f 0x60c0c8873911b2) (w 0x6fc00c881f10e6 0x1cbc29a81b3089a 0x1eaa427c8890e1a 0xecc1b0886f037e))) (q (q (w 0xda46ec41bf909e 0x6fc1b4c70d1c32 0x3e4a0dfc88910e6 0x20a2427c3eb16b6) (w 0xb3c00c48518652 0x21661ff8b1a859f 0x55e16f835b02ad 0x2f0a435c2df0ddd)) (q (w 0x6fc43848758cb2 0x1cfc0f08b6490f3 0xd5400c488d9862 0x22be0f081b0914f) (w 0x3542458ccd10df9 0x1b8c39748b3943e 0x22244f588b58a82 0x9cc15488d89173)))) (q (q (q (w 0x103c55a821d03be 0x384000809d097a 0x1fcc3b687990f42 0xc3c0b285310a86) (w 0xffc3068ac103d6 0x28dc4a387748a63 0x7ac1ff85310976 0x207c43988770c1a)) (q (w 0x1bac2e185c50dd2 0x354450f888a8a63 0xffc43f840d1a02 0x22e4298887d10ee) (w 0x27ac37185ef07fa 0x7ac30688891e06 0x6422689d2881b 0x14c61a9872f0e5a))) (q (q (w 0x28dc67182730f0d 0x349a080c1030202 0x3012081ce5f1912 0x113442a87759b1e) (w 0x340439e89a89173 0x228c4c1852d0a0a 0x11342e186e316fa 0x341c15484188a5b)) (q (w 0x40c13988b90a5a 0xff4397872d131e 0x170c42a80d901aa 0x28142f786e30b8a) (w 0x3ddc4f58f03138e 0x10340f5860d1d52 0x14b678189a68833 0x1dbc3be8a3717e1))))) (q (q (q (q (w 0x14b245cc7d30fb2 0x14cc44d44198832 0x2fc64e84bb0f7e 0x17bc06a810304e6) (w 0x170c75489c7140a 0x26244f586e90b8a 0x7ac206894510c2 0xd4400c452d8c1a)) (q (w 0x28141b38d07123e 0x7ac30686d5138e 0x34044da8945081a 0x14b44ad89950062) (w 0x354151842886a3 0x171401781030802 0x3ddc4f585ef140a 0x18340f58b8b1d52))) (q (q (w 0x236429a872a8853 0x8c20f84790d7a 0x397c48582a30ace 0x35437185c3008e) (w 0x27ac5c584290056 0x7ac3068a051eee 0x11e603587ba8853 0x21c5708a3717a1)) (q (w 0x11e41d68ae08a5b 0x242c683852d0202 0x35401581eb0c1a 0x28dc660410184e6) (w 0x1f643b7877d0076 0x35408084010fa6 0x7ac015810304e6 0x271c2e2803b8c1a)))) (q (q (q (w 0x28147bb89eb0bde 0x172c0f5860d1d52 0x10341a884290832 0x2cb401185668203) (w 0x10642e5803b0a5a 0x1004683890b008e 0x271c08182731172 0xac06a89eb0b8a)) (q (w 0x350408085ef1d52 0x1834502840d1eee 0xc4516402383d6 0x23fa01dc4f70e02) (w 0x1b5448c8101869e 0x3c0c59e89a68207 0x31821a8c9eb0dc6 0xfc4ad440d8a76))) (q (q (w 0x1b442bf8419932a 0x25e44d88e7f0eb6 0xac7bb80230c8e 0x271c1ac81eb140a) (w 0x1062214c3510c1a 0x103401dc9890076 0x6436a89b50852 0xcd41a78355120a)) (q (w 0xac7bb8023123e 0x18340f58a05019e 0x2cf41a889eb0dd2 0x11e21a8c9eb0dc6) (w 0x27f42ca440d84e6 0x10643eb84008833 0x10a64d68085008a 0x1004000841119e9)))))) (q (q (q (q (q (w 0x1e9c3ec841901c2 0x1ac3be87f90f3a 0x10060f584290f26 0x86464487a303bd) (w 0x7ac20083ad0312 0x3fc78c836306ce 0xac2f78f030046 0x1bac0f58a0502ca)) (q (w 0x271c1a889eb0b8a 0x37143bc44018c1a 0x10a6644821d0ee2 0xacc1d6878d08e5) (w 0x36c26e8429056a 0xd441b18401007e 0x271c01581650b8a 0x28147bb89eb0bde))) (q (q (w 0x1de201fc1eb0c1a 0x18344e343518f06 0x11ce78189548803 0x243423cc3ff0bdd) (w 0x2c8c4ad452d922a 0x11e44ad456783d6 0x1b464ca81eb0c1a 0x23ec36a854f132d)) (q (w 0x6a419a83cb069e 0x8c01f89c706b2 0x14c447d478d8c1a 0x1e3448a8fc506c6) (w 0x27ac371884d1262 0x265a3c6c60d138e 0x1d7c3ac891506ce 0xfc30689c70f1a)))) (q (q (q (w 0x1e34781898e8f1b 0x11ca3c6c6d11326 0x18340f5878d08f2 0x7ac23c895888e7) (w 0x23c52047a38c1a 0x33c1ac812900a6 0x27ac375830f1582 0xfc0d481eb041e)) (q (w 0xcd43c687a30046 0x32a44ae40538046 0x2b041ac8a410a9e 0x13ec4f580ad0dd6) (w 0x11e4011833500a6 0x1e8c3af860d03d6 0xfc368878d08e6 0xd9c48887aa80a7))) (q (q (w 0x24347e2840111e6 0x7ac23c883f1246 0x14c3c686d10c1a 0x10441a8863480a7) (w 0xad4363821d010a 0x594296802f06c6 0x14c20085ef140a 0x18340f5802301fe)) (q (w 0x257419a815c86a3 0x8c23c84dd0e7a 0x27ac3718359007e 0x1004502829906a2) (w 0x18340f585ef043a 0x38400081de82bb 0x1de43ce87a502ba 0xaac15b8c070546))))) (q (q (q (q (w 0x1bac781821b043a 0x59401789eb0b8a 0x14c20085ef140a 0x8c30681eb01fe) (w 0x12f43ff897e8003 0xadc224415d881e 0x121c3c286348893 0x1b04363865b0822)) (q (w 0x11146b544118892 0x1dd2222c6bd090e 0x3ddc22286bf0cb6 0x1df43f689eb0b86) (w 0x3fc01f84110546 0x11242f7802f0046 0x7ac3068a0502ca 0x2740ae44458802))) (q (q (w 0x1e7422283ff01c2 0xd440008411180e 0x1bac374802f02ca 0x10044f585ef140a) (w 0x8c07f81eb0c1a 0x63688053007e 0xbe09480a90255 0xe409480cf1409)) (q (w 0xd641e58299043a 0x13e40f5860d0802 0xcd401f81a90002 0xd3c48340538046) (w 0x5761ad83848253 0x14c21a8c0530802 0xd8c4da89eb0dc6 0x24844a488650802)))) (q (q (q (w 0xd461a8890700a6 0xd9c48f870d1165 0x13e402983510802 0x14e011803f0002) (w 0x8c1a8c4f91aa1 0xfc00080530af2 0x13e42bc8d5080a7 0xe16011803f0002)) (q (w 0x8c01f83510001 0x1046065862a86a3 0x23e44c5836708f5 0x1b8c39e89b4888b) (w 0xd442ab838513d6 0x27ac3718a128893 0x42248411088a 0x16741c284010046))) (q (q (w 0x14e029803f06a2 0x262a1a8c6eb13d5 0x26d409280cb18c6 0x30c40ae81a9066a) (w 0xd441878053019e 0x427c8401070a 0x60f58023007e 0x2e2c6c78ed511b1)) (q (w 0x236444288768047 0x1a1c0118d8f1daa 0x1524533402383d6 0x363c396872f0c4e) (w 0x2edc011803f8e26 0x2b041b78c3d1862 0x1c4c64181eb05be 0x8e000860d0606))))))))) (q (q (q (q (q (q (q (q (w 0x2b40d484fb19b9 0x136c37740538eba 0x6ec07085ed02bb 0x1e643d481df0006) (w 0x1fcc3f282191912 0x192c55f8ed50d76 0x363c01f8ab10e5a 0x1c4c641802301fe)) (q (w 0x30c45db80010c1a 0xb7c18181eb061e 0x197c40583468007 0x5745fe402384ae) (w 0x38401181df0b7a 0x23c43cc87a11b96 0x2b043b8876f0ed6 0xc0c61e81eb061e))) (q (q (w 0x14c48f402385be 0x3863ae891e80a7 0x155c4ca8f7512b5 0x15e418780cf00a6) (w 0x7ac00180e10ea6 0xd640008685160e 0x30c44da82df1582 0x2222029c00303d6)) (q (w 0x3843a985791ff6 0x14c4da82df061e 0x2c1c00086850006 0x2b041ac81eb1862) (w 0x11fc284400385be 0x2e2c4dd84bf11b2 0x14e0c781eb0d0e 0x2cfc0f58c311369)))) (q (q (q (w 0x1f6c6e040e18006 0x1d4c2ab85810b2a 0x346c02989b10eb6 0x251406c818f132a) (w 0x434280e11112 0x30f40f5830f176e 0x2b041b783590606 0x18340018b3f05be)) (q (w 0xc5838b3f123e 0xf441ea85ec80a7 0x1fdc2b88bca82bb 0x3d643ce879b0f26) (w 0x6ee5868c290976 0x33c1818c3d0075 0x7ac0ae82df061e 0x23c201dc60d167e))) (q (q (w 0x7343b884290552 0xa0efc36f03a6 0xee07080530076 0xc042ab870b1709) (w 0x8745e981df0046 0x1a1434382ab0432 0xd641818c3d176e 0x7ac0ae82df1582)) (q (w 0x23c446a87708047 0x1d4c2ab8bcb03be 0x6401189b10eb6 0x4342833506aa) (w 0x2cfc070815d06b2 0x6ec4a38a37016a 0x14c07f803b0a76 0x30f4560836f0006))))) (q (q (q (q (w 0x30c416f830f0606 0x247c0f5860d176e 0xe0018b07167e 0x3144614813d0b25) (w 0x89444940238ab6 0xf5c268403b91a2 0x3864e585b480a7 0x13d452541bb80e6)) (q (w 0xd460ab89b083bf 0x7e40e58269044d 0x239c1758f6f1f6a 0x21741ab89b102ae) (w 0xe1648e8903041e 0xd5c0ab82cb11cd 0x240c107885d1362 0x26cc48e80a3110e))) (q (q (w 0xe144c3891d14b6 0x83c42e83508597 0xca4473891d1206 0x284c4d842cb8596) (w 0xe1614a827a86a3 0x240c4d8871306a1 0x13e42da4351930e 0xc0417880148803)) (q (w 0xb2c1998015974a 0x3ed417e8d768823 0x1d744d983710822 0xd4448189b10e26) (w 0x3f642f044118596 0x10a626384c90b6e 0x16d4039854d0929 0x268c168857d0852)))) (q (q (q (w 0x46c53042d18796 0x35da214c3c71a66 0x26cc21482d106b2 0x1c4c7da82fd060a) (w 0xb2c19983511362 0xccc00a84111206 0x94c4d240158596 0x26c41aa8019002a)) (q (w 0x3ed200ac9030596 0xd419683511c92 0x3dbc165801511ce 0x26c200ac01511ce) (w 0x564818015167e 0x90e1218353023d 0xdac2a48ac70f55 0x26ca165cd8f16a6))) (q (q (w 0xedc1d982cb0486 0x3fc00a894110ba 0x90e05189871362 0x239c08f8f251365) (w 0x90c7da83531ede 0x26c400a80a3130e 0x90e1a7891c823f 0x90a08fc015023e)) (q (w 0x47e00a811f031a 0x62121c3530029 0x90e32382431ca6 0x221c0658acf130d) (w 0xcdc1808243023e 0x54176811f110e 0xf9423840159362 0x90e05c8b44823f)))))) (q (q (q (q (q (w 0xe0410e825b0e59 0x17343bc425b808e 0x3aac154829b0ee2 0x341c72f879703a6) (w 0xb2e0f580471216 0x279a020c041193d 0x87a168c4bb0dd2 0x165c0c4804b0542)) (q (w 0x173c1f687f30f06 0x361c3c48065179a 0x213c75c873316ba 0x1082032c5391c1a) (w 0xd3c76c42fd869e 0x1e240e143059362 0x70e17087290176 0xd4663183531205))) (q (q (w 0x51c13b8bb304c1 0x2f544e987290176 0x1e246dd8b171c16 0x24741a88019131a) (w 0x22a44a0885d060a 0x8fa130c9b1002a 0x456086fb06ca 0x986130898684ef)) (q (w 0x62166c2cd0031 0x19c400c43058cf2 0xd4e127835686a3 0x621aac67b0031) (w 0x93c125426b84d6 0x91e12782468497 0x6216dc24f05b5 0x93c34042c98592)))) (q (q (q (w 0x1046339801886af 0x62210c24f0cfd 0x93c03042418482 0x9a6134801880c3) (w 0x62214ca730031 0x93c64942c18582 0x11261278d24888b 0x62238cc4d0031)) (q (w 0x39d400c447392fa 0x11ee517801888f3 0x20021d2c3a50031 0x3ba400c4487849e) (w 0x12fe12788ba892b 0x62264c24f1a25 0xcec00c44db9436 0x1476127851c8677))) (q (q (w 0x62234c4690031 0x93c21840199a6a 0x116c22f84cc849f 0x116e23985da8863) (w 0x2462239c8a71241 0x2e644ca452d8f9e 0x235c5d189508a63 0x156e0658f1e8a9f)) (q (w 0x22222c0c45d108d 0x1602298c8e90a62 0x304578459d8022 0x170435840c187da) (w 0x2bc42ea8657096e 0xf0225bcc2b0bae 0x14b44c143c187da 0x2374051886c8a5b))))) (q (q (q (q (w 0x229c47645cf91a2 0x2ec25d45ed8f56 0x186408f45ef893a 0xfee26583fa823f) (w 0x1672120c2410c89 0x54454459d8026 0x28605087908c4f 0x196e00782f71781)) (q (w 0x197e43b80a3129d 0x2622338c60f1a99 0x234a339c8890146 0x19e60ae889503d6) (w 0x26e233dc97b0f6d 0x123409f467f85a6 0x22b405f8ad2827f 0x2572340c98b03ee))) (q (q (w 0x22b44328c5b1006 0x1f2c4d446b183ee 0x1cb42a487e50c9e 0xdfc3be87130e5e) (w 0x2c044a488650d62 0x22b41508ca71b1e 0x3c42358c3b703ee 0x248435886bb9f8a)) (q (w 0x23aa358c9b5114e 0x18ac4cb80d9057e 0x57c14d8bea8d7b 0x2ecc4ec80410846) (w 0x57e311894910ca 0x53c12e825f0845 0x1894333815f0262 0x1af42948cd30e62)))) (q (q (q (w 0x346c08580b5016e 0x1a044ae804715c2 0x22b43588b171242 0x4a44da871303ee) (w 0x22b43588b171242 0x27e4456412983ee 0x41a0afc9b503ee 0x34e069825d816e)) (q (w 0x1ccc323815f15ad 0x57e09489b50a82 0x364409446818f96 0x59c2b846b1936a) (w 0x2574023810b13fe 0x4a435887770ff2 0x7dc45689b51292 0x22b475b8c948d7b))) (q (q (w 0x27fc2b0847303ee 0x57c35889b50d7a 0x37a44d4415f8252 0x2572239c9b50d02) (w 0x57c29f859708ee 0x334a094c12908e6 0x224245415f9cd2 0xc9c18b8c1488e7)) (q (w 0x1dcc3bc88eb03d2 0x22b465d8771043a 0x1586432894903ee 0x42414d883913c1) (w 0x2fc2b087cb008e 0x25240c0818b1fd6 0x2f145f389210252 0x22b43118047136a))))))) (q (q (q (q (q (q (w 0x57c4c5895d03ee 0x57e0948529031a 0x20f42dd83dd1e09 0xdc233468189ea) (w 0x1f6c49d824f0dbe 0x7142bb8677120e 0x11d404485b70fde 0x129c26983dd083e)) (q (w 0x39a405a85d91cba 0x265c06c8e630212 0x22b402386230d02 0x5fc4a4875f03ee) (w 0x262c4ae815f0252 0x63449040379a86 0x4a201bc129006e 0x8e45f54089831a))) (q (q (w 0x1cc40a085490586 0x16dc2c385031666 0xe2c49387130922 0xc9c1a783cb120e) (w 0x1ac3be87c306fa 0x252443282990536 0x24843af88eb02fe 0x93e05b89da8283)) (q (w 0x229c0a08ad90ac1 0x93c0c58181006e 0x1d7c3118681132e 0x5fc0af80891242) (w 0x257402389b50252 0x20a20afcd431316 0xcb433f89270b0a 0x24840af88ad05a6)))) (q (q (q (w 0x3fc01b88eb0112 0x151c2b6895c806f 0x22b44d4894910ca 0x2264da803703ee) (w 0x15840ea840d0621 0x4f405e81050ee6 0x219406c8109028e 0x62c0c089211292)) (q (w 0x5045dc4105849e 0x42209ec921114e 0x4f406c81050292 0x25740238681132e) (w 0x6040c580891316 0x26a430c817f0d6e 0x22b40c689210ebe 0x4a44da803703ee))) (q (q (w 0x7543318aca8113 0x26a430c88a7020b 0x7dc456818d1242 0x14a409489b5006e) (w 0x63c09440378112 0x90c1654037806e 0x2afc4534089808e 0x4f60b3833e8253)) (q (w 0x6f20a0c36511b1 0x1ac63a415f865a 0x1864051806480d7 0x62e246801880cb) (w 0x229c0ea86631c5d 0x90e157893e837b 0x31c2165ce8707c5 0xdf65ea82a70c3e))))) (q (q (q (q (w 0x32c064845d1e3d 0x199c2fd88d8881b 0x1cbc39986e30e22 0x4f4271445d9b76) (w 0x2d2c2828ce6827b 0x119e0d9870d0e7e 0x17440ec81d11b01 0x32c15f45058ba6)) (q (w 0x1dfc06389528ac3 0x3b8a063c6b70bee 0xeac51e457789ea 0x26547c889048b0b) (w 0x24040fa467f9112 0x105c67b8807181e 0x1b0420bc65903aa 0x19640ea8619153a))) (q (q (w 0xa3c4d946b18556 0xa3e0fb88ad10ca 0x32c19a84fb166d 0x175c37183dd167a) (w 0x229c0ea866318d6 0x26a430c80371116 0x1af60fb88ad12ba 0x7dc456828f0d61)) (q (w 0x12c435e88a71366 0x262a147c9b51352 0x25744d4828f037a 0x6f60fb88ad136a) (w 0x6f449089e50d75 0x22b44da89a90c32 0x31dc4d9428f83ee 0x7dc45686b1806e)))) (q (q (q (w 0x23aa35dc1bd1242 0x1aec4458113051e 0x6f60fb81bd1242 0x2582147c0b519c9) (w 0xa9c33d46bb8c8e 0x6f233dcb170d8a 0x151c39886470bb6 0x277a0dec9b51316)) (q (w 0x32c0de46bd866a 0xd3c48387130d7a 0xb544d941bd936a 0x26d40de888b006e) (w 0x6f620989d2806f 0x3f1448387ab0d8a 0x7dc456894910ca 0xb564da80371242))) (q (q (w 0x23ac08986b11115 0x22b401b892105aa 0x11fc4a5403783ee 0xaac32e8c2e8227) (w 0xb5619886aa83ef 0xcc64ad8df11329 0xbe027802f1cc1 0xda355c42b0f69)) (q (w 0x20ec44841398272 0xd641b3835b006e 0x1af606788248d63 0x1512368c5ff0d71) (w 0x1b4c11544e789ce 0x1d7424888f70796 0x1bae5c785b68457 0x4237dc7db1481)))))) (q (q (q (q (q (w 0xbc45b684830afe 0x7b45b844838e02 0x2242394c9d909e6 0x1dd6455876b98c6) (w 0x31a3c2c893069e 0x189c37183f1080e 0x151c7088a130fc2 0x135c2588a5b006e)) (q (w 0x22543c487f3101a 0x22ac3c28dbb1c16 0x31c3d58774818f 0xfc63d5876a818f) (w 0x1c1c41383590d29 0x223c1cb8fda8d2b 0x1c8c70886270d2a 0x22ac2a383f106a6))) (q (q (w 0xdc1d58823112a 0x28c43484b114b6 0x31e06388a10f0a 0x227c1f8c6830c55) (w 0x2cfc4554683818e 0x63453a86828d2b 0x15e40ef8869019e 0x31c44f84a51fb6)) (q (w 0xdc1ac88ab0d2a 0x77e1ad888f06c2 0x109c44c8b231149 0x17c26986f70bc2) (w 0xc940f0824d04d6 0x42c08680cf016a 0xa644e6807f0106 0x31c44f818d1412)))) (q (q (q (w 0xbac19e83ab06a6 0x191c389872f0a52 0x223c3818b93139e 0x189c3ac835906b6) (w 0xd740ef88a10e72 0x208c44a88ab06be 0x17e1b080370d2a 0x227c02f89f510d1)) (q (w 0x17e1ad888f018e 0x223c041cc1b02ad 0x2c0443480cb1d8a 0x208c44a88ab00be) (w 0x6ca02fc0c7113e 0x93657581df8cce 0x5a40b28daf1141 0x93401b837f1a02))) (q (q (w 0xab414e8dbb1b1e 0x225401883b70766 0x63444c8a111046 0x9ae4c68a08849b) (w 0x2b1a19ec3971076 0x14d42a4835d86d6 0xdc5a98dd9076e 0x28440c6824d067a)) (q (w 0xc0c4488823112a 0x9344f98868849b 0x1eac17680c7113e 0xcf602f88911156) (w 0xdc37e87370815 0x14a43978b53104e 0xdc2ab8d02884f 0x228407484831286))))) (q (q (q (q (w 0x13447268459084e 0x208c44a8a150952 0x224445587ab05da 0xcf4447889900be) (w 0x3a6063889f0196 0x109e41188950e2d 0x1344241cbd707ad 0x1a0e06584a50e02)) (q (w 0x199c392819111b1 0x36ec6c787370e5a 0x189c1b283630bee 0x22842038c1b104e) (w 0x109c01b87230d06 0x227c411889501d2 0x224445587ab018e 0xcf4447889900be))) (q (q (w 0x174452887e081d3 0x198c30b872d0dc6 0x227c06580e9114a 0x224445587ab018e) (w 0x1172074c89900be 0x363c56385f90a92 0x209c15683650d62 0x63460d83b70c4e)) (q (w 0x223c07488691422 0x1eac4118895067a 0x3a602f88911156 0xedc6c78413158d) (w 0x1dc219ec82706ca 0x326c2e8441383a2 0x1cb42a481d90dc6 0x36ec33187e1136e)))) (q (q (q (w 0x93444744279b1e 0x208c44a818d067a 0xa743338a0c849b 0x15044508b0f1d62) (w 0x21a427d84f7032a 0x1eac45580e9049a 0x208c44a805f1122 0x13ea02fc0c7113e)) (q (w 0x2cfc44840e9967e 0x17c44988ab069e 0xbac1938b1e849b 0x117412988a488bb) (w 0x229c455834f1122 0x31c44f805f1126 0xdc72d855484a7 0x189c1878a8903c2))) (q (q (w 0x224416f88ab157e 0x223c22ec8a101b2 0x2afc313875f04a6 0x21a412684f51132) (w 0x229c063889f01d2 0x224c455834f1122 0xffc676424d80be 0x2a040f086bc84a7)) (q (w 0x223c19382eb1956 0x2cf468088a108ba 0x229c063889f0062 0xd3c44888ab0e26) (w 0x117644c805f1126 0x17dc2038edb19ad 0x224c3ad80c7113e 0x117475a806d00be)))))))) (q (q (q (q (q (q (w 0x22444558713114e 0x17c449875b069e 0x8ac6b685ba818f 0x2cf4449875b147e) (w 0x1c4c063886919c2 0x224c1a788911156 0x31f2063c24d00be 0x229c4e78a690c8e)) (q (w 0x224c1a788911156 0x31e063803700be 0x22440638abf0c4d 0x224c453834f1156) (w 0x9c44c405f80be 0x189c45588a5113e 0x7de0fb891c818f 0x8ae15384451239))) (q (q (w 0x7de48681f7123d 0x2902126c59b0dad 0x8cc09644458b0a 0x2f92096c3410686) (w 0x19442e9445d817e 0x16b433445558b7e 0x1a8c77345859a66 0x16ce0ea85b28b5b)) (q (w 0x17de2ff860d1149 0x2e0a334cc6d1149 0x114c4c146838c32 0x2fc26046959232) (w 0x68427c89ae8d47 0x1af60ec8a248d63 0x3ea383c409080d 0x43e0b5810f0c56)))) (q (q (q (w 0xb9c17280250ee1 0x94250841282d7 0x238a209c6ef0ba6 0x1c9647f898f13c6) (w 0x1aaa200c5730801 0xd041a1823b0262 0xd06339891e8263 0x2aba2e2c5c51e65)) (q (w 0xcb45b546ab8a9a 0x1bcc38c888c8ed7 0x256c63188108eeb 0x1e3631188d68f0b) (w 0x2dca3c8ca5b1941 0x1c9e7e685d90e4e 0xbac3938c8711e5 0x188c5b187cb1972))) (q (q (w 0x1e44252860d062e 0x18643118955006e 0x2fba393c62312a2 0x188c01b895b1246) (w 0x1c9e30687270f1a 0x31b455e87cb16c5 0x1e3631188d7006e 0x23ca179c2f31f8d)) (q (w 0x2dcc25382f318f6 0x1d443386850bb2 0x135c3118b63080e 0x18343c683170e4e) (w 0xdc3c880370e1a 0x188c30c8955192e 0x1e3607388128e4f 0x2cc07380f310fd))))) (q (q (q (q (w 0x1196257831708ca 0x176c32389cf1021 0x1c9c3118c6d121a 0x1c9e73f89b0895f) (w 0x12be31184af12b5 0x83c3078fbf12b1 0x1e460d580988c1f 0x14023cbc28b0c89)) (q (w 0xcd460140f381e6 0x249c1dd8d748f33 0x1e8e3288e2c8f3b 0x1e962fa82910361) (w 0x1e9e49a82a111b1 0x133a1d0cded0741 0x1ea625384fb0a96 0x1dc411c82e71845))) (q (q (w 0x1f7211cc77911b2 0x2afc3c48dbb1c16 0xdc66586d5176e 0x33cc1bc873e85cf) (w 0x4023c4c7f30552 0x1c5c48c898305ce 0x269c01b893910aa 0x215438b810285cf)) (q (w 0xde2081c0371272 0x2dc068830d193a 0xdc2578c2705c6 0x220c27d852285c7) (w 0x3a443c4855705c6 0x37d4294875f0206 0xb9c3ef87f316a6 0x215438b89190e1a)))) (q (q (q (w 0x40e4d280371272 0x40a0efc1df006d 0x38746c781df097e 0x14ac0114103806e) (w 0x8fc040821c8047 0x40f585f70103 0x83c42a89a51076 0xd641b28c1b0e6a)) (q (w 0xec43628dbb11fe 0x215449c8ead162e 0x19ec4d38103054e 0x40e42a8939134e) (w 0xda0efc6f91669 0x1d6401b42e38af2 0x142e5846685cf 0x1d8c35b8361125a))) (q (q (w 0x23e438c872f0e6a 0xec2002c3ab015a 0xda40cb8187139a 0xd8449688490766) (w 0x1cd43b186b711f2 0x61e00283ab015a 0x3fc0c38aa90289 0x1c643978529000a)) (q (w 0x175a002c8f906c2 0x342a0a2c443088e 0x61e18589c518ba 0x164c487ab0009) (w 0x144c48bbd1869 0x1eac6b488f8800b 0x37a4743805c832f 0x299447c405d9b1e)))))) (q (w 0x1d644c485410f56 0xda60028037015a 0x9844c181971311 0x212449f419786d2) (w 0x18444c482af125a 0x2b2157c983032e 0x98400280370eb2 0x369855e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(1,56628808704041),(2,116556756058177),(4,14942159955973048942596),(5,7969961829219655180343),(6,990910679573102745),(8,128657491853459),(9,128657491853475),(10,16107511920),(12,77380144857966262831267884),(17,69825498669141),(18,454903697558937605),(19,4612194980717128228937),(20,255046176679795873351557554192),(23,534854781291855228594036088977),(24,1630311),(25,1144045712696524903),(26,106115154387097),(27,2080894),(29,7084238822330750910504),(30,8117526766915173908577),(31,38085775508343431981654062),(32,3837125451857222901777),(36,9740061028098951421956),(37,9740205143287027277828),(38,9740205152083120300036),(40,10201727113),(41,7969952822022749978770),(42,11275534473),(46,309515538777255950176831512580),(47,1376296),(48,13691363373),(49,831929862539108765277960527919),(50,2535578529554214724636926701543430),(51,17614238548354468232217242232575541252),(52,1112514466783338649),(53,311994441502579271313374969862),(54,140203907735654),(57,9445732883617782431840),(58,135255903748198),(59,9076626847212990783590),(61,16949563708186773108130061673681698820),(62,11678236816),(64,1405099412452998472788113635085833565112614918),(65,37781367125941306433798150),(68,17282053243864954479743712516745928710),(70,65289927187904619238072468),(73,77379443782596875762671712),(74,9445732885817342435424),(76,72844274606351017906864224),(79,3800484196077745479725),(80,14757800630218742456341),(81,5704785945),(82,31133566489232894897692717),(83,382838407610703891),(85,74357387474467635791880370),(86,17181605972),(88,68727060865092),(96,3837377677625611460613),(99,8855464092655132876840),(105,47830903496723),(107,3800470681981268074546),(110,14456693229382109350876470473903882244),(111,135255903486054),(112,633897843854618839655090618464),(113,10256777044239291965458),(114,66195256380948201331654803),(116,977398227396436027),(120,74356059178275094559613072),(121,8006711170294772555873),(123,819742003801809042),(124,963857191877664914),(125,963870386419859607),(126,963870386419851410),(128,125357278396474),(129,8412165693312111845417),(130,4612154448320146022441),(135,66498779211523657947078752),(136,7121271975399778410649),(137,37783101295545512528027689),(138,4169450606597618663441),(139,31133566426178101128306720),(141,10805747849),(143,20771236167982058295444023554628173828),(144,100616656592968),(147,3800484178484351311913),(148,106111261614139),(150,20272877059324789673911444252771090438),(152,20272877059324789673911444252838428706),(153,2109620689871344523598971118075908),(155,120409073926299),(156,77380476912861037133086816),(158,20937491106743614927114551351960977474),(159,9445818459157326856288),(160,17614096549201299612075528565802795014),(162,468429892020183076),(170,1107955334167093303),(171,37783064226396087712546822),(172,391847256132952095),(174,57181517406246),(175,106115154387046),(177,77379222417164391754752096),(181,8052366698602980249047719064313862),(182,9445723872017259429983),(183,77380144506635458681217086),(184,75566055071195379098968215),(186,31435871794170939535073345),(194,53332622876703),(195,65300516050693242620359145851237744646),(196,14462684238689358585862),(197,633898146676459623464479490092),(201,62128917282833),(203,1026937268910694444),(204,436871705521209361),(206,14499631789826468495405),(207,106114550341785),(208,95668317397088),(209,106113677910112),(211,88520954880096),(212,106113677860960),(213,106113677795424),(215,463903200232415267),(216,130855172620390),(217,8523849836),(221,77380107892409523036618848),(222,37781367125934158937137158),(223,83571407069208),(224,7932955736240964255868),(225,170158465473165612266191174264539102650374),(226,163425918870836021505156055048),(228,1126035160867070115),(238,1393944955634237999951901235275096629882961924),(239,1130507972424163494),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109418018),(251,8855301899839649194025),(253,92919941062758),(255,100616656707686),(257,100616522457190),(258,100617059360870),(259,819750800968704162),(260,783718705347706983),(261,819750800968704103),(262,819750800901554279),(265,16624574878776449472577556),(272,12953509909),(273,65288230010875998232559764),(274,100616656592982),(276,6494015113544400576534),(277,1080969466973888553),(278,4381478376976922017968844339339314),(280,589316889170314816692704206903),(282,36876222476907902646214701),(283,30527553908795554704728099),(284,1360467971391464294561896375284919268213309444),(286,508963389520060457),(287,311994743918519630106273644550),(288,9224444023324233981996),(289,37783101295528469560926214),(290,3837251568588969656337),(291,837765199679471661),(292,1108016363505762406),(293,1053944579064422445),(294,77380144857966263838416992),(295,47830433685512),(297,3837386685926860963862),(300,1026938926835900512),(301,309521885896094869760757776409),(302,17593863946259),(304,16107864176),(305,454914145738465353),(306,9076798001594171441248),(307,120960709206169),(308,11879669804),(309,1080956273908097049),(311,963858841145106578),(312,17281708413190526589696146536373886992),(315,20937612825962454552002593323711856646),(316,69822948196399),(317,1080995317913337959),(321,783719254499467401),(323,563017030879158357),(324,4169459613797343404077),(325,100067035119783),(327,671076481015029785),(331,4169450606599229251601),(335,4169459613798752444461),(343,1026937270857007169),(344,1071974371340607590),(349,18611342099258987767647473687058432016),(351,12953510036),(352,132503030710316),(353,34088820228122),(354,132503030800542),(356,106114751733804),(357,20771337619650505298670600593571422214),(358,132503030800428),(359,9445818464105128927276),(360,267426484283608800524065120276),(362,100616656592998),(364,855785096552431639),(365,8855234388183416438829),(368,3837377681477190623237),(369,122609975935072),(371,141303418437728),(372,14499402080404331839506),(377,1108005918950777015),(380,131954348261434),(381,69823350890521),(382,1080970021830525025),(386,132507057627180),(387,3837386676579804274711),(393,38085332736931222906052649),(395,16577388646),(396,9076545751630419378238),(397,855785096552431766),(400,15905824860),(401,529893954153925386906538664009),(408,7895778488877669212257),(413,6715416575933127229484),(414,37781367125939106739388422),(415,311992929976338370547667189790),(416,116561118691452),(418,941360630995689542),(420,6174711875),(421,125352849211477),(424,132507057872940),(425,12886425645),(426,130307497500716),(427,1067481769849749549),(430,21104029957138175038355044267867873286),(436,1026937269716156481),(438,118477903409939807010488338),(444,14462819345579271913478),(446,37783101124391132622823430),(447,311979932621640291905047756806),(448,328785315336847385),(449,106115691405456),(450,1080995317913477223),(457,7933059288241168408631),(458,1108016364579504230),(464,58035486835507955630366878),(465,1144019871287689398),(466,1058443780108345388),(467,106115086368822),(480,18777455066106893084544300493750681606),(484,8191327264456335106151),(486,10872832067),(491,13221773458),(492,13355991186),(493,14161297554),(497,2150175605558333572413412574863366),(499,382846103521140741),(503,97926090784102505085403161),(504,7933059299787986960443),(505,11953940565911115702276),(507,14228750533),(508,8412706208291262996684),(509,125359158239381),(512,77379370009135226016702560),(513,277330608654923735874344075313),(514,4169432559761368489989),(515,1753287),(516,16577650790),(517,17114783846),(518,117108861214785),(520,130307900350508),(521,36264869868749403548497216226461729748137172738054),(523,2555863418060517845855463002185769),(524,105785658232683075817701406),(528,1080994218401955885),(529,328789163828871193),(530,16107503721),(531,37782769240634239981469741),(532,1085468676608557100),(533,1824016129241743426),(534,75566940523918666772398258),(535,13758644370),(536,1067471873238515917),(538,137453383598263),(539,135253218680934),(540,14698168466),(541,15771910290),(543,53332018855961),(546,72844901930774556155052072),(548,128654337433645),(549,508966138500743215),(551,62129319977027),(553,1026937271796539457),(557,125908712448044),(558,50033483800601),(561,132506520682540),(562,542273052130951433496960876568),(564,1085468126852464684),(565,3800421132487614685207),(566,1062975420973621397),(567,824247802519543932),(568,125908377247788),(569,12396716473473078755361),(572,1085497816954929196),(573,15772459052),(574,8523374642),(577,1126035160867315858),(578,1108016357062533159),(579,1026922978011217965),(580,12396716465226405969936),(581,12396716473473078755344),(582,132505178579040),(583,391847256132993049),(584,132505178087520),(585,77380144857937673381552225),(586,8744788135112648163372),(593,14647120165776485146642),(597,6107603012),(601,2535551291548029593500162503868422),(602,3837377677628765667349),(603,153824911860972945420415869905207971332100),(612,130307430506541),(621,9445818464107209498668),(627,30528771529025054149287942),(629,1085496715094859878),(631,74356907868122320521814168),(632,4989928379747691700921602983436329),(634,119311441764448),(636,119311441272928),(637,119311307055200),(638,9076856545638199115939),(640,119311374155873),(642,17946687563788653775548177312645267462),(644,53332421509152),(645,4169450604950028886052),(647,18777455066105684232466624513134764038),(654,1080961228623568941),(655,1107991623957405735),(656,100616656568422),(658,77380144776890474221011040),(662,1026937276159164516),(664,7896026202251075575849),(674,3984951630217771237382),(677,121510733455456),(678,121510330736736),(679,7896026158266650681369),(680,121510666272865),(682,481942341511651364),(684,180759195041038193900940091401),(685,117108861214744),(687,4990005136562566303963223368908820),(688,117110941868185),(689,12550865044),(691,4575256456572764086313),(692,68725584339012),(694,2535551292152824576236997109293062),(695,163424709612975018497682907156),(696,12913288357382577635358),(697,122610245099616),(698,140202699612256),(699,8191322759757196058720),(701,122609976205408),(702,140202699120736),(704,89070643593281),(705,1004422578033639521),(706,5192893616969057504202394837459040),(707,1144036915530088606),(708,141304291786849),(709,563009882509910036),(710,1126018118638256230),(716,122610379333728),(717,122610379268192),(718,1053962173263577153),(719,122610378874976),(720,122610110832736),(721,122610110439520),(722,122609573568608),(723,121510599204960),(724,130300651741276),(725,141302076940384),(726,9224457534123116322991),(727,3468379729264097042454),(728,9445732885817342951520),(729,3800484189480675549225),(730,9445732885817342558304),(731,9445732885816805687392),(732,141303351869537),(733,9445723876418527690848),(738,468430990793285667),(739,132507192090726),(740,1360489753783627899612408929167579705587580932),(742,34636696854536),(743,954868686333870134),(748,1085496168426414285),(753,72844901930778955745706080),(754,1260133678297417650244413267080431723813584900),(758,4295442476),(759,6174711827),(760,140203773485158),(761,140203772993638),(762,132507191599206),(764,11275149415),(765,468430992672546863),(766,38387564223371075929284681),(772,1085484072456200288),(775,131948442607657),(777,117110337642592),(781,572024228724326431),(782,508966138030923824),(784,1080947480499396632),(787,16107044904),(789,990910129816895584),(791,17614238565688953697295518918458474502),(792,61030076661810),(794,5354835941247647345186498911862800),(795,106113073102872),(799,171519927288423037495257033114416967073817),(801,508960090381361169),(805,8389533803),(806,508965588677648429),(813,609123930094064863661878567015),(815,116558433681473),(820,125355600715876),(822,62126769414169),(824,4058747620859629346857),(825,116558434107457),(827,132507057823788),(828,819747498138329155),(829,309514328707733705427297574918),(830,4169432591648816554031),(831,7896044216649584721975),(832,5192841617139735033746291780296712),(833,11275149413),(841,9445818459157528182828),(842,1026937276158959716),(844,69822948237354),(845,13503584177088541573166),(846,391858252256043027),(847,130854165962854),(849,50583239688217),(850,7121267469050499432550),(851,436884901674221599),(853,8449581680390569566304),(854,14295916706),(855,1108018015256232038),(856,64986551989824697419333728),(857,1144046262788374702),(858,9076883580981200863334),(860,311992325771710000214114377734),(861,8744211601234835382313),(862,269901457261869364899290955782),(866,35737819275309),(872,38084963802051399995957254),(874,572013781484757033),(885,5192893617573040740123594890412128),(888,534854480019477870189562626149),(893,72844901930778954537574496),(895,554003234286264358),(898,37782510828580774588293126),(899,16577519718),(906,4612154448318535409700),(914,68916667762267005419028505),(915,1067479020398936176),(916,1508141751975410315775010818779060843845543889440298024964),(923,4538362960727824130103),(924,37783101124391132689842182),(930,1126017018992451753),(937,1153061708313116862),(938,62870636635070971071570060),(940,141304358903904),(942,141304358510688),(943,141303418986592),(944,468414498118836241),(946,1026938926835900564),(947,1107991623957405862),(948,977398227396452477),(949,7932969247040450404496),(950,1751958535203815490),(951,14499438098204019703812),(952,14647012050793696116740),(953,163424709428498568361369796612),(954,63778142467338109878493239),(955,1806001730732261442),(956,1783450743219552262),(957,2150187987981889525463080228667396),(958,1841997538375368710),(959,463924643527991334),(961,3252489),(962,12952707144),(963,163424709612943488351884935172),(965,309504959495724688157089972230),(966,8412539545414075080804),(967,1765436344710070278),(968,72844901867707118069547104),(969,1805968741356404742),(970,1825629815405912092242252031639556),(971,75566645439072126056595623),(972,12953264275),(973,3252503),(974,77380144848935422935883872),(975,4612194985665400012845),(977,36876296263883097972891693),(978,1085476374666666086),(979,144295842289531851777725856260198034964486),(980,986405426651365472),(981,1531948),(982,3252519),(984,3350823),(985,3219755),(990,75564874056177465191743555),(991,46734747738132),(992,311980235037580650697946431494),(994,3350847),(995,212945636025510547506212257796),(996,4169419077002918731817),(997,16175112236),(998,3252549),(1002,120960776315042),(1005,132504104607902),(1006,277332120402588647808542720046),(1007,1783483732595408962),(1009,15053020601789300105250),(1011,128657491853511),(1016,163426825565241273669977767940),(1017,1769972933713297474),(1021,31133492715769044853112836),(1023,117110941622368),(1026,77379406902623926412902496),(1027,481942341511651369),(1029,262466260354309245034119086084),(1032,12952600634),(1035,9445818464105330450590),(1036,8191322759758202986592),(1037,117658617004118),(1038,105563989098560),(1040,74357830065706170340933734),(1042,463918595274227734),(1043,37781367125942955701280774),(1046,3984965150914137309189),(1048,7896035226495378194534),(1050,828762947690086502),(1051,68726255485005),(1052,2109551357974814757784663737139204),(1054,990910129817288800),(1056,7010591510958326489190),(1057,22541666271249),(1058,855784546461098086),(1061,8389304345),(1064,100616656584806),(1065,8892402629994643529824),(1067,10872832124),(1068,495452590638293065),(1069,130306959990909),(1071,77379443800611274406346848),(1073,619041354936859388411511070823),(1075,1108018015256494182),(1077,549493036112371767),(1082,4169432590550311477289),(1084,105563317854232),(1085,4362412049),(1088,1580821749363736642),(1099,1053962173263904832),(1102,837769594772398143),(1105,277331515939669833294700625964),(1107,1581100),(1111,130855172096039),(1112,9224480037822031609880),(1114,8389419105),(1115,990909026882715794),(1118,215511124738119),(1121,74355727132370470840049689),(1123,828759099802173449),(1130,3800295016303744548899),(1132,262470491963644309505084358662),(1133,563003834994483255),(1138,508963387439702057),(1144,14610105065593773359110),(1146,3726571092053426774041),(1150,2089268948371163109881464744124441),(1157,3800358072196287201305),(1159,32039744327097051387052036),(1163,360328107062009881),(1165,1148550408412930150),(1171,106115691372688),(1172,4320608862524291282464005604655240),(1173,1130522268021661844),(1175,563012082606866498),(1177,549494685379813411),(1179,1067470223769706644),(1182,1080995317913362535),(1185,999917878962176150),(1190,2535581002108972442637206718496774),(1193,495452590436966473),(1195,68726725288027),(1199,11342651539),(1200,3984951630217771065385),(1201,15053020599040051159106),(1202,262472306053458114634186244119),(1203,15369740493),(1204,117108324352147),(1205,262473817026188621641226010630),(1206,68726725288021),(1207,60480052568102),(1208,64986884076261718724296848),(1209,2089338275129389171431023705268230),(1210,463922444504809545),(1211,1360482944812509530284580905701204096400359430),(1212,4169459615997977010217),(1213,15089873537195483340806),(1218,1126035158719545490),(1222,1080956273908129837),(1224,118761551495316),(1228,69822679621663),(1229,990910679573217442),(1230,88860733674069567843188776),(1233,106114751733918),(1237,4888538616765982386726909710106720),(1245,62128917159968),(1249,391858252256043033),(1250,54429986775078),(1252,454914145604223049),(1254,277313379838514095941922979846),(1255,8389492795),(1256,15089733908562725355524),(1257,309507981847180723676328042502),(1258,77380144857942619103141947),(1259,131957302001709),(1260,262470491963644302907209203716),(1262,6510092350),(1264,25993897577256564964868112),(1265,572004985391734809),(1266,563007134804320297),(1267,3984965149814423920681),(1268,486445391383207977),(1270,828759099802067089),(1271,53330676506679),(1272,117110337847449),(1274,14295687321),(1275,7010587004609315938406),(1276,68726255099945),(1279,68725987065888),(1280,14832083052),(1281,15906611325),(1283,9224480051020600803506),(1284,4362469401),(1285,55617339782623201728323657),(1288,68725986828313),(1290,990910679572750483),(1294,454914145604149284),(1296,35737148137497),(1297,4362559519),(1299,53332622876737),(1300,14161477780),(1304,609131183648982553635815882898),(1307,468396903785209861),(1310,101715093749800),(1312,72844901930778955745534048),(1313,1126035160867201187),(1314,163424709612943488351683543044),(1316,53332018757652),(1318,68726255427661),(1319,990912329042010260),(1321,869295345141883032),(1322,869295345141883030),(1323,1783494180170465346),(1325,116556756066369),(1326,56631627382820),(1330,8389361723),(1332,69827377799213),(1333,1130524467246309524),(1334,117109935120537),(1335,55617339782617703767531593),(1336,828762948562657382),(1342,69825498636343),(1343,12953026618),(1345,563003284097548308),(1347,8389361715),(1348,69822948237334),(1349,51682885427219),(1352,51682885672982),(1353,292766415063457833),(1356,4169450606599229415441),(1358,59380540940324),(1363,69823350890544),(1365,64987621946024667106189460),(1366,12349366420),(1368,68727664943205),(1369,9445602264932320223377),(1371,4169428086949006385193),(1373,116012168552597),(1374,571992890495311913),(1375,68727060521005),(1376,463904850171019305),(1377,7932928714643804045465),(1378,4169401049959085973529),(1380,554002134774620196),(1382,83015275585556),(1383,8389492821),(1384,68725986992187),(1386,328785314464317460),(1388,3837138964855463813125),(1389,9076653869361651851427),(1390,9445818463005819019433),(1391,180759195041015678651917811721),(1392,328785314934104084),(1393,436889298781020180),(1394,454911396825079841),(1395,7932955736791659724953),(1396,62126769414176),(1397,2576128490155725788161253572739078),(1398,454911396825079828),(1399,1004356049392238624),(1400,3837377677627759034388),(1401,15301681255),(1402,83566776385560),(1403,563017030409297965),(1404,4169419070954866581540),(1406,486445391383535689),(1407,50583374045252),(1408,4362584089),(1410,508960090381426720),(1412,8412580091555622682661),(1413,15369609357),(1414,50583374045204),(1415,6510092336),(1416,65288783485260202073383065),(1417,64987511238522682488291475),(1418,887266306096152584),(1419,35737148137504),(1420,16845832340),(1421,60480052568134),(1422,62128917061677),(1423,1031443625975152818),(1425,463926292795432998),(1426,391847256133091353),(1427,74356833941526190025367704),(1428,1004359347591594057),(1429,255035597656455968619560566788),(1431,277327586008310771481005129734),(1432,67626139820052),(1433,15053106174029839482925),(1436,13503584177088541573183),(1437,1112510068736827588),(1438,8389607521),(1439,8389402683),(1440,36876259154194127336546330),(1441,490951190168395849),(1443,391843405828882440),(1444,54432134520902),(1447,7010591510958125113494),(1448,436896998315450393),(1449,8523849820),(1451,1080989263283986477),(1452,47834460635158),(1455,3984965149813551734820),(1457,16106987561),(1460,2190757759251249506933890869272582),(1463,71335072429967475556556808),(1465,128657491853384),(1466,207996898847158481117142654980),(1467,4685936913316762279977),(1469,3837377678728411848740),(1476,2576128491667288936085706539925510),(1479,9445818464106203160752),(1480,69827377856604),(1482,1071986469458567338),(1483,8191327264457341984921),(1486,7932955736791659724959),(1488,106114818842772),(1490,106114214813844),(1491,64684393799417097904922632),(1493,563003283963379743),(1497,2150158270166174178968100162125830),(1498,1085473624411103334),(1499,32439284391977),(1502,1876180),(1506,414377899861417989),(1507,1215534909826863055777139390102380245076197380),(1508,35737819144217),(1510,277330608654923735874344075280),(1511,1053962173263855674),(1513,3837170491702391414819),(1514,35738289020969),(1515,137455463973027),(1516,1159728594007875671700569129997916985918373894),(1518,3800484182881995169835),(1520,12013682812),(1521,436899744678412305),(1523,50583239335955),(1524,486413501519396881),(1527,4686036000755170156599),(1529,2576128492272046993798200480104454),(1530,3210062261837581459476),(1531,3837377677628094578708),(1532,20771662165440960689628557447109558316),(1533,463926291855884326),(1535,77380144785897674012991584),(1536,572024230469492798),(1537,12349284499),(1540,572019281995718711),(1541,53332018872345),(1542,1053962173263822902),(1543,486445941138989091),(1544,963857191877664917),(1545,609131183648982553635815882901),(1546,609122116668086099922378760200),(1547,572010484829003835),(1548,30829600855720030204313616),(1549,4612194961473527013382),(1551,1080992568060772464),(1552,609123930057148783290159931400),(1554,69823350923289),(1555,65965048824849939653355528919397318662),(1557,508965588745101348),(1560,69822948237350),(1561,163421989087109479419942584324),(1563,7583834129),(1564,1053962173263708200),(1565,69825297129531),(1566,12214222855),(1567,7971237063815741353522026489462790),(1568,69826572148783),(1569,8321974316),(1570,69825498406943),(1571,8187830322),(1572,819723306264944699),(1573,69827175915551),(1575,25692736069540179337207812),(1578,571989590349651988),(1579,100616656699544),(1580,35738087710761),(1581,35738087579673),(1583,105784551419031454325391380),(1587,62126769381408),(1588,8634071639123921993782),(1589,4612140935870721400873),(1590,15301681193),(1591,292766414526554144),(1593,508942496181854240),(1595,62126769381401),(1596,46734680629268),(1599,2147688455),(1601,100063745957947),(1603,571992890763747369),(1604,468400752277372933),(1605,62128917061673),(1606,62126769553449),(1607,572019279445581865),(1608,9482653343878499565664),(1611,8322359337),(1612,1076452127142633570),(1613,262470492258837264976979705860),(1614,22541666254865),(1617,62870636657588969543925896),(1618,128657491853436),(1619,35736879570961),(1620,8523849813),(1623,32439284260889),(1624,1466492),(1627,549473243359535130),(1628,137453047832678),(1629,468400752277348360),(1630,1080932084652253209),(1633,864746659497156672),(1636,414363603458793491),(1637,69826370822199),(1638,137455464046739),(1643,132506520862933),(1644,1085493419110473824),(1645,138002401026172),(1646,7969952812676766965910),(1647,69823350825001),(1648,101709120864280),(1651,277332120513260106701752254508),(1652,50583374045209),(1654,3837386685926659637270),(1655,328785314866995220),(1656,486447590608248900),(1657,277332120402588647808542720049),(1659,499956736397221924),(1660,57181517660167),(1661,3984965149814021595204),(1668,17593863921672),(1670,77380144785897670455730272),(1674,9076761955202013356184),(1676,563006585048506404),(1677,22542136057861),(1678,17614096549201299612075528564729053190),(1679,8412706208291128754380),(1680,4612194980716792324132),(1681,118779397026608461018873860),(1686,53330676473887),(1687,102266796204086),(1688,990910679572963476),(1689,106114550341728),(1691,1026939476592181396),(1692,436896996301938708),(1693,89070710726780),(1694,959368986084155450),(1695,572019279445549097),(1699,990910679573217433),(1700,4169459613798752591917),(1701,4169459609948582846505),(1703,4058752127208035762198),(1707,990910679707459780),(1709,508933148923707400),(1710,202679577162711057),(1712,819742003801809045),(1713,508960090515644448),(1714,508965588745117766),(1715,972894630655230105),(1716,68727060865083),(1717,68726725304412),(1718,14832083066),(1719,990910679573217301),(1720,3837386685927331012616),(1724,92366560567303),(1728,207996898847158477818741964804),(1731,53330676359185),(1732,118782532991115391225872388),(1735,1024091),(1736,8389402715),(1737,6789194545576788058167),(1738,9076798001594171441305),(1741,119988322720105807885680644),(1743,571991241496305699),(1744,391851654649405465),(1746,3800421132487614578713),(1747,40878142403238241188233617921160921126),(1748,1053968221517553861),(1753,11745296521),(1757,8389484589),(1758,14026997897),(1765,508966138500227081),(1767,132504104542374),(1768,468430992672432175),(1775,69825498669136),(1776,968391031162069145),(1777,69825498669088),(1778,486445941139071012),(1780,8389484645),(1781,68726725189652),(1785,6308945927),(1786,8523849825),(1793,3578997148809330630676),(1797,68725181620269),(1798,68726658211932),(1800,68727060791341),(1802,69827377897573),(1804,572024229798092847),(1805,529870376669163829950157144080),(1806,69827377897517),(1808,14295695507),(1810,68725986951193),(1812,563012082338439193),(1813,68727664902229),(1815,486444290798067748),(1819,941353489002733713),(1821,101166412513432),(1825,15368970365),(1826,436899746289295377),(1828,828762948092846232),(1830,1130529414847176891),(1831,454916894383218713),(1832,8322359397),(1835,57430765657770610398552216),(1836,4169459613248057319446),(1839,3800358068347996520473),(1842,1026939476592181401),(1844,16175161573),(1849,1112518866104737967),(1851,4685936917165052977193),(1853,14228095076),(1854,74356059205296692592320662),(1855,1085497817693896828),(1857,328785314934104086),(1859,68726255525965),(1862,1004359347591520278),(1864,2576168110887181895000464695066690),(1866,486444290798067732),(1869,1153054011731583152),(1871,4161200135),(1872,68727060832301),(1876,30239120105491),(1877,463904850170945558),(1878,35738087776304),(1879,563005484933226569),(1880,8389492833),(1884,563005485268770889),(1886,15301746793),(1888,3837386664484639416328),(1889,3726467505962992566307),(1890,12282175636),(1898,8389533773),(1902,16107995241),(1917,1053967671761666148),(1918,62126769496111),(1920,1053962173263577112),(1921,495452590638030889),(1924,334873742567327700226755282837327702073493),(1927,864780199165861952),(1930,8322424937),(1932,53330676391977),(1933,14361993223),(1939,549493036448129074),(1943,3837386685926861209608),(1944,7896044184760928911382),(1946,35738289020945),(1948,117110270664857),(1949,47833453600787),(1950,14462814868921438257198),(1952,563006585048506409),(1953,12550373420),(1954,3800484190580187258921),(1955,436884902143959057),(1958,55617339782617703566205001),(1960,571991241227903023),(1963,8191327264457341788313),(1965,14832099453),(1967,15302287460),(1970,490945691871977504),(1972,3726571101399275610120),(1973,3726656680789190975524),(1975,12282306708),(1976,3394583752918440534054),(1977,101713147510824),(1978,463922444504834121),(1979,60480119693379),(1981,8412688192240398573716),(1982,55531042127949),(1984,828762948562657443),(1985,57177826205703),(1987,59380608049219),(1988,125351036928044),(1990,102266796236867),(1992,391847256401567769),(1994,824241753258901528),(1998,1026939476591968404),(2000,1026939476591968409),(2002,31133566525269387625439255),(2006,3837377671030823256069),(2007,752157769398411337),(2010,1080981019430133872),(2013,57179973951495),(2014,1026939476591673491),(2018,68723839295543),(2029,118210252169369),(2032,1026937271796867172),(2033,125358553686116),(2035,8322359399),(2036,1026888892009996373),(2037,68725315903513),(2038,3800421126440300650521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda404f84271311 0x260c0cb892d0bfe 0x98400280371236 0x1c3c1654369855e) (w 0x2b43ac872d1b22 0x24b442489890cc6 0x260c0cb8005006e 0xda446e82af04c2)) (q (w 0x227c4fc8988800b 0x2ef40cb8983000a 0x65e16a8850800b 0x54a157c4330bb1) (w 0x202a165c0bf031e 0x5360a6815300b2 0x1c6467b83730e7d 0x3a1c6c887a682a7))) (q (q (w 0xda62c6840685ab 0x10461aa84110b39 0x1c2407a857b09d9 0x109e2ba803681eb) (w 0xb52223c443165d 0x256a16acde91a5a 0x1b1c360847f0cba 0x12be3798d4688cf)) (q (w 0x16ba006c4fb0019 0x3f1444844bf81b2 0x168468f45239156 0x34da295c6f30b36) (w 0x1448945758dee 0x16be52d80048af3 0x2112229c4530009 0x1bdc3a245d985d6)))) (q (q (q (w 0x44619781108bef 0x1a4a363c03514a5 0xb9411b42cd859a 0x1a4e1948820846f) (w 0x13ba38bc70d0e7d 0x6c5ba44ef8dea 0x1cfe30a88748037 0x326a11ac5c30469)) (q (w 0x1c6c3d145c3879e 0xb2e29d82ca8e8b 0x25e2014c2ad0051 0x56c0ac47598c3e) (w 0x1d8e1ea877a82b3 0x348a3bdc3bf0f39 0xddc7a847899d3e 0x119617b846486ef))) (q (q (w 0x9c23cec5bd1059 0x187c31a42718c46 0x179637485e48c6b 0x8b203dcdf300f5) (w 0x1c8c01b422d8772 0x1c0e38180368e47 0xda380c701006d 0x1c8401b471f8e3e)) (q (w 0x102e20580368e43 0xda3adc75b006d 0x1d2c01b4397872e 0x1b603680368e97) (w 0xda350c6a1006d 0x1d1c01b46a98d52 0x1d263a480368e8f 0xda1c6c38d006d))))) (q (q (q (q (w 0x17cc01b4387870e 0x15fe2bf80368be7 0xda1cfc39f006d 0xe3c01b439d873a) (w 0xe461c88036871f 0xda1cdc39b006d 0x17c401b43998732 0x1d763ae80368be3)) (q (w 0xda2bec57d006d 0x1d3c01b47538ea6 0x1d463a880368e9f 0xda3a6c74d006d) (w 0x1cd42c340378eae 0x1ace39a86b28b0f 0xca1d1c7350745 0x1cd41d440338e6a))) (q (q (w 0x162639a85888753 0x1b22e4cc470b91 0x1b8239ac68510b2 0x1aa43a745a18b42) (w 0x1e8e1a880188eaf 0x18fa3d3cfaf0639 0x1d4231fc3ff1aca 0x101a1c2c74d070a)) (q (w 0x17c43a6824905c6 0x1ede34287528f6b 0x1eee252843107f1 0x250a3e1c3970e9d) (w 0x1f3e25284f505c6 0x1f4e59286e71561 0x1f5e48c83e50161 0x315a320c6410d65)))) (q (q (q (w 0x3522359c1f90196 0x67467847d98c22 0x11423f0c78f11b2 0x199429f805b07c2) (w 0x4409a80e480b7 0x4d60bc817081cb 0x5c61f281d515e1 0x2f623f2c7e700e9)) (q (w 0x1fbe7548c83176e 0x102c390871f0fc9 0x256c5fa89948fef 0x23a2400c1b31112) (w 0x2e4465248039722 0x24144f18994901b 0x204e5c8888911d2 0x1d42410cbbd0991))) (q (q (w 0x154a414c703071a 0x1cc0be84fb0a36 0x20b612c80fc82fb 0x1bea41dc39706a5) (w 0x1c0c3a648459622 0x1c8438f8efa908f 0x21362ce88969093 0x167c427c6a90ea5)) (q (w 0x1d7c1c683cb0bc6 0x216616989aa90a3 0x1b7c117849100a1 0x211e173884680a3) (w 0x1fdc09c840b0fc9 0x5ec40b47e585ce 0x102c3a6874f0b36 0x21967d08552902f)))))) (q (q (q (q (q (w 0xe3e1c8838f00f9 0x219643284fb0aa5 0x21d6169875f00a1 0xd5c2ef861307ed) (w 0x222e3098bbc910b 0x32c08e88050aa5 0x16f44e288e2823b 0xe8c0368af30bd6)) (q (w 0x1cc08c817d06b2 0x1b34365868508be 0x16640bc82228233 0x1f408e87ab0232) (w 0x1b2c22f8429009e 0x68445386770d9a 0x2e4448f411983c2 0x1b42a5811d88a6))) (q (q (w 0x464103820b0026 0x18e422f86470a52 0x23a208cc8a70cee 0x22620bec8ab0002) (w 0x81e45288a10d72 0x446b8afd11c5 0x1b42fc8f1b040e 0x13ec27c80ad023a)) (q (w 0x1eac5e7411d8d0a 0x303465288971f8a 0x14a408e80730a2a 0x18e4365845f0c8e) (w 0x89c45386770d9a 0x46636781a10232 0x1aa41138b9102f9 0x14a408c82930bea)))) (q (q (q (w 0x46636786850c8e 0x114c4348f0300d9 0x1b208ec6850146 0x82e00082079722) (w 0x14b408e8893123e 0x21342a580ad0b9e 0x117c3238529114e 0x19dc31c86cb0d0a)) (q (w 0x25bc036411d8232 0x88e342891f1722 0x19cc1d1ceaf0cbd 0x152c056852d0446) (w 0x89c0f088a7109a 0x191c2948119023a 0x1b3c31c86cb08be 0x1ccc33941198cee))) (q (q (w 0x23b43898730823b 0x1c0c3a883970447 0x152c08e891f1722 0x14a442685150a32) (w 0x18e4365845f0c8e 0x14a4399891e823b 0x28047f444298c8e 0x191c056845300da)) (q (w 0x27d421486770d96 0x4664538119023a 0x47622f8639110a 0x40be8d2f0e61) (w 0x46466c83568853 0x10e208cc63908be 0x17a2ccc0cd155a 0x1b41068dcf0852))))) (q (q (q (q (w 0x191c29488510d52 0x10a61a786cf0d0a 0xa4c6e7831b02f9 0x173e3428033052a) (w 0x32e466684091025 0x2a42148b910b9e 0x146432385290602 0x47408c85530a2e)) (q (w 0x3c1a7845f0c72 0x4642a9859905e2 0xd02214c45f023a 0x46421485999406) (w 0x152c2cc4119823a 0x47631c845f109a 0x81e3238529040d 0x4c00883db00a5))) (q (q (w 0x14e2a584fb0196 0x247c0be85af00d9 0xcac19b80531406 0x18e4342845f023a) (w 0x20e433b411d8232 0x325c74a8bc5134e 0x152c05680bf12b6 0x251465288e91156)) (q (w 0x117c32385291112 0xccc19386390d96 0xf6e08c811d066a 0x10a6670800110d9) (w 0x81c21480bf1bd5 0xc9c1d586850c8e 0xf6c08c811d066a 0x30e2103c6cb015a)))) (q (q (q (w 0x81c2a58c690416 0x474193833307b6 0x14a434286390232 0x1f9208cc45f0c8e) (w 0x4643238529101a 0xc0208ec45f0a96 0xc9c1758cb90986 0x472103c11d0c76)) (q (w 0x72421d420b90ce 0x82c06f8407094a 0x72608e863b0232 0x2d4401880100bd) (w 0x191c2948d371cca 0xf0c180420b8de6 0x82c2d384c70dbe 0x474337875f0232))) (q (q (w 0x102c20486f5040e 0x10ea0e4c1c9040f 0x72608e81c9176a 0xbc425482070df9) (w 0x2e8408e863b0392 0x4760e482f10192 0x117c45388210aa5 0x25844ad411d823a)) (q (w 0x1d3a0e4c8ab134e 0x2fc74a42078816 0x82e44489a712b6 0x191c2948b911fd1) (w 0xccc43a43db823a 0x14a45c88fe68853 0x305221dc11d0c8e 0x278419387091ba2))))))) (q (q (q (q (q (q (w 0x33bc64e810911d2 0x1ba445580470112 0x2fc58684bb132a 0x21844a2895b17ce) (w 0x191c2948b911112 0xf6c33b843b0852 0x11e2044c11d0232 0x16a439389a713d2)) (q (w 0xb0a1edc6470d6e 0x2d41ac815104aa 0xccc2948f6f10b2 0x200c1b88cb682a3) (w 0x1c641f0880b02a2 0x7441a789050ba2 0x16f454e80250c4a 0x3294455847915e6))) (q (q (w 0x251439389a712b6 0x191c35b888910c2 0x2b42a583db08be 0x14a408e875f0112) (w 0x22632385291722 0x14a0a8c88b0991 0x5442a988650cde 0x224453833508be)) (q (w 0x167c4278d328113 0x1f0a0a8c3bd0ebe 0x1c0413242558e06 0x128434e43db85c6) (w 0x203c3d6877103e2 0x6dc13e869b03b2 0x2c8c1ff8953153a 0xc42de83db132a)))) (q (q (q (w 0x25144ad88ab102e 0xb9c32386b710c2 0xf8409e89748853 0x280c214413d87fe) (w 0xd5c312863b0c72 0x1ccc4d3442988be 0x10a632385290852 0x1b9438787110279)) (q (w 0x4f403688168877 0x1b9438787110ba2 0x185c398870b0dc6 0x30e41ed83cd1036) (w 0x1f9c009801116e6 0x10a41a884791df6 0xb9c22f86470a52 0x1c043a6413d8a96))) (q (q (w 0x103c5a443cd85c6 0x155c10d89e70bae 0x102c3da874d03c2 0x7541e6899513d2) (w 0x11e44d3863b0c72 0x31b4501895b194a 0x117c323854b027a 0xf9467d413d85ce)) (q (w 0x256c4d389890c2e 0x14a467d80ac8853 0xf9405644a18c8e 0x128609e82e70942) (w 0x12a6390871f16e5 0x236c261c7ab11e5 0x4e442385bd11ae 0x10a41ab8b730a2a))))) (q (q (q (q (w 0x253c29484990c8e 0x12a408c83cd12a2 0x4f425082e708be 0xd5c21e855286af) (w 0x22621abc13d08be 0x31b403687f7102e 0x117c1ab8af30c2e 0x47448c435785ce)) (q (w 0x3bec1ac835117aa 0x205c09c874f114a 0x476173845f0816 0x7b43b88a570e55) (w 0xd64471846b0616 0x138c79d8753108e 0x4747ba83ff0aae 0x126457f802107be))) (q (q (w 0x14a41e6898f161a 0x24e442a82e70c8e 0x255429486470852 0xd5c424813d1306) (w 0x262208ec11908be 0x1adc50187270a96 0x18c419f413d823a 0x2d644a9816708d6)) (q (w 0x2ec4ba83df0ff6 0x126457f83ff0042 0x256c4748995161a 0xf343998861128a) (w 0x145428c8139108e 0xb9c32385290a06 0x3292010c13d0232 0x19bc22f80211406)))) (q (q (q (w 0xe3407b4021823a 0x13e43a98177109a 0xb8c38084e909e6 0x246207bc0110fce) (w 0x3da081c8e30206 0xf3437b87210e3e 0x6fc05180048233 0x16bc044891e823b)) (q (w 0x14a45c8854b0042 0x8209ec0210c8e 0xd9c60c416790b6 0x21ec5ea82191896) (w 0x247c1538cdf162e 0x303c4f386e30112 0x8445581d513d2 0x269c4ad861708f2))) (q (q (w 0x4f435b81670e4e 0x1c1c35741bf8c8e 0x13bc0e543578362 0x134421a80cb081a) (w 0xec21efc4f5094a 0x243c4ba89530e76 0x2652235c5bd0052 0xf741f0846b07be)) (q (w 0x2a743ce85d103a2 0x21841ab80310b7a 0xd5e4ad86170c4a 0x32c4748a4510f1) (w 0x12942688435016a 0x103c34b83dd09ea 0x2fec2f585d1132a 0x185c4a285bd1646)))))) (q (q (q (q (q (w 0xa744cc878e87bf 0x61c1d883b31e6a 0x7441ef418786ce 0x23a42758a9d0f3a) (w 0x247c1ab81e1030e 0x256c30b894510c2 0x14a421481bf0112 0x269c23c80210c8e)) (q (w 0x18e431d86b70e4e 0x4f40b38ca50c7a 0x16ac36d413d88be 0xec20c3c13d0db2) (w 0x23a41b381870532 0x152c65285c709d6 0xcac47441878a9a 0x32c1b380390256))) (q (q (w 0x22245ea821f09f6 0xa9c1db817f031a 0x61c455868303aa 0x1ad412c8406830f) (w 0x108c44484fb00d2 0x256c2e5821903c2 0x22220dfc1d50c32 0x101c48b84a51cca)) (q (w 0xd5e4ad85cb07fa 0x42c1f481590ee5 0x11c1c0841f049e 0x23a44ca888901b2) (w 0x251418b840900d2 0x75430c895b0b96 0xf7e6188a7e80d3 0x23a419789271481)))) (q (q (q (w 0x7841c0888907be 0x169c1ab80690d6a 0xaa436e84750922 0x256c0ea81bf0532) (w 0x171c0c3891f0ebe 0x4f42a6854b194a 0x1a442988aa80d3 0x171c09e8187123e)) (q (w 0x1a62a6854b194a 0xa2c0e38255048d 0x1d3c3da86450b5a 0xb9c205871f102e) (w 0x152c65285c700d2 0x12d2034c13d0a9a 0x130424d849d0d7a 0x10a430b83e50972))) (q (q (w 0x2514430852912b6 0x1a603489890b96 0x754474890b12b5 0x61e44480691156) (w 0xc9c2c2877b0795 0x61c652821f0532 0x11c4c4854d0a96 0x1d7c09e895b0b66)) (q (w 0x1a445581d50c32 0x3b44a141879112 0x1b64252859b0fb6 0x3d1434289950dae) (w 0x1d7c09e88e902fa 0x6fe27d895b1156 0x6fc197877b1089 0x256c2d9898909f6))))) (q (q (q (q (w 0x6a4455813d00d2 0x2bb44ca4187830e 0x145c4c48943037f 0x2d41fd88651ace) (w 0x5dc0398125091a 0xf2c4ad85cb02f6 0x1d7c0c382d30672 0xa5436c41c78352)) (q (w 0x1d2a123c49100fa 0x1cc36e85150b0e 0x4f4370428b827a 0x4f412387db0ebe) (w 0x1d7c19c82d30796 0x71c45342478352 0x26520e3c9a7048e 0x13ec27c898904c6))) (q (q (w 0x269c4ad8529038e 0x11b430485dc838f 0xa541d48177024a 0x169c429838f0706) (w 0xf2c0e38add0922 0x4f416980350672 0xfda092c1a90ebe 0x2f844f841c78996)) (q (w 0x98e60182478b5e 0xd641b385d911d1 0xe0e72889a686af 0x43408381b50ab1) (w 0x22221efc0b5081a 0x108e1d983fb831a 0x7b43198bdd0475 0x30c434c8ccb133a)))) (q (q (q (w 0x8ec2b189048477 0x1de43c787ad0f66 0x3ce447483771332 0x21c21183370196) (w 0x269c43084530766 0x310a043c95b041e 0xd841ab83ad022e 0x256c4d3808706ce)) (q (w 0xedc13183fa810f 0x21c553820f1ee6 0x305c78c8c42810f 0x32c1758aab132a) (w 0x29f43b289948477 0x22ac11d835791d2 0x8ee22980cb010e 0x32c11d832b06ad))) (q (q (w 0x964229423b88a6 0x2b7c58a42598476 0x15ac06d84dd09a2 0x30ec5448c310eea) (w 0x3d1455e87ab120a 0xd9c12c8995080e 0x3ef4123832b11d2 0x114c065823b09f6)) (q (w 0x21c45589a7128a 0x3094444423b8706 0x11c7b48c430476 0x22ac11d8889134e) (w 0x18a43354087810e 0x8ee1f785d70baa 0x34da043c08712b5 0x13d43dd424789ee)))))))) (q (q (q (q (q (q (q (w 0x1c0c384833084b3 0x94c101885686af 0x26540f080cf01ce 0xe347ed87671cfa) (w 0x72a1b0c70305d6 0x80c03882490c82 0x215c20383170d4a 0x3e5407380ef1416)) (q (w 0xbac19780ff0d6e 0x1dbc2b5878e86ef 0xd6404d87411b3e 0x20d473e807f10ae) (w 0x218450583170d4a 0x1c64620832f128a 0x119409d80b28137 0x20d442b80c5095a))) (q (q (w 0x3f6c1ac838b1802 0xf9c38c809b132a 0xcbc07f834f120a 0x3c541b0837705d6) (w 0xf2a04dc0351156 0x1d3a1b0c38d0eba 0xb6a1bbc06d0eb6 0xddc3a783cb0be6)) (q (w 0xb5c3ad83ca85b7 0x39f4101846e8707 0xe3418b82eb0ece 0x1d41e68406875b) (w 0x176c21085f10e3e 0x1e5c12443ef8816 0xfee20585f10e3e 0x19fc482835b123d)))) (q (q (q (w 0x10d67e288e68847 0x241222fcfc511c5 0x10d448144659892 0xbc41778580886b) (w 0xb8c3a8446b81fe 0x11be09e89d688db 0x15bc3f88d9b11e1 0x7545db82370082)) (q (w 0x202c38e83428943 0x11dc02d44a993b2 0x9c47d6877280b7 0x34406a80d90436) (w 0x171410d4271808e 0x38c3b883ff03ca 0x256c04f87aa81c7 0x1e9c4ca44c7934e))) (q (q (w 0x1c0c7ed832b05d6 0xd6404384c708ca 0x1f1a263c95b134e 0x28dc10d8b23039e) (w 0x33c04e832503c2 0x23a42e6810b0e06 0x66c4b9804715c2 0x21c4a2886108d6)) (q (w 0x2764d383590c02 0x256c04e84c71111 0x3dbc56d840c813b 0x1eac23287030652) (w 0x131e76288e8864b 0x12f424e86bd1d29 0xf9430b853315e2 0x222c4ad89a709ce))))) (q (q (q (q (w 0x262405a894510c2 0x15f47ab449d8196 0xcdc24e44bd89f2 0x256c2738e7a893b) (w 0x2514430849d0a76 0x5c224ec0cb1312 0x256c73d81718c46 0x262424e88ab016a)) (q (w 0x1fdc1bb44eb8196 0x13be205806d071e 0x14561c687030e9d 0xdcc34b829b0501) (w 0x23fa119c23303d2 0x143d5854714ca 0xdce4fa8281934e 0xd1c0a18ae112a9))) (q (q (w 0x18b4069877105ca 0x1de446c872d1a36 0xacc1af85490a6a 0x2824580872f0542) (w 0x634452893910aa 0x25521a3c9a70e26 0x263c45283f1051e 0x269c5088281068e)) (q (w 0xd1e7c483731106 0x269c1a3845f1f11 0x3e0413481ca868f 0xca47b7840d03f2) (w 0x20c471426985d6 0x269c49c885504d2 0x23fc1a3820f0502 0xe7418e40838f56)))) (q (q (q (w 0xcac7af83008503 0x2c5c04143478206 0x158c47f4373832a 0xfc619b80cb167e) (w 0x117e3818397063d 0xdcc45283f1134d 0xfc650889a686e7 0x238a1b9c3731106)) (q (w 0x24e442a8703067a 0x269a28bc883031a 0x1a8412a45199eb6 0x269464888e311fe) (w 0x1cbc574833d0e26 0x220c0c685191092 0x14a4041893910aa 0x152c2a68efb134e))) (q (q (w 0x9343a6425586e6 0x40c53688a4849b 0x1a8412686f50e06 0x11bc1d589a51922) (w 0x9542a58efb0106 0x9361b9854d1092 0x21541268ebd0485 0x9364d380831272)) (q (w 0x93212ac0cb1ef5 0x93629489a716a6 0xeac45289f50205 0x282444143738106) (w 0x20c45282a706e6 0x14d41ae8b0086e7 0x21545048b530a92 0xd7604380831272)))))) (q (q (q (q (q (w 0xcdc5148769099d 0xdcc1ae88830196 0x269a1aec087049a 0x13ec4fa88e30e0a) (w 0x215419b8a29099e 0x93406580831272 0x14641a388a48a33 0xd1e04183ab0196)) (q (w 0x12940c68acd09d9 0xfc427a45198e02 0xd1c44180b50a32 0xfc4315451986ba) (w 0xd1c441824d0a32 0x9341f882e2849b 0x9361a3888306ba 0x34541f8c40d1edd))) (q (q (w 0x145c19e88e30a33 0x20c49c8855134e 0xd1c441818d06ba 0x1e32126c24d06e6) (w 0x382c19f434795b6 0x1c4438781950306 0x263c548872f076e 0xe5c22f8fdb019e)) (q (w 0x24e415381030656 0xeac34a852d0106 0x93400289a70a8e 0xd1c22f410385da) (w 0xbb434a8703072e 0x14b408188a5066e 0x2362081c3ab049a 0x1c3c0c881831c16)))) (q (q (q (w 0x1cbc19e86c50e22 0x40c47183478a8e 0x14041893910aa 0xeac1a989a7049a) (w 0x38a44aa40058106 0x40e5ab89ce8107 0x24641a78b3f11fd 0x2d5c396424d800a)) (q (w 0x24642be87db06bb 0x1b41ae4373800a 0x34cc1b083730ea6 0x24641c68767040a) (w 0x33222fc703000a 0x196c2db83010a9a 0xa4c13d848d1a66 0x20a43a9871f1092))) (q (q (w 0x24641c6876705d6 0x260a28bc703000a 0x2bc2d1859f1336 0x3e41b08a91001e) (w 0xb8c2be8373131e 0x83c22f85170aae 0x23fc38988a701fe 0xc7c067824d069e)) (q (w 0xbac0028919071a 0xb4c1ae400f8e06 0x22940fe8d3306c2 0xe343818767001e) (w 0xd3c47f8713114e 0x3e12680051232 0x7c46a7873b1b3d 0x263c12983ff1e9a))))) (q (q (q (q (w 0x9b452a876b019e 0x17641e585e30356 0x229416988e305d6 0x249a057c0051232) (w 0x2bc1ac83bd02de 0x269459987b112aa 0x2d4c29a8abf0366 0xd3c47f88a71272)) (q (w 0x2be47180051232 0x13242db82590b0d 0x3f843bd849108de 0xe2c49383bd114e) (w 0x5be76e80051232 0x2bc0b78af30bb1 0x238c007824d114a 0xef416c810a815f))) (q (q (w 0xdd430d416f82fe 0x2ecc0a9804111b2 0x5bc340898f049e 0x2554023825b03c2) (w 0x14d44c1865318da 0x32a44e785290a92 0x215400780af16a6 0x23fc38988a71272)) (q (w 0x9340028919069e 0xb8c394400f91c6 0x263c32984970e02 0x1174398858b0976) (w 0x2fc7f58bc5014e 0x24e442a834b0a8e 0xc447f82df0e26 0x2c1ed40af92aa)))) (q (q (q (w 0x1eda0f8c4f5094a 0xd642728d4f0aae 0x36459283ff04b3 0x260c0f8898f0e4a) (w 0x25545798031015e 0x2be47f82df0606 0x3c126834f114e 0x1c920f8c0051232)) (q (w 0x23fc1a589830726 0x1244277426d8606 0xb6603686df1d36 0xd3c16981f104da) (w 0x3c12680051232 0x23fc45388a50206 0x7c60028919069e 0xfe21a5c0d9061d))) (q (q (w 0xd7627a82e317fe 0x3641b9c8430389 0x151c4c1835d131e 0x9b402387310a52) (w 0x40c389893912aa 0x11c1b9435d91fe 0x263c06c893912aa 0x1234375437391fe)) (q (w 0x1d4c42483bd0776 0x9b403682e3079a 0x7c40818373015e 0xd3c47f824d001e) (w 0x3e0028919114e 0x2be00288a71231 0x24643ad80831349 0x20e6fa800f000a))))))) (q (q (q (q (q (q (w 0x1d7c4538b570365 0x246400780830eba 0x273c080400f800a 0x2464057808396ae) (w 0x403640af800a 0xd3c48c41018d0a 0x3541884103800a 0x236206ac37903d6)) (q (w 0x6620f8c2a91b22 0x2f4c46c89d901a2 0x309a0ccc1f115b2 0x66414d81e71d52) (w 0x14f43298caf0fbe 0x21543978d91139e 0x84a0ccc7131272 0x1fbc06881eb0b92))) (q (q (w 0xaa461381cd03a6 0xb7c46c87df0082 0x37a0e6cbb7195e 0x34454481010816) (w 0xccc45281eb03c2 0x2464007832711c6 0x2d0439840df800a 0x10437785070a22)) (q (w 0x7ac06f87730ec6 0x215456c8bd30fde 0x229416f87131272 0xc9c4718caf0666) (w 0x37e0028919001e 0x1bbc18485110685 0x7ac10a87e3038a 0x32bc3be82df03c6)))) (q (q (q (w 0xb8c3a941d3976e 0x30c41a58101131e 0xaa40e941f185be 0x24e442a81cd01be) (w 0x238c19988a50e26 0x3c0028919064e 0x6643af835c81bf 0xccc452810311fe)) (q (w 0x2bc007832711c6 0x7c20e6c0051232 0x23fc0cc875f01be 0x238c19988a50206) (w 0x2464057800f064e 0x7343298667000a 0x2be0028919114e 0x37e2db81670db9))) (q (q (w 0x246400783b9015d 0x3c1998669000a 0x24aa007c0051232 0x151c4c180cb01d2) (w 0x1c4c00788830e5e 0x27541c783771092 0x23fc001840b0202 0x1448c875b069e)) (q (w 0x1d4c2be86fa815f 0x2cfc37d40e98eb6 0xe343818e7d01d6 0xd3c47f833505d6) (w 0x1448c800f1106 0xcd459e8a408207 0x220c1a788ff0e26 0x2bc45282d3001e))))) (q (q (q (q (w 0x1448c810311c6 0x1842308adc82cf 0x229c12684910eaa 0xb4c0b3838f034a) (w 0x40c47180af114a 0x246400788830eb6 0x1d2c2db40af800a 0x59e6fa80ae8207)) (q (w 0x3e720ccc28b0b75 0x3f8c0d2c0cb09f6 0x220c0b380af066a 0x20c0028919001e) (w 0x269c0028919114e 0x3e2138828800b 0x1d3a041c6850a29 0x7b446a40af870e))) (q (q (w 0x1a1400085f082cf 0x74e3ae82d8839b 0x24f442041f185a6 0x1f3a109c6f90e3e) (w 0xb8c07c424d81de 0xc740ef82f71052 0x68c69981fd14aa 0x1d7419680350e06)) (q (w 0xe643ab41a3871a 0xe6c03e426d8e46 0x1f5c486428b852a 0xbde390813885b3) (w 0x76a16cc2d91239 0x7c2e0876d0f42 0x3a542eb85d119e2 0x1ed200fc3e50c2e)))) (q (q (q (w 0x1f20edc40b0e3e 0x12442be852b04da 0xb9c29285bb0b6a 0x24546618afe86bb) (w 0x2a74607807a86e7 0x1234009407b8c32 0xf341d285b70e42 0x1b4158820305c6)) (q (w 0x23d44ad42b185ce 0x11540498b8e8733 0xf343a987210aa6 0xb8c2bc82d90202) (w 0xc4101409389f2 0x2b0c0468b971e1e 0x24c46882eb0656 0x141b982e309f2))) (q (q (w 0x462046c5790a8e 0x68416c848d0d52 0xb8c27c85b10b6a 0x151c002808d06e6) (w 0xb9c16c408d8af2 0xf32046c579011a 0x15343f3871f039a 0x93413383db11a2)) (q (w 0x88a049c0cb0f52 0x1469086551612 0x101c7a283fa8233 0x3b144688915121a) (w 0x14c08c891d027a 0x24c06585290a9a 0x1f52049c005011a 0x15f469887ab0742)))))) (q (q (q (q (q (w 0x2344080874f0e9a 0x341ee80b1123a 0x13ec25780cb14d6 0x4f40ea8714827b) (w 0x1400683dd0c32 0x23406580931d8a 0x4f676288d08127 0x14a400683dd0161)) (q (w 0x24c173891d0232 0xf32046c005011a 0x15b448640938dee 0x151c48488330233) (w 0x88e4e785ec839b 0x195443881cd0f92 0x14046824d923a 0x15f42cd87a285b3))) (q (q (w 0xd647f643738d42 0x211c3a9840b11a2 0x1c7c35083730e9a 0x21c42a6854b109a) (w 0x11c0e285ec86e7 0x21321cdc0d91212 0x6600c8305860a 0x364421839b1219)) (q (w 0x1d3a1cdc87111a2 0xc040368249062a 0x29ac267849712ea 0x25d2124c70305d6) (w 0x14941588d1f092e 0x324570881d02fe 0x24341758249016a 0x245c26e810a8493)))) (q (q (q (w 0x16c42da847502fe 0x243402382490aae 0x16841a883048493 0xac62be84270582) (w 0x1c8438f839f0031 0x213200cc8470ea6 0x64390871f091a 0x9241588735108e)) (q (w 0xe6c1b9890d080e 0x7342bc82d9122a 0x926002808d10e2 0xc163d182cf1099) (w 0x1430c81050491 0x1c7c35083cc862b 0x16d404a81ac86a3 0x2134390854b026a))) (q (q (w 0x129427a8bff06a2 0x25aa09ac2e30f9e 0x201c12785d7181e 0x92402381d50cc6) (w 0xc5429a8833121a 0x15e416c8135122a 0x18640468871039a 0xb9c12641cd800a)) (q (w 0x247c002808d039a 0x73632a8732811b 0x1c4c26142498a8e 0x151c75789f90e5e) (w 0x2652126c0050af2 0xb664ad8c6715ca 0x1c8c2324315800a 0x1c041ac8fdb0ea2))))) (q (q (q (q (w 0xc541718c8d06e7 0x1c8c7628464862b 0x107a1cdc3590e9e 0xebc15982170916) (w 0x73c3b887eb0736 0x30c20581490266 0x2bfc25580b50176 0xf9457681750e6a)) (q (w 0x12647be894510c2 0x144ca895b0c32 0x1b41cb817c8743 0x1c8c1e687510d0a) (w 0x62a1fcc2e30e02 0x13b423c80f701da 0x1c041e686f70e42 0x3b61a884f905c6))) (q (q (w 0x1a1403683c902f9 0x3b20bec4f905c6 0xe841fc817d06a6 0x234126831504c2) (w 0x92416c417d8af2 0xd8c474418b84c2 0x60c1ac88d91fb6 0x195c6338c8d186e)) (q (w 0xf9425585450c92 0x9244a2886112b6 0x140c58261000a 0x15e4046817d05ce) (w 0x62e2a3810482fb 0x93644485470745 0x15e4051817d000a 0x1534029417d811a)))) (q (q (q (w 0x8fc000840a80a7 0x60c1ac83630e9e 0xb6643d83b70762 0xc56532854911b1) (w 0x1b9c1e78c3d1835 0x1954181872d0162 0x1f243d58d2e8743 0xe861d084b11562)) (q (w 0x236437b86610de1 0x20bc0c1836305b2 0x3ab41db83b111de 0x18646f48d8f10f6) (w 0xe8e2a4883685b3 0xf260c183650765 0xfe6477882f11b1 0xa841d183c91f8a))) (q (q (w 0x1eac21a810105b2 0x279443d8d8f1bd2 0x236216cc0cb0c32 0x1eac4678a2318b2) (w 0xe8c43d8d8f1bd2 0x279422ac8d31056 0x13ec4fa83a105b2 0x3b141d042d98c32)) (q (w 0x27943d543a18196 0x1864181843508bf 0x11bc76288e688df 0x32c16c82e70742) (w 0xb660be808d000a 0x12c41898ead1885 0x32c26343a1856a 0x1b621d0c3a108df))))))))) (q (q (q (q (q (q (q (q (w 0x102c43344dd85ce 0x256c2038ca51e8a 0x1374160857d17fe 0x1423c80ed132a) (w 0xb9c06587a909f6 0x159c4ca42c18202 0x9b40d0835c89bb 0x1426e840b00d2)) (q (w 0x26c41a982e709f6 0x3da0d0c0050742 0xb8c252835117fe 0xb9c08082c10342) (w 0x32c3d484fb1362 0x2340be82d90742 0x5f416c846f000a 0xc14213801881ef))) (q (q (w 0xe741cf807d0922 0x1c8438f859c8033 0x9b66b4886e8343 0x31dc13687c90f55) (w 0x21ba136c0050962 0xfe2160c86d1f8a 0x236216cc3c906b6 0x20ac46988cf06be)) (q (w 0x2c041db82a105b2 0x363c6f482c1031a 0x186422f83a310f6 0x31646c784b28583) (w 0xe8c437887b1446 0x14439881f0f56 0x193c6c788d885b3 0xe8c1d9872d06be)))) (q (q (q (w 0xa8415983058e26 0x21743d589031412 0xd460c680051282 0x153429282cf0359) (w 0x1d4c0d0857d0562 0x3dc0be808d0e9e 0x236410a85cc835b 0x16f467c8f770bd6)) (q (w 0x37a40d6868500da 0xe8c1d983591b1e 0xedc15982a10e06 0xb0416c818d06a2) (w 0x3dc002861904da 0x6b210ac08d02fa 0x279410a40198032 0x240a0d6c0050c32))) (q (q (w 0xa8415983050f56 0x2c5c42e8941076e 0x6b41738887031a 0x5f407b800504da) (w 0x11941d941ad811a 0x222410ac18d0f56 0xac6510888884db 0x23407b81ad04da)) (q (w 0x26c4381801884db 0x3dc444826d18ee 0x256a00cc1ad011a 0x4d44ca80190e6a) (w 0x2340be8c771362 0x1407b81ad1112 0x641738cbc8033 0x3dc0d68889011a))))) (q (q (q (q (w 0x23407b81ad0562 0x150c00f401980be 0xf9430b8cfb0ad2 0x23603684da803f) (w 0x7743f981b706d9 0x198437680c3096a 0x130425585ef0c9e 0x3fc01d801f0972)) (q (w 0xf9457f89091066 0x21c201dc6170a8e 0x83c1f2803b0d46 0x3de002890d0a8e) (w 0xf320bec5790032 0x1ac418086a90df2 0x3a340d841ad85ce 0x6c61ac81e10ea6))) (q (q (w 0x3e820dbc1fd0501 0x6410784fb147a 0x7f632a822283bb 0xb7c59281b10695) (w 0x245439a80d90bda 0x32440e41b1880e 0x88e7b787031a2a 0x88c46881b11219)) (q (w 0x7f448e82e7026a 0x5f400281dd10e2 0x24320bec91f0032 0x20cc002854709ce) (w 0x15e448f817d1212 0x219c74d88968363 0x27220eec40b00da 0x7f62a38af70dca)))) (q (q (q (w 0x1c8c1e6828b0ea1 0x62136c2e30e02 0x6940d84281866e 0xffc0ee42818502) (w 0x15f421384e5058a 0xffc45741dd8aae 0x1d4c1ac8da10622 0x2434203873503ba)) (q (w 0x7ca0eec91501b2 0x1f4c21d834b00c6 0x7443d689150fd2 0x295c294883d0fe6) (w 0x1b9c388870f1592 0x2ac41d1873307ba 0x2424308892f0162 0x4d40ee40638cc6))) (q (q (w 0x1448f8063123a 0x21c40be8019041e 0x7760d8828111a2 0xb9c48f80630029) (w 0x1446881b103ba 0x21c40be8019041e 0x1c0c0db40638502 0x6de1cf8b9c8363)) (q (w 0x20741a9839715b5 0x88c17185770652 0x247c3318acf0af2 0x5f414080630e06) (w 0x130a031c019000a 0x92441f88d702ae 0x5f610785471d5e 0x5d426d82f708f1)))))) (q (q (q (q (q (w 0x5041d941dd8e6a 0x151457284ab0c92 0x30dc24c8f7d07ca 0x21840a0c95b1dfa) (w 0x185c0ee41f3928a 0x23a40f9801512b6 0x4820bec17d132a 0xb0a0eec5471d5e)) (q (w 0x24141ac81330372 0x2ec061814313b2 0x12e43248f430bb2 0x15140ba8aed0956) (w 0x50e7be895b07ca 0x218411284990c22 0x1b442344175928a 0x21840ba801512b6))) (q (q (w 0x15e40be822503ba 0x195400f865e82eb 0x15e4051824c803f 0x504474417582ea) (w 0x9244308945132a 0x9244a281428283 0x89424c86111e36 0x21cc00f41418282)) (q (w 0xb9c00a81411112 0x15e4051820f02ea 0x5061248578803f 0x23ca0a1c1a71a19) (w 0x3abc46b883f02ae 0x540a1826d0a8e 0xb8c2bc820f0282 0x50626b822509f2)))) (q (q (q (w 0x50417382490029 0x1e3a0a0c01f0af2 0x30dc77e83b30306 0x12ac32486570fe6) (w 0x23a44a283e50a8a 0x256c43084d7044a 0x12f20bac2e306e6 0x1aa4036807d0062)) (q (w 0x5d400a80ed0286 0x1e3a076c4f905c6 0x1fcc61b8efd0792 0x151425586490cae) (w 0x894474894507ca 0x544ad886109ae 0x15e40a080ed05ce 0x1400c8063003e))) (q (q (w 0x15e40518005049a 0x248c1a3401f80c6 0x3b60fe88d7107e 0x1407681fd0241) (w 0x1512076c0630032 0x251443081218cb2 0x5439a80748283 0x101c052840b0282)) (q (w 0x3b44ad899507ca 0x29600280630032 0x127409081ad0029 0x256c4a28861066e) (w 0x6400280a501da 0x197a052c01f0af2 0x7c052888903fa 0x18c2bc80a3000a))))) (q (q (q (q (w 0x12ac7be8b68803f 0x2961f2849915da 0x64076c4fb04a9 0x3a6c5034121803e) (w 0x4e4205806d10ce 0x306c0ab8af48273 0x207c4398019041e 0x50603181211112)) (q (w 0x1c3c0c881831a39 0x1cb419e88270a6a 0x207c43987330746 0x1403181410cc6) (w 0xfc20a0c1211112 0x20ec2ec4157964e 0x1c0c0ab83db0062 0xca4031801f04d2))) (q (q (w 0x4840a0886d0032 0x4d40218ba68243 0x306c00a89cd05ce 0xd6c3d588f311de) (w 0x2f241db8c7f06c6 0x3fc107818d1602 0x1ef44a981388283 0x8fc38586e31246)) (q (w 0x36ec3968359067a 0xab45808bc918fe 0x101c1db8299053a 0x54173818d08d6) (w 0x54173813502af 0x504331818d15d2 0x3fc002801f0032 0x8520a0c0630242)))) (q (q (q (w 0x1eac23241758606 0x5d20d3c30302fb 0x5d603181210282 0x4e20d6cae90029) (w 0xa617382990052 0x1d3c3a98e8d0815 0x1c8c01483af06b2 0x256c20387350846)) (q (w 0x6b4173846b01fe 0xb9c09a899501b2 0x5040ba818d035a 0x3fc002801f0032) (w 0x3cc2014c0630242 0x1e3c3d5816902ca 0xf3c3f98c7f107a 0xe8c1d9852907ba))) (q (q (w 0xa9415c81cd0162 0x1b9438887130e1e 0x2c60c68ab1076e 0x10c0458d710119) (w 0x185c4e783050c8e 0x234c46f88d7119e 0xedc580827318fe 0x1c0c28c408d831a)) (q (w 0x5043d5808c8283 0x54173813501fe 0x2542046c0ff0162 0x59409c84e1022e) (w 0xdfc38586e502d2 0xab45808c7f0e5a 0xedc4e78299053a 0x198c0c6846b080e))))))) (q (q (q (q (q (q (w 0x6b4173813505ce 0x18c0c68029011a 0x3fc00f80050032 0x1c8c37e408d8242) (w 0x1c0c2fb826906a6 0x11ac014808d11d2 0x7c03180190242 0x16d200fc8a70033)) (q (w 0xa617187cf021e 0x13ec38f805314d5 0xe3c16d40638196 0x1bc416408d8816) (w 0x1be0d484fb19ba 0x12440a182e30331 0x42f88c1e8163 0x16d4342854d0a96))) (q (q (w 0x2c41c7410f8ea6 0x2c60d4875d0722 0x1d3a08bc54d0a49 0x486205871f0be2) (w 0x1d7405689610f09 0x1f6c05841398cc6 0x1e6403740b18722 0xe3c18181390287)) (q (w 0x21ba0bac0050032 0x641c38175139e 0x5d6002801f0cc6 0x4e600c81390009) (w 0x33742be82e301f9 0xc0c3ae810f0f32 0x3f627d80190352 0x43e080833501d1)))) (q (q (q (w 0x4e425887c901fa 0x62a07ec0050032 0x3d0400241398c32 0x15d449b85a08317) (w 0x4841bb8f010dee 0xf2c17f818b0816 0x1d4c2be87db084e 0x10c20c5c0190eba)) (q (w 0x4841bb8f010dee 0x169436e89e90816 0x109c3ed818b0b46 0x221c08087530afa) (w 0x3f409c887d0f92 0x198c00c875d02ea 0x3f602f8005003e 0x7c00286590392))) (q (q (w 0x4e40a189888273 0x641c788890606 0x1aec4c4413981fa 0x124427d86dd12b6) (w 0x26c408080b10fb6 0x141c8838f0272 0x22ac00f80190eba 0x2622058c0fd1112)) (q (w 0x1400f86590392 0x1bc046413981fa 0x4e419a80630f32 0x22ac181875d156e) (w 0x222400c81a9000a 0x26c2037c01f01fa 0x2224058806f021e 0x1be00c80fd1156))))) (q (q (q (q (w 0x23647386a118d1 0x44410482f51cf9 0x27e400240b181d6 0x1b4c2db40eb803e) (w 0x3a637d80e90afa 0x2622075c0eb00bd 0x3f609580cb1522 0x13ec4c4809b12b5)) (q (w 0x1cc2ab80fc8137 0x1f404b808f0136 0x39f41428995019e 0x147417587671fb6) (w 0x6a41e587030d6e 0x1ce3ae838d065e 0x1cc4d8818701d1 0x6a41c6832f0796))) (q (q (w 0x7c075888911d2 0x643ae800500de 0x1ce3858ab080df 0x2622047c5ff03a5) (w 0x75c06080cf0f9e 0x2c944ca87f1061a 0xe3c482807f05be 0x18644a28359070e)) (q (w 0x6744b588bc812f 0x1ba424f89e70baa 0x139427081e303d6 0x75406c8a8b097e) (w 0x1ea04dc619100e 0x101447a850b0dd2 0x18640ea82ab0cb2 0x2a443ea898880f7)))) (q (q (q (w 0xf2c10080cf0b46 0xc9c3b3831f0bc6 0x26c40c387db05d6 0x23a4381838d00f6) (w 0x15f417189950136 0x218400c875d0aae 0x3ac4558005128a 0xe6203dc01f00de)) (q (w 0x1d4c08089b10556 0x22ac3ae88e9012e 0x30628f8218812f 0x22ac0ea86190556) (w 0x7c04b838d0e06 0x1bc075807b000a 0x123442f40e98032 0x3a44d881870d52))) (q (q (w 0x1d4c390871f194a 0x1ec04b838d1052 0x1403780eb003e 0xba037c0190eba) (w 0x38ac4bf402f8672 0x13e4070816280f7 0x6a41e582d31566 0xccc03740978672)) (q (w 0x153401440e18032 0x3964090402989ea 0x6ac27d802e81d3 0xbc55f886e805f) (w 0xbe3318acf015a 0x1c4c6978b2511f5 0xbc55880eb8dce 0x1d542308060805f)))))) (q (q (q (q (q (w 0x125c45840fd9346 0x21fc43b83ff09be 0x43c075872c821f 0x3f407d84ff12d2) (w 0x7c424886dd0332 0x7c331802f002a 0x1d243a587470276 0x1d742ab82e3084e)) (q (w 0xe341c38359000a 0x6ac03783911346 0x252075c019071e 0xbc00240959402) (w 0x13d456780ac805f 0x1bc3ae802f012a 0xe3c1c6838706b2 0x1433180eb0032))) (q (q (w 0x28042db402f803e 0x198c01780150922 0xe3c0d580eb003e 0x1403780190eba) (w 0x1d4c342879e805f 0xf2c14c89a30afa 0xbc03780190eba 0x276204ac0050c22)) (q (w 0x20bc43788fb01a6 0x15240e881d911de 0x2b2438887130e1e 0xb8c075cab1039a) (w 0x6a40bf86550c22 0x195430880ea81f7 0x1c04039875081d7 0x5fc0d480fb01d6)))) (q (q (q (w 0xd3c19988a7012a 0x1bc00c875d000a 0xc242724073805e 0x21dc11883ff1646) (w 0x21bc389887f10da 0x125c266807a81d7 0x237c47d88db0e26 0x1d3a03dc5d107ba)) (q (w 0x2b459d84cd0dee 0xf74075807b1fd6 0x155c00285bd0ba2 0x169436e86470ea6) (w 0x5443a982e30b46 0x178c52083cb0d52 0x7c4047834f01c2 0x14039801505a6))) (q (q (w 0xbc03780190eba 0xb4c04a8014805f 0xcb40d183610592 0xbe0378019005e) (w 0x11b2039c08f0029 0x1844039407b8e02 0x2c944f6888880e7 0x241416f8359132a)) (q (w 0xe444d188e9070e 0x13e4116408f871e 0x2fda027c8e9009e 0x144ad820b0d7a) (w 0x262405f894510c2 0x262422e80959112 0xc3406780d10f9e 0x229c047804f1112))))) (q (q (q (q (w 0x24144d182df00e6 0xd641c38391071e 0x64037802f11d2 0x2622027c0e1000a) (w 0x256c0dd84fb014a 0x265432c861110c2 0x268c00a857d012e 0x6a455983cb05a6)) (q (w 0x125c6b7408f8eba 0x2a4427081071312 0xf2c0bf859f0b46 0x1d742ab857d1346) (w 0x256c0748ca4812f 0x33a44c4854d0a96 0x1b0c23a85b70a52 0xb4c00a86110cb2))) (q (q (w 0x1d4c34283cb0532 0x2963ae80d9012e 0xf1c14988c70215 0x1d4c052817f1a66) (w 0x25e3ae80d9012e 0xb4c00a86590415 0x2964c480050796 0x1bbc0e881d90bc9)) (q (w 0x5432c8545153a 0x17cc35480730b7a 0x26240528d33078e 0x1c7c65284410052) (w 0x1d443a9870b0e42 0x25c4ca870105c6 0x22241a7890505be 0x384027801f011e)))) (q (q (q (w 0x2514430875d11d2 0x1400c806f005e 0x1d4c1098828803f 0xd8416989a30afa) (w 0x7c1c6832d0346 0x6600c875d00de 0xb5200fc5f3040d 0x47c486402f9b0e)) (q (w 0x29342f782e1009f 0x224c48f85470c32 0x1be2bc88331212 0x6242c9816918e5) (w 0x1e0c31a827d11b2 0x190c3608a570fe6 0xd24706828712ae 0x9c32a8a4d1af2))) (q (q (w 0x9e15a86150a72 0x1aa039c17d1919 0x49c2aa8a9919ee 0x1cc32c87d903aa) (w 0x9c43088e90d4e 0x1bc2bc8615056a 0x1400c86b7018e 0x36446c38bcc80d7)) (q (w 0x38340ca85971d5e 0x1ce29c8a4d0692 0x3e94755408f8af2 0x1d34380840b132a) (w 0x27bc2ab89050e46 0x15e44748101144e 0x514244409782fa 0x1fb44b18a1d0b1e)))))))) (q (q (q (q (q (w 0x155c7a383b512f6 0x1c8c3a7874d06b2 0x864205890503ce 0x7540938a93100e) (w 0x40430c8097054e 0x23c430894511d2 0x2362047c2610af2 0xedc69683630116)) (q (w 0x277470685971b22 0x223c29c8a4d032a 0x22e44a88231156 0x1bc2bc806b011e) (w 0x12035c0050032 0x2a1c61e406f80de 0x186456883490386 0x192047c9f90a72))) (q (q (w 0x1adc047882b11a6 0xf941088f7080cb 0x6541da895b1ed6 0x274205408f8a76) (w 0x155c0478359006e 0x23a40808723144e 0x2412047c0050032 0x64474808f13de)) (q (w 0x142bc801900ca 0x15e400c85b90116 0x196035806f000a 0x18ba013c02700e5) (w 0xb947618b7b0c5a 0x26540f081cf181e 0x1e3c7ed831d0ede 0x31bc1ac83b71b0e)))) (q (q (q (w 0x1eac48289dd1446 0x14ec0ca82e10bde 0x218430c82eb0e06 0xcac278832b128a) (w 0x186417580270682 0x1c0c2bc8019000a 0x9e02f806500de 0x2cfc47681050f55)) (q (w 0x224c00286190a82 0x172032c91f0032 0x584541814f003a 0x361c74382a111b2) (w 0x27746c78e0d076e 0xba00ec541032a 0x2994467882f11de 0x144fc87ab0a82))) (q (q (w 0x9a017c0650032 0x72017c02f13ea 0x21cc40f861913ca 0x19400c8005005e) (w 0xbe2528394803b 0x6544f78b171885 0x32c762801911d2 0x194013801d1112)) (q (w 0x2cfc2f6401d80be 0x150430c8105004f 0x42a02ec0050032 0x19630c804704e2) (w 0x1ae374812f12ed 0x3ac2037ca110031 0x1bc02e40738cc6 0x27bc621405d803a))))) (q (q (q (q (w 0x22e48f88e900df 0x303c2e9806b0edd 0x288c3c78ac91bca 0xe02035c61918b2) (w 0x3d92047c0471842 0x1ac047823b0a7e 0x66c68d846b0146 0x34243b7406b8c32)) (q (w 0x202403581cf042e 0x1de43be878f0f9a 0x329c62d8c5906b2 0x310c63383b70766) (w 0x1468d808b0e06 0x640cd894510c2 0x3c6402e801d123e 0x17c00c805d123e))) (q (q (w 0x1dcc2ae8184803b 0x87c10d82a303ea 0x27643d787810096 0x2a7460780090ede) (w 0xfac6158f6b0326 0x14ec17085ef096e 0x14bc28940098c32 0x176582890c8097)) (q (w 0x1ae59f87ab11d9 0x15e204bc019123e 0x15040e6409d92da 0x100a052c019000a) (w 0x65458785971b22 0x198475c85390692 0x2762bc809d0c9e 0x364413981690575)))) (q (q (w 0x2c3c4ee89ff1c8a 0x193c3308541032a 0xaea063c20f1d62 0x15046968d9117c6) (w 0x6541db89dd04e6 0x32c76288d681c3 0x1984327820f01c2 0x31c43b80c71d62)) (q (w 0x6400280a5013a 0x23a204ec097003a 0x2bfc621822513de 0x15e429d895b07ca) (w 0x222404b8019000a 0x52c01d013a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,56628808704041),(2,1867876),(4,18777536190792338608188283965143187462),(5,7969961829219655180343),(6,990909029164458080),(7,77380476813767555505176672),(8,128657491853459),(9,128657491853475),(10,16107511920),(12,15301853280),(13,25390246441303525526994953),(14,125357211844734),(15,9445858970111482773606),(16,1085497817156272224),(17,69825498669141),(18,454903697558937605),(19,68725986820140),(20,633890287736155300456131706976),(23,9076870058088563261542),(24,1630311),(25,1076488965479981159),(26,106115154387097),(27,9224480053219892379774),(29,3894601491335800535868147214155816),(30,8117526766915173908577),(31,38085775508343431981654062),(32,3837125451857222901777),(36,9740061028098951421956),(37,4501442454832139616282),(38,9740205152083120300036),(39,261357629031448721997908879106921426108420),(40,633898146676225420341676277856),(41,1053963823135006816),(42,11275534473),(45,454916893846347821),(46,7084058684394849173536),(47,1376296),(48,13691363373),(49,1130520614727041120),(50,2048704129163859728495675164532752),(51,17614238548354468232217242232575541252),(52,72845934651164423063601197),(53,864759854441955372),(54,132507191197798),(55,558499684470415404),(57,68726255525933),(58,135255903748198),(59,9076626847212990783590),(61,9445858983856384753760),(62,11678236816),(64,1405099412452998472788113635085833565112614918),(65,9445858971761287086191),(67,125352849408065),(68,8892398118148678606944),(69,864791192335556652),(70,591802139789078179472883843126),(71,4989943235028162985840326029344793),(73,9445804940662265593952),(74,564564736590941682642402517010),(75,1026926276612980780),(76,72844274606351017906864224),(77,2048756128992776158868988894584838),(78,8412580058017632190488),(79,3800484196077745479725),(80,14757800630218742456341),(81,5704785945),(82,8412670166294130425880),(83,382838407610703891),(85,74357387474467635791880370),(86,17181605972),(87,77380476935389485127393406),(88,4989950664784203804821703183507559),(96,609124837009790465027313311780),(105,47830903496723),(106,7951019032533302474366585011306502),(107,3800470681981268074546),(110,14456693229382109350876470473903882244),(111,5192893617573040740107650897780832),(113,297096063561156233993265647149130447516363372990873604),(114,70729687520766035332595859),(118,1026937824371482720),(120,74356059178275094559613072),(121,8006711170294772555873),(122,7969961829223414095968),(123,68915856028935229633200172),(124,963857191877664914),(128,1085498910291976233),(129,633897541549340921010334974048),(137,37783101295545512528027689),(138,4169450606597618663441),(139,77380144758874426444087392),(140,31904007450130133774236080146934341638),(141,10805747849),(142,116558434132033),(144,1153050709974827110),(146,72845934961949634481586272),(148,106111261614139),(150,20272877059324789673911444252771090438),(152,20272877059324789673911444252838428706),(153,2109620689871344523598971118075908),(154,633898145827805806135182606432),(155,120409073926299),(158,864775251027296310),(159,9445818459157326856288),(160,64685390486609711858696257),(162,468429892020183076),(166,17614137114020506693974371236686495750),(169,4685941401522220113956),(170,1107955334167093303),(171,291309788581627409996303453682660656128025),(172,47832447066143),(174,57181517406246),(175,106115154387046),(179,3800295021801772449827),(181,8052366698602980249047719064313862),(182,9445723872017259429983),(183,58337460022474984873205768),(184,3726625148992850567188),(195,596753899208286886129065263149),(203,12282306662),(206,14499631789826468495405),(207,106114550341785),(208,1130515666857607233),(210,1026937825378115680),(211,558482092150153260),(212,106113677860960),(213,106113677795424),(215,463903200232415267),(216,6789226075725204103294),(217,8523849836),(219,7932928714643803988094),(222,37781367125934158937137158),(223,7895764965432524087316),(224,7932955736240964255868),(226,163425918870836021505156055048),(227,121509726691477),(228,8412471970525923156013),(233,8892199935021566181472),(237,9445791402919644151904),(239,1130507972424163494),(251,8855301899839649194025),(253,92919941062758),(255,100616656707686),(257,100616522457190),(258,100617059360870),(261,1026904286246568021),(262,819750800901554279),(272,12953509909),(273,529902719198411212615589019712),(276,6494015113544400576534),(277,1080969466973888553),(281,4685936897922592776233),(282,4501492001575671291949),(283,3726508045506934284323),(284,1360467971391464294561896375284919268213309444),(286,508963389520060457),(287,311994743918519630106273644550),(288,9224444023324233981996),(289,37783101295528469560926214),(290,3837251568588969656337),(291,8412683688643522666644),(293,1053944579064422445),(295,47830433685512),(297,3837386685926860963862),(300,633863385114819247494014689302),(301,309521885896094869760757776409),(302,17593863946259),(304,16107864176),(305,828746452599537729),(306,9076798001594171441248),(307,120960709206169),(309,1080956273908097049),(311,963858841145106578),(312,17282012649333070207477987458339233808),(315,20937612825962454552002593323711856646),(316,69822948196399),(317,1080995317913337959),(321,783719254499467401),(324,4169459613797343404077),(327,671076481015029785),(331,4169450606599229251601),(335,4169459613798752444461),(343,132506520821965),(351,12953510036),(353,34088820228122),(357,53332018405388),(358,9445818459157528125484),(360,267426484283608800524065120276),(368,3837377681477190623237),(369,122609975935072),(371,141303418437728),(372,14499402080404331839506),(377,1108005918950777015),(380,131954348261434),(381,69823350890521),(382,1080970021830525025),(387,3837386676579804274711),(393,38085332736931222906052649),(394,2535563670948053480896239912484870),(395,16577388646),(396,9076545751630419378238),(397,855785096552431766),(400,15905824860),(401,529893954153925386906538664009),(402,527419886947570710633786105900),(408,7895778488877669212257),(413,6715416575933127229484),(414,37781367125939106739388422),(415,311992929976338370547667189790),(418,941360630995689542),(425,12886425645),(426,130307497500716),(427,9113515799321632366689),(432,58337460022480482365063264),(436,1126017018187104358),(443,75566940609472214338617446),(444,14462819345579271913478),(446,37783101124391132622823430),(447,311979932621640291905047756806),(448,328785315336847385),(449,72844901930778954671726718),(450,633900867054719691905198702695),(454,106115691372670),(455,106115691053182),(456,106115691176062),(457,7933059288241168408631),(458,1108016364579504230),(461,5192905996970887672984760121565247),(463,105015642677374),(465,8389435469),(466,1058443780108345388),(467,106115086368822),(468,7047494005754975993983),(470,7121267455304791982182),(480,18777455066106893084544300493750681606),(484,4362526751),(486,9445858996502446194784),(491,13221773458),(492,13355991186),(493,968391031161602144),(495,4320522173774844314571611998257177),(497,2150175605558333572413412574863366),(499,382846103521140741),(503,633897844112819167857870635053),(505,11953940565911115702276),(507,14228750533),(508,460545734469137488663927832592),(509,71335294218790557849731174),(512,77379370009135226016702560),(514,4169432559761368489989),(515,1753287),(516,16577650790),(517,16576921702),(518,117108861214785),(520,8744788135109963817004),(521,36264869868749403548497216226461729748137172738054),(523,2555863418060517845855463002185769),(524,105785658232683075817701406),(528,1080994218401955885),(530,16107503721),(531,122610244370528),(532,1026937271595401308),(533,1824016129241743426),(534,75566940523918666772398258),(535,13758644370),(538,8855274924975223341121),(539,135253218680934),(540,14698168466),(543,53332018855961),(546,72844901930774556155052072),(547,277327586008279246283613536262),(548,128654337433645),(549,508966138500743215),(551,62129319977027),(553,125358553686081),(554,55010736933383354953596969),(557,125908712448044),(558,50033483800601),(561,132506520682540),(562,837769594571071551),(563,4169459613798484017197),(564,1085468126852464684),(565,12013019161),(567,117108257030198),(568,125908377247788),(569,12396716473473078755361),(573,15772459052),(574,8523374642),(577,1126035160867315858),(578,1108016357062533159),(579,1026922978011217965),(581,12396716473473078755344),(582,132505178579040),(583,391847256132993049),(584,132505178087520),(585,77380144857937673381552225),(586,8744788135112648163372),(592,1159776235367156226079785508059183283840270340),(593,14647120165776485146642),(596,17613812570706838555742885950705942532),(599,1112510068736827545),(602,3837377677628765667349),(611,84122572652598),(612,130307430506541),(627,30528771529025054149287942),(629,84122639761453),(631,8892249483964524249190),(634,119311441764448),(636,119311441272928),(637,119311307055200),(638,9076856545638199115939),(640,119311374155873),(642,17946687563788653775548177312645267462),(644,53332421509152),(647,18777455066105684232466624513134764038),(650,9445858996500970266750),(654,1080961228623568941),(656,100616656568422),(657,837761894030172200),(658,77380144776890474221011040),(664,7896026202251075575849),(674,3984951630217771237382),(677,121510733455456),(678,121510330736736),(679,7896026158266650681369),(680,121510666272865),(682,481942341511651364),(685,117108861214744),(687,4990005136562566303963223368908820),(688,117110941868185),(689,12550865044),(696,12913288357382577635358),(697,122610245099616),(700,14228652116),(701,122609976205408),(702,122606217838688),(703,122610245099646),(705,1004422578033639521),(707,1004422578033639551),(708,141303351337057),(710,1126018118638256230),(719,122610378874976),(722,122609573568608),(730,9445732885817342558304),(731,9445732885816805687392),(732,141303351869537),(733,9445723876418527690848),(737,32039855012065095822385156),(742,34636696854536),(748,104465886945382),(753,72844901930778955745706080),(758,4295442476),(759,6174711827),(760,131407411134566),(761,131403384602726),(762,132507191599206),(763,117112149827753),(764,11275149415),(765,468430992672546863),(766,38387564223371075929284681),(775,131948442607657),(777,117110337642592),(782,508966138030923824),(784,1080947480499396632),(787,16107044904),(789,990910129816895584),(795,106113073102872),(799,1405100772419330793207916444504422974826758169),(805,8389533803),(806,508965588677648429),(813,609123930094064863661878567015),(822,62126769414169),(824,4058747620859629346857),(828,819747498138329155),(829,309514328707733705427297574918),(830,4169432591648816554031),(831,7896044216649584721975),(832,5192841617139735033746291780296712),(841,9076883552391952138342),(844,69822948237354),(847,130854165962854),(848,132507192090750),(852,132507191599230),(853,8449581680390569566304),(854,14295916706),(857,959367337286590613),(862,269901457261869364899290955782),(866,35737819275309),(867,106115154436265),(874,572013781484757033),(895,554003234286264358),(896,16577650814),(897,16577388670),(907,69827377872958),(911,16846250110),(912,16846119038),(913,16845856894),(915,1067479020398936176),(923,4538362960727824130103),(924,37783101124391132689842182),(927,508962288599146537),(930,4058765636908144353325),(934,9445859000902036996222),(935,9445859000902036734078),(937,1153052361390276734),(940,508967238280519721),(941,141303418986622),(942,141300197212256),(943,141303418986592),(944,468414498118836241),(947,1107991623957405862),(949,7932969247040450404496),(952,14647012050793696116740),(955,1806001730732261442),(956,1783450743219552262),(957,8892393599155754688608),(958,1841997538375368710),(959,463924643527991334),(961,3252489),(963,163424709612943488351884935172),(964,14499438113599665651716),(965,309504959495724688157089972230),(967,1765436344710070278),(968,72844901867707118069547104),(969,1805968741356404742),(970,1825629815405912092242252031639556),(973,3252503),(975,4612194985665400012845),(978,1085476374666666086),(980,986405426651365472),(981,1531948),(991,46734747738132),(992,311980235037580650697946431494),(994,3350847),(996,4169419077002918731817),(997,16175112236),(999,968391027940376672),(1002,120960776315042),(1005,132504104607902),(1006,277332120402588647808542720046),(1007,1783483732595408962),(1008,141574247968162237132455074069538412822534),(1017,1769972933713297474),(1019,1130534362044940390),(1021,31133492715769044853112836),(1023,117110941622368),(1027,481942341511651369),(1029,262466260354309245034119086084),(1032,12952600634),(1036,8191322759758202986592),(1038,105563989098560),(1042,463918595274227734),(1048,7896035226495378194534),(1050,828762947690086502),(1052,2109551357974814757784663737139204),(1054,990910129817288800),(1057,22541666271249),(1061,8389304345),(1062,1053962173263904920),(1067,10872832124),(1073,619041354936859388411511070823),(1075,1108018015256494182),(1077,549493036112371767),(1084,105563317854232),(1085,4362412049),(1088,1580821749363736642),(1102,837769594772398143),(1105,277331515939669833294700625964),(1107,1581100),(1114,8389419105),(1115,990909026882715794),(1121,74355727132370470840049689),(1132,262470491963644309505084358662),(1133,563003834994483255),(1138,508963387439702057),(1144,14610105065593773359110),(1146,3726571092053426774041),(1150,2089268948371163109881464744124441),(1159,32039744327097051387052036),(1163,360328107062009881),(1171,106115691372688),(1172,4320608862524291282464005604655240),(1177,549494685379813411),(1190,2535581002108972442637206718496774),(1193,495452590436966473),(1199,11342651539),(1202,262472306053458114634186244119),(1203,15369740493),(1205,262473817026188621641226010630),(1206,68726725288021),(1208,64986884076261718724296848),(1210,463922444504809545),(1218,1126035158719545490),(1222,1080956273908129837),(1224,118761551495316),(1229,990910679573217442),(1245,62128917159968),(1249,391858252256043033),(1255,8389492795),(1256,15089733908562725355524),(1257,309507981847180723676328042502),(1260,262470491963644302907209203716),(1262,6510092350),(1265,572004985391734809),(1267,3984965149814423920681),(1268,486445391383207977),(1274,14295687321),(1275,7010587004609315938406),(1280,14832083052),(1285,55617339782623201728323657),(1288,68725986828313),(1290,990910679572750483),(1296,35737148137497),(1297,4362559519),(1300,14161477780),(1304,609131183648982553635815882898),(1313,1126035160867201187),(1316,53332018757652),(1319,990912329042010260),(1326,56631627382820),(1330,8389361723),(1332,69827377799213),(1333,1130524467246309524),(1335,55617339782617703767531593),(1336,828762948562657382),(1342,69825498636343),(1343,12953026618),(1347,8389361715),(1348,69822948237334),(1358,59380540940324),(1368,68727664943205),(1373,116012168552597),(1374,571992890495311913),(1375,68727060521005),(1376,463904850171019305),(1378,4169401049959085973529),(1386,328785314464317460),(1389,9076653869361651851427),(1390,9445818463005819019433),(1392,328785314934104084),(1393,436889298781020180),(1395,7932955736791659724953),(1396,62126769414176),(1397,2576128490155725788161253572739078),(1399,1004356049392238624),(1400,3837377677627759034388),(1402,83566776385560),(1404,4169419070954866581540),(1406,486445391383535689),(1408,4362584089),(1413,15369609357),(1415,6510092336),(1417,64987511238522682488291475),(1419,35737148137504),(1420,16845832340),(1421,60480052568134),(1422,62128917061677),(1423,1031443625975152818),(1425,463926292795432998),(1426,391847256133091353),(1428,1004359347591594057),(1429,255035597656455968619560566788),(1432,67626139820052),(1433,15053106174029839482925),(1436,13503584177088541573183),(1438,8389607521),(1439,8389402683),(1441,490951190168395849),(1443,391843405828882440),(1447,7010591510958125113494),(1448,436896998315450393),(1449,8523849820),(1455,3984965149813551734820),(1457,16106987561),(1463,71335072429967475556556808),(1467,4685936913316762279977),(1476,2576128491667288936085706539925510),(1480,69827377856604),(1482,1071986469458567338),(1490,106114214813844),(1493,563003283963379743),(1498,1085473624411103334),(1499,32439284391977),(1502,1876180),(1507,1215534909826863055777139390102380245076197380),(1508,35737819144217),(1513,3837170491702391414819),(1514,35738289020969),(1515,137455463973027),(1524,486413501519396881),(1527,4686036000755170156599),(1529,2576128492272046993798200480104454),(1532,20771662165440960689628557447109558316),(1536,572024230469492798),(1537,12349284499),(1540,572019281995718711),(1541,53332018872345),(1542,1053962173263822902),(1544,963857191877664917),(1545,609131183648982553635815882901),(1546,609122116668086099922378760200),(1549,4612194961473527013382),(1554,69823350923289),(1555,65965048824849939653355528919397318662),(1560,69822948237350),(1561,163421989087109479419942584324),(1563,7583834129),(1567,7971237063815741353522026489462790),(1569,8321974316),(1570,69825498406943),(1575,25692736069540179337207812),(1578,571989590349651988),(1580,35738087710761),(1581,35738087579673),(1583,105784551419031454325391380),(1587,62126769381408),(1589,4612140935870721400873),(1595,62126769381401),(1596,46734680629268),(1599,2147688455),(1601,100063745957947),(1603,571992890763747369),(1604,468400752277372933),(1605,62128917061673),(1606,62126769553449),(1607,572019279445581865),(1612,1076452127142633570),(1614,22541666254865),(1617,62870636657588969543925896),(1618,128657491853436),(1619,35736879570961),(1623,32439284260889),(1624,1466492),(1628,137453047832678),(1629,468400752277348360),(1636,414363603458793491),(1637,69826370822199),(1638,137455464046739),(1643,132506520862933),(1645,138002401026172),(1647,69823350825001),(1651,277332120513260106701752254508),(1654,3837386685926659637270),(1655,328785314866995220),(1657,277332120402588647808542720049),(1660,57181517660167),(1661,3984965149814021595204),(1668,17593863921672),(1676,563006585048506404),(1677,22542136057861),(1680,4612194980716792324132),(1687,102266796204086),(1688,990910679572963476),(1689,106114550341728),(1692,436896996301938708),(1693,89070710726780),(1694,959368986084155450),(1695,572019279445549097),(1701,4169459609948582846505),(1707,990910679707459780),(1709,508933148923707400),(1710,202679577162711057),(1712,819742003801809045),(1713,508960090515644448),(1714,508965588745117766),(1715,972894630655230105),(1717,68726725304412),(1718,14832083066),(1724,92366560567303),(1728,207996898847158477818741964804),(1731,53330676359185),(1732,118782532991115391225872388),(1735,1024091),(1736,8389402715),(1737,6789194545576788058167),(1738,9076798001594171441305),(1741,119988322720105807885680644),(1743,571991241496305699),(1744,391851654649405465),(1746,3800421132487614578713),(1747,40878142403238241188233617921160921126),(1748,1053968221517553861),(1753,11745296521),(1757,8389484589),(1758,14026997897),(1765,508966138500227081),(1767,132504104542374),(1768,468430992672432175),(1775,69825498669136),(1776,968391031162069145),(1777,69825498669088),(1780,8389484645),(1786,8523849825),(1793,3578997148809330630676),(1800,68727060791341),(1802,69827377897573),(1804,572024229798092847),(1805,529870376669163829950157144080),(1806,69827377897517),(1808,14295695507),(1810,68725986951193),(1815,486444290798067748),(1819,941353489002733713),(1821,101166412513432),(1825,15368970365),(1828,828762948092846232),(1830,1130529414847176891),(1831,454916894383218713),(1835,57430765657770610398552216),(1836,4169459613248057319446),(1839,3800358068347996520473),(1844,16175161573),(1849,1112518866104737967),(1851,4685936917165052977193),(1855,1085497817693896828),(1857,328785314934104086),(1864,2576168110887181895000464695066690),(1866,486444290798067732),(1869,1153054011731583152),(1871,4161200135),(1872,68727060832301),(1876,30239120105491),(1877,463904850170945558),(1880,8389492833),(1888,3837386664484639416328),(1890,12282175636),(1898,8389533773),(1902,16107995241),(1924,334873742567327700226755282837327702073493),(1930,8322424937),(1932,53330676391977),(1939,549493036448129074),(1943,3837386685926861209608),(1948,117110270664857),(1950,14462814868921438257198),(1952,563006585048506409),(1954,3800484190580187258921),(1965,14832099453),(1975,12282306708),(1977,101713147510824),(1984,828762948562657443),(1985,57177826205703),(1987,59380608049219),(1990,102266796236867),(1992,391847256401567769),(2010,1080981019430133872),(2013,57179973951495),(2014,1026939476591673491),(2018,68723839295543),(2029,118210252169369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be0378f3911d1 0x292063cc0310ad 0x6404e888900de 0x2844037c097003a) (w 0xeca04ec0970032 0x1032052c19b034e 0x3dcc3818f6f1186 0x15e404e80a511d2)) (q (w 0x6404b806f0146 0x33ea037c01d041e 0xbbc1eb409787d6 0x42a051c2f1013b) (w 0x2960e884150f0e 0x27c070c07312b5 0x12c44b6842881d3 0x1192075c0190a76))) (q (q (w 0x32c4ee8eb10ac6 0x740758579066e 0xe7c14140eb8032 0xbac34989f70362) (w 0x142207dc40b066e 0xa6436d83e308ea 0x21844a288e9076e 0x191c33286630ca2)) (q (w 0x3a403680fb01d6 0x140378195003a 0x284443b40e98032 0xfa405240eb92b6) (w 0x14bc1f187e10aaa 0xdc2ab85930b2a 0x1194474872306ca 0xd6443088890bb2)))) (q (q (q (w 0x16c4ee8f871d62 0x654587829d055a 0xde04f840b0c2e 0x1654284816911b1) (w 0xab436d89dd08ea 0x25145878299053a 0x1994331865110c2 0x27c03680370c8e)) (q (w 0x1400a80e901d6 0x640378195003a 0x760378019163a 0x1342b880850b21) (w 0x302a01bc7810fea 0x6c684404d8782 0x26ec14b804d0a0a 0x63c54e81d10ba2))) (q (q (w 0x6e2de86110cb2 0x247a026c53b09cd 0x1400c806f00e6 0x2c403e401d803a) (w 0xe34381819f0706 0x216354806f865e 0x23a204fc4a51b4d 0x1c842c140a59e82)) (q (w 0x1542058c75300f2 0x36542bf8d6708b2 0x6438084f704ce 0x31a074c01d066a) (w 0x3cf2063c00500e6 0x1dfc58d819d03de 0x19441ff85bd01ae 0x32c5d280c681af))))) (q (q (q (q (w 0x21844a2804d015a 0x643ad80e100e6 0x31e00e8005066a 0x38600c80e10009) (w 0x1cc4c480e91329 0xa6411381e11646 0x38423f8afd0d92 0x6406386270cb2)) (q (w 0x17fc00e83350062 0x256a063c05f000a 0x2c2070c1d51a32 0x1bc042874f1fb6) (w 0x2c63ad8703071a 0x2b438084f7013d 0x3d1402682df132a 0x241405880a503d6))) (q (q (w 0x25144d8875b069e 0x38411e8d1910c2 0x31c10781d50c06 0x142de801d0032) (w 0x15c11a8238813f 0xfac22e814d1662 0x63c29d82cb017e 0xfb40ce803680af)) (q (w 0x2fc524845d021a 0x63c29d8e4f16a2 0x2fc2f78066806f 0x1e243c740678a76) (w 0xc2408540b18f82 0x17ac2f484a9081e 0x180416f85bd0e8a 0xb7c4788b2a818f)))) (q (q (q (w 0x3a6577875281c3 0x2222075c77101c1 0x74402b40fb80e6 0xdc2608059153a) (w 0x32bc29d80bf0596 0x12041c780e8806f 0x1dc434280e100fe 0x15e0c78cc9018e)) (q (w 0xccc6e78c990925 0x34e44ca405985a6 0x1fe26a8d57016a 0x434068804301d5) (w 0x129426980b5020e 0x15c294807f0a02 0x7641ee895b00b6 0x16f454e85d103a2))) (q (q (w 0x2514430818f0eb6 0x15a03fc5ff00e6 0x2f1c0128a5d02ce 0x943288665031e) (w 0x3440da896a80af 0x2d4064810710ae 0x31e43083dd09a6 0x1af440580b70295)) (q (w 0x31c52e81d104be 0x129402b85290a5e 0x256c06b8025132a 0x2b403f86650ca2) (w 0x63c35b82df006e 0x3ec039894510c2 0x388442b40378eb6 0x2b6c4ad8e4f015a)))))) (q (q (q (q (q (w 0x1cc3ad8703071a 0xdc53f40578666 0x1cc455805711d2 0x5a4161403781f6) (w 0x1a1c128880b11b2 0x1afc364844b120a 0xd3c6b18509052e 0x11fc01281d100b6)) (q (w 0x25140c7801b153a 0x19642ff88611112 0x6401b862700e6 0x6e002809f003a) (w 0x360201bc2df0941 0xc7c04780cf04ba 0x1c0c1c682eb064e 0x6bc0338037014a))) (q (q (w 0x19940ea8a5d0bfe 0x63c68d89e90ca2 0x2184444894514fe 0x1404f801b1e82) (w 0x160a00dc01d0032 0x15e37c872115ce 0x105a033c723015d 0x348429c87590626)) (q (w 0x1fe30c81d50cc6 0x3a6c36f8e3709dd 0x6c3ad806d05a6 0xe342ec409f8666) (w 0x27e04f801c814b 0x218429d84e712b5 0x32c418040af928a 0x2bc4c480cb018f)))) (q (q (q (w 0x27c3138ea10666 0x35e00e80050032 0x16fc38d84130ae1 0x1e4c3bc88d90ff2) (w 0xd3c48282df195e 0x11fc6b185090896 0x63c4dd829712b6 0x21844a2888911d2)) (q (w 0x35c7508659014a 0x3b7400e801b0032 0x17c002809f0c4e 0x23642ab804a813f) (w 0x4b41ac836f0ea6 0xfa437186e91016 0x2fa42eb880713ce 0x256c11b805b176e))) (q (q (w 0x2184002861903aa 0x23a416f809f128a 0x19c4828019075a 0x74205875b00da) (w 0x24436e404b8036 0xe3c1de83bb1252 0xdda048c75b0722 0x262460180911632)) (q (w 0x191c4ad84eb009a 0x1419a83ad0096 0x2184036840b0032 0x12e00d801d128a) (w 0xe343b381e10701 0x346c01b404d91d2 0x256c0c7804d0c32 0x19c482804b1112))))) (q (q (q (q (w 0x1d6c0368861128a 0x6c205801d0032 0x26c4002809f03aa 0x19c2a08486806f) (w 0xdc205875b00da 0x12e00c801d0036 0x198c2a08d6b18d5 0x6401b804b12b2)) (q (w 0x2201bc005013e 0x218432c81d501fe 0x2fc1684009928a 0x262429d80091112) (w 0x27c00286150cb2 0x302004c019006e 0x12c418988e9071a 0x6c205801d0012))) (q (q (w 0xaac002861503aa 0xdc03f8037013e 0x64002801b013e 0x661c68ada8013) (w 0x2600488a70039 0x1e428a80570ea5 0x21ba00dc06f010a 0xccc02f401d8e26)) (q (w 0x14dc3328096806f 0x13634887448097 0x28446c812f1ab9 0x5ac37782790946) (w 0x1c6400287df0eee 0x29bc02d804d0012 0x15e5348004809b 0x2bc002406f8012)))) (q (q (q (w 0x247a03fc0091bea 0x2652042c009010e 0x23a45148a7d048e 0xc48240918196) (w 0x27e1a7805f012f 0x129427b800b14fd 0x2453e8989132a 0x158447440a19112)) (q (w 0x21444480a11312 0x1c6443540a180fe 0xd3c6c98904814b 0x2be16983330012) (w 0x2414622804d12b5 0x378c4a288e9069e 0x142de85ff19f2 0x2bc199818f0012))) (q (q (w 0x3240798fbc809b 0x2624474852110ae 0x214057804d176a 0x13605080ff00fe) (w 0xe0457181e51b35 0x297433287df0b86 0x2be30c880713d2 0x33cc1ac8bf30e85)) (q (w 0x23d402d808f0536 0x29741e780ae811f 0x17fc67c8de31a36 0x7540c780090b7a) (w 0x1944ad40af800a 0x256a060c005128a 0x23a41758317011e 0x1044038de30182))))))) (q (q (q (q (q (q (w 0x2bc30c8861128a 0x63c02688ab03aa 0x1fc00480050142 0x1340398004809b) (w 0x33c41a404d9362 0x136037804c80e7 0x39cc5ca8f090601 0xa3414a8afd0c8e)) (q (w 0x15ec658807d0522 0x14942da8491194a 0x6a427c84010b76 0x83c1698445066a) (w 0x494018895b0ebe 0x1bc793899480df 0xd447482df0b7a 0x2c4a037c34f120a))) (q (q (w 0x215c09d80c5095a 0x10042da857b1962 0x1bcc433407d89f2 0x32c442b80e50166) (w 0x5cc2db848d1a76 0x1e941d4817b02ee 0x1bc5da807d080e 0x4941698035088a)) (q (w 0x1c640d48005041e 0x243af834f120a 0x2ec299813280df 0x2bc427386650186) (w 0x7544a288610392 0x256c1f288ab0c32 0x247c444806f000a 0x1be004804d010e)))) (q (q (q (w 0x1bc03ec1a51311 0x21c48f8889066a 0x252037c04d0012 0xb7c05386ef0936) (w 0x12c4004871901fe 0x1fe00285ff0b7a 0x74412b880b0585 0x174452e86650ca2)) (q (w 0xd6400285ff0b7a 0x141f280710bc6 0x23c3b581be811f 0x23a4175895b004a) (w 0x2514430800500fe 0x1bc05f834f120a 0x21c48f833305a6 0x1a6203fc04d0012))) (q (q (w 0x24578820b04ae 0xf9430b80bf01fe 0x23a2047c00512b6 0x1fc047809594e2) (w 0xd3c169890500de 0x24043891f0666 0x1444068879480ff 0x2945448d9f0686)) (q (w 0x1c6416f8371164a 0x7e427e8ca4811f 0x15cc0d58857022e 0x1c24132876b1c42) (w 0xbac199875f09ea 0xcc36b40a18bee 0x296004843d0992 0x161c2db80890ef5))))) (q (q (q (q (w 0xe2c1c48491014a 0xb4c00483cb124e 0x22602683330ebe 0x28404486c71a65) (w 0xc4012808f11d2 0x251443080050b7a 0x256c037834f120a 0x21c48f807f1312)) (q (w 0x266a012c04d0012 0x2c944ca84f5094a 0x1bc16f837100d2 0x1fc4c4834f120a) (w 0x247c0128bb5000a 0x2540268009010e 0x247c19982d3004a 0x1fa2012c009010e))) (q (q (w 0x199424585c1187e 0x107c2ea80b9096a 0x11c1f281711c5e 0x2514430804112b6) (w 0x22ac30c81d500de 0x106002804d004a 0x20f434289531329 0x191c1ee82990db2)) (q (w 0x256c54e8a5d11ea 0x1bc0c3875f0b7a 0x1401288ab03aa 0x21c48f80411312) (w 0x1142034c04d0012 0x5240ce83e1028a 0x1e3c2b28b89028e 0x1a044ca81590136)))) (q (q (q (w 0x194138817f0212 0x11c0ea894510c2 0x201c47a82a90536 0x19600286190012) (w 0x5bc3408c13057d 0x23a41758327062e 0x11c10d81e100ca 0x1044c4806912b6)) (q (w 0x61c45581d50c32 0x1d7c03780ff004a 0x140268087123e 0x22012c9b10012) (w 0x1401286630366 0x1e0c05c8048804b 0x7643ef89d9083e 0x12c1f28e9503a2))) (q (q (w 0x1cfc14b8b5f0046 0x1432c86bf0d12 0x2435b8edd08fe 0x1a3c14f4023804a) (w 0x1432c85fc8083 0x9400486b71dba 0x278c1c989148093 0x3b7402080048097)) (q (w 0x10601280090d6e 0x8c01a80911311 0x19647c388611156 0x2435b8edd000a) (w 0x21419a895b004a 0x25142a2807c8047 0x196419a802310c2 0x2144ad8025000a)))))) (q (q (q (q (q (w 0x377c02d88d88047 0x1afc34482970082 0x3b74002865908fe 0x311401280090d6e) (w 0x2184042834f120a 0x106004895b128a 0x24141b883930cfd 0xc5c1ac8318809b)) (q (w 0x13447485d903fe 0x26241a789050e32 0x22ac02480410a8a 0x2140118861128a) (w 0x9400480050cb2 0x11fc39f402392b6 0x8c0ea8af90f92 0x15c012800512b6))) (q (q (w 0x2ac400240238012 0x72c27e824a804b 0x12601188a68083 0x15e0048087123e) (w 0x207202dc40d1039 0x1967b780c90d66 0xfe4086804311e5 0x6346128b0106d6)) (q (w 0x37a42a480651c32 0x3dbc05a872f1b1e 0x1400488790e1a 0x189c23480230f56) (w 0x10e02480570046 0x12e468804b11d9 0x12c034c89d1601 0x243d5804a80df)))) (q (q (q (w 0x1eac037404b8046 0x12443c80230086 0x10e02f80ed0012 0x24021870d0049) (w 0x13602688e8804b 0x222402480650095 0x38540434025804a 0x2400280250097)) (q (w 0x224a012c0ed0086 0x10c01280490096 0x372012c009000a 0xadc08a404381b6) (w 0x15c70a80088097 0x1f746654065800a 0x23442f686d5176e 0x146f480231212))) (q (q (w 0x363c034806f8012 0x1401187ab0746 0x15c032800910f2 0x1f52034c0250092) (w 0x2d417f8ad500e6 0x27642398d1a80e7 0x125c127841f1266 0x1354267891507ba)) (q (w 0x11c41986190c56 0x1f648487f30fd2 0x16f446c8dd11d81 0x2d40398c9d18aa) (w 0x2434476804700fa 0x19438689091066 0x8c43c87ab00d2 0x363c30c83a31bd2))))) (q (q (q (q (w 0x15c00280250092 0xdac1fc40698012 0x329c66f8c251602 0x37a41d18d8f00d2) (w 0x21e400280230f56 0x9402480570012 0x327462a88d880d3 0x2dc05e89d880e7)) (q (w 0x15c7ad806880fb 0x3a7c46c40698012 0x227466f887b0792 0x3e346c7806f08aa) (w 0x3b140d983a30c9e 0x1401180cb0f56 0x9402480690012 0x25d2034c06500ae))) (q (q (w 0x25ac1f0890f0aca 0x3cbc34881e507d2 0x242de89531646 0x1be02380050c32) (w 0x75c05e815300e5 0x1ce00480050c32 0x54c15e84d91085 0x27640e78cbb1266)) (q (w 0x1fcc74887b900e6 0x17b41d18de91b1e 0x2434023824f00de 0x8c4848833122a) (w 0x186427a80650e1a 0x1a427d8879000a 0x9402480570012 0x1c174847c80cb)))) (q (q (q (w 0x386c575878f01a6 0x363c63f836706d6 0x329c66f83a31bd2 0x14612818d1602) (w 0x13ec43c80650012 0x94024806909ea 0x12003c00900ae 0x114c41989090232)) (q (w 0x1c2bc85470012 0x224c07b8578804b 0x1c2298879004a 0x114c48f80230012) (w 0x13a012c0070012 0x198441989090bde 0x14229861905c2 0x1c2bc85470012))) (q (q (w 0x15e448f85471722 0x13e004800708a6 0x1448f803b1219 0x114c2bc804f0046) (w 0x1240128009000e 0x1e0f18130800b 0x249c4b882010ecd 0x1aa012c70905d6)) (q (w 0x12448f80050046 0x246fa80868047 0x172c002c023000a 0x8e3e580048013) (w 0x389201dce430009 0xb5c0e986df08ea 0xec036875b09de 0x1260028627055e)))))))) (q (q (q (q (q (q (q (w 0x229a027ce1d114d 0xfd41f740579d42 0x1d7445380050bbe 0x12435b804f00ae) (w 0x101c2bf8cd68093 0x1d6c3fb80750e9a 0x14157840b00da 0x2f40c080b080cb)) (q (w 0x2d1c42181c50216 0x1632034c04701b2 0xbf2035c2ed0e46 0x15e02b8df500ca) (w 0x712037c5db0009 0x1f3c1fe80cf048a 0x2edc034899307b6 0x2d8c4ac8903008e))) (q (q (w 0x1941a788e710ba 0x1a602b83ab0076 0x23cc4ec80b71071 0x2f4c76a8d8f105e) (w 0xaac55f84051b76 0x1ce1a7861f114e 0xd3c0398129119d 0x92a024c04900d2)) (q (w 0x1a61ca81cb0be6 0x1082039c1a10b19 0x1d41fa806d0be2 0x1420585db0bbe) (w 0x63c2a0805c80ff 0x3334241405d9422 0x11ec4268721094e 0x1420585df08e2)))) (q (q (q (w 0x284402e891c810b 0x22607f8084810f 0x142a083210bb5 0x101c0358352811f) (w 0x12401d808900fe 0x1fdc1b480748093 0x2412044c06d055e 0x246157815519b6)) (q (w 0x2b1434284850439 0xaac4ad8467008e 0x13140e3899a812b 0xfd41808b1f03f6) (w 0xccc2ef8cb11c76 0x2442c6409b800a 0x188c04a8cb11362 0x29f44ca840912b6))) (q (q (w 0x24600288ab11d2 0x132050ce690009 0x26c04880ff069e 0x102c04a404d81fe) (w 0x129c21640918c3e 0x25639084270a96 0x15400f857d1945 0x134c22b86f70b6e)) (q (w 0x36a4585854d0bc2 0xee41e28121194a 0x3fc04d83010786 0x1420580950eba) (w 0xd642478994803f 0x76c090858d03c2 0x78403440a58e3e 0xa44ca80d9061e))))) (q (q (q (q (w 0x32442b80a5194a 0x3fc3ae8095003e 0x102c1a7890505be 0x26c40488cb111d2) (w 0x26c455804d00ca 0x21200fc0ff114e 0x3fc3d58905184a 0xbec48f4029923e)) (q (w 0xfd4039404d91d2 0x1403f85df080e 0x14205808880d3 0xa4026806880e7) (w 0x12400f891f08d6 0x273c31b401f81fe 0x229c03288870cba 0x1ccc32e89028053))) (q (q (w 0x1504453834f167e 0xa419a80650c26 0x212014c01f0076 0x28c2ef404990f2) (w 0x21c4024800500d2 0x274180404990f2 0x32c19b85df12be 0x323c467404d800a)) (q (w 0x196468888f11ce 0x1a034c5231125 0x192c76a82df06e2 0x24744768bb71862) (w 0x134032806917de 0x7c02487cb0f56 0x1e00280290e1a 0x1965f78e1d1239)))) (q (q (q (w 0x1406587a919ad 0x20ac1be888e80ff 0x194042c8e711a2 0x1340038df500fe) (w 0x1e00f80290092 0x2cfc4768c8b1205 0x322c473406580d2 0x19603288d1111e)) (q (w 0x299412085290fa9 0x23b42f08da90be2 0x306a034c005092a 0x1f2c03484351af2) (w 0x316439c4069800a 0x22615a83b70306 0x20ac44788e7119e 0x13ec3d4806911a2))) (q (q (w 0x1f2c3d5806500c6 0xa4024804d0196 0x1960028007003e 0x1d417882ef07b1) (w 0x1a6205806d00e6 0x7dc33d8d7910b9 0x10a036c08500be 0x3224185830f04fe)) (q (w 0xbc39681e10dce 0x12c37e89150d0a 0xbb40358bd30f3e 0x243432e89cf11da) (w 0x8ac2058833123a 0x21740de402f96c6 0x10c6bc837c8087 0x21402f802f0d8a)))))) (q (q (q (q (q (w 0x1a4026806d00c6 0x36a42f88074805f 0x1ac2038a01001a 0x32c3d4865d0816) (w 0xbc0324043800a 0x7c0148049000e 0xa619a80c6800f 0x32c4055402f8196)) (q (w 0x102400584d1120a 0x29f44ca84a509ee 0x23a4065807f00d2 0x34fc455400b800a) (w 0x247c4d88889009a 0x32c1cd8c8c8093 0x26c42dc8d4b0d0a 0x1194646404b923e))) (q (q (w 0x17841fd8da880cb 0x10dc360406d800a 0x1ac203806d0c8e 0x26c415a895b0c46) (w 0x102c02688ab0016 0x12c03280cb0f52 0x2c4d880490816 0x22ac4ad802f123e)) (q (w 0x1c4748889009a 0x129c1794007803e 0x1d74390800e8017 0x7e2fa824a801f) (w 0x12017c5dd0009 0x19d4002404986aa 0x19600483f28097 0x12036c5df0009)))) (q (q (q (w 0x118c00240758cde 0x21600488a280ff 0x12048cb6f0009 0x39fc002409b9616) (w 0x2966d480048147 0x12053cbbd0009 0xb3400240ab88f6 0x2c60048bf8815f)) (q (w 0x12059ce4d0009 0x335c00240b992ce 0x260048ce68177 0x1205ec45b0009) (w 0x4fc00240c1963e 0x31639380048187 0x12063c4110009 0xabc00240d18d56))) (q (q (w 0x35e2ad82be800b 0x33c0c78221020d 0x36e19382eb063e 0x36c43b8113110d) (w 0xafa06dcb63114e 0x2afc47940dd9f6a 0x37406b8c15008e 0xd3c69983cb0532)) (q (w 0x229c5b180db0eba 0xbac039815f00be 0x1d9c1018205064e 0x18a06bc317071a) (w 0x10e421788b70aa2 0x35c06580e7130a 0xe343b3831f0406 0xbac19383170076))))) (q (q (q (q (w 0x88457140d7800e 0x1de18b807681bb 0x34cc07882d70131 0x1540308077040a) (w 0x7a03bc31710ae 0x80c34f81cb0142 0x222406e834f00ee 0xbac19388a702be)) (q (w 0x17c002856112b6 0x11c60a401f82be 0x1dc2b0888880ef 0x26c478a82ab12b6) (w 0xc9c4538317003e 0x1c06b815f00be 0x17d4005824a803f 0x1a7c0e580a10176))) (q (q (w 0x8c17583170406 0x16e064805a8017 0x2944268049005d 0x21c04a80ab0093) (w 0x2561758073062e 0xd4c39186ad1971 0x2244374095812a 0x188443882430f56)) (q (w 0x25402f881f110e 0x3dbc175803b00e6 0x31c037408980b6 0x1c842538cb8812b) (w 0x1261d28048818f 0x1a14135879f1239 0x2d8c115806b072a 0x1cc7b7805f06a6)))) (q (q (q (w 0x80c17580c70092 0xbfc41840d7862e 0x4c052854d107a 0x16341ca4013818e) (w 0x35c009871f0be2 0x80c0398317010e 0x90c438401385d6 0x17c40f88870c42)) (q (w 0x12403981970026 0x22417580c70406 0x2412009c9f50076 0x22ac65c8cdb190e) (w 0x1400581970d5a 0x31dc44440058046 0x65c4fa88ab123e 0x1648f80051362))) (q (q (w 0x2222005c9f50129 0x31c00589b10cda 0x247c00282eb00e6 0x1c00f801313ea) (w 0x1bf4059806c800b 0x236c477847d05ba 0x24c4252840907aa 0x1ac1e983d11386)) (q (w 0x236c4e188ef1262 0x21cc1ea83d307a2 0x106a003c00511a6 0x4e311800b808e) (w 0x1c00fc9450009 0x1401d8944800f 0xf4400989228047 0x2c44a4049879e))))))) (q (q (q (q (q (q (w 0x1cc4918197084a 0x21cc1e783d105d6 0x1e0118007000a 0x1c4c641400b93ea) (w 0x144a287ab11de 0x7e02b801e80d7 0x248c4a0865d0c39 0x24240268069131a)) (q (w 0x7c0038005128a 0x23ba00fc06b0046 0x250432e89cf0086 0x1c002894500d2) (w 0x2c00f806b0046 0xfdc0174005814e 0x2e1ee806c800f 0x1c845eb401f8026))) (q (q (w 0x10e60480048047 0xa22019c2930065 0x1ba4338405798f2 0x2b02034c00512ea) (w 0x6a035c0011672 0xe3419780350eb6 0x15c440401b800a 0x1ce024887280af)) (q (w 0xac0168253107d 0x11410e402b800a 0x140f583790552 0x1b7c0108102805b) (w 0x1d741c7849115ba 0x12c36e404585a6 0x27443e88064810f 0xf6c47d40659976)))) (q (q (q (w 0x1ba459487528113 0xc1c185877f06b2 0x1430583ff19da 0x13e404984e8812b) (w 0x2544ca82e30e02 0x140f580010d0a 0x256c72c89948127 0x384445340b3800a)) (q (w 0x264417780c0818f 0x1b405383d70196 0x35e19a805f12be 0x144019c0330009) (w 0xccc0508dcf05a6 0x37d4313875f00be 0x2592027c0d7009e 0xb47558e7716ee))) (q (q (w 0x1df2016c25b103e 0x3aa461382a901aa 0x140f5883f10ee 0x2ccc3ef87f3005a) (w 0x1cb45a98d8f089a 0x434b8691114e 0x18346fa870d03d6 0xb6002804f00e6)) (q (w 0x2b8464e81810ef9 0x7942a48b3300fa 0x6cc6dd8d8f03d2 0x21b4453825b16a6) (w 0x1cc01688d71056 0x14027870d0c1a 0x37d430980a6805b 0x30c2016c02d066a))))) (q (q (q (q (w 0xd3c6e7890503c2 0x27a027c6271156 0x13c0028051841e 0x13e01688e9005a) (w 0xb41a780431209 0xb44744043809e 0x2cfc408402d8086 0x1d6c45a80588087)) (q (w 0x182c02f8005005a 0x13e00286270086 0x178a022c3bd0089 0xb4c11780451b66) (w 0x5a43e040458666 0x3684272824503de 0x96202cc0d91b4a 0x182c1ff8f9101b2))) (q (q (w 0x11402f407d800a 0x13e0168627009e 0x9d412d86e711f9 0x18340008e5f114e) (w 0x19a04fc00503d6 0x27c437887f0e02 0x204417c875b012a 0x1a140f5802d0006)) (q (w 0x1402780730002 0x38947508af4809f 0x19e021847f167e 0x22204fc1291021) (w 0x151c37280ad0c7e 0x384432e872d1daa 0xc41a788ef114e 0x143ae809f0c0a)))) (q (q (q (w 0x29a033c0670c6e 0x4a4033408987b6 0x239a027c04f005a 0x2cf44538abf008a) (w 0x223c1a788cf1a5e 0xe9a033c04f005a 0x2c797409f967e 0x12ec62781088017)) (q (w 0xf9c05f854719de 0x1d460640d5808e 0x1d4c213802f0096 0x1a4699816c81c3) (w 0x235c34286a9011a 0xf6c46f88e70eb6 0x236002802d0062 0x12c03a84271819))) (q (q (w 0x1f6c0d586dd01be 0xb43ad8391071e 0xf7423a808d01c2 0x237c1ff8f2f122e) (w 0x6bc06a88dd07b6 0x27c1a788cf114e 0xb401888e70eb6 0x235c43680470c16)) (q (w 0x2360028067009e 0x1e7c6ad85e7003d 0x11c04688a70556 0x235c436860b00ce) (w 0x8a00fc005009e 0x2e94051804b1576 0x834380806f00da 0x124c6d286a9132a)))))) (q (q (q (q (q (w 0xdc6e782d303c2 0x189c3ad88891156 0x1400f802d12b6 0x26ec44084188047) (w 0x229c326818f0a12 0xb41a78905195e 0x11fc7dd844f0a1e 0x8c302801f12b6)) (q (w 0x14400f8889000a 0x22aa011c005003e 0x139201bc627008a 0x13e3ae87530aae) (w 0xd6402786850165 0x26541ff80d91f22 0x13e002834f120a 0xe441808d6109e5))) (q (q (w 0xf343a986f90dee 0x1c04171875d0062 0x3582028c005005a 0xc04279827b00f2) (w 0xc437c86f70e3e 0x19e002802d0e02 0xe142198639000d 0xb8c380805100ce)) (q (w 0x22ac199804f07b6 0x1adc444875d0062 0x7c011895b006e 0x14c2003c005005a) (w 0x7c01180310112 0x23a40028007005a 0x7e06b8007803e 0x1f140b2827f06f5)))) (q (q (q (w 0x2a1c599830f1582 0x5742a08d8f0e66 0x40f58003114e 0x7c306802d0756) (w 0xa200fc09f000a 0x1c00f88a709d6 0x7c3ff80a6803f 0x152c2934007800e)) (q (w 0x7e41df81c0803f 0x1c06e88ab1b9e 0x29bc4ca402392b6 0x256c44480230053) (w 0x16240028007064e 0x36f436f40239bea 0x373c169822f0066 0xb600383270142))) (q (q (w 0xb4019c0dd1155 0x37d4003895b1112 0x215c0fc8040806f 0xd3c45384a50192) (w 0xbac3b580711ede 0x10fc0564041800e 0xcc41ab847f0082 0x14003888912b6)) (q (w 0x1c0198888809f 0xdc4d8804f12b6 0x182011c0231bea 0xefc7ed40338136) (w 0xc9c5374037800e 0x256c01b8995000e 0xde0028df50046 0x3b1429d80b50abd))))) (q (q (q (q (w 0x3bc6f08359015a 0xc40118fdb0e12 0xa40028037000e 0x1c6fa895b064e) (w 0x3a843134023800a 0x1c0c1c688a701b6 0xf2a014c0070046 0xb4c1178f6f0236)) (q (w 0x1bfa01bc007064e 0x17e459e870b0106 0x784014875b006e 0x8c381838d0ece) (w 0x1da014c005000e 0x1c19388a70556 0x215a01bc0050c0a 0x17c7b780190152))) (q (q (w 0x22244ad818f1d06 0xc9c1c6831f019e 0xa4003870305d6 0x38444c940298046) (w 0x7840218005104a 0x1c0c18f80cf0ece 0x8c00d838d1fb6 0xc9c45380290a82)) (q (w 0x2652021c00705d6 0x183c021895b04a6 0xd400d8fdb00be 0xc7c0f080cf0052) (w 0x8c1c687030ece 0x1400382eb064e 0x1f6c03087908037 0x266c07a80d1004a)))) (q (q (q (w 0xc9c45384a509ea 0x262011c01b000e 0x1c49383bb077a 0x3042da40258036) (w 0x6c00382eb064e 0xbe265802e8053 0x2d3a01ac2bf000d 0x10e2f183cb04de)) (q (w 0x2ea019c033114d 0x13e00d8007001e 0x1d4c3ed86a90bc5 0xbac19382e3036e) (w 0x6c3ae8007071a 0x1694043801080a3 0xd8428a87530e3e 0x1e416386a901f2))) (q (q (w 0xc7c00d800f0eba 0x1c0c1758327071a 0xafa007c051000e 0x13c007865b019a) (w 0x1c0c1c68327008a 0x3e002801b000e 0x6400a8abf1a79 0xd3c19388a71ede)) (q (w 0xec00780070e06 0x9bc28e83608023 0x229c01a80c91822 0xbac193838d063e) (w 0xf6c00780070e06 0x44002801b0062 0xa4c13d40118076 0xb8c03d87530e3e))))))))) (q (q (q (q (q (q (q (w 0x31c1304019800a 0x3c00880ad0a8e 0x4600d803b0eba 0x116053801b0ffd) (w 0x167c1e540118022 0x18402a8023004a 0x13d407a80d10fb6 0x229c01884a51032)) (q (w 0x6c3af8007064e 0xc9c0214023800a 0x10e00d875f000e 0x7c01480c5005d) (w 0xc6c72b86f302f2 0xbac1938a3103be 0x1c3af86b70022 0x397a00fc0c90036))) (q (q (w 0x1f6c1e3801f03c2 0xcc01280430532 0x15401a80c910ae 0xb401188ab1112) (w 0x4400d895b0ebe 0x1c24191401f800a 0x256c0038327006e 0x102011c0050022)) (q (w 0xc8c00880070e12 0x7c4d880231156 0x2224003832712b6 0x8e200fc0050022) (w 0x117462787bf0466 0xf9c6778109193a 0x2fc38c8047035e 0x251443089051156)))) (q (q (q (w 0xd3c016898912b6 0x1c45383030ebe 0x7c008801b1112 0x117402b4025800a) (w 0xdd4505864d18be 0x181c38c8c010e7a 0x262448280b50d16 0x3dbc00a894512b6)) (q (w 0x1c19388a7069e 0x5600280110036 0x98400880231155 0x222400f8025002a) (w 0x181c12940158022 0x78400c89b1132a 0xc7c18e895b019e 0xe34381875d001e))) (q (q (w 0x1c1758327002a 0x11400280110036 0x3e6128c42800f 0x467b78e4900b5) (w 0x1c00ac03b123d 0x21e417d88e88033 0xca4008401b800e 0x1c00c803b0036)) (q (w 0x1c00788788023 0x4401d88ab1442 0x3e00388790032 0x1c007811d0029) (w 0x1c047891e801f 0x20cc03e80588023 0x1c00283ff0c16 0x1c0078222802b))))) (q (q (q (q (w 0x11c04889148033 0xc41ed80191126 0x1c438890d001e 0x16c269401b800a) (w 0x213439084a71486 0x6c010804b00ea 0x64449801307ba 0xffc00a88d10e06)) (q (w 0xc448683db122a 0x21c4007801105ce 0x460028007123a 0x442bc884b123d) (w 0x247a008c00710e2 0x1c438801100ba 0x5a418a87c0802b 0x138c27281ef0a1a))) (q (q (w 0x3646d28da1048a 0x141ff88331212 0x64468401b800e 0x24541ff8d650036) (w 0x3c018890d07b6 0x44302801510e2 0x660028007123e 0xf6c023800b1229)) (q (w 0x644498031121a 0x443028871001e 0x2e0038005002a 0x21c4005884b0af1) (w 0x2e003891f000e 0x4603f8345015d 0x1b8c38985fb06fd 0x1e6c0714015800a)))) (q (q (q (w 0x173408580b70ef2 0x380c6538d1b0606 0x2184455808b008e 0x2c3c1398a11128a) (w 0x2c30581950766 0xd641928007000a 0x256c0ca800f0766 0x149a00cc00b1422)) (q (w 0x1c042bf8bd7026e 0x2942538a4f0a02 0x6e0078723007a 0xd3406c84490451) (w 0x164c281851b0ae2 0x6c29480b90aa2 0x2f24391877d0ffa 0x3c1808f7306a6))) (q (q (w 0xd64430846b032a 0x6e003800b13ba 0xf7c4748f731f01 0xa74156801b081a) (w 0x25144ad8b0f0532 0x284402f80a1032a 0x6478c8b1d0c4e 0x2cfc57a40198016)) (q (w 0x236200dc0191112 0xa7415684771756 0xedc2cb89dd0e1e 0x150443b8b3d1b22) (w 0x6440f8873032a 0x64444800b0036 0x23a42328f908033 0x153c479401b920a)))))) (q (q (q (q (q (w 0xffc39b80b0803f 0x23bc47d88cf1836 0x86002860b1b1e 0x237c011cb430109) (w 0x3f144e78549129a 0x1c4c5118a651906 0x5043d5801f0042 0x31fc1db803107b6)) (q (w 0x3c5808d8f031a 0x7e002800b0032 0x1dc43fd81e50bd5 0x34c01f87790a92) (w 0x346c1598a2314ca 0x2264479895118ee 0x363c63f800f1246 0x6341db8b0104e6))) (q (q (w 0x8600285f90016 0x273c39c85490045 0x22444508a2314ca 0x8e0028d8f112a) (w 0xcec3cd830301c5 0x42c2e68779016e 0x11c1598ae1051e 0x8401180731a36)) (q (w 0x9cc00f85f90f56 0x11ac1db8b0118fe 0xc41ed800b031a 0x7e002800f0032) (w 0x2c0a087ab0035 0x3c01883db132a 0x6e0028019003e 0x316c79784470839)))) (q (q (q (w 0x182c1db8c590566 0x14633804707fe 0x6c45587ab120a 0x218401883db132a) (w 0x634007801f12b6 0x6e002800b0032 0x226419e814111ad 0x7e005800f1246)) (q (w 0x55c371895311bd 0x1bc34286470e5a 0x30c42684270ea6 0xedc14c81410142) (w 0x4d400f8b0106b2 0x189c63f800f05ce 0x63400d8b1715d2 0x1c00280190016))) (q (q (w 0x6c0c68b1700be 0x5c619401f8016 0x7b40f7836501a6 0x36840858107048a) (w 0x251447480d91b4a 0x265430583ff10c2 0x504002818d12b6 0x64007803107b6)) (q (w 0x5e002800b003e 0xac68d80d300c9 0x12400989170886 0x141ff80470c1a) (w 0xc44ad83db132a 0x3c00b88ab054e 0x6c0c680190962 0x4e002801f0016))))) (q (q (q (q (w 0x306c44382e70021 0x207c439814110da 0x21fc1ff800b1112 0x21dc007803107b6) (w 0x1eac00e4011800a 0x363c4398c670162 0xc41ed887f07fe 0x182c0088869001e)) (q (w 0x64444800b10ee 0x8fa00bc0050026 0x1c3c4a9877f03d2 0xffc30580b10dc6) (w 0x239439c401b800a 0x21ec00b81830036 0x21fc1ff801110d2 0x21dc6c783db0c16))) (q (q (w 0x207c439800f0062 0x2c00c80131112 0x15243974011800a 0x6443c588d90e6e) (w 0x36ec19e86c50306 0x50200bc0051b1e 0x1a200dc00b001e 0x15244e9833f04fe)) (q (w 0x21ec0c180150e5e 0x6c4348b1717aa 0x21fc6c7801710da 0xc443b83db0c16) (w 0x21cc00780111b76 0x4c00c8889103e 0x2e05380050016 0xcdc180809d00d9)))) (q (q (q (w 0x17c007c00b12be 0x12008c00b0196 0x10ac40a813d00d6 0x36446fa8a870cce) (w 0x23b43d587331b76 0x1c2a08909167e 0x2c00880cb0016 0x33e413b88ce8027)) (q (w 0x1b8c38789f50f56 0x2a1c3978b171b0e 0x15040ca8b3f16a6 0x14008860d0026) (w 0x384401340138016 0x4464580130a82 0x3c45540138026 0x5e04b88e8801f))) (q (q (w 0x1400989f50f56 0x4c48f8f190016 0x32c009800f000e 0x2f445b400f8016) (w 0x3c3d484fb142a 0xffc05840138016 0x6600288d311be 0x1eac468800311d9)) (q (w 0x2c003800513ea 0x3b1443183528037 0x29ac69880a5130a 0x14a400684af142a) (w 0x13ec0d98b530c8e 0x83c00780cb0f52 0x2c00280070036 0x7ac0808094803b))))))) (q (q (q (q (q (w 0xf6c48a813d000a 0xc4065801d05ce 0x1c005800f121a 0x4448f891d000a) (w 0x363c004401d800e 0x3e3438b81b316a6 0x5c00587ab13ea 0x444fa87ab113a)) (q (w 0x260058005003a 0x3b14467864710c5 0x22dc1b381b3014a 0xec40068a1514d6) (w 0x32c3d484fb1eb6 0x321c153820f001e 0x23a2006c00b000a 0x34131832b157a))) (q (q (w 0x2c008801d0012 0x23cc04a88fa8013 0x140f580030202 0x235c69780188007) (w 0x10d41738d8f0006 0x27d4008801d0c1a 0x3c01883db0f56 0xe00580050012)) (q (w 0x26c44ad82e70125 0x3c018800308de 0x1400580090022 0x7ac36280808007) (w 0xec40ad8f830002 0x600282a70c1a 0x1d3c00a8d6d095d 0x30341ff86a10ec2)))) (q (q (q (w 0x235c03d811711be 0x1ea427d88e705ce 0x18c008860d0196 0x56c1ac817f001e) (w 0x476280050016 0x2c5c1d88f831b76 0x44153860d0196 0x131a000c0050016)) (q (w 0xb9c018895b0126 0x2400180011362 0x44065800f003a 0x2a000c0050016) (w 0x5941874003809a 0x3b5437388d91582 0x356c6e58d8f0e5a 0x1b04343868d03d6))) (q (q (w 0x4415586050cba 0x32c09e80050002 0x4400d88331212 0x1c48f80070016) (w 0x4c0558052800f 0x2600580cb001e 0x35e476286790485 0xc00086050196)) (q (w 0xe00580050012 0x5fc3c78d890245 0xe461b8b170306 0x7ac33e8d5b1912) (w 0x1814065800f09f6 0x400882b50012 0x1c001894510c2 0x32c26380050016))))) (w 0x29c00580070006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,Z1787,Z2650⟩,⟨⟨(R u7 Z339 7),Z3953,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1151 u151 151),Z2029,(R Z2804 u126 126)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z2274 u100 100) u124 124),(R u121 Z3037 121)⟩,⟨⟨(R u14 Z759 14),Z4133,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1580,Z2427,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,(R u37 Z1873 37),Z2666⟩,⟨⟨(R u1 Z396 1),Z3991,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1187,(R u57 Z2080 57),Z2834⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,Z1391,(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,Z1600,Z2466,Z3488⟩⟩,⟨⟨⟨Z158,(R Z3916 u100 100),Z158,Z158⟩,Z1056,Z1905,(R u101 Z2742 101)⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,Z1212,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u14 Z656 14),Z4095,(R u14 Z656 14),(R u14 Z656 14)⟩,(R (R Z1469 u30 30) u157 157),(R u14 Z2345 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z827 1),Z1641,(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z3935 u126 126),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1941 101),Z2770⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R u57 Z1250 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2911 u116 116)⟩,⟨⟨(R u7 Z719 7),Z4115,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1557,Z2389,(R (R Z3311 u124 124) u126 126)⟩,⟨Z917,Z1724,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R Z1814 u100 100),Z2654⟩,⟨⟨(R u7 Z343 7),(R Z3958 u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),Z2034,Z2808⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4065,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1358,(R u37 Z2284 37),(R u121 Z3041 121)⟩,⟨⟨Z768,(R Z4138 u126 126),Z768,Z768⟩,Z1584,Z2435,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1885 37),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R u121 Z2100 121),Z2841⟩,⟨⟨Z597,Z4083,Z597,Z597⟩,(R u90 Z1422 90),Z2329,Z3166⟩,⟨⟨Z803,Z4157,Z803,Z803⟩,Z1605,Z2474,Z3496⟩⟩,⟨⟨⟨Z162,Z3921,Z162,Z162⟩,(R Z1072 u69 69),(R u37 Z1910 37),Z2754⟩,⟨⟨(R u90 Z476 90),Z4013,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1219,Z2158,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u14 Z665 14),Z4101,(R u14 Z665 14),(R u14 Z665 14)⟩,(R Z1473 u157 157),(R u14 Z2349 14),Z3256⟩,⟨(R u65 Z851 65),(R u94 Z1647 94),Z2511,Z3632⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3940,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 Z1104 94),(R u37 (R u7 Z1973 7) 37),Z2776⟩,⟨⟨Z523,(R Z4048 u126 126),Z523,Z523⟩,(R Z1256 u26 26),Z2217,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z725 7),Z4119,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1562,Z2398,(R (R Z3316 u124 124) u126 126)⟩,⟨Z924,Z1728,(R (R Z2615 u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,Z1825,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z367 71),Z3983,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),Z2057,Z2817⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2294 37),(R u57 Z3111 57)⟩,⟨⟨(R u14 Z772 14),Z4142,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1589,(R (R Z2457 u44 44) u176 176),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨⟨(R u65 Z430 65),Z4001,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1198,Z2117,Z2855⟩,⟨⟨(R u14 Z609 14),Z4087,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1428,Z2335,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R Z808 u78 78),(R Z4163 u126 126),(R Z808 u78 78),(R Z808 u78 78)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2482,Z3506⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3925,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1077,(R Z1931 u166 166),Z2760⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,Z1225,(R Z2167 u122 122),Z2894⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R Z4106 u100 100),(R (R (R u14 Z677 14) u30 30) u142 142),(R (R (R u14 Z677 14) u30 30) u142 142)⟩,(R u94 Z1528 94),(R (R Z2379 u78 78) u126 126),Z3260⟩,⟨Z871,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3945,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,(R u121 (R u90 Z1271 90) 121),Z2221,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z742 71),Z4123,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,Z2408,Z3321⟩,⟨Z938,Z1735,Z2638,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z992 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R u60 Z2662 60)⟩,⟨⟨Z386,(R Z3987 u100 100),Z386,Z386⟩,Z1182,(R u57 Z2067 57),Z2829⟩,⟨⟨Z581,Z4073,Z581,Z581⟩,Z1384,(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨Z776,Z4147,Z776,Z776⟩,Z1594,Z2462,Z3424⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z1032,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨Z444,(R Z4005 u100 100),Z444,Z444⟩,Z1202,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4091,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1437,Z2341,Z3227⟩,⟨(R u1 Z817 1),(R u94 Z1633 94),Z2486,Z3546⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3929,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1088,(R u101 Z1936 101),Z2766⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,Z1229,Z2183,(R Z2907 u116 116)⟩,⟨⟨(R u7 Z710 7),(R Z4110 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2383,Z3298⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3949,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),Z2023,Z2795⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,(R u121 Z1279 121),Z2256,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z749 71),(R Z4129 u126 126),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,Z2414,Z3325⟩,⟨Z945,(R (R Z1761 u66 66) u100 100),(R (R Z2644 u113 113) u116 116),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,Z1788,Z2651⟩,⟨⟨(R u7 Z340 7),Z3954,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),Z2030,(R Z2805 u126 126)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,Z1341,Z2276,(R u121 Z3038 121)⟩,⟨⟨(R u14 Z761 14),Z4134,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1581,Z2430,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,(R u37 Z1876 37),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z398 1),Z3992,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1189,Z2086,Z2836⟩,⟨⟨Z594,(R Z4079 u100 100),Z594,Z594⟩,Z1392,(R u101 Z2320 101),(R u121 Z3144 121)⟩,⟨⟨Z794,Z4153,Z794,Z794⟩,Z1601,Z2468,Z3489⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,Z1060,(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨(R u14 Z458 14),Z4010,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1213,Z2150,(R Z2882 u184 184)⟩,⟨⟨(R u14 Z659 14),Z4096,(R u14 Z659 14),(R u14 Z659 14)⟩,(R (R Z1470 u30 30) u157 157),Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z828 1),(R u94 Z1643 94),(R u57 Z2499 57),Z3611⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3936 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1100 u30 30) u150 150),Z1958,Z2771⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z720 7),Z4116,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1558,Z2392,(R (R Z3312 u124 124) u126 126)⟩,⟨Z919,Z1725,Z2594,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1817,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z344 7),Z3959,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2035,Z2811⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4066,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3105⟩,⟨⟨(R u14 Z769 14),Z4139,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1585,Z2437,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1020 u82 82) u116 116),(R u37 (R Z1888 u5 5) 37),(R u37 Z2708 37)⟩,⟨⟨(R u65 Z421 65),(R Z3997 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1195,(R u121 Z2102 121),Z2843⟩,⟨⟨Z598,Z4084,Z598,Z598⟩,(R u90 Z1423 90),Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z804,Z4158,Z804,Z804⟩,Z1606,Z2475,Z3500⟩⟩,⟨⟨⟨Z163,Z3922,Z163,Z163⟩,(R Z1073 u69 69),(R u37 Z1911 37),Z2755⟩,⟨⟨(R u90 Z482 90),(R Z4015 u126 126),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1220,Z2161,Z2887⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4102,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,(R u94 Z1475 94),Z2356,Z3257⟩,⟨(R (R Z859 u82 82) u113 113),Z1657,Z2541,Z3633⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1125 u82 82),(R u37 (R u7 Z1974 7) 37),Z2777⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,(R u121 (R u90 Z1265 90) 121),Z2218,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2401,Z3317⟩,⟨Z926,Z1729,(R (R Z2616 u59 59) u179 179),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,Z1830,Z2659⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R Z2059 u100 100),Z2819⟩,⟨⟨Z576,Z4070,Z576,Z576⟩,(R (R Z1367 u59 59) u155 155),(R Z2299 u173 173),(R u57 Z3112 57)⟩,⟨⟨(R u14 Z773 14),Z4143,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1590,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z436,Z4002,Z436,Z436⟩,Z1199,Z2124,Z2856⟩,⟨⟨(R Z625 u5 5),Z4088,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u90 Z1431 90),(R u14 Z2336 14),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z810 u78 78),Z4164,(R Z810 u78 78),(R Z810 u78 78)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2483,Z3519⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3926,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1080,(R u101 Z1932 101),Z2762⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,Z1226,(R Z2168 u122 122),Z2895⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R Z4107 u100 100),(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,(R u94 (R u90 Z1531 90) 94),(R (R Z2380 u78 78) u126 126),Z3261⟩,⟨Z876,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3946,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),Z2786⟩,⟨⟨Z535,(R Z4053 u100 100),Z535,Z535⟩,(R u121 Z1274 121),Z2222,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z745 71),Z4124,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,Z2409,Z3322⟩,⟨Z940,Z1737,(R (R Z2641 u113 113) u116 116),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z994 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2663⟩,⟨⟨Z387,Z3988,Z387,Z387⟩,Z1183,(R u57 Z2070 57),Z2830⟩,⟨⟨Z583,Z4074,Z583,Z583⟩,Z1388,(R u101 Z2311 101),(R u57 Z3123 57)⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,Z1595,Z2463,Z3425⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u101 Z2734 101)⟩,⟨⟨(R u14 Z447 14),Z4006,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1205,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4092,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R Z1445 u124 124),(R u14 Z2342 14),Z3231⟩,⟨(R u1 Z821 1),(R u94 Z1634 94),Z2487,Z3550⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3930,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1089,(R u101 Z1937 101),Z2767⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,Z1231,Z2185,(R Z2908 u116 116)⟩,⟨⟨(R u7 Z713 7),(R (R Z4112 u100 100) u126 126),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2385,Z3299⟩,⟨(R Z885 u26 26),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3950,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),Z2025,Z2798⟩,⟨⟨Z544,Z4057,Z544,Z544⟩,(R u121 Z1280 121),Z2262,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z751 71),Z4130,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1577,Z2415,Z3327⟩,⟨Z947,(R Z1763 u66 66),(R Z2646 u113 113),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,Z961,Z1791,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z341 7),Z3955,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2031,Z2806⟩,⟨⟨Z557,(R Z4063 u126 126),Z557,Z557⟩,Z1353,(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨⟨(R u14 Z762 14),Z4135,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1582,Z2432,Z3359⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3900,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1017 u82 82),(R u37 Z1879 37),Z2700⟩,⟨⟨(R u1 Z405 1),Z3993,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1191,(R u121 Z2093 121),Z2837⟩,⟨⟨Z595,(R Z4080 u100 100),Z595,Z595⟩,Z1393,(R u101 Z2322 101),(R u121 Z3149 121)⟩,⟨⟨Z801,Z4154,Z801,Z801⟩,Z1602,Z2470,Z3491⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,Z1067,(R u37 Z1907 37),(R Z2748 u113 113)⟩,⟨⟨(R u90 Z469 90),Z4011,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1215,Z2152,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u14 Z661 14),(R Z4099 u126 126),(R u14 Z661 14),(R u14 Z661 14)⟩,(R (R Z1471 u30 30) u157 157),(R u14 Z2347 14),Z3247⟩,⟨(R Z833 u145 145),(R u94 Z1644 94),(R u57 Z2503 57),Z3612⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3937,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1101 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2772⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,(R u57 Z1253 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z722 7),Z4117,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1559,Z2394,(R (R Z3313 u124 124) u126 126)⟩,⟨Z921,Z1726,Z2606,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1819,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z365 71),Z3980,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),Z2051,Z2813⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4067 u100 100),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z770 14),Z4140,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1586,Z2439,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u116 116),(R u101 Z1889 101),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z424 65),Z3998,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R u121 Z2106 121),Z2847⟩,⟨⟨(R u14 Z602 14),Z4085,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1425,Z2332,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z805 u78 78),(R Z4160 u126 126),(R Z805 u78 78),(R Z805 u78 78)⟩,Z1614,Z2476,Z3501⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,(R Z1075 u69 69),(R u37 Z1913 37),Z2757⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z4016,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,Z1221,(R Z2164 u122 122),Z2888⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R Z4103 u100 100),(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1499,Z2366,Z3258⟩,⟨Z865,Z1659,Z2551,Z3635⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3943,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z2778⟩,⟨⟨Z526,Z4050,Z526,Z526⟩,(R u121 (R u90 Z1268 90) 121),Z2219,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,Z2404,Z3318⟩,⟨Z932,Z1732,(R (R Z2618 u59 59) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3824,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z976,Z1831,Z2660⟩,⟨⟨(R u71 Z369 71),Z3985,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R Z2060 u100 100),Z2821⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,Z1372,(R u101 Z2304 101),(R u57 Z3116 57)⟩,⟨⟨(R u14 Z774 14),(R Z4145 u126 126),(R u14 Z774 14),(R u14 Z774 14)⟩,Z1591,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1027,(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,Z1200,Z2126,Z2858⟩,⟨⟨Z638,Z4089,Z638,Z638⟩,(R u90 Z1432 90),(R u14 Z2339 14),Z3211⟩,⟨⟨Z811,(R Z4167 u126 126),Z811,Z811⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3524⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3927,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1082,(R u101 Z1933 101),Z2764⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,Z1227,(R Z2169 u122 122),Z2900⟩,⟨⟨Z705,(R Z4108 u100 100),Z705,Z705⟩,(R u94 (R u90 Z1537 90) 94),(R (R Z2381 u78 78) u126 126),Z3262⟩,⟨Z877,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2011,Z2791⟩,⟨⟨Z538,Z4054,Z538,Z538⟩,(R u121 Z1276 121),Z2250,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z746 71),Z4125,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,Z2411,Z3323⟩,⟨Z943,Z1755,(R (R Z2642 u113 113) u116 116),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z995 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R u60 Z2664 60)⟩,⟨⟨(R u1 Z389 1),Z3989,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,(R u57 Z2074 57),Z2832⟩,⟨⟨Z587,Z4075,Z587,Z587⟩,Z1389,(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨⟨Z778,Z4149,Z778,Z778⟩,Z1597,Z2464,Z3427⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,(R Z1047 u5 5),(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u14 Z451 14),Z4007,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1206,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2875⟩,⟨⟨(R u14 Z653 14),Z4093,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1447,Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z823 1),(R u94 Z1635 94),(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3931,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1092,(R u101 Z1938 101),Z2768⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1235,Z2188,Z2909⟩,⟨⟨(R u7 Z714 7),(R Z4113 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1555,Z2386,Z3300⟩,⟨Z887,Z1712,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3663⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2026,(R Z2801 u126 126)⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,(R u94 (R u90 Z1320 90) 94),(R (R Z2270 u100 100) u124 124),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z754,Z4131,Z754,Z754⟩,Z1578,Z2418,Z3328⟩,⟨Z948,Z1765,Z2648,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3816,(R u1 Z17 1),(R u1 Z17 1)⟩,Z964,(R Z1813 u100 100),Z2653⟩,⟨⟨(R u7 Z342 7),Z3956,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),Z2033,Z2807⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4064,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1355,(R u37 Z2281 37),(R u121 Z3040 121)⟩,⟨⟨Z764,Z4136,Z764,Z764⟩,Z1583,Z2434,Z3372⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1880 37),(R u37 Z2703 37)⟩,⟨⟨(R Z410 u137 137),Z3994,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1193,(R u121 Z2096 121),Z2839⟩,⟨⟨Z596,Z4082,Z596,Z596⟩,(R u90 Z1421 90),Z2325,(R u121 Z3150 121)⟩,⟨⟨Z802,(R Z4156 u126 126),Z802,Z802⟩,Z1603,Z2472,Z3495⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,(R Z1070 u69 69),(R u37 Z1908 37),Z2753⟩,⟨⟨Z470,Z4012,Z470,Z470⟩,Z1217,Z2156,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u14 Z663 14),(R Z4100 u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,(R (R Z1472 u30 30) u157 157),(R u14 Z2348 14),Z3253⟩,⟨(R u65 Z849 65),(R u94 Z1646 94),(R u57 Z2506 57),Z3613⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3938,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1971 7) 37),Z2773⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R u57 Z1254 57),Z2201,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z723 7),Z4118,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1560,Z2395,(R Z3315 u124 124)⟩,⟨Z922,Z1727,Z2613,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1822,Z2657⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),Z2053,Z2815⟩,⟨⟨Z573,Z4068,Z573,Z573⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R u57 Z3110 57)⟩,⟨⟨(R u14 Z771 14),Z4141,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z428 65),Z4000,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1197,(R u121 Z2109 121),Z2850⟩,⟨⟨(R u14 Z605 14),Z4086,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1426,(R u14 Z2333 14),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z807 u78 78),Z4161,(R Z807 u78 78),(R Z807 u78 78)⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2479,Z3505⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,Z1076,(R u37 Z1914 37),Z2758⟩,⟨⟨Z493,Z4034,Z493,Z493⟩,Z1224,(R Z2166 u122 122),Z2889⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z4105 u100 100),(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,(R u94 (R u90 Z1527 90) 94),(R (R Z2378 u78 78) u126 126),Z3259⟩,⟨Z868,(R u37 (R u1 Z1666 1) 37),Z2560,Z3639⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3944,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),Z2780⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,(R u121 (R u90 Z1270 90) 121),Z2220,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1565,Z2406,Z3319⟩,⟨Z935,Z1734,(R (R Z2619 u59 59) u179 179),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,Z1837,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z370 71),Z3986,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,Z2064,Z2824⟩,⟨⟨Z578,Z4072,Z578,Z578⟩,Z1374,(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨Z775,Z4146,Z775,Z775⟩,Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨(R u14 Z441 14),Z4004,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1201,Z2135,Z2859⟩,⟨⟨Z644,Z4090,Z644,Z644⟩,(R u90 Z1434 90),Z2340,Z3226⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485,Z3545⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3928,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1083,(R u101 Z1934 101),Z2765⟩,⟨⟨Z500,(R Z4038 u100 100),Z500,Z500⟩,Z1228,Z2170,(R Z2906 u116 116)⟩,⟨⟨(R u7 Z707 7),(R Z4109 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R u94 (R Z1550 u78 78) 94) u126 126),Z2382,Z3263⟩,⟨Z880,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3948 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1143 7),Z2022,Z2792⟩,⟨⟨Z540,Z4055,Z540,Z540⟩,(R u121 Z1277 121),Z2253,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z748 71),(R Z4128 u126 126),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,Z2412,Z3324⟩,⟨Z944,(R (R Z1760 u66 66) u100 100),(R (R Z2643 u113 113) u116 116),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z996 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u60 Z2665 60)⟩,⟨⟨(R u1 Z395 1),Z3990,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1186,(R u57 Z2076 57),Z2833⟩,⟨⟨Z589,(R Z4077 u126 126),Z589,Z589⟩,Z1390,(R u101 Z2316 101),(R u121 Z3142 121)⟩,⟨⟨Z790,(R Z4151 u126 126),Z790,Z790⟩,Z1598,Z2465,Z3446⟩⟩,⟨⟨⟨Z157,(R Z3915 u100 100),Z157,Z157⟩,(R Z1049 u5 5),(R u101 (R Z1904 u69 69) 101),(R u101 Z2740 101)⟩,⟨⟨(R u14 Z453 14),Z4008,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1209,(R (R Z2142 u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u14 Z654 14),Z4094,(R u14 Z654 14),(R u14 Z654 14)⟩,(R (R Z1468 u30 30) u157 157),(R u14 Z2344 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z825 1),(R u94 Z1636 94),(R u57 Z2493 57),Z3555⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3932,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1095,(R u101 Z1939 101),Z2769⟩,⟨⟨Z514,Z4042,Z514,Z514⟩,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2910 u116 116)⟩,⟨⟨(R u7 Z716 7),Z4114,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1556,Z2388,Z3310⟩,⟨(R Z889 u26 26),Z1723,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3665⟩⟩,⟨⟨⟨Z334,Z3952,Z334,Z334⟩,(R u7 Z1149 7),Z2028,(R Z2803 u126 126)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u94 (R u90 Z1326 90) 94),(R (R Z2273 u100 100) u124 124),(R u121 Z3036 121)⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,Z1579,Z2420,Z3351⟩,⟨Z952,Z1773,(R u60 Z2649 60),Z3767⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
