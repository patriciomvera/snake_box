import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1862849 : Store4 := (node (node (node (node (node (lf 286739) (lf 12819226791) (lf 1062977070778040484) (lf 102265050841116)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 1007715) (lf 1867876)) (node (lf 2214846487) (lf 55531042086981) (lf 3178761) (lf 2214846487)) (node (lf 8412526040113556504708) (lf 14564368537) (lf 3391829) (lf 8412526040113556504708))) (node (node (lf 13221601413) (lf 11879686313) (lf 66527500754985) (lf 125355600674856)) (node (lf 47832447000599) (lf 864793395117523100) (lf 17114783975) (lf 47832447000599)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 3195163) (lf 8191210140627843104918)) (node (lf 819750800968704162) (lf 14832853205) (lf 3457381) (lf 819750800968704162))) (node (node (lf 918828892453707908) (lf 12550856883) (lf 59930565189677) (lf 105565196386356)) (node (lf 18143619751945) (lf 69823216672815) (lf 8523833451) (lf 18143619751945)) (node (lf 12953329817) (lf 14698602707) (lf 3522861) (lf 12953329817)) (node (lf 1044931881915957412) (lf 14967070879) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 10403111059) (lf 1396149973036711958) (lf 16040911023) (lf 1523770)) (node (lf 50031738724379) (lf 9371810785588751483038) (lf 3187075) (lf 50031738724379)) (node (lf 55528894275619) (lf 9076798002144061571270) (lf 3350935) (lf 55528894275619)) (node (lf 11068262641749675245580) (lf 6913040483) (lf 92369177608216) (lf 11068262641749675245580)))) (node (node (node (lf 1335443) (lf 26941189365801) (lf 13208364209916567371846) (lf 117658213859356)) (node (lf 86321931657349) (lf 855786745484361882) (lf 811059) (lf 117661971955796)) (node (lf 4228112407) (lf 125358017388676) (lf 3244303) (lf 4228112407)) (node (lf 56627600613411) (lf 6376104027) (lf 3539287) (lf 56627600613411))) (node (node (lf 1122313) (lf 11879653521) (lf 15638257833) (lf 100067101294636)) (node (lf 10256777044239291965458) (lf 35738356244511) (lf 16577781943) (lf 10256777044239291965458)) (node (lf 18143888220177) (lf 14832771277) (lf 3522845) (lf 18143888220177)) (node (lf 26940786647049) (lf 1810637) (lf 3342701) (lf 26940786647049))) (node (node (lf 11678236816) (lf 1482805) (lf 1941739) (lf 125356405981236)) (node (lf 10330573011789929414664) (lf 140200686117051) (lf 8255135803) (lf 10330573011789929414664)) (node (lf 2886000675) (lf 12544200349672429731908) (lf 3424565) (lf 2886000675)) (node (lf 1400875) (lf 140202699612375) (lf 3449251) (lf 1400875))) (node (node (lf 29139004465171) (lf 105015642742935) (lf 1144045712696983726) (lf 126456320278586)) (node (lf 120409073901723) (lf 70922862583841) (lf 3260675) (lf 120409073901723)) (node (lf 55528894308389) (lf 9076798002144061472918) (lf 3522881) (lf 55528894308389)) (node (lf 3288719399) (lf 7181459491) (lf 105563317338136) (lf 3288719399)))) (node (node (node (lf 4630618117) (lf 26941055115281) (lf 9076870068535266394278) (lf 139648446742556)) (node (lf 117108525670533) (lf 1532077) (lf 2023635) (lf 139652204838996)) (node (lf 10805829783) (lf 1753287) (lf 3211543) (lf 10805829783)) (node (lf 56628540203047) (lf 14967087323) (lf 3277149) (lf 56628540203047))) (node (node (lf 92919001325701) (lf 3959857203) (lf 1117020816129425576) (lf 116559775957036)) (node (lf 118209782161559) (lf 69823350956087) (lf 206716776947816) (lf 118209782161559)) (node (lf 10625473221738958618640) (lf 14832738445) (lf 3227943) (lf 10625473221738958618640)) (node (lf 10920940892388331913224) (lf 14832738461) (lf 3285391) (lf 10920940892388331913224))) (node (node (lf 3288604689) (lf 1387137825643986964) (lf 1941677) (lf 1490998)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 14093889002893577404478) (lf 7969714099905612644488)) (node (lf 11476967587) (lf 990910679573217428) (lf 3359031) (lf 11476967587)) (node (lf 58827831861283) (lf 14832836817) (lf 3187075) (lf 58827831861283))) (node (node (lf 29139004497941) (lf 1107986125593821334) (lf 15906709713) (lf 116561118134336)) (node (lf 18143888187405) (lf 11806492703664705503264) (lf 3350935) (lf 18143888187405)) (node (lf 55528357404677) (lf 48934106603545) (lf 3227975) (lf 55528357404677)) (node (lf 4228243495) (lf 15504007331) (lf 125354526933016) (lf 4228243495)))) (node (node (node (lf 10000343173) (lf 11879702701) (lf 9076870067985174806694) (lf 102265856147496)) (node (lf 30238247673875) (lf 1581213) (lf 17114800375) (lf 139652339056726)) (node (lf 12819095707) (lf 1794253) (lf 3408153) (lf 12819095707)) (node (lf 127005338443943) (lf 51133398294557) (lf 3342687) (lf 127005338443943))) (node (node (lf 24740957921293) (lf 3691405347) (lf 16040943787) (lf 136350985551916)) (node (lf 963870386419851410) (lf 34638576148511) (lf 136905708339416) (lf 963870386419851410)) (node (lf 10805813401) (lf 6107603027) (lf 3424553) (lf 10805813401)) (node (lf 97318121824393) (lf 1576312102422495262) (lf 3359091) (lf 97318121824393))) (node (node (lf 7674638256168252833928) (lf 12148056213) (lf 1648378493627318318) (lf 126456051843126)) (node (lf 972865490711117960) (lf 140200551866527) (lf 140204243271870) (lf 972865490711117960)) (node (lf 8338730055520019054755) (lf 12617996333166656897094) (lf 3359035) (lf 8338730055520019054755)) (node (lf 1417261) (lf 122060556337312) (lf 3383707) (lf 1417261))) (node (node (lf 46732801155093) (lf 67624193450027) (lf 130857723297968) (lf 136352327729216)) (node (lf 10478164982626875768844) (lf 12953575585) (lf 3482023) (lf 10478164982626875768844)) (node (lf 125906229469349) (lf 119311441764505) (lf 3244363) (lf 125906229469349)) (node (lf 16040468655) (lf 13134568226422340206660) (lf 92369446043676) (lf 16040468655))))) (node (node (node (node (lf 141839281831940) (lf 16040583343) (lf 1062975421309026468) (lf 105563585773596)) (node (lf 86321931657363) (lf 94905178124557991190806554) (lf 1007699) (lf 1884262)) (node (lf 4228128799) (lf 55531042021381) (lf 3195149) (lf 4228128799)) (node (lf 8412526040113757855876) (lf 16711884953) (lf 3490133) (lf 8412526040113757855876))) (node (node (lf 11074183301) (lf 11879686289) (lf 66527500738601) (lf 126455112319016)) (node (lf 30238650327059) (lf 1564735) (lf 17114783959) (lf 30238650327059)) (node (lf 1318945) (lf 7315497029) (lf 3244315) (lf 1318945)) (node (lf 1035923583082487970) (lf 14832853149) (lf 3359079) (lf 1035923583082487970))) (node (node (lf 148437157003280) (lf 12282388643) (lf 59930162339885) (lf 1474612)) (node (lf 48930482233365) (lf 96114251522628260181950494) (lf 8523833435) (lf 48930482233365)) (node (lf 12953329809) (lf 14430134419) (lf 3178801) (lf 12953329809)) (node (lf 1044928033423917192) (lf 17114587351) (lf 3375481) (lf 1044928033423917192))) (node (node (lf 1220629) (lf 1396146124410372118) (lf 17114718383) (lf 116560715481146)) (node (lf 10404368998033204142098) (lf 9371806279240076607646) (lf 3195139) (lf 10404368998033204142098)) (node (lf 29140078370853) (lf 8191327264458147414166) (lf 3375425) (lf 29140078370853)) (node (lf 11068532859376786243596) (lf 7181475939) (lf 94568200896536) (lf 11068532859376786243596)))) (node (node (node (lf 10872832132) (lf 35737416622125) (lf 13208364209916567371814) (lf 125354795368476)) (node (lf 99516071190661) (lf 1581243) (lf 679987) (lf 125358553464916)) (node (lf 6375596055) (lf 1630279) (lf 3260687) (lf 6375596055)) (node (lf 30239724216359) (lf 6241869851) (lf 3359067) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 12953460881) (lf 16712016101) (lf 102266124582956)) (node (lf 100615582834835) (lf 69823350956091) (lf 16577650871) (lf 100615582834835)) (node (lf 35736342732825) (lf 14832738501) (lf 3178785) (lf 35736342732825)) (node (lf 10920940892388331929636) (lf 1810589) (lf 3211631) (lf 10920940892388331929636))) (node (node (lf 1140957193) (lf 1387137825643986964) (lf 1941733) (lf 126455917625396)) (node (lf 10330573015638421438472) (lf 106115691372719) (lf 1933532) (lf 10330573015638421438472)) (node (lf 6644129827) (lf 12544200349672429731860) (lf 3473717) (lf 6644129827)) (node (lf 32438747504683) (lf 1144036915530088606) (lf 3473785) (lf 32438747504683))) (node (node (lf 46731190509587) (lf 855784546461073558) (lf 16040960233) (lf 136351925076026)) (node (lf 837756402579759250) (lf 1441187619047604256) (lf 3285391) (lf 837756402579759250)) (node (lf 55528088969221) (lf 9076798001593970114710) (lf 3547567) (lf 55528088969221)) (node (lf 4228259887) (lf 15504023779) (lf 1245208) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 8781695141208057757862) (lf 94569274638376)) (node (lf 7822122132367603810436) (lf 1532061) (lf 2023603) (lf 125358687682646)) (node (lf 12819112095) (lf 1884359) (lf 3227927) (lf 12819112095)) (node (lf 10847144907794660253730) (lf 14832853203) (lf 3342685) (lf 10847144907794660253730))) (node (node (lf 92919001391241) (lf 3557187619) (lf 7315742763) (lf 117659287601196)) (node (lf 118209782145171) (lf 69823350956079) (lf 206716776947800) (lf 118209782145171)) (node (lf 10805829789) (lf 1712333) (lf 3309863) (lf 10805829789)) (node (lf 97318121824421) (lf 1826911) (lf 3309935) (lf 97318121824421))) (node (node (lf 10805715081) (lf 1387137825643986964) (lf 1957999) (lf 116560447045686)) (node (lf 972865490711134356) (lf 140200686117023) (lf 14093889002893577273406) (lf 972865490711134356)) (node (lf 12013838499) (lf 990909030104334484) (lf 3408183) (lf 12013838499)) (node (lf 837765199746654370) (lf 14564335777) (lf 3219847) (lf 837765199746654370))) (node (node (lf 46731190542357) (lf 1107989974220062870) (lf 15906513073) (lf 117660629778496)) (node (lf 51129505521677) (lf 11806492703664705503264) (lf 3416479) (lf 51129505521677)) (node (lf 55528894275589) (lf 66526426882073) (lf 3342663) (lf 55528894275589)) (node (lf 7449468967) (lf 15772442787) (lf 126454038577176) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 106114751783081) (lf 1908841) (lf 105564391079976)) (node (lf 47830433718291) (lf 1482925) (lf 16712130791) (lf 136354743648356)) (node (lf 12819095703) (lf 1925325) (lf 3424537) (lf 12819095703)) (node (lf 127005875314855) (lf 51132995575837) (lf 3514795) (lf 127005875314855))) (node (node (lf 24740957888517) (lf 3691405331) (lf 15772442795) (lf 139649520484396)) (node (lf 1253401) (lf 69823216705591) (lf 16712122600) (lf 1253401)) (node (lf 10805813393) (lf 5704933395) (lf 3457321) (lf 10805813393)) (node (lf 97318121808009) (lf 1576329145188302878) (lf 3391859) (lf 97318121808009))) (node (node (lf 1543675923) (lf 99517749035156) (lf 16040943847) (lf 136351656640566)) (node (lf 1269787) (lf 140200551833775) (lf 140204243140798) (lf 1269787)) (node (lf 1351717) (lf 12617996333166656897046) (lf 3440955) (lf 1351717)) (node (lf 26941055131685) (lf 122060287901856) (lf 3408255) (lf 26941055131685))) (node (node (lf 29139004465157) (lf 11585104751532957909034) (lf 130857723101360) (lf 139650862661696)) (node (lf 10805813403) (lf 12953460897) (lf 3514795) (lf 10805813403)) (node (lf 125905424130181) (lf 16711885015) (lf 3260747) (lf 125905424130181)) (node (lf 11745452199) (lf 13134568226422340206628) (lf 94568469331996) (lf 11745452199))))) (node (node (node (node (lf 1204357) (lf 8781505959783715651750) (lf 1892455) (lf 1277980)) (node (lf 99516071190675) (lf 12819325099) (lf 1007667) (lf 2031736)) (node (lf 6375612447) (lf 1459221259950268420) (lf 3162383) (lf 6375612447)) (node (lf 1368103) (lf 1117012018962530456) (lf 3539285) (lf 1368103))) (node (node (lf 13221666949) (lf 106114751733905) (lf 15638257893) (lf 139649252048936)) (node (lf 47832446984211) (lf 35738356244535) (lf 17114783927) (lf 47832446984211)) (node (lf 35736342749213) (lf 5167947789) (lf 3277083) (lf 35736342749213)) (node (lf 1384489) (lf 14832804045) (lf 3457383) (lf 1384489))) (node (node (lf 1302673) (lf 12282388627) (lf 1639370194860736556) (lf 116560312827956)) (node (lf 48930482233353) (lf 106115691405487) (lf 8523833403) (lf 48930482233353)) (node (lf 7084274890716363292816) (lf 981902380739747986) (lf 3375413) (lf 7084274890716363292816)) (node (lf 1044931881915957384) (lf 14967038111) (lf 3408249) (lf 1044931881915957384))) (node (node (lf 29138736029715) (lf 1396149973036613654) (lf 140203773485287) (lf 117660227125306)) (node (lf 10404369013426501148690) (lf 1581121) (lf 3227907) (lf 10404369013426501148690)) (node (lf 55528357437477) (lf 9076798002144061571222) (lf 3408193) (lf 55528357437477)) (node (lf 11611185293) (lf 6778806307) (lf 98966247473176) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 13208337187768711561254) (lf 126454307012636)) (node (lf 117108257235077) (lf 12550840493) (lf 1666398938913718322) (lf 126458065109076)) (node (lf 6375858207) (lf 21878194247) (lf 3293455) (lf 6375858207)) (node (lf 56628540153895) (lf 6376087579) (lf 3178845) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 1466419) (lf 15638241449) (lf 105564659515436)) (node (lf 118207768879251) (lf 35738356211759) (lf 2039929) (lf 118207768879251)) (node (lf 35736342732817) (lf 15906480325) (lf 3359011) (lf 35736342732817)) (node (lf 10920940888539839889416) (lf 14832804045) (lf 3244399) (lf 10920940888539839889416))) (node (node (lf 2214731785) (lf 169328347856932) (lf 15906676941) (lf 136351522422836)) (node (lf 88520954929289) (lf 106115691372703) (lf 70927023726655) (lf 88520954929289)) (node (lf 87650737709102135901454371) (lf 12544182333624451366932) (lf 3506485) (lf 87650737709102135901454371)) (node (lf 32438613270563) (lf 14967087321) (lf 3506553) (lf 32438613270563))) (node (node (lf 46732801122323) (lf 1107989974220161190) (lf 16040960209) (lf 139650460008506)) (node (lf 1286173) (lf 1441222253865320496) (lf 3293443) (lf 1286173)) (node (lf 29140078338053) (lf 1777753) (lf 3178821) (lf 29140078338053)) (node (lf 7449485359) (lf 15772459235) (lf 116558433779736) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 35737416572945) (lf 9076843046387410583718) (lf 98967321215016)) (node (lf 7822230220957683957892) (lf 1581237) (lf 1859763) (lf 126458199326806)) (node (lf 14966595743) (lf 876635) (lf 3277079) (lf 14966595743)) (node (lf 100616656707747) (lf 999920078253867162) (lf 3277151) (lf 100616656707747))) (node (node (lf 83572548509828) (lf 3557187603) (lf 7449960547) (lf 125355869110316)) (node (lf 819742003801809042) (lf 69823350956063) (lf 206716307046488) (lf 819742003801809042)) (node (lf 106113677910169) (lf 1712273) (lf 3326247) (lf 106113677910169)) (node (lf 92919941079177) (lf 69825364451415) (lf 3342703) (lf 92919941079177))) (node (node (lf 11879456905) (lf 169328347742228) (lf 69826438324327) (lf 117659958689846)) (node (lf 972861642219094152) (lf 140200551866551) (lf 14093889002892771967038) (lf 972861642219094152)) (node (lf 11476983971) (lf 1761367) (lf 3473719) (lf 11476983971)) (node (lf 1053937981860438178) (lf 122060556402896) (lf 3416479) (lf 1053937981860438178))) (node (node (lf 29138736029701) (lf 9076653868811560468630) (lf 15638077617) (lf 125357211287616)) (node (lf 10477894764999764770828) (lf 1441222253865205792) (lf 3449251) (lf 10477894764999764770828)) (node (lf 95119098552483) (lf 66526426865689) (lf 3162443) (lf 95119098552483)) (node (lf 11879702699) (lf 1876069) (lf 136349643374616) (lf 11879702699)))) (node (node (node (lf 10000375941) (lf 11879702697) (lf 66527500755045) (lf 1376296)) (node (lf 30238650343447) (lf 1482909) (lf 16712130775) (lf 136354877866086)) (node (lf 14966579351) (lf 1925339) (lf 3490073) (lf 14966579351)) (node (lf 127005875298467) (lf 1567303803656044572) (lf 3375461) (lf 127005875298467))) (node (node (lf 42334217805837) (lf 3959840803) (lf 1071986469458690218) (lf 100067638165556)) (node (lf 48929945346069) (lf 69823216705583) (lf 16712122584) (lf 48929945346069)) (node (lf 106113677861009) (lf 14430150867) (lf 3522857) (lf 106113677861009)) (node (lf 128104984289445) (lf 14967070935) (lf 3424627) (lf 128104984289445))) (node (node (lf 1812127763) (lf 1499191) (lf 17114718443) (lf 139650191573046)) (node (lf 32437673631771) (lf 140200551833759) (lf 140203706269886) (lf 32437673631771)) (node (lf 24741763391523) (lf 12617969311018801217558) (lf 3522875) (lf 24741763391523)) (node (lf 26941055082509) (lf 120960776274080) (lf 3539327) (lf 26941055082509))) (node (node (lf 46731190509573) (lf 11585104751532957909018) (lf 130857454665904) (lf 1736788)) (node (lf 10537312397) (lf 106115624206496) (lf 3547567) (lf 10537312397)) (node (lf 8412526040113757855906) (lf 14564384921) (lf 3293515) (lf 8412526040113757855906)) (node (lf 12819226795) (lf 13134550210374361710628) (lf 98966515908636) (lf 12819226795))))) (node (node (node (node (lf 1335429) (lf 1450033) (lf 57731273252903) (lf 116558702215196)) (node (lf 117110136283283) (lf 12819325083) (lf 811091) (lf 2080894)) (node (lf 2080595991) (lf 116561924366468) (lf 3211535) (lf 2080595991)) (node (lf 30239321546787) (lf 1794139) (lf 3359063) (lf 30239321546787))) (node (node (lf 13221798021) (lf 12953460905) (lf 16712016103) (lf 98967589650476)) (node (lf 10256777031044749778962) (lf 35738356244527) (lf 16577781975) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 14027432133) (lf 3391773) (lf 35736342749209)) (node (lf 26940786663433) (lf 1810645) (lf 3309933) (lf 26940786663433))) (node (node (lf 1433745) (lf 6863008549520194945170) (lf 15906726117) (lf 117659824472116)) (node (lf 10330573015638421454868) (lf 106115691405471) (lf 8255266875) (lf 10330573015638421454868)) (node (lf 2885984291) (lf 1744981) (lf 3391797) (lf 2885984291)) (node (lf 1044931881915941000) (lf 17114587295) (lf 3424633) (lf 1044931881915941000))) (node (node (lf 46730922074131) (lf 105015642841255) (lf 140203773485231) (lf 125356808634426)) (node (lf 120407194837147) (lf 70922862583857) (lf 3252619) (lf 120407194837147)) (node (lf 29139809902597) (lf 9076770979996205891734) (lf 3440961) (lf 29139809902597)) (node (lf 3288719403) (lf 6913024035) (lf 102264782405656) (lf 3288719403)))) (node (node (node (lf 4630585349) (lf 35737416605737) (lf 13208364209916567142438) (lf 136349911810076)) (node (lf 117110136316053) (lf 1532085) (lf 2023651) (lf 136353669906516)) (node (lf 10805829787) (lf 21878325319) (lf 3326223) (lf 10805829787)) (node (lf 56628540137507) (lf 104576584825608357357961242) (lf 3244381) (lf 56628540137507))) (node (node (lf 1188972292932182020) (lf 3691421747) (lf 16712016041) (lf 1409068)) (node (lf 100615985504407) (lf 35738356211743) (lf 1693423836756508760) (lf 100615985504407)) (node (lf 35736342700049) (lf 13758931085) (lf 3391779) (lf 35736342700049)) (node (lf 10920940892388331929608) (lf 14832803997) (lf 3260783) (lf 10920940892388331929608))) (node (node (lf 3288473609) (lf 169328347856916) (lf 1941709) (lf 102266795671606)) (node (lf 720660063086346376) (lf 140200686117047) (lf 70927023595583) (lf 720660063086346376)) (node (lf 11208532131) (lf 990910679573217476) (lf 3522869) (lf 11208532131)) (node (lf 58827831877675) (lf 14967087313) (lf 3539321) (lf 58827831877675))) (node (node (lf 15944596496389) (lf 1107989974220161174) (lf 16040960177) (lf 1572928)) (node (lf 18143888236565) (lf 1441222253865320480) (lf 3326211) (lf 18143888236565)) (node (lf 55528894341157) (lf 66526426882133) (lf 3211591) (lf 55528894341157)) (node (lf 7449468971) (lf 15772475619) (lf 117657945423896) (lf 7449468971)))) (node (node (node (lf 78582687194285503361908741) (lf 11215841098488869093392) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 1237015) (lf 1581229) (lf 135255098540210) (lf 136353804124246)) (node (lf 10671579287) (lf 181426532859980) (lf 3375385) (lf 10671579287)) (node (lf 100617059377319) (lf 1810525) (lf 3318163) (lf 100617059377319))) (node (node (lf 92368641532036) (lf 3959873587) (lf 7449960491) (lf 126455380754476)) (node (lf 963857191877664914) (lf 34638576148527) (lf 1693423836756508760) (lf 963857191877664914)) (node (lf 12953329823) (lf 5839167571) (lf 3375401) (lf 12953329823)) (node (lf 128104447402149) (lf 69825364418591) (lf 3482023) (lf 128104447402149))) (node (node (lf 11879587985) (lf 12148170917) (lf 69826438291503) (lf 125356540198966)) (node (lf 972865490711134344) (lf 140200551866543) (lf 140204243271902) (lf 972865490711134344)) (node (lf 12013887651) (lf 52232641372183) (lf 3522871) (lf 12013887651)) (node (lf 1053944578930204834) (lf 122060556402848) (lf 3359103) (lf 1053944578930204834))) (node (node (lf 46730922074117) (lf 1531963) (lf 130857723298000) (lf 126456722931776)) (node (lf 10478164982626875818004) (lf 12953575601) (lf 3457285) (lf 10478164982626875818004)) (node (lf 125906229436579) (lf 14564384981) (lf 3195211) (lf 125906229436579)) (node (lf 12819243183) (lf 57731139264581) (lf 139648178307096) (lf 12819243183)))) (node (node (node (lf 11074117765) (lf 12953460911) (lf 57731273498665) (lf 116559507521576)) (node (lf 47830836387863) (lf 1417373) (lf 16712130743) (lf 139654620758136)) (node (lf 14966841503) (lf 15705260236) (lf 3522841) (lf 14966841503)) (node (lf 127005875364007) (lf 1810651) (lf 3391845) (lf 127005875364007))) (node (node (lf 9887797112474236461060) (lf 12282405043) (lf 1941613) (lf 102266661453876)) (node (lf 48930482233367) (lf 69823216705567) (lf 16712007896) (lf 48930482233367)) (node (lf 10805780625) (lf 14698586323) (lf 3457325) (lf 10805780625)) (node (lf 792726454291169416) (lf 17114587355) (lf 3539315) (lf 792726454291169416))) (node (node (lf 10134659219) (lf 1396149973036711974) (lf 17114718439) (lf 105565599039546)) (node (lf 32437539397651) (lf 7084410014100092207262) (lf 70927023808577) (lf 32437539397651)) (node (lf 29139809902627) (lf 118211661586583) (lf 3244351) (lf 29139809902627)) (node (lf 59926672416781) (lf 1859683) (lf 85772107743256) (lf 59926672416781))) (node (node (lf 46732801187861) (lf 11585104751532957843482) (lf 129757943038128) (lf 1753174)) (node (lf 8117288054694580748428) (lf 1613893) (lf 3383707) (lf 8117288054694580748428)) (node (lf 8412490009117514285188) (lf 16711885013) (lf 3342667) (lf 8412490009117514285188)) (node (lf 16040452267) (lf 1062977070778040516) (lf 100066027552796) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p1862849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ee06681be89d70c5c275857a8a3b166c28e46a787da1a9a35ec27104da025c15180c705d61af428d4763846213ca3b0c0b104e11d7e0c6825e8d5f1abc127475d895212ac346836f0d291d6e20f818d03551d66357824c8b0f01e412a41838bb2161a0bec17d000e060a3abc13d044a0bf23aac11500ae01223a9c3c309ad1d4626f84b28e9f11743a1474d8896182a3a5c3bd06820d823a4c0af00911d1e1df84d68e8b048c1774743889211da115c22b043e01222bac33507b513862708575062d1d06118824c8e7f0f841fd473d823203aa39dc33706b51ce6245834c8e6f131413d4735890a134a399c2bb04c11cc6255826e8e5f15dc18b472d894a09ba16cc70509650b5e16b82d900911cae22586748e530f0c25184da875f0f0c1eb42c7875e0cf41a842c5858a0b1a393c3830e4b10bc25f472385aa09ba0e3c1c5029e071a390c19700911c7e280834c843b08740e2471d8dc60bd22d0c3fd0b4213e42a582548e370fac1ff471989621abc3804717887e132a293c5d50a4d1c5617a87138dc60952388c43f072e132a196c32d0656132a387c3c708c60122386c44b09951c2e250845f09b11c2622884ca8e0f0a6c31745cb8b4212c427c85ca8e0b171c17a4703832a090c1384701845e0942163c2c700911bde0cb86f705961bfe24982728dfb07dc37dc11300911be610e80488def0b2c13546f58436065c0e246f389f2152a294c4fd0a5114fe2db853e8d530a54321459f8d52167a378c21b00911bbe2ea859e8ddb112c20046eb86de1ba619b834c8dcf117c2fb442988521a0a290c5d30a411b96175824b0dc71ab42b246e18442171236fc6430dbb0a5433746db8786128c26b46d9893e12f236bc42b097d1b1e15286c68dab10ac25d45378d8614da1f9c3f3092d1b4e107862e8da30aec26945518aa2176428b46cf80860c5c28385d30aed1b3634186cb8936109c25c455789fa155a2ebc5d90bad1ae611f826e8d6f1b242e140b5822e018405a46ab831a102a2dcc3730cfd168e0b1862e8b0713f42a7454788da0f622a1c0c90a1f151c2ea85188a030a342a644ff86de19fa27dc5b9091900be021802f0a0a174428044f1808613c428744f382c60932237c137028601221d1c16904990a3627d8582831f08c4127417186da0dec1a583370cfd054636185c2811b023422f868308ba118c35583a30922126425184a50d0a19440a886b90c85054622986a7087e112c340846f08a218bc235859d0c3a0a5433784f30092054418f844f051a11fa0a8c3e10cfe0a3c33082a5046e05c41ca8151021e19f40c7854289e70f8435b85c30b8a13fc27985a30b3e102c1fd818502b607021d1c6ab011a117c22e846308a6136c1d186cb099610fc228846b08da11bc2258295051e18bc366865105ba012436784bb0d091b3e34086830d6e0f842e185c509fe13cc2d1859f08160fec0c2815b02ca070430e46cd84ba0b7c08983d88d9711740b8459d87c205940c683fb08161674364c5d90b451b1e107818d05d6097c362c5630d8717642a8417f800a00240bf46c1885e12ea35fc2ef0b8f171c35ec5c90acd139e001804309c6174c28343a389b6023422e864307461a1425d846b0d4d139600184e709c90e8e355808d08be1a0c22e83a30ca21ae61178171099610fc22586b90d0209341f083fb0d77152c1d6c5b70b410e8e04686ab08ba118c16a82dd0cc2012411886b70b8a13cc2a3824d049e1ae426583a3075a181403f867c8d731144225862f02de1a0235bc4b506da05c435ac33507a91aae20d86ab0d0a1ace24c84ba8d6308bc127456989fa15a21d6c3a1075a0c7a355c08d08be1a0c20e8681011a117422586a782e2132a110c5d50b0105c61cf83a9063d023626b848f093212843428683011a106c20e84210d021874225840107fe132c23b817b064e0e9c1834151870e0e5414780db02e21982046c4d7094a194424c8685044218bc2508683094619fc26e82a30922054421f844b0892113c340831f07c20e1c1cf839501b60a1c330823702e219f40c784b506da0dcc1a783510bd60234184418f8b86171427f84f30aa2167c13083fb07f202840b782ff0bd6190c047835282e308dc1f0836f096a170c2e284ff09e615442ac859f04be098413e83fb07f2063c05284c702e20c04164c003062e13942e0857882a3135c24c868505920884251867f09ba124c265839707560e9c1cf83a90cfa0c7c1b783370d4e12d40fe82850b8a0a840e984f302a216041a5806304b5152622582d3874e132a164c4d709421a0c2528651094619fc24c868509ba0a8c16982d1059201243308549046e12d42e185c509fe13cc2a8854704be09840c68097014218742f5813d0066033c0318295049e190a2a4c36d066a050c1ed44f589ea1522110c45104411aa62ea85c484431374110821903fa11ec353828d89960ca41cf831e8443135c24c868509421a0c11084a50ca21374251828d0d52012408985430d561abe2e286ad8baa151a355c4cb053e0a6c1d386050c8619f403f824e8a8719fc25a836d06de0f5c1d3867c8443106c21084790442187210bc043042e14142e885428d53088c19a847a851b08dc1178661051a190a353c45d087a123c26b46a5827604cc02446a3883a108c341819b0c391a86214819b03890e8e1d183b1063d) (q (ReplayFast.packedGroup 6 0x1b0c2ac85d709a6073c268438d8b620942125c09907be1b7c12582a30576132c21f838d0ce21a4414b863109321364229844b08be1a2c2ce868c871b0aec265843f054608dc03c873f0a8a15342a586c303061474146853f071a0a5c24d81630ae2069c2ec85da834f0dc405085bf04c603240d381e28bb7132c2ea872e8ae30a6421f86110896126426c860b0ae2114c2ce45d98932127434c45bf86e20cdc050834b01e6031a24dc63b0932136c1d986f30e5218ca1c6c67b0932136423584ba849708dc24d838d052e16fc34886310932058c12585530ebe1b3434645bf846e1cfc2a286c30eee1d7c2ea85be8423084401c81e28bab0dec33f45bf8b7e1cbc26545718d9a18321c6c237098a0e3414b863102c6092c2a985db0eee134c34483b306f60f5a125c6ad04960a640388606871b131411b82970e7e151436185590bae1ddc3af84d309a218dc0e7c41703161ae404e82370ebe1ddc262873704fa073c22c8571071a16541dc4561889e0c7a24dc67100f208dc39f85b70a8a028436186730ebe1274366867687bf17a414a82970bc60f7c15182bb0bee126426584d908a610fc22f844b0be616742f843df8bca0a5c2f182370bda13cc2a286c30ebe17cc24d86cb084e0dec2f78311066e105c0c283df0dce104a04cc0990d1e17d433582a50ac201e40c786ad0aca1da434a860f053e18e22b0c0990cd617d4347864d0baa18e414e85d90ac2183a2eac0990536193204cc099045e175433185e70e1218ac39f820f0a8a1ab40c1856505da0a8c158866d0932136c39483b30de619922eac22f054a1754304879d0e7e13cc318479d854a151435686c30aca1ddc3af86950c6f18cc36386368c13178c34a85650d5a13ca2eac22f0baa0a7c304873f0c0e1e6e038824e8e7f01e41274609854a151435686c30aca1ddc3af87690c121834363c37b0d951756152822f0bda0a7c2ef807f049e1514361875f0be616f624d86cc85071314268828303de10dc02185b308b116ee04b86b88133026414d864281331b1c04c86010c56198c2f385d90b7902662f585bb0bf618c404c85bc8b771cfc2ea85bb0c0d1cfe26582a5046e1a542b186c30ebe1ddc2df872f897211c41ee46c78d8e0a7431f46c78d8e0a742f246c7854a08dc363829d0c4e1a542b186c30eee0dec32346cd884e12ea363c29d0c4e18fc1078237054a12f4176849b0ac6192c361875e8d2b083c17640998bf60db404c43df8bae1314268845308320f7c11145b9856e16e22ecc36d0baa026430745d5841e0db404c8601046e0a9417685630d861ddc1bd86088ba7072c27345d182ca1cfa2e4c5fd052a180a2e0c65f052a18fa2dec62f041e17042f385bd0be9170633085618256158436686848b7f126c24e8694813301cc0958099054a198204cc2ef0ac6159c361851b018e032c015802d0cc216e411b8099030e097a2dec237054a0bb42b186c30ebe1b2c2f945bb8256083c3bf837b0d1116e611b818b04bd119623283ef087916de117857d049e16c635685528b5f16e42f545a586c60d9425383128513090416a82888b2f08cc11a84e48b170f94111457d845e098220bc22f04bd104e209848f082d158611b86c689df158427745358ac214d218bc597062d010e2cb80428007165c00144e98b6213a22b8c5b10b5d14c62e085308a271704289456b8b8215c22a0c5d30e5d138e2e984e28a07174c28144f78ba213da29ec56b0a7914be2b585408a1b172428645098baa1422282c5d50a09005e2db80168a5b16dc2d2438f8bb20e3a0a6c5d9029912362df848c8a1b16f424645098b7612321c7c58b071d0c5e2be8316829b14b40a645058a5e0532021c50d008513de282804289db1424021401789ee005a001c4ed000513a6274800289df13bc00146e186de1b822cec41f0b391bce1b886f28f030cfc3c04733883a1cfa35cc2370e6507fe24f86b883ab07fc0ea479987c2102a37ec2cf05f91bce19b80a106b5142e28580428b5708d4119816709c9138e27180028abb15ac2ae45598bb2156202bc0570df913ee1df84da8447176427d4219844608640244577862e11642bb85d30b5516061b783750bdd153e2e785c50ad617542a785810de6093a3cbc45d09b11e562f081690be10ede1db83b50d9d14ae02185050ba214aa1b4c047008a0b8a1b1c36309220da2285c5b10a150d5e1ab840c8f2705a431a4791845e1d7a0a8c151096514ee128853b03551c86056836487270cdc1a5436184de09b40578720859b0e4c1c8836085970b3416580488f1f05bc0b186208f1b08bc279478b8c3a108434146f1844a1bc23c4c2db05ba01223c3c1830b850166019805888730cdc1ae41d5887207520bdc17b08011e1622784ca8a03093c280834a8aff15fc18b47838196143c127478187420e5237dc27104de080437d46bf8d7e12ca3bfc2a5046e0bac36287768efb120c1a54099813a0264273477b82d21c02379c48b069514ee379853a8ef30dec25e47778142098228fc37f0979146e2e4851a89fb13f428f45078a0e010a3bac50f01951dce3ac84b489f313e429d477182a212d23b7c5c309691c1638284b68dc30cdc25a86e1069514e62e485388edb1094200476b816609c22bcc579062d1da609582ee8ecf0ff4243834c8ecb0e0c25e46af80f20d322cdc6af0965) (ReplayFast.packedGroup 6 0x42428a80a680eb0cdc19d840d09c615bc186400f80ea003c06585190d5a088412880150d5d15060b98250801f003400785408aff01fc2bc422984521be22bcc2b10b6d150638f82508a5f0d44037c025061100ae015806f019513be24284d0896f0b2c136826f033e1d22233c243048a002a220c09f0136139a1d7c2390476138a1c9c2d5094a1e5a1c7c46709b10c9624e85c0860b0dc437442a9847e096a141c3710725092e22e84d6842315e41f284e48413083415982ec83c71bbc110830302d61d9a0e7c215025e0bd2060c2cf0e59004600880c10c32078c30f85e1039e1854118807906ea166a0e7c375052a186c10481cf0ea10826312870d099618842278449083a0c7c311845f09421d1a0f1c61f0bc20dd425b81cf8b9e15a42c181cf0c360a543038614839f181c30a81cf007e0c920e7c62509960a7422784490bf20c7c3b482a3054a185c1df84a509b5057609784ec825300ac0b581b081e7120c26384c9064215fa078c3010889030633e8011018204a42f380f10962173c2b4858301e617941188763049e178c03f829f0bbd03ce14a829b0bd215b42f140f18bee03cc0788129884604a2078c4b70b9e160c07881298e1a17c2078c3f501e217941188795049903ce1b683af0b0103c614a829b053a132c2f485e30bbe10fc0b280f10b9e12c2078c20f0ad214bc34a82f503c60a8c07880f30e521b842f740c1802203041ba870d0cce108c25b81290b9e18fc2c181690b0d04a614a829b053a197c3158601041e04ac38240c186ea030425985cf0ad2160c09484230c0e126c2c58295007e1cac265412986ea12cc2e78569025201e4039858b02ba17f2094c3750966173c2c18569039e181c0ae85fd007e190414b86270252126a0e7c3750966173c2b482950536162c01f862d0506132a094c3750966173c27e8129098a170c2e28221071e175c12586ef0a7a14bc0b2876704120c0418185070882073a094c02d0252032a104c4c5057a082426881f30355073e0b284c50bae156439983fb0422073a141c3750966173c2b4803f098a170c2e28221071e13f42eb824b0dde14bc2ac843f0e5605943b3873307f608441808303039f122424383e30a820c1428380df057a0a0a060c1cf00f201cc06084230552126e30884ca8553132c14e874c818301dc033807300f20dd425b85cf0b8a15a429e86ef093617f414c829f0c82189c3068695041e0aa4060449b8996126c27741cf8c12108c0e7837509961844118859a8c23112c3244609839e0dd425b85cf0b06181c32141cf89960a5414d829d039e108c3a6872b08460dd409582d9041e1c3431a41cf89960a541ba84b70b9e17142b486ef0cde0a6c24d812b0ed20bd415182a5041e18a431d84a5039d126e21f829d05361844270869508960a8c385849a82bb0a6414f86410ada189a060c705025e030428381b102ba138a301c233046a059c27285d88b2300b409780ca8b1b08c413e44eb864213aa0d7c1ab001a06ba2c5c4e109de15b6155869489df0a5414e860289c30a6c14e85fa860b15fc27084ef0ada08f42c5830486430d2c190834c89d713ac2c8839c89ef182427b850b0b1a16541dc83370dd60d2c190839c888311042a0438f867203841cc8609071d18c609382a905dd183610682a705d9092e26285f50496031a304c33907120d2a303c079031d092e262810b049517d6081810509a50046008861c8a0712743bc4325853a17e215fc2ab09a500460088684856f1e1418f424b857e134a0f8c0db07660e52008c0110cf9073e26d8449089e02661df831e807f0aac3b44011813217ac15b8011007e07c40e7842b0649073e330842b04621cfc2a583ad08361a0421381cf0d0507c632880c5893e12ea01fc2970cdd004612587090da601e421583250b0e1ab42b2854b09f2106c01f81b103560bb4093812f0256031415181f1002212e615586608023132c21f83250b0e152c29f854d051a1a1c39480108497092c10787090c5d092e3868079007e049c097812b0cc201e40c7854d0a961ab4146853f0aca0bb415582a709961144281843f049612e2281c499093e197225cc4b906da0042192c1630f2500fe2f9866702d21c52008c67f0c5e141c19b816303c6140c3578011064a00fa2f9c71d031d10262b58597061a094420485ed8a5a152a2edc1630e29176615982b509d90ade04c82b70c8517461f0841f07f517061bd84b8856f1b742f58651093e12f425d836d05360a7436982b70b7f04ac30242b7883608fc17a85670a7210ac15b449b8bf618342e8860a8193025c06442b7893e181415b812b00e6126a2b8c05f016d126e0d58323830a1af215cc1830a2d0ade321868102ca1c1a0e7c3e10e2e0fea0d3c4ed0ad60c3a04cc099039e197c33586630bce0a5c2e0862b045e01e40b182510a8a15342a586c30a3a0a3429f82970c560a6430084cb087e069c332824b893a0dec39741cf813208dc12586790d1e17d40e782a305760ae415b869f052e18e414a82990c9a183c03c81630ec60bf42a2854d0a961b0c28e828d0a7e1ca434b8371066e02842df81a70d5e0d2c0638399025213c410381e108660c8c2bf41cf8bea19e411b81cf0d3e0a5c31c82950c9a1d8c2a286c30eee1d7c34b869d07bf128c22f8752839f17d426282970c720a5432687630a8a))) (q (ReplayFast.packedGroup 6 0x16a407886cb06da05c4015839b09c6074436740f182d21a0c19683e10ba20ff421980f083630c1c1498605025604a40c4c2910c5d04a618383230d0205a42c3854b09f2153428e8545030601e4107833906c20acc15a84cf099a04a420286cb06da0dec2c8867f034e177a094c2b302d201e4341832d025206c40d58409005a062419b837108820d6a191c347095e0c1c321828f0cc20aac14786610d020a7414d86050c5e04ac039820f02ca0bac2b185670d8614e41918651046e1aec3af867f0d8e1a0a191c49f018a08fc20d84bd03560db41914307868e0c1c25785eb070614dc36586510d021a0c15887910b620e8a284c3a90f090c1e1a385eb060e12be215844b0d4e15ba183c3830d961a0c1da82b10c861a04383820f02ca0c1c11b8676876b14dc32841f9852617f2098c31b03f10416082813082bb049c0ae43598b12161419b837106b20c841da84ae869315a41a4414984f605240c944af873a0a0c1dc43ff8b561cfa00ac0150b2d0d262c181cf0e7e180c2c3425b8c5a0c7c11cc3a9099501ae3778221066e14240354211885a112c35383fe80d70cdc375834900c601f4035839b0732096c108823888ab0a7414d83b78d0219fc302862f083a0cdc1b784af0b86173c2e285d70ad20884268863b09a6115410983b707360c041a44213825a084a178c48f0879021611f837d095602c402987030109084e10982f082f305e4274c44b0d4e13a229ec33706de0d2a29bc49f0ec913ae097850681670d0c0598364867713ac3be432b86561c3219cc20f02c61c4c17540e386720cec071452f8a4e00e407a44778e7e1a7c2c3400d809e00342f043078a6e1d7a0bdc17b060d0d5e297847681030204181871f010215020d7c4df056210842f785c30b9e0d5c29e81ae893b127425e4581853a0a7c313455b831a1e6228ac18d0d5d13be0f481ed09de097a245c07f09131b04177416b82d6156a179c215025a0bca22bc07f0d6100860108308889b1e2c34243578d921b0c0c68421089a1b5c24483568473056c1fe41af8d921b0c158818d0ebe113436b85e9047208ec0858457014e144428a81af09c5029612f8261014a122a2adc30307f9113636185d70899109615882ab0c9d06be2858215035d057e118858082b307240ac40698ad2160c212815f046a01a2212c20907d60bbc21282f481ab083c3154053895602c406a80d300a61bea286c50d0ab51a2617782ed00a2082c09846118d121e1c25942bf898a0afa2c0c5810e81183617682ef042a04c22edc20f05e9109610a85d887d7049409684ec82bf057c03dc07b04990cae212832b004d022e30883fa804f10942258307004e0faa042c0850116002a1b0c20f0bb5070e09e813500910226340860d09d9020e04480830015015e3c48360806300c40cd826b04e21c240e18057019d1c7627d831e8e370e7c386471786ea19f238ac31108311c260cd801b08cd1c1621186808dff090439146f9874e01ba196c61d083e1a0a012c34f004a0d42037c34f06a20cb403746ed884e0312374c2930cc1162e15582ee87cb15ac18641a18142162a03dc07b04a905361f2814c82ab05540d046e7824600422d5c5ab0b0d1b8e03385068dbb058c12a46d7831a0992357c2370d5d1b4e0b481ac80b7016c13146cd845e0ac412f45cb883a172a35dc12b0efd172e2e587328ba305a42e886bb0e811b0637186b08a6f14dc3ad426d89520674136450f8a1e031a244c48904bd10261f081b1025200b420485d88d7b08bc3bb46af8576097a03dc07b0b2d078e03c834a80ef01dc0f1469f82da165a223c44708ba11ea34cc45d09b91a3e20d84788807100c19583068a570d0c39040a98a161454054415f82ce057c27241318a5604c22a8c55104c117b615184da889b1cd43af440d883e0f840c6877b0bda10320fcc44d03f101d624380748d1b08c43cd43eb87d61db2344c36f0e7518ce25586328cbb12ac32e4425889610921c6c22f00f20e34131448d8aae123233dc391079519de14786608ce70dfc36b466d8172035a335c4990d0d197e18483528cbb0d0c059836a8037070400d81c4822f066c138406180c2045a284c22d0a1118ee159845709a118e6181802e85a30b4423184d8822f045c05b463787de116c20c4635806e035a00cc0d30032035a319c2450ed509ae37f826a8c5b113c224831e8c4b058c30b460980fe1b822cfc4890b3e12d22d0c22f0c1108461f1821084e7089410d82cb009202bc13944b7895212da2cfc59f07f50bfe1a8834f00c60bfc2d0440b83da07a42054623833612a4136461b8e72166a308c489084605a43ac84b080d301a4127460d82c21392304c16f0ee51096212871a8823116c1f784108be3117c25084d7023e13622f7c421096117a63af818d0912102a2f3c0730dc1150e1b880a1045e01e42a1873e8917062c0c384e686bb122c1ae406780ce01dc27145e58eea09522f1c49f0d81178628384ed09c6165c032824e8387006401181c28b8317041ff4469898211a22efc33706b111de19e834e88d3130c367432787de125a0fcc42b07fe0c9c23f847703f211a22e8c1690ba117060138306874708bc1d1458b80f216da08ac1150795160611185448af3028403c85788adf10041ff8027065a0c1a15cc35b0572031a274c42d0dd90946131825f09d2) (q (ReplayFast.packedGroup 6 0xbd406a8618806300ac26f83750966173c2c1828f0086014c2fc861500620eac2c3870d0f1d014e148828f0056137c1ba84b30b9e160c2b481cf0412014c17682ef041e049c31383ff09d9014e01584df06ea12cc2e7828f00860a4c1a485fc80870a44147802b09be0dd425985cf09fa15a4095807305de0bd4065804f008601a430a40438056137c1ba84b30b9e13f4039812b019615a417a8583041e06a42c38626807b01b402180010bd600ac26f844b0d4e01f405180890536029425884b30bde106c1b6836f080218bc33f866104b2095c2628053007a1942052c08901460e64036408980860004225807d0112190a051c07d0971022601584df00fe198415584c5031e151427a86ad0bae159c2e284d105da12c422982070d1d01f6000806d008600ac26f84ad05220cac10a828f0962173c2c1807d0c8502162e0840080fb168c070406d80021c341d4861d08961a9c00140438c0a0d740004003842210b40bd40018cfa1a04000800301e100c607186128007000402181890062000c2f5802b09be187403684b10966181420d841d06da0dbc09c83ab0d060f5c1ee867f077a0f1419a8333094e01240cc8411063d01b601584df0b86173c36185d70ad20bbc08086888003010c0c480310006000405184570109000602181890062000c2f5806d0056137c03e86770c8608bc03f848b0afe1ac42cd81250a8a13d41b786c30ace097c17681e907d6144c29880a70002064a03ec02b09be131411b807c80db03b401584df083a12c42e185cf0bae15a42c1806d05da0bbc109820b024a00ac26f841d0962170c2eb86c30b8a1bbc20281d90c860c4c04484d3076e0ecc1be83630b7619da051c54509ea1b0c2eb85670056137c17682ef025a0494277821681131204234830108860fe2021c0310ca1000e01584df084612c42e185cf0d86175c2b48003011200ac26f84230962173c2b485ff053e1a5431440038056137c21184b10b86175c2e286ef0b9e15a436182f30ca205cc00184d109aa121424084c304c2097c0b5810b0316142c2ca80a50771000e01584df084612c42e185d70006010c26940038056137c21184b10b861b0c2e7856905e61714377848509021304130825f02d6062c0c384590b6a16cc27880a3000502163838642808700ac26f84230962170c36185cf0ad20bcc2e286ef04120bbc092850b0086141c2ca85b308b20c541f183b902d602120b9c1af0055022601584df04120bbc080860c810b0ebc05240318d0217ac015818909be00c42e185cf0bae15a42c1808500da03c401584df06c101b601584df00fe038412782ed05de01b40b98485025a049426881ed011103c6078860481c301fc12a4085810a190c14e8604810b0e6c2e785690b86060c321802b09be0bb4177823f005618743838085041619fc33b83eb06de13142b580e1061e1a0c21c8097022d0e6e32183998b9e15a401584df0d2a1c1a018c4b109661074211836f0eba00c430e436182de1a24177824d090a17d2018c41d08361a8c341867f016218cc38180310015062633e82b10ca20aac3308681055619dc0c48339852618120c4c02b09be0a8c19c84b10b9e160c321807f04aa05bc0c443398482107421186830c46187204fc5e5018e0bac04f804f0672082c017435d87561c32015c68506ba00aa0f9c5810bf900ae0f9802b0cf90d7633984ae83e70dfc0f9435b86d602d41ca433b81421b0c0c1833a86b304ac038848886770d743bb41f3874e01bc169833f0c5905261f0848d0ebd03e620e868081c3021426f845480fb01f42b1821305de0bb4092820b09e2010c2cc85b50a6603842ee85570aba0522070c4d109a6116418a8437086a0ee439b83370a1901f611b86c30ab2175c357873709a207cc21b814908b214d42da403d846e15b42b185650d8615642eb85270d721abc2dc873704fa1344269810b030e10dc06f80e108b215dc2d685b5073600f427284f100fa04b407c42758952066c13a40a9820e0174054432f856a01b4039812b08ee148c2ec803901ea03e4072c39901c90cb61558325853a180208bc4a9022d0c8e2a881ca820304042fa848504c1052611b84c502921aba183c293052217ea082c2ef05da01440824031895200c202bc4a500ad09b620f855a846b090c13640b3895602ca10ac1a5089907ee24c84d882e3129437f4021865e00820aac1fb02a901b6036816d846a093a03dc07f049e0ac4155864f0bb201ec2cb816d02e101a603f8583049e08d41198255056a0acc03484e702da0a4430941d189060742106c12b0d7d07461908468839704ac03980c68363130426184830675069e255876082e30a44314402b805610bc19285e30e4e069c0b885ea834f00ac0d3842f064a19fc32183710bc6194414e80a10c0a04ac03980c70a2e1b0c35c8676834f00ac39385ea82e319442bc867e82bf049c275412f845e1cfa094c3ab0dcd00ae015861c81c70a7c2fc402b868e12bc191830703621984015860501c603c614f862e81c71a040b485870a8a156426282ab046209ec13e858300f20ce40e58127025e13c428585990b261494071815f07c21a0c0d386cb06b21752015c323060e1a040b485870a8a15640d88661098a0aac118827b04fa152c1d6854d051a147403c812b01be038406e81290dca083410a84f10a0e) (ReplayFast.packedGroup 6 0x4ac1ba8073001e038c32a833701461c6c32b8291051e18a431e816f0b0e153427a851d051a159c1a68303013d028e284831f0146112416b84cb066a0e5c05440e38a12038c250845f09ae02643858449050a1192071c0e1045e0a3c323864b01420392070c37500fa003c19180a10cfd026e17280898e520f0c25184d70406092c1ef850901120b7c08d831306d60d0418f40898a12128c1e1824b0e520c7c1cf8341050e0e52029c07d001e02ec32d808900a61a5c14783710142198411b83228113128c1e183df0496096c1cf83130111005625282d5002901f6302807d0135029607084d68137181400880a50cd60b9404d40a585ca18141a380bb07560a4c26580a501e2112404d8491063e0efc1ca80fb00a1026e1d584cb052603c4224809b063e04cc1df80e309f5029625187290786029408980e389ae080c16f40c7845e08c4327405380a61a5a04dc3ab099603c4224831f077e026a052c4a30786026e2a384d681130d041e4835a80fb12941d584cb01e2112418f83bf09ae118c23686a507b101ee08982de80cf109c3594031894a1e2401840538c9a068432d4051870a0f5a025c2210505010e1188500801f003c029401589b607ec0b88061023a0a4414480b700120752007c00f002219ac151807b03f5003e0338079054601f419b8371001e04ac1748043094a1a142cd84b3045a173c2e2854f0b06088430d8321002a163c1ce838901c61842021c00f05d2019c03c807d06e2010c2cd822f0095010e007812b0c1e196c15286e8801f01f403382a30086003c02584a509b60efc03c833706e2129426d83b30572025c26c845d0e5a0dc419b8079045a14041cb82b680970dc4033807905461c2c32c850901460e7c38d84cb0cae10fc228841d0c5205bc2cf8772801f019c03e804300f20dc419b80510546196c252808905ce136c1d982b9012e026c0b88661054e181c11885450a9a152c3c1800f0a02060c146853f075a0e5c2ef832104620a8c385870d0d3a1a6c1f08223098e132413c82c90d9e0c5c0b0804b0b4e05340f08407088a0fea044c06700fa010c03c8371066e014400880890a32146c35682210ace1cfc303830505ea00540f5855f05850226033807900fa0dc419b8051018e032c0448661054e181c11885f30a8a15340078501009e1564146844109e20c84079822307d2052c367838b0501022603e806706e201e40638097008605c432d407d80d219fa033c0670112029431e84a500f903c622783b1099502960338089054a028431f80a509321284326864b01cb0dc414985fd00e6072c28c851d0442173429e84b5072e107424d40a580ce0224152863f054602841b884db07661bcc2c484fd039607e2044c089014a0a7415184a506e20cdc26d83b301ca184417482b900e61812072c4a5047e0a8c071c09704dd029603e849100220a7404483710546038c15282ad055e02840728387073e0efc1ca80db051e0a6c05286010c560eec09580730396165428c852f0a15039614e82a30a120a3c052831f07661a62071c355095a0d1c05d85ff00e61424051839f077e132c26e80e188da03561c283d48147028c26e831f0892132c1cb83cf01531b8420d874e80fb0a8c03e40a586e20a9405086f30c02162427e81ca8147117412d4089854602240518097094a0dc419b806d053a136c30783b30151028e11f872c8113022405284990146196a052c2a306e20cdc26d829d07660294054c12b00e60ae2052c5ff01470a9433b408981421942033c067054a0a8c0348655094a01f626c807b88ba13ec12d406d894a136426d86d9018a0f3423584ca80d30a8c394406785461ca4323828f0cc9014e008868680a3043408181090571010e03c812f06e20284287403189b61c3c26c4015802a161a008c02b09be0dd425985c50442173c2c185690b86175c2ac801100a6019c021806905561314303863105da0bbc26881f300a207b4018806b0dc501a6300863f053e161c315815b02de13a4333404380ce014c00881a50056137c1ba84b30b9e15a401f804300da18fa033c02b09be0dd425985cf0ad2014c034832d05da170c2eb82ef00a2049c270820b0b8a08842ac815f0062019c192806b847a073439b406980a600440d2802b09be0dd425985c50442173c27e8569025601cc01f81cb05de0bd4065809705460ad41598425009e05e40e8823f022e1cc433386690cca01ec1f0841d00d5014e029828f002200ac26f83750966173c2c1830703f2161c0ad816f09d20a4c3054053851e09dc00881a50056137c1ba84b30b8a08842e7852909fa160c2b4812b00e6072c02182ef05ea032c04b82a305620ad4159804f00a6090413a806900ba141c054852101ca14f203dc04f0c7101b601584df06ea12cc2e7812b0ad20bbc2948583065d01a603980f501ee077c0ee83970b0e1c3432485cb0c95014e158807b0c79010e01584df06ea12cc2e784fd0ad204ac03982ef05ea032c15a82b3009e085a018c1b109ee134a008c02b09be0dd425985cf0b0615a41a380310022076414d804303e6181c14f8600808700ac26f83750966173c2b4812b007e0bbc31f83490c31004601584df0176010c02985f90c320eac15587450021014e01584df00a60aac2b682ef025217ea029c6010c560eac37385da808700ac26f812b007e)))) (q (q (ReplayFast.packedGroup 6 0x1a3433040c3828e18fa060c421033102f6085811301ea04ca057c377058d01f615d807c815708dc15d84c504fa07c405e40a388ba10f414284d88137003c000405b8476016a00ac421002a021621086aa80df0e84037403b88961b54215848f025a021201cc03b007208dc05140838106062c17e408382860bf202cc26b05fa010c0a180050012060401a81be80af0f041ec4033806604fc06b405384620aac262802b09be170c2e785590bae15a42698053020901062e785830ad2170c2ac84df0b16007c077818e803f1314155858c803b007c02b801d037603340e7402382ba068c1e5839105960cd41ee401f803e1bd40e180590046002c12280ab01ae0304041804104d5020e1be8082808303f400e4023803e1bd400e8023019e02bc0204059803a053c06181c680831bc402481c504d21d5a00fc01d036e06f40b880410046007c0a081a301b20b2c0cf8058808300740db81bd0016054c0ba81a7013605040d182cb05320cd4020813c82e3091405586330dee09ac06081c30106035a0aec141034615d416540cf8dee070c067411f8462094a07ec1b30345020e1658225003a1bdc0e18057019e008c0cf805903ca03f40204057803a06d401982cb04d5007602b815d03a206540bd817101ae033c11382fd05960df40cf808300b2007414b804180820cc408f417183a2057401981b902e105ee0e8819702f507460ea80c38de20bdc061417b815e09a43ab804882bb05740bd405783a2015c167875683a3074411381bf04ce068a0e8c49303a206e413941d5837e07460bd81cf806605c203dc4a306fa1ca426b86b500f60f5a0e5c1d9054101ee3c482d7040601ea0d8c6c30f210546117837302a21dda08fc31906660f6408f83ca82bb086c0e141478516190208bc3ab0995021e00280870cbd019608b821c802708c42e185cf0ab215a42c1827b05da0bbc3a0818f00ca079c0a3815d002613920d7c1f703ea0bc41c740e38222038c17041a9843211ea008c02b09be0ac400841a382820bf20cfc33507a605c20cec49909760674235844f0892026426b419d89960ea41cf831f08ba092c26c83cf05ee11ea0bbc04502ed05b60a1813702d9066e33587648327093412a8231032506663b885148327198c03f860080fb12d403e85ce831704dc0244189867a0d5a0c3c333074a0f520c1c4a30786092a0b6c0490456044423e40c988520322016c41f0059014e2628052827b04f40b6417f821a1d0a045c423096217143778169099610fc045417b8386065c2bd86f682f31564361823704be09ec0c281c9040905de057809e82e7037c086843c827310a41138449021a11e2051c06b0145035608580f50486125a064c10101ea04e406a8271005203220b8c2cb05f9030e057826a813b0a2c330408f81421ae203cc08f018500b60c683e1045e01e41c68701081a14ec050809d0a8a152c18686c909f215cc20586d3005a13c20b6c22500b105ae0b785ca82c3119c058801882bf0dd425a415b885203d408080e481c30384341415986561a0a013c0270d0505362de868282970c9c34141398e121a0a099c7150d0504c611a8682825f18dc341412d880a04c2094c4b70d05049e202878a824b067c341411783321a0a089c19d0d0504462308682821b116c341410b87e21a0a080c19b0d0503fe253868281ef101421840f589521a0a079c4190d0503c6209868281cb105434140e388be1a0a06fc3ef0d050376202831281ab1a8434140cb8446170a062c449099501be19f806e8137089c37e84a50135030e19e837906a102fe03381d309ba07d41e78446817b131436840ad808a0154336403d801e00f2006c4df025601c43a8820d0b360b642e782b5056608cc2c184fd04aa0034065406580ca05b2054c231098a088a052c343015a0d9a051c4c504fa1cdc06e80df0ba5027e00c863481370b440e14093800e05dc2014089884612d203ec2370aba155c12f827b030a0562036c02b0d22003c2fb4067850a07f40e94053857a09ec0f784d08097018407f4043822202da008c011017e030c2db401180220bbc05e86c08063143c358401185de1b142be400f8022003c34340158d6e12d2007c031001e0dc4029400f8062019c036833706aa012c007803100fa01cc05d85e30112005433086830c3a1a0432185d10e22010a044c031068e12ba036c03100a7140c33f404b801e00c43768031001e140c06280110cd601f407683470176178c215804b00da0b7414d8571016e05fc154404b847e07fc13882db03460024003814f01260aa2007c07d05ca0224025867f0ca2003c0d0864280970b94044828f0cc219fc328800f046e0284191403180fa03b4029809b0a12012c1ba812b001e0d1c05d8031066a028c18f839f077e0352025c05300fa03b404f807d01da014c04d869700e604ac007862d04b600c4265845d066a0e5c23d820705d6012c2b2409f813612941a380bb073e0efc05284ca8137142404f84a507861ca412582dd04b60e7c04d409f894a0e4c16a871c81370d041ef83c3072a0c4c32e80ea80a7014c04d809f0ca2142417280a90e16128422f85f109ae0b7c0fe809901c3112423240a986ea01f400780e1046e19a433280a10396145c28e86c30676173413284070969028e22e84490e9e11ec20d8207096a171c175409f80fa) (q (ReplayFast.packedGroup 6 0x504067828b05320a54007868702aa01ac0788475000e024c03380090f1e064c2a2855902161982004c67d0c7e191c26282bb06de05e43b740078012001c04a803701a2025c321878f0326151436186b90cc1005e09c80cf08920a5418d82d3004e021406f810d02e60a2c007868702fe11ec10f80d901260db41be8157017a01ac00b80c70f1e1dca00bc63f098a01f200ac14104b60a6402a80cf05161124169800f0d0e00541be8605052a037400c867d0ca20a54321866100fe0aec35885450d5a1b0c2e28791096a187400b80030d01006625580b1014a034c00c8094802b096c22482d30cfa096c14c860500aa0054067801d0c3a0a54321801d001e01fc36e86ad0b8a12d41b68022802b033c14582990c0a11241698295001e1a1c00a807b0c7a185c329865500fe031c1b780030066195a03dc00f0d0e112416982950532181414580cf002a0b9403d80810c2a030c32384c5046e0dbc19b80030c920f8406584b4810301fc063824f0d5a171427f84b480f71124169867c802b01ec00a86450cc61e342d88514802b0054040863f0c8e0dbc060408180fe1b740b187190a8a13340d8407b834a01ae31e86530caa031c312836f0ee5017e224817302aa04ba001c44906360fb4001404f8bd6033435685c5096a0db438b85af0d020cf41f0816f05fd003e0278239001d01761cf84ca80ab00b4342404f889e003e0078099011900e6147808701d5003e046844908ba00b41e3805d0e9e11ec114800f01c210f41f680f6801f03141e6845d0892017423d83c7035e012402a8755030600e4252805f078e1174224805d08f608ac169874f018a0eac3028397083617ac007867c807310ec1e3845d0892017423d822b035e02741698183063a1364051806705be0024121804e801f00b401c800f0bce19e202ec449079e132a01cc6db0cfd00ae0158678806705bc129854d051a151400d803300721684328403986fa19fc14583370dd619841fb80a88067007430e401b8c3a0d1c00e8651044e03b40b783f504921684380841b0a8a05040d186c30546105c2db8185012e006c0e080d3012a002403d401782de02ec1b6836f0282187400e82270ca2068c1178701054615142a585b70ab2025c01980d7058a00a433084c504fa01ac02e81070532029c30285110072138c181801680ef1a1c1fa834700eb026c337405f80be02b2036c141013e035c023805501de020a026c3dd0cf60f6a020c39f0165004e26f8041098a0aac009403b844e0322018c3dd07b20ef41c2402f81ce0482012c34f004a0c2418c8333030e04541ee402d80da19bc281867f0532181403b8651029a02fc34380b90bd600ec1fa802f0e4a12f424886f90cfa0dc4016402f80ee194405c85eb0142053405f8687007601b4337836d06fe19f419b8073005a069406780fd052a190c1178031071a02040d08543020601340c8802e805b17ac30e802d0c861c1c14780750cc101de01d814d07c202fc343806d0cde127c36c85e30a3e0dec30e867d0cfe0a2c19b866100ee0a5432181690152151408f4077893e147c33e80b90bd601cc03b40fd82de1aa201dc0bf029a1a0421584bf06fe00ea03bc06d0cde0a64302407582ca131420f83e1031a145415d82370aa615540a480770a5a01d40e6850480db02fc03640b98e4e12b405c866f0056066a05cc383076a097405f84bf01b2068c05c80ef85160da205cc383097e03640d1814101de0ed412e809f01fa127405c40fd800a00dc02f40ef808a046c04f40d9828208ac23a810507b5008e0a081770456008a05fc4990eca067433785eb001e147c33e402d82d200b2036c4ad005619ac28f84bd070601b202cc1d900b102760d4862e80cf0764033409383b2074a042c1d902f901ee0ec818080d307640eb405b88a218ba027c34507e5005632180ef002a0df40c68421045e016c027808509be1a1c251818300d21554296840f06161d2c18f83a900f501a6034875e810b19bc027c0850d0e013c2a986ad052e1e34317404f845e0634131875f02120b0400a8355031a108414b862f02c61e342a2854b0d9213e420781ab035a013c07e408581de0504117801506fa063425183c307ae0f6c19480850bda1d7a042c4a308421554296840f06160b340c1831e80b703bc00a83550176063421081130962170c2e786c90b0602141f3805a80bf035c02f80d880b708bc12686b102ce016a00ac18d002a024c05f81170d5e02743374117845e154c356812d0cdd02fe0c684df02261b32049c0150842024c13686c90b8612c426f86de81271a0422582d30cfa00f436f40158d0e19fc00a84510c5e112c21f859d0d01005616980150d02045c049867d0e1a0e5c21086090c09024e386839f07520b4c3218093063d00561f0801506de19f2049c3ed08ba10f4147829b012602fa089c4210d86044a096c29709e618ba077c0ef0a9217ac077812d0e1a0eac1cb8421096a00542e28487044219f400781e3069601cc2e4412d8a921c5a077c5eb084204b42e1815f0cfa1a04169843f08a203ba096c6c9010a0f84340405b80b60942059c3bd07ad014e1de834101660e541eb813701d50106015804100a504761d3865e80f70f0c03d41138b8612c2085c23705761cda082c045026a047404f40fd87ca13b2077c59d0c5d033e14b862e819b) (ReplayFast.packedGroup 5 0xe12005c66f001e1a1c01c83810bd6000c169805b087e0cfc1b6802d073e1c34015800709be1d442e185cf0ab2175c2b4800b01f2007415584c5057e0bb41d9839501b609fc00f827d03b6167c324400b801a000c1cf870d003200e4010800b002600f2010c381067e0c64030803f07821e02009c03906da003c34383810bd600b40158003073e001c3a885cf0ad2137c00c831105a6016c15182ef05da048c095820f0c0a0a4c0098429020203c4236805701c5004e30c80130c29002e001833f01aa03d400c803906220b4c02d8381000e0e7c3868495048209140e5800b01220d4c0108037005e099c072846b01e500de021804a805f09ac09280490d4a0f04017400d80720db40078687070217ac016802b00060e7c38680070ea2173c2b485c30bae137c00c831106320b4c02d843f067e011419a800d07b20ecc15f801d007e011c01e84950482056c01b4047808a011c15182e105de0a4c2df403f870215c405b80050239007626f864302d60074333400d86da00ac09d8605001a190a01ec0f504dd00e6001839f0e1a01bc012402380ba000a00cc003077a0d0425580190bd602c41be83648033000c1cf800f0e1a006401183770079008e001839f077a0d041ca80fb07ad006605d8003073e0ef41a08395000e003c265805b039603a400c83d70d6a051200cc68706ee008a003c00f0d0e000c1cf870d000e0e7c1de8341072a0a7418c803900820ddc00c4039821e00e400c402580060e7c386800f0079001e003829d0c0a0a3c00780bb0d0e00b401585af0cde137c3a885cf0ad200fc330400780060e7c386800f0bd6001c19f838100f2009201ec66f0d0e026c33e40378c7e18640458666804f0cfc1c086f8800f003c3438003073e1c34003800100ee19c200cc0750cf9000e00c8003001e1a1c38683a7004719f401e866e8033000c12d844905a6006433e401d801a0ce200cc00f0d0e11241698074800f19d404d868a800700b434280070006049c0038003002e0564001800700321c1431040198006001c211861c802f0e9c38680158e0a1872001c00700060e9c38680f9000604e42b082d28007000c09c8561000604e41138007083611fc199831e8007089c003841b083a18b423f86810666000c18f400784b6015400385eb05160a64302844905a60a54004c717096a173c2c180cd0c85001e12d80550516003c2248295028200540b98139002e0cd4003837d01fe002402f801902820df400480ff02960d7c036401986fa055c2658247079e14aa004c1610251001e00b8139001e03141e88023002e0cd418880c507a20c6c22482d3004e05cc0e4810d0272))) (q (ReplayFast.packedGroup 4 0xf4c145800505f9002607c804f0c85001630281190e7a0b8c1008005006a0714004401580020a2c00d8001004611cc001839f0022067c0294009802a002200dc01b0002001c00680110c0a17ac38b8295096a173c2c186430516033200dc02d00060e7c003800d00620004386841b01f205b200cc717002612d42e785830032191436e861e8033190c3c78586802f065c02c401380e601c4322401185320002006c001053200b4342860500020a54321800d06da000c1cf8001000e033c386800f0d0e00440b7828b0cc208c43b987050cfa01fc019401180060e7c3868680801b00b4001839f0e1a00040678295000e050402082990d0a0a2c32186810c0a05bc0c986ad0b8a19f427f807f0112006a003c003073e1c34013800d005a001c342400d80060e7c386831906ee0622003c001052a17ac003836d0c86000c1cf870d0002003c343828b0532181406680710a8a153435686c30a3a171425a80f9002e00ec33086510cfe0aec35e400b8cce1a4c0478656800f000c1cf870d00dd00060038643000600941cf870d0002009c2f54001801e1a1c016802b0cde000c01280010ca2137c19f839f045e0ac4008835902a21d442cd86050b86018c14985590bae02bc0558664800300b4001839f0e1a003c34380190072002c33780010176) (q (ReplayFast.packedGroup 3 0xe002800b0622001c00685eb0e2e00443028003073e000414a802d0e1a002417c80510782190c02480cd0406080435685c5096a106c07c80f080170034003800100060e7c016822b05f60f040284009800a0044302800d0bd6001c001839f00020a54067870d063a0054091846f0012002c07c80170031002e0988111024a01a41024009800a001c0078687001a17ac38b8003073e000414a80110c0a004c067870d0c86002406680c70a8a1ab43c186c30b8a00a400584b50112106c032861c802b0bf400040058022003c00685eb00060e7c0008295000e1c341de8341072a006c19a802308e611c400a80b50b4a) (ReplayFast.packedGroup 0 0xb434280010516000c003802d001a00141c28001001e011419a81430099)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862849 : (runProg 5 (evenMask 217) (s1862849,get4 s1862849 0) p1862849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h48 h58 h59 h92 h94 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u112 := (R (R (R Z4107 u36 36) u48 48) u100 100)
  have good : Claims4 f s1862849 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1172 71),(R Z2589 u122 122),Z3964⟩,⟨Z460,(R Z1472 u30 30),(R u57 Z2923 57),(R (R Z4108 u36 36) u100 100)⟩,⟨(R u7 Z710 7),Z1729,Z3351,(R u7 Z710 7)⟩,⟨Z915,(R u112 Z2262 112),Z3708,Z915⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1221 120),Z2656,Z3993⟩,⟨Z503,(R u94 Z1547 94),(R u121 Z3036 121),Z503⟩,⟨Z754,(R u37 Z1910 37),Z3443,Z754⟩,⟨(R Z964 u67 67),(R u126 Z2361 126),Z3780,(R Z964 u67 67)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1274 121),Z2760,Z4019⟩,⟨Z557,Z1571,(R u57 Z3116 57),Z557⟩,⟨(R u112 Z803 112),(R u121 Z2102 121),Z3534,(R u112 Z803 112)⟩,⟨(R Z1018 u92 92),(R u112 Z2412 112),Z3854,(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1364 u28 28) u59 59),(R u120 Z2839 120),(R (R Z4053 u36 36) u100 100)⟩,⟨Z609,Z1603,Z3318,Z609⟩,⟨Z873,Z2217,Z3613,Z873⟩,⟨(R Z1097 u30 30),(R u57 Z2490 57),Z3940,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1183,(R Z2615 u59 59),Z3972⟩,⟨Z477,(R Z1499 u125 125),(R u57 Z2927 57),Z4132⟩,⟨(R u7 Z722 7),(R (R Z1761 u97 97) u100 100),Z3385,(R u7 Z722 7)⟩,⟨Z921,(R u37 Z2278 37),Z3724,Z921⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R u120 Z2680 120),Z4000⟩,⟨(R Z519 u3 3),Z1556,(R u121 Z3040 121),(R Z519 u3 3)⟩,⟨Z769,(R u101 Z1933 101),Z3458,Z769⟩,⟨Z982,(R u126 (R u112 Z2369 112) 126),Z3817,Z982⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1288,(R u126 (R u120 Z2781 120) 126),Z4028⟩,⟨(R Z570 u28 28),Z1583,(R u57 Z3124 57),(R Z570 u28 28)⟩,⟨(R u1 Z823 1),(R Z2138 u58 58),Z3566,(R u1 Z823 1)⟩,⟨Z1023,Z2420,Z3861,Z1023⟩⟩,⟨⟨Z446,Z1384,(R Z2858 u103 103),Z4060⟩,⟨Z641,Z1616,Z3323,Z641⟩,⟨Z879,Z2221,Z3619,Z879⟩,⟨(R u7 Z1135 7),(R u57 Z2506 57),Z3945,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1194,Z2642,Z3979⟩,⟨Z484,(R u126 (R u94 Z1535 94) 126),(R u121 Z2937 121),Z4139⟩,⟨(R u71 Z736 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3424,(R u71 Z736 71)⟩,⟨Z935,(R u101 Z2304 101),Z3746,Z935⟩⟩,⟨⟨Z181,(R u57 Z1242 57),(R Z2697 u100 100),Z4008⟩,⟨Z529,Z1560,(R (R (R Z3074 u28 28) u58 58) u59 59),Z529⟩,⟨(R Z780 u48 48),(R u101 Z1940 101),Z3501,(R Z780 u48 48)⟩,⟨(R Z996 u28 28),(R u126 Z2375 126),Z3823,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1312 u28 28) u58 58),(R u126 (R u120 Z2794 120) 126),(R (R Z4038 u36 36) u100 100)⟩,⟨Z594,Z1588,(R Z3233 u59 59),Z594⟩,⟨(R u65 Z843 65),(R Z2166 u122 122),Z3572,(R u65 Z843 65)⟩,⟨Z1041,(R u112 Z2472 112),Z3866,Z1041⟩⟩,⟨⟨Z452,(R Z1391 u92 92),(R u120 Z2897 120),Z4070⟩,⟨Z663,(R Z1630 u30 30),Z3328,Z663⟩,⟨Z883,Z2227,Z3645,Z883⟩,⟨(R u7 Z1146 7),(R u121 Z2529 121),Z3954,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1212 120),Z2646,Z3983⟩,⟨Z496,(R u126 (R u94 Z1542 94) 126),(R u121 Z3026 121),Z4146⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),Z3433,(R u71 Z745 71)⟩,⟨Z950,Z2336,Z3757,Z950⟩⟩,⟨⟨Z261,(R u57 Z1250 57),(R u101 Z2742 101),Z4014⟩,⟨(R Z545 u67 67),Z1565,(R (R Z3099 u122 122) u128 128),(R Z545 u67 67)⟩,⟨(R u112 Z797 112),(R u57 Z2070 57),Z3510,(R u112 Z797 112)⟩,⟨Z1002,(R (R Z2404 u39 39) u48 48),Z3833,Z1002⟩⟩,⟨⟨Z386,(R u94 Z1331 94),(R (R Z2829 u39 39) u56 56),Z4045⟩,⟨(R Z598 u92 92),Z1595,(R (R Z3259 u125 125) u128 128),(R Z598 u92 92)⟩,⟨Z859,(R Z2191 u59 59),Z3589,Z859⟩,⟨Z1076,(R (R u112 Z2485 112) u128 128),Z3881,Z1076⟩⟩,⟨⟨Z456,Z1462,(R (R u120 Z2907 120) u128 128),Z4076⟩,⟨(R Z678 u30 30),(R u94 Z1635 94),Z3335,(R Z678 u30 30)⟩,⟨Z905,Z2253,Z3665,Z905⟩,⟨(R u71 Z1165 71),(R Z2562 u58 58),Z3960,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1175 71),(R Z2592 u122 122),Z3965⟩,⟨Z467,Z1473,(R u57 Z2924 57),(R (R Z4109 u36 36) u100 100)⟩,⟨(R u7 Z713 7),Z1732,Z3373,(R u7 Z713 7)⟩,⟨Z916,(R u112 Z2268 112),Z3713,Z916⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1224 120),Z2662,Z3994⟩,⟨Z505,Z1553,(R u121 Z3037 121),Z505⟩,⟨Z758,(R u37 Z1911 37),Z3445,Z758⟩,⟨(R Z966 u67 67),(R u126 Z2365 126),Z3784,(R Z966 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1276 121),Z2772,(R (R Z4022 u36 36) u100 100)⟩,⟨Z559,Z1579,(R u57 Z3117 57),Z559⟩,⟨(R u112 Z804 112),(R u121 Z2106 121),Z3545,(R u112 Z804 112)⟩,⟨(R Z1020 u92 92),(R u112 Z2414 112),Z3858,(R Z1020 u92 92)⟩⟩,⟨⟨Z440,(R (R Z1365 u28 28) u59 59),(R u120 Z2841 120),Z4056⟩,⟨(R Z621 u5 5),Z1605,Z3319,(R Z621 u5 5)⟩,⟨Z875,Z2218,Z3614,Z875⟩,⟨(R Z1102 u30 30),(R u57 Z2493 57),Z3941,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1184,(R Z2616 u59 59),Z3974⟩,⟨Z480,(R u126 (R u94 Z1530 94) 126),(R u57 Z2928 57),Z4134⟩,⟨(R u7 Z723 7),Z1765,Z3386,(R u7 Z723 7)⟩,⟨Z922,(R u37 Z2285 37),Z3733,Z922⟩⟩,⟨⟨Z155,(R u120 Z1228 120),(R u120 Z2684 120),Z4001⟩,⟨Z522,Z1557,(R u121 Z3041 121),Z522⟩,⟨Z770,(R u101 Z1936 101),Z3469,Z770⟩,⟨(R Z992 u28 28),(R u126 (R u112 Z2371 112) 126),Z3820,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1309 u28 28) u30 30),(R u126 (R u120 Z2790 120) 126),Z4029⟩,⟨(R Z572 u28 28),Z1584,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R Z572 u28 28)⟩,⟨(R u1 Z830 1),(R Z2140 u58 58),Z3568,(R u1 Z830 1)⟩,⟨Z1025,(R Z2434 u103 103),Z3862,Z1025⟩⟩,⟨⟨Z447,(R Z1388 u92 92),(R u120 Z2886 120),Z4062⟩,⟨(R Z646 u69 69),(R (R Z1627 u28 28) u30 30),Z3324,(R Z646 u69 69)⟩,⟨Z880,Z2222,Z3620,Z880⟩,⟨(R u7 Z1137 7),(R u121 Z2516 121),(R (R Z3948 u36 36) u100 100),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,Z2643,Z3980⟩,⟨Z488,(R u126 (R u94 Z1536 94) 126),(R u121 Z2938 121),Z4141⟩,⟨(R u71 Z739 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3425,(R u71 Z739 71)⟩,⟨(R Z940 u3 3),(R u101 Z2307 101),Z3749,(R Z940 u3 3)⟩⟩,⟨⟨Z184,(R u57 Z1244 57),(R u37 Z2710 37),Z4009⟩,⟨Z535,Z1562,(R (R (R Z3075 u28 28) u58 58) u59 59),Z535⟩,⟨(R u112 Z788 112),(R u120 (R u112 Z2051 112) 120),Z3505,(R u112 Z788 112)⟩,⟨Z997,Z2382,Z3824,Z997⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1313 u30 30) u58 58),Z2806,Z4041⟩,⟨(R Z595 u92 92),Z1589,(R Z3234 u59 59),(R Z595 u92 92)⟩,⟨(R u65 Z845 65),(R Z2168 u122 122),Z3574,(R u65 Z845 65)⟩,⟨(R Z1070 u69 69),(R u112 Z2479 112),Z3868,(R Z1070 u69 69)⟩⟩,⟨⟨Z453,(R Z1392 u92 92),(R u120 Z2901 120),Z4071⟩,⟨Z667,(R Z1631 u28 28),Z3331,Z667⟩,⟨Z884,Z2233,Z3651,Z884⟩,⟨(R u7 Z1148 7),(R u121 Z2532 121),Z3955,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1213,Z2647,Z3984⟩,⟨Z497,(R u126 (R u94 Z1544 94) 126),(R u121 Z3027 121),Z4155⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),Z3434,(R u71 Z748 71)⟩,⟨Z952,Z2347,Z3763,Z952⟩⟩,⟨⟨Z264,(R u57 Z1251 57),(R u101 Z2745 101),Z4016⟩,⟨Z546,Z1566,(R (R (R Z3100 u92 92) u122 122) u128 128),Z546⟩,⟨(R u112 Z799 112),(R u57 Z2074 57),Z3512,(R u112 Z799 112)⟩,⟨Z1008,(R (R Z2406 u39 39) u48 48),Z3835,Z1008⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1338 u92 92) u122 122),(R u120 Z2833 120),Z4047⟩,⟨Z599,Z1597,(R (R Z3260 u125 125) u128 128),Z599⟩,⟨Z864,(R Z2193 u59 59),Z3593,Z864⟩,⟨Z1077,(R (R u112 Z2486 112) u128 128),Z3882,Z1077⟩⟩,⟨⟨Z457,(R Z1469 u30 30),(R (R u120 Z2909 120) u128 128),Z4078⟩,⟨(R u94 Z681 94),(R u94 Z1646 94),Z3337,(R u94 Z681 94)⟩,⟨Z906,(R u112 Z2255 112),Z3666,Z906⟩,⟨(R u71 Z1167 71),(R Z2563 u58 58),Z3961,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1177,Z2594,(R (R Z3968 u36 36) u100 100)⟩,⟨Z469,(R u94 Z1475 94),(R u57 Z2925 57),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u7 Z714 7),(R (R Z1735 u33 33) u36 36),Z3382,(R u7 Z714 7)⟩,⟨Z917,(R Z2273 u100 100),Z3715,Z917⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R u120 Z2674 120),Z3998⟩,⟨Z509,Z1554,(R u121 Z3038 121),Z509⟩,⟨Z761,(R u37 Z1912 37),Z3446,Z761⟩,⟨Z970,(R u112 Z2366 112),Z3789,Z970⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1277 121),(R (R Z2777 u56 56) u62 62),Z4025⟩,⟨Z564,Z1581,(R u57 Z3118 57),Z564⟩,⟨Z805,(R Z2112 u97 97),Z3563,Z805⟩,⟨(R Z1021 u92 92),(R u112 Z2415 112),Z3859,(R Z1021 u92 92)⟩⟩,⟨⟨Z443,(R (R Z1366 u28 28) u59 59),Z2843,Z4057⟩,⟨(R Z625 u5 5),Z1606,Z3321,(R Z625 u5 5)⟩,⟨Z877,Z2219,Z3615,Z877⟩,⟨(R u94 Z1119 94),(R u57 Z2497 57),Z3942,(R u94 Z1119 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,(R Z2618 u59 59),Z3975⟩,⟨Z481,(R u94 Z1531 94),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4135⟩,⟨(R u7 Z725 7),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3388,(R u7 Z725 7)⟩,⟨Z926,(R u37 Z2291 37),Z3742,Z926⟩⟩,⟨⟨Z158,Z1235,(R u120 Z2686 120),Z4002⟩,⟨Z523,Z1558,Z3052,Z523⟩,⟨Z772,(R u101 Z1937 101),Z3477,Z772⟩,⟨(R Z994 u28 28),(R u126 Z2372 126),Z3821,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u120 Z2791 120),Z4031⟩,⟨Z577,Z1585,Z3220,Z577⟩,⟨Z833,(R Z2141 u58 58),Z3569,Z833⟩,⟨Z1028,(R u112 Z2462 112),Z3863,Z1028⟩⟩,⟨⟨Z450,(R Z1389 u92 92),(R u120 Z2888 120),Z4064⟩,⟨Z652,(R (R Z1628 u28 28) u30 30),Z3325,Z652⟩,⟨Z881,Z2223,Z3632,Z881⟩,⟨(R u7 Z1139 7),(R u121 Z2519 121),Z3951,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1199,Z2644,Z3981⟩,⟨Z491,(R u126 (R u94 Z1539 94) 126),(R u121 Z2943 121),Z4142⟩,⟨(R u71 Z740 71),(R u37 Z1885 37),Z3427,(R u71 Z740 71)⟩,⟨Z945,(R Z2325 u125 125),Z3754,Z945⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u57 Z1245 57),(R u37 Z2712 37),Z4011⟩,⟨(R Z540 u67 67),Z1563,(R (R (R Z3076 u28 28) u58 58) u59 59),(R Z540 u67 67)⟩,⟨Z790,(R u120 (R u112 Z2057 112) 120),Z3506,Z790⟩,⟨Z999,Z2394,Z3825,Z999⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2817,Z4042⟩,⟨(R Z596 u92 92),Z1592,(R Z3236 u59 59),(R Z596 u92 92)⟩,⟨(R u65 Z849 65),Z2170,Z3577,(R u65 Z849 65)⟩,⟨(R Z1072 u69 69),(R (R u112 Z2482 112) u128 128),Z3875,(R Z1072 u69 69)⟩⟩,⟨⟨Z454,Z1393,(R u120 Z2904 120),Z4073⟩,⟨(R Z673 u30 30),(R (R Z1632 u28 28) u30 30),Z3333,(R Z673 u30 30)⟩,⟨Z891,Z2239,Z3661,Z891⟩,⟨(R u71 Z1158 71),Z2541,Z3957,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z1215 120),Z2649,(R (R Z3987 u36 36) u100 100)⟩,⟨Z499,(R u126 (R u94 Z1545 94) 126),(R u121 Z3028 121),Z4159⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3437,(R u71 Z749 71)⟩,⟨Z958,(R (R Z2353 u48 48) u62 62),Z3775,Z958⟩⟩,⟨⟨Z267,(R u57 Z1253 57),(R Z2748 u125 125),Z4017⟩,⟨Z550,Z1568,(R (R (R Z3101 u92 92) u122 122) u128 128),Z550⟩,⟨Z801,(R u121 Z2093 121),Z3515,Z801⟩,⟨Z1009,(R u112 Z2409 112),Z3837,Z1009⟩⟩,⟨⟨(R u1 Z398 1),Z1341,(R u120 Z2834 120),Z4049⟩,⟨Z602,Z1598,(R (R Z3261 u125 125) u128 128),Z602⟩,⟨Z865,(R Z2194 u59 59),Z3596,Z865⟩,⟨Z1088,(R (R u112 Z2487 112) u128 128),Z3886,Z1088⟩⟩,⟨⟨Z458,(R Z1470 u30 30),(R (R u120 Z2910 120) u128 128),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u94 Z695 94),(R (R Z1657 u92 92) u128 128),Z3339,(R u94 Z695 94)⟩,⟨Z912,(R u112 Z2256 112),Z3668,Z912⟩,⟨(R u71 Z1169 71),(R Z2565 u58 58),Z3962,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1182,Z2604,Z3971⟩,⟨Z476,(R u94 Z1476 94),(R u57 Z2926 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u7 Z716 7),(R (R Z1760 u97 97) u100 100),Z3384,(R u7 Z716 7)⟩,⟨Z919,Z2276,Z3716,Z919⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),(R u120 Z2678 120),Z3999⟩,⟨(R Z515 u3 3),Z1555,(R u121 Z3039 121),(R Z515 u3 3)⟩,⟨Z764,(R u101 Z1932 101),Z3452,Z764⟩,⟨Z976,(R u126 (R u112 Z2367 112) 126),Z3816,Z976⟩⟩,⟨⟨(R u71 Z321 71),Z1282,(R u120 Z2780 120),Z4026⟩,⟨(R Z569 u28 28),Z1582,(R u57 Z3123 57),(R Z569 u28 28)⟩,⟨(R u1 Z817 1),Z2117,Z3564,(R u1 Z817 1)⟩,⟨(R Z1022 u92 92),(R u112 Z2418 112),Z3860,(R Z1022 u92 92)⟩⟩,⟨⟨Z444,Z1378,Z2847,Z4059⟩,⟨Z629,Z1615,Z3322,Z629⟩,⟨Z878,Z2220,Z3616,Z878⟩,⟨(R u7 Z1132 7),(R u57 Z2503 57),Z3944,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1193,(R Z2619 u59 59),Z3977⟩,⟨Z482,(R u126 (R u94 Z1533 94) 126),(R u121 Z2936 121),Z4137⟩,⟨(R u71 Z733 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3390,(R u71 Z733 71)⟩,⟨Z932,Z2299,Z3745,Z932⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u57 Z1239 57),(R u120 Z2691 120),(R (R Z4005 u36 36) u100 100)⟩,⟨Z525,Z1559,(R (R Z3073 u58 58) u59 59),Z525⟩,⟨Z775,(R u101 Z1938 101),Z3479,Z775⟩,⟨(R Z995 u28 28),(R u126 Z2374 126),Z3822,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 (R u120 Z2793 120) 126),Z4034⟩,⟨(R Z593 u92 92),Z1586,Z3221,(R Z593 u92 92)⟩,⟨(R u65 Z840 65),(R Z2164 u122 122),Z3570,(R u65 Z840 65)⟩,⟨Z1032,(R u112 Z2463 112),Z3864,Z1032⟩⟩,⟨⟨Z451,(R Z1390 u92 92),(R u120 Z2889 120),(R (R Z4067 u36 36) u100 100)⟩,⟨Z653,(R (R Z1629 u28 28) u30 30),Z3327,Z653⟩,⟨Z882,Z2226,Z3644,Z882⟩,⟨(R u7 Z1145 7),(R u121 Z2525 121),Z3952,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z61,(R Z1205 u56 56),Z2645,Z3982⟩,⟨Z493,(R u126 (R u94 Z1541 94) 126),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4144⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3432,(R u71 Z742 71)⟩,⟨Z948,Z2329,Z3756,Z948⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u57 Z1248 57),(R u37 Z2716 37),Z4012⟩,⟨(R Z541 u67 67),Z1564,(R (R Z3078 u28 28) u58 58),(R Z541 u67 67)⟩,⟨(R u112 Z794 112),(R u57 Z2067 57),Z3508,(R u112 Z794 112)⟩,⟨Z1000,Z2401,Z3830,Z1000⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1319 94),Z2824,Z4044⟩,⟨(R Z597 u92 92),Z1594,(R (R Z3258 u125 125) u128 128),(R Z597 u92 92)⟩,⟨(R u65 Z854 65),Z2188,Z3579,(R u65 Z854 65)⟩,⟨(R Z1074 u69 69),(R (R u112 Z2484 112) u128 128),Z3880,(R Z1074 u69 69)⟩⟩,⟨⟨Z455,Z1447,(R (R u120 Z2906 120) u128 128),Z4074⟩,⟨(R Z675 u30 30),(R u94 Z1634 94),Z3334,(R Z675 u30 30)⟩,⟨Z899,(R u112 Z2250 112),Z3663,Z899⟩,⟨(R u71 Z1163 71),Z2544,Z3959,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1217 120),Z2651,Z3990⟩,⟨Z500,(R u126 (R u94 Z1546 94) 126),(R u121 Z3029 121),Z4166⟩,⟨(R u71 Z751 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3439,(R u71 Z751 71)⟩,⟨Z961,(R u126 (R u112 Z2358 112) 126),Z3776,Z961⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1265 121),Z2753,Z4018⟩,⟨Z553,Z1569,(R (R (R Z3104 u92 92) u122 122) u128 128),Z553⟩,⟨(R u112 Z802 112),(R u121 Z2096 121),Z3531,(R u112 Z802 112)⟩,⟨(R Z1017 u92 92),(R u112 Z2411 112),Z3841,(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1363 u28 28) u59 59),(R u120 Z2837 120),Z4050⟩,⟨Z605,Z1600,Z3271,Z605⟩,⟨Z866,Z2211,Z3609,Z866⟩,⟨Z1092,Z2488,Z3939,Z1092⟩⟩,⟨⟨Z459,(R Z1471 u30 30),(R (R u120 Z2911 120) u128 128),(R (R Z4106 u36 36) u100 100)⟩,⟨Z700,Z1712,Z3341,Z700⟩,⟨Z913,(R u112 Z2261 112),Z3670,Z913⟩,⟨(R u71 Z1171 71),(R Z2588 u122 122),Z3963,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1862849 ok1862849)
