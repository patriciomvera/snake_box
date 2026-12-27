import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (lf 155653) (lf 69823350956091) (lf 136904835915977) (lf 11275395112)) (node (lf 1286291) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 15033663584)) (node (lf 106113677910173) (lf 120960776315076) (lf 140203773386943) (lf 116560715481146)) (node (lf 1433647) (lf 9371950412022486253726) (lf 3244363) (lf 16643981391))) (node (node (lf 1368199) (lf 140200686117023) (lf 7315742763) (lf 14228185172)) (node (lf 118209782210711) (lf 1925327) (lf 1085498367919587536) (lf 116559507521576)) (node (lf 1384611) (lf 136903762043081) (lf 3211535) (lf 123158187999296)) (node (lf 35737416622121) (lf 1876069) (lf 3277151) (lf 126458199326806))) (node (node (lf 112161729937549) (lf 106115624206496) (lf 68726792233005) (lf 10470227992)) (node (lf 1270064574955216914) (lf 13758931085) (lf 25233924200) (lf 13892943916)) (node (lf 127005875314855) (lf 14967070875) (lf 3178785) (lf 15301640259)) (node (lf 132504104607919) (lf 130857454854310) (lf 3285391) (lf 131956831289446))) (node (node (lf 5436088337) (lf 1026932878649893058) (lf 9298240007368016167084) (lf 131951596797976)) (node (lf 12819112095) (lf 101553901283135817486237712) (lf 2072701) (lf 13893025846)) (node (lf 1044931881915957384) (lf 139103322218701) (lf 3440961) (lf 126457259802696)) (node (lf 12282282134) (lf 62129454227529) (lf 3187075) (lf 12282282134)))) (node (node (node (lf 1335443) (lf 69823350956079) (lf 132506789388489) (lf 12214919222)) (node (lf 1745049) (lf 647245) (lf 13577312605488510992464) (lf 16644276344)) (node (lf 106113677893785) (lf 122610110881943) (lf 3227907) (lf 126456320278586)) (node (lf 4228243495) (lf 1585320401457348688) (lf 3211601) (lf 17046683727))) (node (node (lf 22541666230281) (lf 9371810785588751483038) (lf 1941739) (lf 15033491552)) (node (lf 18143619768329) (lf 1679437) (lf 1085497268139327664) (lf 126455112319016)) (node (lf 1417385) (lf 136903762026697) (lf 3326223) (lf 136352327729216)) (node (lf 26941055115281) (lf 195720049893444) (lf 3473761) (lf 139652339056726))) (node (node (lf 647215) (lf 565315) (lf 132507057873069) (lf 102264782405656)) (node (lf 10805813403) (lf 647239) (lf 16712007896) (lf 125355869110316)) (node (lf 8486285992611741450374) (lf 68725718605909) (lf 3408169) (lf 16107724912)) (node (lf 106114751733905) (lf 1908841) (lf 3457393) (lf 136355548954736))) (node (node (lf 11879456905) (lf 127008023060679) (lf 1957999) (lf 11275567144)) (node (lf 14966579355) (lf 132506252353741) (lf 208915598639164) (lf 125356540198966)) (node (lf 58827831877675) (lf 139103053652125) (lf 3547567) (lf 139651399532616)) (node (lf 1414164371881811994) (lf 57731139051561) (lf 3416479) (lf 1414164371881811994)))) (node (node (node (lf 872488965) (lf 106115691405495) (lf 136905372803241) (lf 12886007872)) (node (lf 17044108140563) (lf 876611) (lf 13577312605488242360368) (lf 100066832859176)) (node (lf 106113677861009) (lf 118761685827734) (lf 3416479) (lf 139650460008506)) (node (lf 12819243183) (lf 123710025212121) (lf 3391829) (lf 125358553464916))) (node (node (lf 110512261177481) (lf 11806208975238779502624) (lf 68726792478821) (lf 16107044871)) (node (lf 1261025489527685128) (lf 7315628109) (lf 991287) (lf 139649252048936)) (node (lf 1368103) (lf 123709622395033) (lf 3277079) (lf 1597519)) (node (lf 35737416572945) (lf 129757943210180) (lf 3424613) (lf 136354475212896))) (node (node (lf 1695889) (lf 1613893) (lf 139104396091621) (lf 109961363914776)) (node (lf 1302559) (lf 1695943) (lf 2072795) (lf 138550008840236)) (node (lf 1333091880732508168) (lf 123709890978005) (lf 3522857) (lf 17046683715)) (node (lf 7084346957107568115856) (lf 57731273498665) (lf 3252619) (lf 139654620758136))) (node (node (lf 7674638256168252833928) (lf 57729796874309) (lf 110621361574202983892762670) (lf 12886179904)) (node (lf 35736342749209) (lf 132506252353681) (lf 16980476124) (lf 138550679928886)) (node (lf 1053944579064422562) (lf 105785658223678075989245982) (lf 3227975) (lf 14362992726)) (node (lf 35738222026797) (lf 66527500509225) (lf 3539325) (lf 35738222026797)))) (node (node (node (lf 319495) (lf 106115691372719) (lf 8855486620552901755048) (lf 13422878792)) (node (lf 84023517546408279781031942) (lf 1679555) (lf 132507192074417) (lf 13087604776)) (node (lf 159432004911139) (lf 136903762043093) (lf 3547567) (lf 12885549120)) (node (lf 16040452263) (lf 1013431976714764448) (lf 3539285) (lf 138552693194836))) (node (node (lf 1207006482650996740) (lf 1441187618913386528) (lf 68727060930637) (lf 16912449543)) (node (lf 119307817394327) (lf 15906513101) (lf 843863) (lf 11543273516)) (node (lf 56628540153895) (lf 9150562459341049888920) (lf 3473689) (lf 14362001475)) (node (lf 106114751783085) (lf 131407277777063) (lf 3359083) (lf 131956697071716))) (node (node (lf 927837191354318982) (lf 97926681079912863791333380) (lf 132507057627309) (lf 117657945423896)) (node (lf 2080595991) (lf 62128917192781) (lf 2089147) (lf 12214362166)) (node (lf 10920940892388331929608) (lf 121510733455517) (lf 3277119) (lf 116561655005256)) (node (lf 105015642742935) (lf 66527500755017) (lf 3449251) (lf 105015642742935))) (node (node (lf 1237139) (lf 12101532530700077006856) (lf 132507192058031) (lf 1278031)) (node (lf 53328528744465) (lf 186923151433796) (lf 1720444884026638398) (lf 13087752250)) (node (lf 90673421238059478307651596) (lf 140202833862815) (lf 3457353) (lf 15302516836)) (node (lf 1564735) (lf 128108608659625) (lf 10201653272) (lf 1564735))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738356211759) (lf 136904835915945) (lf 11543085063)) (node (lf 1745043) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 15302099044)) (node (lf 123705863954589) (lf 1761367) (lf 140203706269886) (lf 117660227125306)) (node (lf 3288719399) (lf 1843297) (lf 3293515) (lf 16644694136))) (node (node (lf 1630343) (lf 140200551866551) (lf 7449960491) (lf 14362001415)) (node (lf 6715326495144419672198) (lf 1794243) (lf 1085498367919587504) (lf 117659019165736)) (node (lf 15369314467) (lf 119311441666201) (lf 3244303) (lf 125357211287616)) (node (lf 62125695688745) (lf 59930430971973) (lf 3318163) (lf 131955757547606))) (node (node (lf 385041) (lf 106115624206496) (lf 110016382146554406048989228) (lf 92369177608216)) (node (lf 102815008792731) (lf 15906611405) (lf 16712007896) (lf 116559775957036)) (node (lf 127005875298467) (lf 1810525) (lf 3211553) (lf 15302418532)) (node (lf 106114751766673) (lf 127558852591782) (lf 3309935) (lf 136354877866086))) (node (node (lf 5436219409) (lf 1630279) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 14966595743) (lf 101553901350691461298487312) (lf 68726792364093) (lf 116560447045686)) (node (lf 1400875) (lf 123709890863261) (lf 3473729) (lf 131954818023496)) (node (lf 104465886920854) (lf 62129454227497) (lf 3219847) (lf 104465886920854)))) (node (node (node (lf 1597587) (lf 69823350956063) (lf 136904835899593) (lf 12482723847)) (node (lf 1745053) (lf 745549) (lf 13577312605488510992432) (lf 16912711804)) (node (lf 106113677893777) (lf 119311441649815) (lf 3252619) (lf 131953878499386)) (node (lf 7449468967) (lf 1585320401457348640) (lf 3244369) (lf 17047347326))) (node (node (lf 40133852274697) (lf 9371806279240076607646) (lf 1958123) (lf 15301640199)) (node (lf 1261025489527685128) (lf 5436448837) (lf 1040505) (lf 131952670539816)) (node (lf 1876137) (lf 119311307448473) (lf 3358995) (lf 138551351017536)) (node (lf 62125695672361) (lf 1603340847951945796) (lf 3490145) (lf 125359358771296))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 139104127639781) (lf 105563317338136)) (node (lf 14832378013) (lf 778319) (lf 16712007896) (lf 126455380754476)) (node (lf 1384489) (lf 68725987057749) (lf 3424553) (lf 16643981379)) (node (lf 132504104607913) (lf 62129454243941) (lf 3482023) (lf 138554572243056))) (node (node (lf 11879587985) (lf 7896134315035445444742) (lf 62129856929839) (lf 11544002604)) (node (lf 12819095703) (lf 123709085556881) (lf 1711436585126035516) (lf 126456051843126)) (node (lf 58827831861283) (lf 1826911) (lf 3178821) (lf 14227767375)) (node (lf 1414164371814563866) (lf 66528037642313) (lf 3441021) (lf 1414164371814563866)))) (node (node (node (lf 1105927) (lf 106115691405487) (lf 132506789159081) (lf 1597447)) (node (lf 30238247673875) (lf 876635) (lf 13577312604388730732592) (lf 102265856147496)) (node (lf 123708011454617) (lf 122060220711062) (lf 3449251) (lf 12885450816)) (node (lf 16040468655) (lf 123710025179297) (lf 3424597) (lf 126458065109076))) (node (node (lf 110512261243017) (lf 1441187619047702576) (lf 68726792478765) (lf 16107233392)) (node (lf 153933775577096) (lf 7315496973) (lf 1040487) (lf 100067101294636)) (node (lf 25841275035683) (lf 136904298930329) (lf 3375385) (lf 1695939)) (node (lf 62126769446953) (lf 1892455) (lf 3457381) (lf 138553498501216))) (node (node (lf 1433759) (lf 55531042054213) (lf 132507057823949) (lf 10201194520)) (node (lf 2214846491) (lf 1827023) (lf 2072763) (lf 139649520484396)) (node (lf 1333122667527872550) (lf 139103322218715) (lf 3457325) (lf 17047249022)) (node (lf 8855234388183685070992) (lf 66528037642343) (lf 3375481) (lf 139654889193596))) (node (node (lf 1204243) (lf 12101532530700077023300) (lf 132507192090855) (lf 1278019)) (node (lf 53328528793625) (lf 8265082710607389065360) (lf 2089087) (lf 139650191573046)) (node (lf 1417261) (lf 123710025195735) (lf 3342663) (lf 15033172047)) (node (lf 68723839311931) (lf 132506789404901) (lf 3359103) (lf 68723839311931)))) (node (node (node (lf 581639) (lf 106115691372703) (lf 9150634525732254580904) (lf 1105999)) (node (lf 100615985504407) (lf 1794253) (lf 132507057856721) (lf 109962437656616)) (node (lf 1368227) (lf 123709622509769) (lf 3383707) (lf 13893107776)) (node (lf 16040583343) (lf 1013431976714698912) (lf 3359063) (lf 139652204838996))) (node (node (lf 95118293082253) (lf 106115624206496) (lf 68727060930605) (lf 16912539772)) (node (lf 972865490711134344) (lf 14027432077) (lf 843831) (lf 13087637548)) (node (lf 100616656707747) (lf 9150593986187708924056) (lf 3490073) (lf 14362894422)) (node (lf 132503030849709) (lf 128108608413863) (lf 3457387) (lf 136354743648356))) (node (node (lf 1187857) (lf 125907840344261) (lf 139104127590605) (lf 123155503644696)) (node (lf 4228112407) (lf 62128917192777) (lf 1925307) (lf 13087719478)) (node (lf 1333122667527872520) (lf 139103053766813) (lf 3350935) (lf 117661166649416)) (node (lf 104465886920854) (lf 66527500754985) (lf 3473785) (lf 104465886920854))) (node (node (lf 1269907) (lf 114912455614661) (lf 140203907735727) (lf 1695900)) (node (lf 53330676293657) (lf 22817767509) (lf 17114718431) (lf 109963645616186)) (node (lf 11068532865974057410572) (lf 140202699579551) (lf 3490121) (lf 15436734566)) (node (lf 35738356244535) (lf 136905372803303) (lf 1277959) (lf 35738356244535))))) (node (node (node (node (lf 1204359) (lf 35738356211743) (lf 128108608430249) (lf 11543830572)) (node (lf 1286297) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 15436316774)) (node (lf 106113677910169) (lf 1540282755446259734) (lf 3187075) (lf 123157785346106)) (node (lf 4228259887) (lf 53332689952801) (lf 3342667) (lf 16912449615))) (node (node (lf 1122313) (lf 140200551833775) (lf 1630363545496281130) (lf 14362402902)) (node (lf 7895918115861830975622) (lf 1925315) (lf 1085498367919390896) (lf 123156577386536)) (node (lf 1417379) (lf 136903762043033) (lf 3260687) (lf 126456722931776)) (node (lf 62126769446959) (lf 1603340847951945796) (lf 3408225) (lf 136353804124246))) (node (node (lf 647185) (lf 12953452704) (lf 132507057873125) (lf 94568200896536)) (node (lf 120409073885339) (lf 15906480269) (lf 2040040) (lf 117659287601196)) (node (lf 127005875364007) (lf 53332555817045) (lf 3326241) (lf 15436636262)) (node (lf 132504104607917) (lf 1071984270166769830) (lf 3408241) (lf 138553901154406))) (node (node (lf 11879456909) (lf 56630687899719) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 10671579287) (lf 123709085556937) (lf 208915598770268) (lf 117659958689846)) (node (lf 32438747504683) (lf 139103322218653) (lf 3506497) (lf 136352864600136)) (node (lf 1531963) (lf 66527500738633) (lf 3375485) (lf 1531963)))) (node (node (node (lf 1597603) (lf 69823216672815) (lf 136904835899561) (lf 12483354682)) (node (lf 116558702772370) (lf 745551) (lf 111225344864161882050265136) (lf 17046929534)) (node (lf 123705863938193) (lf 122060287959238) (lf 3326211) (lf 136351925076026)) (node (lf 7449600047) (lf 1585320401457250336) (lf 3342673) (lf 117661971955796))) (node (node (lf 40134926082057) (lf 1581121) (lf 1941613) (lf 15301927012)) (node (lf 153933775577110) (lf 6241787981) (lf 991335) (lf 136350717116456)) (node (lf 1876141) (lf 136903762026649) (lf 3391763) (lf 139650862661696)) (node (lf 35737416605713) (lf 15906709733) (lf 3514795) (lf 126458870415456))) (node (node (lf 1302673) (lf 1614019) (lf 130307900350637) (lf 10201096216)) (node (lf 14832345229) (lf 909391) (lf 2089213) (lf 131952938975276)) (node (lf 26940786663433) (lf 68725718556749) (lf 3457321) (lf 16644595832)) (node (lf 132503030800529) (lf 66527500755045) (lf 3506545) (lf 139654083887216))) (node (node (lf 14027071633) (lf 8486430125394151096454) (lf 69826572574823) (lf 12215091254)) (node (lf 14966579351) (lf 132505178579089) (lf 1711436585126035516) (lf 131953610063926)) (node (lf 102816082665643) (lf 69825498701915) (lf 3227973) (lf 14228774996)) (node (lf 12819325083) (lf 66528037642281) (lf 3473789) (lf 12819325083)))) (node (node (node (lf 73735) (lf 106115691405471) (lf 136904835670185) (lf 1105987)) (node (lf 30238650343447) (lf 12175328519692063703106) (lf 132507192107241) (lf 105564391079976)) (node (lf 123708011454609) (lf 123709622509781) (lf 3482023) (lf 13087801408)) (node (lf 11745452199) (lf 123710025113761) (lf 3473749) (lf 131955623329876))) (node (node (lf 900812294652502150) (lf 1441187619047702560) (lf 68727060930661) (lf 16643981319)) (node (lf 10805780631) (lf 14027432133) (lf 1040471) (lf 102266124582956)) (node (lf 30239321546787) (lf 136903761928345) (lf 3408153) (lf 14227767363)) (node (lf 62125695639569) (lf 6912794663) (lf 3506533) (lf 139653010145376))) (node (node (lf 1695903) (lf 55531042086981) (lf 139104396091597) (lf 13892780056)) (node (lf 2214846487) (lf 1958095) (lf 2089195) (lf 102266795671606)) (node (lf 10920940892388331929608) (lf 123709890977949) (lf 3522861) (lf 13422420040)) (node (lf 1499191) (lf 62129454243913) (lf 3408249) (lf 1499191))) (node (node (lf 1812127763) (lf 12101532526851584983048) (lf 140203907735787) (lf 1597596)) (node (lf 53330676293663) (lf 8855378520966094717072) (lf 8523735103) (lf 105565599039546)) (node (lf 11068316686594672508940) (lf 140202833862875) (lf 3408201) (lf 15034081376)) (node (lf 68723570860077) (lf 136904835916005) (lf 3383707) (lf 68723570860077)))) (node (node (node (lf 1122439) (lf 140200686117047) (lf 9150666052578913616040) (lf 1695879)) (node (lf 118209782161559) (lf 1925325) (lf 132507057856689) (lf 11274936360)) (node (lf 1400995) (lf 136904298930391) (lf 3178765) (lf 116561118134336)) (node (lf 1450033) (lf 1013431976446263456) (lf 3277149) (lf 123159664394326))) (node (node (lf 112710479126669) (lf 12953567408) (lf 68726792429645) (lf 17046683655)) (node (lf 1269787) (lf 14832738501) (lf 712759) (lf 109962706092076)) (node (lf 127004935774371) (lf 6241869851) (lf 3522841) (lf 15033172035)) (node (lf 106114751783081) (lf 131407143297191) (lf 3309933) (lf 138553766936676))) (node (node (lf 1140957193) (lf 125908377247941) (lf 130307497500845) (lf 125354526933016)) (node (lf 6375858207) (lf 62127843385361) (lf 1794235) (lf 109963377180726)) (node (lf 11879653543) (lf 139103322218709) (lf 3375425) (lf 123158724870216)) (node (lf 12752183462) (lf 57731273269289) (lf 3506553) (lf 12752183462))) (node (node (lf 10403111059) (lf 119311039013063) (lf 140203773485287) (lf 14228357204)) (node (lf 10625756950164884619280) (lf 22817710148) (lf 17114718399) (lf 12482895930)) (node (lf 15906250925) (lf 8265145767599913156766) (lf 3162443) (lf 16107044943)) (node (lf 35738356244527) (lf 132506789404873) (lf 1278087) (lf 35738356244527))))) (node (node (node (node (lf 1335431) (lf 69823350956087) (lf 136905372803301) (lf 12214255623)) (node (lf 14295474329) (lf 8560262142083443753096) (lf 1974385) (lf 16107405424)) (node (lf 123708011454623) (lf 122610110881991) (lf 3195139) (lf 125356808634426)) (node (lf 4228243499) (lf 53332555735073) (lf 3178833) (lf 16913129596))) (node (node (lf 22541666164741) (lf 140200551833759) (lf 16040960235) (lf 15033171975)) (node (lf 1253401) (lf 1053962173398220994) (lf 1085498367650955440) (lf 125355600674856)) (node (lf 1876131) (lf 136904298930389) (lf 3293455) (lf 131954281152576)) (node (lf 35737416605737) (lf 195720318353509) (lf 3440993) (lf 138552827412566))) (node (node (lf 647199) (lf 1597507) (lf 139104396091627) (lf 100065759117336)) (node (lf 981886983952621714) (lf 663631) (lf 2040024) (lf 123156845821996)) (node (lf 6715398561535624495238) (lf 68725987057755) (lf 3359011) (lf 16107044931)) (node (lf 132503030833297) (lf 130857387475110) (lf 3441009) (lf 139653412798566))) (node (node (lf 14026940557) (lf 98531217821735768159698950) (lf 9298240007367613317292) (lf 139648178307096)) (node (lf 12819095707) (lf 132505178579145) (lf 208915598770236) (lf 123157516910646)) (node (lf 32438613270563) (lf 139103053717709) (lf 3522881) (lf 138551887888456)) (node (lf 1414164371881812010) (lf 66527500738601) (lf 3391869) (lf 1414164371881812010)))) (node (node (node (lf 106663500726406) (lf 96114251522628260181950494) (lf 136905372803273) (lf 12885426183)) (node (lf 1237015) (lf 876623) (lf 13577312605488510795824) (lf 94569274638376)) (node (lf 123708011454621) (lf 122060287959190) (lf 3350935) (lf 138550948364346)) (node (lf 11879702695) (lf 1585320401323032608) (lf 3375445) (lf 123159530176596))) (node (node (lf 110511187435657) (lf 35738356162593) (lf 68727060930667) (lf 15436144742)) (node (lf 153933305790472) (lf 6241755205) (lf 991319) (lf 138549740404776)) (node (lf 125355869667490) (lf 136904298930377) (lf 3211543) (lf 13423370312)) (node (lf 62126769446957) (lf 15906676933) (lf 3391845) (lf 131956428636256))) (node (node (lf 1433745) (lf 1630403) (lf 139104127639725) (lf 13087473688)) (node (lf 990879889489084556) (lf 1712335) (lf 2072811) (lf 136350985551916)) (node (lf 57727649128457) (lf 12839366271999406669900) (lf 3506473) (lf 16913031292)) (node (lf 132504104607889) (lf 57731273498697) (lf 3539313) (lf 138555109113976))) (node (node (lf 14027202705) (lf 1646665) (lf 110621361578709332299202606) (lf 12483526714)) (node (lf 1318945) (lf 132506252353737) (lf 16980484317) (lf 136351656640566)) (node (lf 1053937981860438178) (lf 69825498701911) (lf 3342661) (lf 14362001487)) (node (lf 104466155389082) (lf 62129453998121) (lf 3506557) (lf 104466155389082)))) (node (node (node (lf 188423) (lf 140200686117051) (lf 9150666052579048063144) (lf 1597575)) (node (lf 47832447000599) (lf 1695949) (lf 132507192107185) (lf 11274838056)) (node (lf 1335331) (lf 119311441764553) (lf 3514795) (lf 109964048269376)) (node (lf 12819226791) (lf 1013431976714764496) (lf 3490133) (lf 136353669906516))) (node (node (lf 1155085) (lf 1441187619047604256) (lf 62129722662957) (lf 16644104312)) (node (lf 14563877015) (lf 14832771277) (lf 1040439) (lf 105564659515436)) (node (lf 30239724216359) (lf 8265118743802991411352) (lf 3424537) (lf 14228676692)) (node (lf 62126769446929) (lf 131407277777095) (lf 3539301) (lf 126459138850916))) (node (node (lf 1695919) (lf 55531042021381) (lf 139104396091565) (lf 116558433779736)) (node (lf 4228128799) (lf 1712209) (lf 2089179) (lf 105565330604086)) (node (lf 1333122667058085896) (lf 139103053766869) (lf 3359035) (lf 13893173320)) (node (lf 4228309015) (lf 62129454243881) (lf 3424633) (lf 4228309015))) (node (node (lf 150634838016019) (lf 12101532530700077023240) (lf 140203907735783) (lf 13423050824)) (node (lf 35736342700049) (lf 1744981) (lf 8523604031) (lf 12482797626)) (node (lf 11068532865974057410602) (lf 140202833862871) (lf 3424585) (lf 15301640271)) (node (lf 68723839311917) (lf 128108608659657) (lf 10200743943) (lf 68723839311917)))) (node (node (node (lf 1237127) (lf 140200686117039) (lf 7449976939) (lf 14227767303)) (node (lf 118209782145171) (lf 1794255) (lf 132507057660081) (lf 13892911144)) (node (lf 11476983971) (lf 123709622509721) (lf 3162383) (lf 117660629778496)) (node (lf 35737416622125) (lf 1013430876934635680) (lf 3211615) (lf 125358687682646))) (node (node (lf 112711552966797) (lf 12953567392) (lf 68726792429613) (lf 17046757502)) (node (lf 50031738707987) (lf 15906480325) (lf 2039929) (lf 11543371820)) (node (lf 100617059377319) (lf 1827035) (lf 3195163) (lf 15033983072)) (node (lf 132503030849705) (lf 130857454854342) (lf 3211631) (lf 139653278580836))) (node (node (lf 2214731785) (lf 954875284611965122) (lf 139104127393965) (lf 126454038577176)) (node (lf 10805829783) (lf 101553310987325458780586000) (lf 1144052859522465978) (lf 12214460470)) (node (lf 15637749927) (lf 123709890928797) (lf 3408193) (lf 125357748158536)) (node (lf 12752183446) (lf 66528037642341) (lf 3539321) (lf 12752183446))) (node (node (lf 1253523) (lf 114912455614601) (lf 140203773452463) (lf 14362574934)) (node (lf 10625756967207516225552) (lf 186923151433796) (lf 17114587327) (lf 13893058618)) (node (lf 1062946280693907596) (lf 9371954918371161129118) (lf 3195211) (lf 16107823216)) (node (lf 35738356244511) (lf 132506789404841) (lf 11274616839) (lf 35738356244511))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fea289c43707c614462af850b8a2222820b2c1a703e21d4431e878911621bcc0fd82310aba158428d85130aae14dc0f381e911a602cc0b2807501b2009c014850a90c7133434645158a2a15323fdc1dd0de51fe617087f38096161c2f0851e8fcf05040ee47d98fe61302143c4cd050e16463ee86b0882f046c41642bf801201e43fd81e1032e077a143c4cd12061efc15f82870ea61e2c43284cf0d1a1e2c3a987d9119a218c22f87cd03561b4a15fc4cd07920f9c26287d0850f13343a9878b10ca24243f387d112061efc2c881530262056c01288810ed2105c3fc82bf05060a1c483826906161f1c0f0889f0de51fe626687530f16219448488810ed20bdc26788cd09e20af41418287095e1ea419182690ff1242615c82b709e1105e26687e712061efc2c8815311da13343e881311206052c440876905ee1d4c3c58865099e241c20b845507fa23343fcc7c70ff2023220bc4cf099a105c13483c70906064c0cd823c920f1334482c4af0f511f9e26689030f7e16440a9813111021da431f84c5098e100419083350f8e1fe444f882d0de5164626688810ed2152428885af0b221b4c3f387d1098a103c46b84370f991f9e2a685150bb613022c8c5490a22164426687530f16219422f87e709e1240e26688810ed21d4c3c5886508b6096c1d8840b07ee22e43e847f9826204e43fc86f28fe31fc40ad454b8bb2152a471c7f310f9220626687530f16219444087bf08b6133c47149018fa21f343fa86b091ff056c11b87f18fe2152a47ec2db01f609e411b88df8fe215da440c4cd11021f4446f84c491f70b6c1c74881899a094c1d0888110d61752478c51111e123e604f81e091ef13343eec7530c7e1f7434645818b020a5247ac5d5098123ce1e484c091e316bc1d448ef8cce23b6042868c91d712e43d448e98a9a172c29c45738ae61642473c83f0a91239612983a891c713c43ec868c91bf0f2412988df09e20d0c470c7db0b2a14542d983a891bf094c21688dd8756236e2d985150b2a0bf246cc09d0621235e1e483a691ab094c1f083aa91a703ec05648b780fa22da468c437074d233e12982fc919b1f6427848cb813a077a464c325098d231e197883a918b00b405948c3817a03bc06748c1807a033a45fc13b03b922f625886f2917707c411948b9895a1f1a0b8c195023e05c245bc0e5018d22ce01684c1116602ba45ac4c1015a22ce2ee853b8b5a14ea458c1e103ba023c0fc80ad046222be3f88536915b0fbc16d8276915702740f047e989e2133c3f448a984d20fdc1e148a7835e10ec452c1fb09ce228e4038232914316bc1d3489f87a204e40a9489d82720f740ab489b90c60af44324899880e13122cdc0fb104e139a2acc5f50b351416030815302b60624025851f0a0a15042c380fd005a0b7a107c04b041e14942e08558912f1f84273489581c601ac02c489388ee129c442822106f2140a1b9c373061922460778234837f06fc02c488f888a0ec2444c88f11121a1a447c4c107920fb41e983eb0cd21a1433b84af096219fc3368269102d222626088890cee0f2425584ad095e1a34342867f111b11dc445c269077d222626083c907e20f643348685095612c4346866d110f11dc0a083c0910b073c0e08058910701ac0c980588afb14142be829490c713c4223845510c5220626083e510ff12ac3df487d87e2130243dc5eb0b2717642c9487988da122243bc269062521d632b887381161902438c841092515fe2bf829490df07c4387486d8472157c435c5110b220bf2424c213109121a620a885c90cf103c26147dd81021f72432c4cf10c713441534861847e217e10f822100b1217619a84ca90b712b425786a904d21a8a42cc22703bd215e25684af0cbe09a432c485588f60162429c5150bb5214613483108fe71fcc11c484f887e139a2a9c17b0aa6139a426c5cb0bd9212e007824d049e0a12424c21500b1211e2d985cb0b2903860c880e100b1154e2f685cb0aa521160de80589087124c1d588418b8a20fe2f485ae907b1fcc11b453f8bc614fa410c8210b2120ee20584c8907304a436447378e6e003a195c33506561e5a41bc72f0c321f722d8c5d90b611be637c860d001d20d619a83230f4920ce1fa84c290630c64263482f80960a5429085e30afd20b60ee81e101d60292415c407098520a61fa84c4904f201c11c48258aca16ae2d685aa90470e2c2f3c5e7104317a42d2481f900a17122f9c5f50be520762ec85d690370fe41e04819824e003a40bc1410785205607d823690270d8c1aa82a68ae717a429a45298ae6143e025850f0a512046083811500b1203e192875a8b2f03ec11a45178a2e165a405c0fb101520364038234901708d4404c4e9100f157c402c5e90bcd200e25c875a90030cb426347ff85e20e6a3fec08b0ced1fee00781490ff301e40f047f7801204ba3fac41109891fce2eb87f18bb21582285c0030096141c2f185208a13000c28585088fdf172c2d945678a32159a3f6c55f0fd717a42c847e986a60d8415347e786860bea3f2c5110b220bea3f1c2f1039a129a286c0030a1e14323f0c5e70bd217523efc4d509ae0a9a086c10d020601623eec121001d05861ff814102c11f6e12982f8854b0a9400747d986b60da415347d78fae1edc1e987b88faf0f7c1e687c08fab07c40fd81af0465) (q (ReplayFast.packedGroup 6 0x260601683ef02b5024e1e483ef077e09a43b24077812601da4bfc6c10d9a11544aa497d89a225ee3bc800d001616b20bec4f112f605f4122497b89a213c422f844f0c271c6c00686128a7314e43a287ce92f302042f04977897a1c0a29cc7450e1e14e4368866503f622ec25e87a70ac214dc4bb8321063a1d9c4ab87b292ef07ec45d84bb0f8a157c41f87991066130c3de83fb08021f2c3b38975886e235247ec4010e930c8426145398f3207ec3328749097a12ec3d387c506420c743b387b3005a03ec25b87d312ea23f43e583fb118a14e4296812d12461ef413183e904e923f601681b307de23f24bac253025a1ef24b9c675046d1d260fd8665097a12ec3d387490f8a00b4261883307f60f243de87cb04a606cc47e87b3073212dc1bb87d292e312f43d3496f8a5a14e24b6c0810bd11d4e37f875292d704944b4c0810af5259e092895e92cb04944b1c0810be9258604085ca92bf0204007494d87d225324aec8c50ced256e0678081018d25661fd84c492af03ec4624955801600342bf495391761b1c36680fb036608da4a8c02d07de06cc46a88e702b522ee0d388ba916713c426784d108be1cda456c00d0016178a3a9c4f1099e134422f874f801a002c37c474d801a002c2dc474989861d143e284010ecd1d1625b87e88e8700b4456473f89e2133c268845f0c2b003430a473b8d1618a43384737801a002c2f047338356124a398c4930e5f152c2e34529859214a41254715835e124a36dc66b0d7707c43374699805a08e433ac8af0165193e1fd84c28c5313c4262823f048a133424e81910456187602681d28c371eac1f386a4834b0694217882e8c2f1a9c21a86aa8c2b002c2e5461380161742282c0d70a090afe00282be8bfb0fc4459400f8c66003a2fac6290c2517a631d85f48bc717e42f445e18c6e178a2ecc6090bc1174630885d88b97188439b45c98c4a17422ddc62f0b9516e62fe85c88b5b18b42dd45a38c7e16e22c1c6010b5915fe30285a28af718642c142a78c3a0a9a2adc61b0af5004e009855a849f008c12742478c2a091a135c2d104d509b6168826c84cf18742bf424b8592092c13342a78c2e0a9a006c00d054d002e00582a6801f1d2400746138e7e003a2fac74f001d17a6327800e8bc71d3400745e18db6003a2ecc715001d174639d800e8b971d1400745c98cea003a2ddc743001d16e63a9800e8b5b1a6400745a38d76003a2c1c72f001d15fe399800e8af71cc4007455b8c26003a151c2a3001d093e127800e848f091c00742998532003a126c24d001d15162ad8544852b168c14a404b8b46012a2b8c5d10ae115a62f1857e8007178c001451f8bc2147a2a8c5690aa115562b485548aef17642bb45278bd2149a2bcc5ad0af514ae2e5852a8a8f172c2e4452d8b9615e2212c5f5084904662fa811880ef17d403b44258b721092295c5bb08490a562c182948233151c08c40778a5601da293c52d00ed012e293804a8a3f147c02545238a46012a282c2c70a090afe00582be9137093444d48a783ee229a409c69f102511be166846e85c30b1c170425984920962238c2cd08e10dc6165837084cf006c13342df858e0b7a171c2c705c5026600b809891070b54441489585a6225212fc24d04bd0bd616782f485e70b3c17940a5803e0292051c01f01450526010814889030b5424041478042051a1bfc2d306fd0986126826089070b54241438185a60e021bec2d306f909ae127826a890b0b54242426d849e09b201ac01d0069253e10e82428a4b0ddc1cc45078a4a012a001c507000525361298274929704e40ab494987ce0fb43dc45578bea155a070c06b01c1251e04f81de928b071c0dd8058928702840ef48f791ee13a20edc01f0042076a3f0c7e109c90ade15b82c3094916be2f485af0755170623b84a28a83012c28f85e10a81013e027804d045514962e08524917b12ac45e4941895e12c4372436f8e0a1c441b78702927f1164252493d87fa11dc253493b88ea1124252493986ee0c6c187493785aa0b441e248b9895622e2449c21b043201623efc47707e60f044918021049e0b4444982e90fbd204e34c88130cd124d649a83f107b21aa249ac69b07b61d82499c1c9108910ae28182d5085607740a084809263089411380588177027405d492f85aa0b3c25349278cbe249c32845d78bae17642f584e8925b10fc21d87b892570b6c249492988120ec2493c141115115b62e8856c924b175c2ec85c6924711dc1df49218f8e247e25d86f2923b1ea425e86f29237104426545858b0a0a5248cc0b1115e08e244fc3d1113e245e47383a6922b0f7c21a8913912e130243dc90f10f613a246ec25311b9244642383a4921f0d2c17d490d881e242e19784ca914b07cc452490784a60e92481c4eb11ef21ec17d48cd863a131a450c143105922062738865903e124a09dc13b1059218e0e181b900b1214e2d983a4909b13942d9c84d0b6514f621a84e68a6f176429b45198a3214f240cc1af0fb11486290804a8ff7069c47147e9899a05943cd854d81161a3228dc0e9018d144e20084c2850f214c2a6416590c6133447b86b1050e1cb43a9878b10ca134c388863f0102021440c800f0cce1efc08b812502361b4c0f881a70a361fec28987cd08aa1fa43da80fb02c91fee266828704661cb228dc1f903f6) (ReplayFast.packedGroup 6 0x16842b046158eda1852506c17d141712ac3f44a098352056a503c61308aa1c9a502c2e90735280e22b845f14031dfc006800b001d27fe18d852493fb0bbc1cd49fb895605924fcc3ed036627de07d87d893eb06ac0d986b693e712ac38849f181021be24f7c02901ee02ca456c655099e134445649ed8102178a4f5c6c7025a1eaa1a2c345071527a600b80150161279e16382cd092127960ff80f110790ab615682ab05fd20f61f681b3107a13022d0c81d098114fe28f85070b0e16841708371071914be0fe8236855f009c0ad40c185f60abc17e407580ea0264297853f0181278e12482fc932f0fdc4cb49e181e207fc11a400192a6147c283856b0a6209640008027013202ba4efc1a103fa08ca4eec51f0ad60bec17e82af04b114e62a080fe84af095c001417d82fa1a8435786ad0a72059425b8690870f1a7c1c345398d3e14e4355899d898a101c2788457088e1154268800d025d14e62438669133a144609280810b050e1e006800b0b0505f629c817d0de21e6433287cf0a221f2c1c3872b133e1d9c26284c7080e0fec3de87c513ba21ae07d8253005a02cc4358534933f103c26243878c761e1c2628899098e0f2420783fb0f7a1d9c3e28253005a0ea42db85b50a3215e428b827904ea0bfc13287a7063a1ecc1c380ab011e077c12288b184362212288c6f10e1e19943cc84c5098e0f24288872b036627644588767005a26e42cc88cf0f7a20a43e2899f13bb1ecc18e84b90f4d267e0d980fb133e08e2458c32f08161ecc45887bc8a231e6433285110fa6272610e823e8a23131c262851113921ecc18e89d1896a1e9a4e4c3c913922742458c72b0366276407d82390ac2152c1f188b10262054a4edc32f0a2527660f889d78da2275634589d3824a25b2288c7bd0a221a2a4e8c767005a094c4e7c2db04f215d44e6c83f1309272e08d896c939310044e2c4b30f891446093896c82fb14e40be85109253080411948c1868a0bea288c51113061f2239fc25b1251144638684cf0f06134439b87e90dde13c4459842d08b61b3c3dd85110e5204bc39f8009011914461f182010a2222ea45bc25b07ee0ec239fc6370f0625e408d81dd03c2224c45b88c08a2b12d43d2441792f21a220bec539082e1b8c32b8701098a0f244e28795081e1d64016817d0e7e1b0c0d381f102b614542b1823304021fa24e2c73f090e267239fc76d0e7d26c6122823f0436218a4d3c6b311a21ba24c4c30b03c125fe098808f03c5254e00b8015015d18a64d38310882f14e44a9841702fa18a2478c8f104e91dd641f857482fb13140be84f1133a1274223845509a20eb4122812f0e36003220bc989138a1dd426283c9098e13c420b84cf09a21fa410089b1065e27244e581a712fe115c4b3845f0efe002c04649cb846615842a5815b02a600b409886770c32020441649c983e2271e4bf8457135926c619b840f080226c24d7c7eb0fb51dd6263831d098a13c426684cf09a20eb43ba86ff0e1611543a74775845a26bc22b845512fe04bc0d381f10236003445880fb0ee9271637684f1088e115426889b692a714e44a98629090e05f44ce49b98aa214644e1499d898a13c426784d1075a118c09782c50012046c04681e1116e033a314c6d702fa18a24a9c98912a61b544ce8417898a18343a9841709e1267626284c7063a0c8438286fb136a07e40ee875309e20eb408d812e92a726244dc899d12a5270e0ac813103c2023c05749c1896a1e824a9c4f10366131c26283ad0792254c2b0854b02a604c44dfc1dd03c203ac4bec0790149254e3f48201099e13c421681b3090e254c45d832f137a00b40ad8549107e2354364845f12f926f635e896b92d619da4ddc0fb0d0126760d984870fd2080426384c5063a0c841e489530ac214dc2a5815b02a600b4098899d0eb9254e11b895301f625964b28680937326e437284b50fd126e6278842d099e13443f48201136e117c22d86b30dd222ec259855f0dd620fc47e88d50db926de370800d001617624dac1b301f6267c11b49b3896a1e8a4d7c7270f9a08044d7876311fa26c625987c0935f1ebc07d88c50a7615944a989ad92ce1a1a4d5c1e1032e26a608d81489083210424549a781420dfc18649a5824e17444d0c09f1341268e04085d091e323c42ba49a183be07840cb8148933f158429b8956933b078404788d2933712d43724999877e0f0c0cc8482932f09a445483bf0332265608d8146931b151c4c64843835610dc16d8842931f064c240498d88d2122a4c4c9891319105e1d6812f0012105a4c6c659098a263433083fb13252636263898f0cb60cbc3288659131a197441489938972197a4c8c2d707352636129898d11b7236c46a498f898a0f242638383066e103c200840b0cc2197c32e898f131a0e9c41f85c5091611b40b24989898a264433083fb131126464c784c50792131c1908651063a196c16d89910cba20a44c4c65f02ca13cc4c44991931a124c42088d4931f06ac0d9817d0c89263621684f0931712d432c49898966199a3a2c2530e7616d41d4473b84a6145c17e45398a721d1439d87ce930f15dc2e3483b864220ea4c2c3e911c91cee39584b70fa618ec3c381d5048a08fc42f82210386019439d80cf0102135c06349838f0613c4223845509a21cda459c783116503e601480f90165))) (q (ReplayFast.packedGroup 6 0x10e421d8435085e0d2c1a484c10baa1fac4f185df0a3208b42ed8547095612b417e81bb0ad204642df80d500c2010c0da8471092103564f185690a8604640d1802701fe035405741bb941a1dda0d1c9e30ad215f408c85430ad603fc0d18258812313042ea880509ce13940fa834b012203cc08bc4c10baa1fac25588cf022d03ce25580f302d5068e2fe80d5118905ae25884ad117a1ba437686e70fbe1baa08bc14d01e7272412286d3038a1f32048c22d01e613042ed85470a1a175440284e5069a0d241a587eb0bbe14644f180910ad215f445884230a8615ac07f80d50bfa02bc01389fa81e70a4426085db0a8e175440284e5069a0d241a5822d0122108c0f5819d0489000626085d5100a05d408b81bb000213a40f981f50ce21adc0968723086210f435b87270e3213042ea87eb02d612ac39680f303461c82000c175022e13042ea87eb0bbe14642a885d30aae138c1a58349069a000421f843308421c6438985458c1e1514308c0291411183e08c80d701a7034c0f445458b0a151407f81198166231408c4421898217543f585df0a32159c4a989df13c205f431c86790133049c040855a800305d408b8001143e13042e9841f0bbe14642ea87eb0bba15e40dd84e30ace277c2108098883f12ac3c440998982177c2b389e113be254c1a683490baa1fac28c8638800305d41a581170376000439386710e42068c35b400189c606ec26085dd0af217543f585df0a32159c2e9895313be278404c834d06920d2c27186bf000214c204cc4c10ba617543f584e30bbe159c4a989df13c2107c1a68349037617742bc85190842026229cc5fb0ce620ba04cc4c10baa1fac2ef85190c721df404c812d02f9026626080990ba9142623b818a81331fac17e82530eaa12bc17780990edd10861a6834b09c60a3c000c4210862155c000441f869a0d241a58773143210c44f541bb8d7210ec35b8435083d045e26085d5100a05d427384e503e607d41a586b70ce21c8408b8727143e068e308871b098217742bc81a303760b5c1778717005a09e4129841f825a1c8a0ddc39b127606ec20f41a3898217742bc84bf03460e6c1cc82d705de0ce438b802d0bfa09dc04782630625068e1ba83790c2600fc4ad41178982175440284e703e613941a6834906961c84338860f0e261c642ed85470122108c04085d1022e14240d185390956035439685fd095e1c5c4ff871e9457069c514c0fb0471289e0a183c0944b12c436a4a238cba04b43224a218956199a460c4ab0f99167e25587b48b1313041b8c7e50ba903ce26085dd0b5617543f585df0a32230425780f90fb615a42c4859f05c20e3c1c480f306e1287e255872c943b18c43a3882e9433189c39e882e92a706c40f3c0f7047100064f78953095e12c425681e705fa07fc28f80010a52161c01682e304ed025607980950161285e25886e28233009c4f181188adf258c34040918982175440284e50692176c2a3850d0fd6278c4f2856f012127961a6843909c9108e0da8061092507ae26085db0a8e14342ef851912a6174c2ab848b13ca108c06b80d303d52836096852b824e11ae2bf80810cd5092616382cb071105ae12482f8829b12c44a088bd0dce27fc36e40918982177c28c80b3004e23142ea87eb012204662be8a0c812313042ef8519016600a445a88c513d2176c2a385d30aae02440b5852b08d6285c28f858705be124c0a68118942f036c06c81ea812313042ef8519016600a401388b5118a27a42ed85470baa1fac0484a0d8ad627ea4eec2af04b115be21a88b08a1b0b1c1668488812302440d189dd142e14342b789fb84b20bf2284c4c10bb6151c2ef85510baa0abc249848b00c2279406a80d30bfa0b7c2c585270a11279607f85390a8611ac2b448b18982142e28585d48123124c24582df0b1616242c385090ad20244235851e817f1ae43b587350c3e07cc0d984c113ca1f642ef85d50bb603dc2b38551100a151c4ef84e70a4210e421780bf0ad11ae60f981b3098227943ec85df0baa176c07b85670a321fac402854713be139c2748439085e0d244f3863992a6278c41745318d7e180c35c882e82fb1ddc3a0862b105d05d60be80730d4227ec357407382fa283450c817d141a01cc0ba452f848a22c411f42b3826a0abc2844135826a054a0bac4ab0e561f4c25889c90de102661bb839a80e705f450680730cca0264260416782ce05dc0ba82b30071107e1bc837500b200ec4ad40998bbe146431d8787095612bc25884ad0fa61e9c37887c508ee026446280fb0f66062e1bb87ff1262140a04cc7d308ee1e9c3b383fd111501ce25586650e1e1f2c3e984c10bbe14644f781b313ca176c2a385510f0a18e425787a700e61ecc1bb839b07320b5c18d849109261d9c20f802d03160562039c6390f0a12c437884c10bbe12b43e284af0a3227bc0d989e50ace03ec29788d3107a141c04781f90a62078c04c814300e617a250cc3db0f8a0fb43e583f10ece0f2450c892304d2286e25787a68a5f03ec297497f92fe056250cc4ab0fa5285e04888b4942b12c4378428b843a0772099c21d03bd02fe149828b036626040a9815b004e00a40c5849105be162c2c3851f03fa04cc11b8509015202fc293418b8316012c2e184ad08e11fce3f982de94271e1c006800b0bd12846255879a941f) (q (ReplayFast.packedGroup 6 0x21562db85511301214619784c690171bfc27884d1099e0d843a747f1899e1d3a3f2c9f10cdd1be604186f88fbf0c9c2634735875a1c4a1b3c7130ea6113c1b3471389e2133c1b3c6ff06ae0d9a35cc45111360ec2326c6ff09a2133c225874f06c213c22d4c52d0b51187e0d9898088971bfc225845b0e9d186e3f8823886cf0d9c3a7454583e61512307c415099118162a385628bfb201c27345f986320c320e6c25307d224443ed4195832a047c0b741bf839a06fa2fbc4c307f6103c13645d39356077a2dfc0df014516f6174839e85db06ac21b889e838f071c176893e8b3b209c276457d80ca256a2b9c09708dd15ae273881f091515a625c87028a8b07dc069c0d30d69150e25d86d48a7f04944b045278a0e10fc292c7ef0bda139a025c435009514361a584e90bd614262c987da8a0f10fc1d3414787860efc0cc814689c70c74261446f85fa15cc057444392ca1b1a212c31d0a49108e21d81ab110110863d688cd0f410dce1fa82bf01190d3e04f8850868f0b1c16489e7130e09da19ec52d0b29068e1a581a285f710d41f1802d04a60d2c16d84e504f215dc2f542b1824a268a157c4350527094c12dc85309cd06ee1a5880a834707cc07d81b3104e13a2025c1f30366166a000c00107920fc41ed83ed00961c2438586fb13e6248c134809082d712ac25788b9117a18fc3c587690f520bbc18d88a904d2050c1df8373050211cc126825b0015053625787a2809700041f683db07e20f2402587950f261d64255879b124612bc134878c809705d4000804b07da0f6c1f883e7079205ac0f581bb029a068a148c0810b45068e25584af034505364e4814c837706ec4e4829084f709ec250429189622504375888d0db907ae0e2824483770d2c43d81f503d505ae0dd86cd03ea062c255816b13921f320ddc77f0c6626c40dac4b10dd905e61a580bf89ca17ac2c982f8809700041f683db07e20f2402586510cbe02fc33040d583f2140a05fca2110ae248a025c17500020f9c05f80d511ee0f241f383f107b60fb4025834b06920d340bc842d095612bc0d180f3036a06ec49a41eb89561b4a0dac4770782128425182f1031e07420bcc3e707e202fc27385f10bd6159c2aa881d111212ac25784b1034605e438b8721036a1c7a0bcc95313c205e20d1c7b50ed21ea4177831b073d05e64ef83db07e20f240d181a7117607e40bc89350f5a06ee3d081b586ee27f20bcc4771246140c26b81b506ee0de439c876f0c46256c417803702d205e20dac75d04d21e720d1c6050d821b1c36586c50a121aca025c0bf0e4e1b343dc88f70c660d241a68687009610b40d1404b89561df431884e70bca17c42b3895313be27840258a1d0b8605a4237842483470ec409380810499062e1a5887a82cf17ac2c9890e822f069c2cd40f38f3a1d7444687ac81ab0f9c1f883db07da02fc06a84e909ce0d2c21680f3025a045c43f41198d0a02042dd411787921d7c3db861b05de11dc25040f3825a1ee206ac3e707e20f6c1f680bf0be217ac2f785670b2616ac25584af096204b439187770f721de4316862b0f6e1efc3cf86e912a6277c4f084770a3e161c06a818b0c35035607d834b071e0be415582e0817f07cc0fa8723025a1ada000c00102ea02fc06a80f30d6a183437f84c10baa2014273843b02310356000870102ea192426085d5100a02fc274834d0692139c2ef85670dea254c3f585510dfa1bdc30580d50d6a069c219843f0fb208cc2be80f10ad620bc0c48159005a277417e40bf800205d405f87010dfe183407986b5022e0466385852f1449045e26085db0a8e1754402843b03561394249834b05ae1c141cd89f313920ddc4bb86d481ff1c1c45486fa81e71bfc30689b1144902fe00081750dea07dc00080bf0cdd035600080d3815219ba05fc0010d6a02a609289f081330d2c3f24091895e1c0a021c23f048a070c42f400182ea000402186550bf2026404886610a5e0182048c6550bf2244c21d8090813319542fc81f5012319144d880618962191a021c6570c9607cc26085d5100a13a41a683490696139c2ef85510ace174c2ab80430cc2018404886530c9a196c4ef85f7105e016c0d882390466017c0fc820102b2199c098809903f6191a04cc6550bf2078c25786590316028442a409183fe034c11a4061886210cc51140438c9607cc48a80038876288a000c1750002000c02187950c421db42978a16808701843b686210876010a030c4c10eda18842ea880509ce07d4021c6c31362285a001c00102ea1c74021871d03e61e5426085df0ace278430f876b12a6277c28f851d0baa201427384e9056214842a885550e6a01840488433034e20bc11c833d055e02640b380028133149c054815a81231c7426085df0ace278430f876b12a6277c02585bd0562110c14984ab0c3e1dac26085df0ace254c4f089df0a0e16742ee85ab0a320d3c3b5861f01f602cc01684af0a7d018630f876b05621cd4218882f068e1e3c310876d095612bc25884ad0f361e3437185090f25010e0d981f3098227e42ef80bf0ace24a2000c1750002024402184c10baa1fac17d8061012208b4271834b06920d34079843301aa19e404c877681ab13042ea87eb13c6177c28c85510ba6155c2a24061898217543f582fb012210fc1a58116808713042ea87eb05f6) (ReplayFast.packedGroup 6 0x17da39fc3cf120d1c0e229873e8a5307cc4ec401b803614a2239c3fd08e51146228870292c3022c4b049ed810a27b24aac44f14051d3e36089548dff1bfc3a747378f061cda136c02304d91c36054870c823f047c0a44745879e1d12524c55102a525be4b780b0948f22bc056400b8f16003400585a2948b113c27840ab81560782521c1411485214610881dc837b06f4428889294870fe41e1499986861f6a416c021105914761df8999053a109c28e426b804609aa4a1c89312860162520c36909e106f611e823f037a1bea09dc009027528fe04f8312947b078407581dc85e7128c25382b900da0bca51dc1210102099a51cc245047a087c37d4a378106178a51ac907146716cc2764021803e00840f04a31827e08940ee4a2f82820782072c43b09cd01f603e80e4945b020409085c8944711a4247453f8cfa14fc3614a218b5a02043414a1f8cda020409085d8943b27b43204a1983ee213a310c67d0c42020409d896094131c740d786c293ff10d442689f88a4b10d429289f893fb17440408670920710fc48149fb810217624fcc43513e70f2c1d349f1810219fa4f0c5cb010219f24d1c9a308761aca4eec71d1357022c33849a38dce1bc4371899d8696261e0b384e492ef022c33640e581ca02924abc14303c1048e091824f07851d3633d874c927f1e0c22a84470e6d08ae02a8057045524d616882d3062510c621884e6925302a4260870c8e070fcc1d846fb821624a2239c473111503fe054870d095a12bc25884ab0e121c0c36a871101fe1c2c23b83c901521c3444583c10df605041f8869281ff02a438683ed01fe050434940ff81521c341f583df01fd24a608080589107087411f823d11ae220a48bc3f31245237621984e691b703ec11c855f100a150e1a584e8815302a4349866f024227c219ec1c9037a072c42f823f112a140c26a889b0901034e07782448153034c36a84bd0e06150c38488cd0e0a23f437d84c706321c0426285430e120cf4054870f07f60fd438582fb0e0d2286129846e90c30fec49147e586ee0c321c5c34b0715193618c864c8eeb0c64261454381a6150a3a9c40110b90e961d2877504e5183620684c88897100c264433d8c920cf44648702867b1d4c069c4c5098e034c1fd87090896131406983fb0e122264383840f0df61fd434984c7079200b43068705119a0c9c381870104ca094c13a833d05f9183606988990e0e13141fd8709081e1bec1e484c701521c3c25c870306321c04129834b11c1112e225864886cf166417e40d3898a131c06986fb08020c8443040d38e162374262826f0fca1c1c20c80d306ce183438086f984a6236a306c60d1062020c45086f88fcb049c3f240d38152034c38748dd898a105437d888d0e0e02a438784350792245c46e87008e771cec2da4917900220c430686f9010604ea433c32910cd244e10e88850932244628180ed10b1235e06f81de8e27042c08088930e25223620684c490cb21942764845882a2082411c42f09cd06960d284e690430ca426447f1904613a2069c43b01a502ae04780aa89ef0d2c0dd84e90bde16ac27b838a82f310d412981788c1f0c8430745e787aa099413b438989ca179c1c4473583ee08ca389c86304791936188830d01da173603c80a28a3b097c1d840398a3e147401c448586160f0a1b7c82105f10d9e042866e81530dbc32480a90dea0d9c38584c50fea0f24203840f0d2619bc38386fb005a12143f886b5085a069c42b448586ce1c2c22b87348327101c1d882b5095212840c984848ad3103c3a4436f86ce1c2c2b489590e110d9e1b3869301521bd41b781af0b4f04a435a436f911a1bec1b3869311361c241ea864d0e0a0b6c05486f5098a103438385a70c9203ec38984910b8a173441f85ab071a1fa4279836f10621c0442289068e270d9c349889b0e261c222d3c3670d26169c44dc403098922361b3869310ff1054262487b85b60fbc248448b886e122a289c3290a250d9e1b383c909890d9e1b38845885a1cd63f8866e86cf131439a83670df51cd605486f50366102c20087070e120e9c2d885c709161c4e23687e886cf02a437a81b30c9a1c1416d84930b9e171428c8551107e0d9c38383f50b4e255c32445a78e1215a6263844b864a15a21b3c8d50e02187c4008648815313141e4844b0c92169c38580a906ce1c4c35a842d0e6a1c1c42287090806100434986fb035621e60168857922e056a054c4c50c9a02a422588570df61004430c5690e11215e13788568b4f02a4326844b098a103c2d38857866e131a3a9c4bd0da9169e37f8713088e1154268874e8897169c383844b0cdd169e26383350df602a4262864d0e0a211438483fb0e160b6c42b85950b261fbc2d388d7086e1ad43a98343099a0dbc1c44857898e0cb43808335119e1bea422c569015313141e4864d0e0a1bfc30680a90d261034208841508061c1c38586fb0e1220c416d870104a619bc42887f1085a0e942d885c710f21c44430885f10891fc637f87f109e1211608088450479214608581c9048902a6263832106321bec380814b098a0f2432687050dfe19bc225870704a602a442886b5133a210c385444b90a213c4268844a90a31bfc3f8c35b06d21fc2405c02d08dd1936262880b085a0f243ef87010c9a1c1c46e88510df5211e1d2884705f1)))) (q (q (ReplayFast.packedGroup 6 0x1f12449c6e309761e4a3bfc4d5142517663bf85d8910b19fc438c4b90d09200e401876090c71ba425e879e90bf217c34d83cf0d51217e1f483d10ec121263e084b90f45204635484b90d451e2e3d684b90f391dfe25d877e8bb3176437547878d8a12e4365477f89721b92028c05112651dee0288a388a8301442a0477980a2250a0dec05103791c4e0288712867b014419e477180a2244a37dc0510df51db602889b08087014402146b980a21ae20dfc051037d14be028852e8eaf0144431400d80a2003238dc0511125038602880e08dff014449846e180a2217a360c05112891a7e02888848cf70144408465580a2212202cc05100b10436028810c8c0b19b425d86848b9b269436b45278806100434d4485890a0782248c437076b0f8c1d3435391660b561b08353099e1cda169c40709c50b46473861e859f239c1d442a18f861e943b288a90f750a7e3e184110f81015e02b8236852f03ec40c40518cf628ec028869e82ab06bc0aa415d887213b2028c05102b9099e0d98232845310ec0fb84e68423283c11941d987da13020e8c0810e99055621d856a80ab10044d4405183b201443708055097a1dc42e6893480a3084426384c502960a7c1508297014e1d34028848705a20b5404082670236049c41683c706421062084c253086a02fa055c0ef02e9015e302849080a31dfc0ae82d5059e02ac25084110d3e1bfc3bc84a507f61dec2078757033a0f2416882d300a2195401680570ee217e43b68253075216dc2da85510af205541da827480af1dfc16780ab05aa057425083fb09721dea028c15d0efe0b5416780ab09420fec3bd80510f0e133451a40518efe057416a82cf015612841fd877b10e21bfc3bc877f05aa0b3c05580510e36128425281c50d820f24084852680a30574055877f059e0b5402884110941014611680ab0efe0a7c02b805105420b3c14b82d5094a0744114874c8f0707dc29346ff81561dfc16782d502ba101c2504229810208a215fc0ef073508ae1a585d68453049413342118caa076614f82a1052e280a084c29f05420a5c0fa874d0dfe0424108823e815702ac0aec78305a20b4c16a84ab095a12c4257878b0ef61b843b88503126a07641e340ab8efe02ac44c877881570574216877f05420a5c1d082bf08ca131424e83fb081e1dec3ab84cd0456134c26383a102960b4402b805505a604bc08d81dd03c208a405b82450caa25f4077802d0bf202ac3b68535107e1cfa115c3fb0ef608ac360892f034e08f438d422b899a134c115492f913e1b8215fc15d057e1dfa426c84d0e7d0afe49782bf0ef524be16882d507f60efa15fc14b076621c409282bf04cd05760ae869e82bf06b4417415d8efe24dc0af815d125d24de3bf89370ef61fd44fd493787fe24da51ac4b30f15280e042874c93f712b43c1487189761b82410c3e105b621c23bac775104209aa4f9c32f063a09aa4ecc8d507c216c42e382db0911269e0fb834b0b39201e0fb8735100e213a4d2c4bd0e3d252635589490f91243e0428660920712b425987d090ef036c05644c3898627ca420c34b09c91fb625d86ec8fc30d2c10a45d9897a1e822d7c4350dd1154e25e86a28a731fb448744df8b5e152217fc02d02b223a405742f38f761f2421a87ce84271a940d987ae83db121c0db83e10d4d06de0db83e307de1d7a0dbc7b907d21d8a08ec325066a09aa066c7e1098103261f685b1074d013e26f86090dc202042ec8457023a013c06481b70dce136c26e80cd136e07b40f780cf007a21220f6c1ed047d06de02086ed07060bdc26981b681931bec064821303dd013e04085d9024e1ba450f869100821bb41f184570d6610dc0d580850daa013c080810f01461b9c17982c10de61bc4268816f06fe1b7417f86eb134e130e236884085ff21dc4cd404f80821bb40408a1f0d22115c35985d9024e1ba4122823f0322074c02782f389e61b5416081650de10b060fa83e30a4d05be12985388083182437080410202043c37d810b110a0bcc42f819703361bcc16086ef02de12cc375417f807e05fa179c0410dc21824080888504790b063708609120622f211dc4a70572128a0b7c3fb078a129c179827d0985039e13683128083115c02081cf0489032e22a89b681870d2c17f40418196182437080e70daa2124061823b019e07bc0e08041053a04740b740e7848a1b8430489030d66032c0ce8885047e039c067803700820b041628a410de207d42a986e913b226922a9c43f0aa5276620383b0934b22f437740c39092030c442823a920728e42a0810111091506122823f039e217a1acc43f1469085640284e4819b0d541b189b68197033435980cb0686022c04085d906b21bc437186090dc2091411f8885042a1b540fa812712061ba21acc35b06d21502066c3590199115e04081250bb10d661618449136e0d5437383590dc6115c378842d0686261a066c1c5019a05fc08e89fa8a83133c4db44df81161b8a152c7bf040e1ba2151c2a50546137a07ec54101f917a604081210bd1268e25e86f0920f0fa40ad484389761bc20c9c4530325119e09589a488c3136426a84d70dfd1036230829d08cd06de4d186f0834b06dc0d24373881a0dca29cc3ef10850fe633c853880e7052c039409387da024a091c3f9024504ee003813a91af089c46b45f78046) (q (ReplayFast.packedGroup 6 0x29bc34283bb864a0eec26444c393da096c093865c8797296c4c5866311fa19420cfc1b314f5057e0cf815e826b06ac09a4029858e00a2064c1ab159d005621a80c880230054008415f83ee057a014c015005103b61e584c280bb0c64076401180ba00421ddc325077500060a580008b1b27cc2fb42df8cc60fb43214019802a00642ff81b307da0562050c01f01420162114c1f7041706bc451822884131f0c3c0863503660804104820b0e1a2ad40fb8229087613742f885ed0ace151c4a9850f0b1a2bbc16f82a909b61cda16fc3ef05be123c23480930a292bbe2f585930be2154421182ad02b500be00a802e84af095c335496992d219da544ca890cbd2b7e21684a088b72b7c5778365099e13c4268845b03a2003425985ba95df12cc34249fb83a227ea576c9cd0a91291626784d10e99233e05388cf0dd21edc4668a351441233e0db88cf0dda2bb426980a903e219b43598365148a13c4268845f136d05b6269816c95db06cc01680a709c20bdc336836509a605d4077861a919f00b40db80a7119a26fc0988157119e15221b3c1a713720d9a575c1b3032a08ca56fcadf10650a7654d831d1065064e14e819295d312d43b74ae7825a1aca572c1a70aa2056a571c4bb0dd106564e18560823f07740f784db023e0652167c3e304a60b3c30f496d92da1a2a4e1c5370a96270a4edc4f305ee2b844ed87b90ec606dc12988530c2d25464ed8ac112a226f2570c833118e2b7e4f9851c855b005415680288fe700b40ac4029805200b43f94ad195a2198256ec127023100ae07b802b1231201e0d98119024e049408d87b70d9607740fc8806959f0f5c567415583ee055216ac2d50f912b6e0f0807914f1296645f8a58855f0f8456282ae8c2f26b436641ed8d361aac353861703da0a4a540ca810cc50b5616a898295b301fc566425b84a610d41f0825a9433286421f85eb0b621cfa56bc1af09152b564ed857a90a7286421f885295a702143414ad1810a1a1a1a4c34909d12b3e21b84c2952304ac5484acd959a04a4090857e959b1a3c092858291ef0d2447b4acb917e15ba564c1df03ba01e408d85f4958f14dc46944578d66115c33642a38102049415149cb93961a2a562c1f701952b0e090846a95831b2455fc12514412af620386e8956719040fb8ab29577027c1874ab9917e105a55bc02d07e2056a55ac689156a1b3a05fc253017d2ad609289789567191409289ec9563134c05449638242258a523ca47046d2abe090856e955b04840074aab810220b2410c69b10421a9a065c0d90a2100e637684d1099e032c01c4a1f943e1a42288c6690a221a3a554c08100250366090812908d500e633680d909e100460088038916722cc2678a5494ef069c4834825904a08d2306c65b13da0204306812702360494330865d105a19144fa8a77086e0f8c32884c311fa197a553c12113d92a9647c808c91571904306c8ad06d20d5e22a84f0862304842f1415f91ba057a013c02701650986071837e81db22ac30785f906221834076837f05360d5c13083009547021433548ab9156132238ac3e1086e0b6c38a4aa18cee183c33f4821886e06bc4108974953f1b440f986b4953b04942dd4257824a16e209ac3e3086e04d412b83aa953709ac54b45e1824e178254cc0850cd91ae620386b8952f0fd40a34a95834e1cd20a3c14702360f0a549c6c904a61af2548c1270b0505b610382010da9047e0b6811e919f1fac4674a8f89721c7a546c4b50d8929fe04e895714fd13e623484f886db0f44283434586da0d12545c1210b952a260428684950f0214338432d810a1a0207ec0850cf9017e344832d0cf900be02f80fc803b00740174a8580fe16e2541c25f08a12a06042868894ff01fc2f0451d87ea147253ec3c90a3a07b253dc567046513de07d84f694f304842f04a77824e049432e816f0c8929d63cd8a73896a1e3251ac009146929c625a875a94df1a3425a867e94db168c25a85c894d714543e845d78bae13022a9c00d0aa529a626a84d7001921661bd85028137026c42c41118222041402c4a678ee2090a532c45f1159298e3e984b70de126ce4d987cc94c327143e94a5f88a6111439b4a5d94aa1a22226c45d089a1cda2a9c1d10bc506fe2a9869082c306fc0b044a3894201bc25149c182860f0a4c9c9930cb1266e01086ff03ba077c0a2809b00b100be017805890f706cc43d4921924212cc25b86ea923b247425b899a91b3199c25b86469157100c20a826c877722ac1dd88d89317262c33348eb91d612cc4e04a5b8cce12cc32f4a59928e178252bc3ff08ee0f1206cc35b06d226da03ac0d900e929561ad83690e6d29465288a53895a12bc3d04a518f4a293e25c87c2949b074400742b985d60ae415a8059076202841dc81e29497074400685c89477074400685f4854f0fc41f3875e84bb097415381d1001a093251cc26908ee0ff41df4a07940e1e4a49dc93b0e6d28d60a1882c945311dc1fe84a0941f0fb407987ae940f1e343ca8a0384d2245a4a2c1b3128927ee006857a93631c9c2238a06934b0fc41f68762928b0fb43ec49438f7e05ac3e64937843a272411e806b004207740c787788e271c4c3b6478b8f161d7418e880291d723ac3e3493589761b9a499c1af145124c625c878c8f170c84197878a925f11dc1e049139086) (ReplayFast.packedGroup 6 0xb424384b3096e1fbc07d803912b21edc42f8195100f049408c4629896625643b0419592b218a40ca47ef92b21eb23c1c23709e60ed211bc15500ea1e0c3f7808b046e19da3f7c1b70e861fbc3dc87af10d61e523f7c02d004a06cc3c780fb11fd1e0e466829e8e871d6401287628ceb0d9c350425d899e134412e430189761f0214fc155053e0c0211bc08b005a26ec4b981b30d0d06560ca82368c53069c3654301814e18a419b84f30602193c475462989e60ed418045f9897a1d6a2fbc26d0c9901d603a8116886704b4367411f888210cc2c24117822e047c28ac68901021782057c5190aa225fc057411f822e0bfc08f81170f76045c3e787650a2a16a440385f70f85145608b85148bef286455a411f822e1ab408b87650f76047c2d4c7970acb022c34444858a3e161c171407d80fa077a08fc3e90f9e094c4298ab4822f047c08b856509e6298c4e283f50992272c242456593a2047e08f84c68a7f17e419f8628823f14fc08f455d89761eb229fc319053d13de045866a840f00b44e1411f822e223408f811702aa081c27b87590f1e1a8401680fb025a1b0c33a8a9489ef13d429f81ba89eb1a0404081270be9081e0fc820709ea1d643c786a10dc600b40ef80fb025a023c36181f7034e246227ac20709ea1b9c09684f703ee1aca27ac1f909ea14fe0fb8a0c89eb13dc564411f822e223444c811f004a1aac25989db0f81115e25b86ec823f13cc2598ae10f2501f603e811e88ab06cc3a188df10290a7e25a829e8897022c201c08304ad0e361c685a904ed0f6604185b8879712dc3734367811619a208bc11706ce12dc4bb43bb81161a121b3c3671062045a1b3c4b3022e05540538083011626fc2dc81430d090b460458680853f022c33f4117822e0a7c0aa84b305a2226c3c942d189660b4444d87c485a312cc0a58ac509ee226c3d64117853e055416887990f221a843c781170a7d0b4625b815505a21ef435786f10ece00b412983e90d16274c1b386d085a3055416886a70d361a94562850c85a30b443d584f703ee2b02168c3bb12d6094c16882fc87770eec35e81170eb90eee12983e910a61b1c1a587db05a316543f78984822f07dc21f8116853f0b443fa82d109660c0418e84c908961e4c012829e85a3055427982d1076b256446688ea85a312cc16887950d561f044ed87ca85a300943ac87990f221a8421a82d107690c062798a75004a26ca12ec25d06010d4e22a88ac82ab0d4c044815501fa0d4e0aa8874868b0f641e6875e82ab13cc25984b702aa27cc3314155896e12d4259802509e605541a2895914b6232447543458cc21e8c1dd87c082ab23643778921123a1bb4192864e804b12ac0aa802485ff12dc377416d82da1ab2012c025096e287a0aac155004a0b3e356816d0d11082618d826c82db020453c4155804a13cc25984b502da0554104808101962a4415088fd059e100c0a0844b1312205a167c8210d490a86354828582420462104c685113619a2100c89b11d505b64668155898a1a8c20188ea80eb08045584025895601d41e581b3029613cc10484b71242247437786e702aa26d440a86dd0abe15842008997064209a441f854b0dd20f8c1d483e304a20a14012815a82ab055403a816c841301d41e5814b02aa121c27984b3096e248448e86ef09c610041fa88cf0db901d60d98155079601d425984b509561f0c16782ff0f6226d440a855f107e1a2445986cf0922082415042ff859e01d4255863709661f0c25a83cb0366055427080a705ee134c17f836500e603bc0868237028a157c2b0883f0a6e0d4c3678491118a0a8217fc4ab00ea1a22167c4ab02aa0804269870c854b09a41e34229805a056a104c14312f101d60ea83cb0366055427984bf096612d4269870d0402082411488cd11fa0a943ae80fb102a15742b285570b560d144de81f103d201d452342a582aa08a446684bf0796134c386820105fe26d40f88442845313cc1e58155096612fc269870d040217dc104c1b311d623343d689b5102a1d842af883b107e1edc24886850d96020454e4155895612dc279820912421bbc0aa889b0d21055625b82090de20554114845682ab12dc0a584f3123a248427a82cf054a265c36e83ef02aa2b9a167c4b707c61e0c22b4209895612cc27982cf14d61f0c10486ad100f050447c8a788b3708a411986cf0abe2014261c4e7025a0bca104c2cf09561f3c1048229156908261e584ab0f9e06cc2598ab5041210ec0fb859a859f121c25a82cf0986226c35186af11fa2b1441481ec89870b3c25984f314c223ac354860f0ec20abc44687b685ff0f2c1f7802d15d50b3e26183cb09e617dc47e82ff100e020416787670af608a409286bc859f121c17b802d059e187c2a7853b015e023c4ab824f0a3a2882403c4f30796130c17f85f711fa1a2c33b8229136a19ac340812d157e10d44a842ff898613cc1e584870bee23f40d9814b05ee07e40ef81dd011e027c0988143049e15ec53e82fe8c1b04b455f45f7814e28d4537808114d9130e25984f3100e29821e5c3cb095612dc25984f313e60f2c25b8a99079612cc27985f6879712ac2798a5b0cc6228c25b86470956198c279898b0796233430643cb8956199455984f30796130c32049f394d61f0c53f86ee9147226c321460d845a183432045f7810a))) (q (ReplayFast.packedGroup 6 0x16341db84690dda09b40d988c70b5e15aa157c14b0fea223426286ed0dd2105415786dc82c7136c0b1830489b70cec38881f30ea21e2431e80a70bbe17542b38805069213a41a681e70da6241438881f309d20d0c17b8521047203bc00084db0d61148638881f30ea21e2431e84db0d6206c426ec43d025a1efa26dc8bf03be027c2d1445b83e6121c22d81350baa2014274834b095e1e7209ac4af0269116e24381f305ee029c18181350bbe17542b38805069213a41a1834b069a1dcc39e862703ce116c11c80ef00022b2c352445b8c4e1cf43b98acb0d4a06c4155c43d13d504d626081350a8603ec1a588db0be217ac2f787f10a32164c2d582cb13d20be41c782ab04e2018c3fc4441895a13043f38add0fad079e46e815f03ce20ba0d2c5df0baa159c40283491046057441781a503cd0e8e0f981ac8717005c512430583161ed20b4c1f3055a068c0d987730e7a189c0b486c68567259c0d181d6855b07cc3d786cd06962024515425983161a92128c69107920fbc48586dc82d310ec0b4420f89721baa102c18b0f6102be0d984e70be217ac2c98881055a02ba101c7810c6a1d2c21c842f03df18a447b882e835b10ec0d7816989ce209c060c1f309ce17ac2c985f10aaa03dc0bb81690181064e0a1841680fb2964356403d86c600f44ad4017802e0cec26c8788802f0cec00b81f709b21b4c3468077824a0a42013c81d11e5005e19d801701de03ec03b8027002e08bc07d80f701e207940fc833b09b2136c26e863d0f6a002c258820f0de606240b185df0baa1544402807d09ce10ec21f87cd0f7e1c0c3b483f10fe5058e26088b907921f9c35883ed10fa0f9c4a14135898212b41e487ad0fce1a9443e8a0e81bb1ce4311882e817b0d340d64027802e03ec077833b004e01de26c84db09ba1ed4369868d001604941b1803f019e01ec2d140278676009c0fc84d90de61a340ee80810236168a013c027002e08bc07d80f701e203bc0fc833b040612f40ea814b0aca148c29084d909b613743a887b50d1a1f443d4800b063a0d8c2de87cd0876139c2f285f10bd615542a885b102ee058c0f780bd00ee0acc09a83d707de1efc3e389970ed1009e19d84d90b21005e00b80dd0472157c40280e5002e037411c855f100a009c19d84dd09b2136c27387cd0fa2002c21f895903261efa0ebcac90dcd06b622084ec81bb005c0d381af004e0cec26c890081b7258c35240ad8f4a1fd43514027802e0cec05681850472157c402807d004e13643a840278472158429b80270ff6157c40284e7087e110446e83490b0215b412c886c815b005c0f2833b01b608e4258855f0ac2201429b89e900fa18a405640db802e079419d81ad034e12c403e85f10a3227a4056c877041d01f626c84e70d6210fc09587be802f07e400b8181030a080c11c855f0ac220fc29b807d01b2144455a8099118a02b40ef81dd159201e408d8ad5029102b6359866d0dce1b740568125121a257a03ec2390abe20143ec84e7079210b4436825107460ec4560401783f2005c06c851103ae034410280db01ba0e2c03e8ab4815b04b456083e3086a0e9a03ec33b014e02b429985370ab2158411c81b300fa0c0c4be83050972077c13186eb0de62184376407d8a7e26b4092856f098a23341fd807d0dc90e2e04c85a5071510f61a48431105e0d3421e84ec83af0cec06c851103ca18a40eb820f0c0617ec0928aa883af0cec2b2845b0be214640eb40c191ee0304417445b86760364288862908b5075e0eb80ac88b70d240eb80ad0a6a1fac4f1853f08b610c4306445b905e0d3427442fd8c5206cc11c855f0ac21fac40285370692208c0ae8638802f0cec00b80db015a22d429a87eb100a139c17e83a30c1a14fa00bc1e50676116c31480170962083a00bc0170c0622d41f3812d0c5518a64f788af12a5116e0fc84b10a2212b4094845a8acb136431e453f89b21b4a28ec3e7098105761a6815c88b71acc3f386ca88ab13440e84451953e07dc43743cb956619921aec12713d90d4e1a984f0867712ac01242d58fce1e4a15ec0fd0cad055638487e70d2500e608d89be804b05542b281550f2e055425987c3096e1bbc01c80250f920ff42798a6b04d2270420b4055899226fc08b8054853f00244d04155807201740aa4261801e0494366425d92a620ba11bc9bf022e26a20aac4f3123a055405389bf023613cc25a89f114d9045e4df8053032e25f40ef4075835e1aaa02ec321098d00e602e803904b9017602e803900ea045c11b876509c2055405384f30f2e0cec01287c9096612dc3e186ef053e1eec2288a8305360af42f08abb09a609840ba429f8d5a21ac3d8425d896612dc3e186ef02822b6a11bc4f3007229aa03ac05d022e00e43cb802505a901762b2803980ea00e408b84f30fbe017414f407580721fd403a81958cfa02045454075804a12cc44d87c08073065414f8039022e08dc18c882b02aa01d4279808b04ba134c1ae812d07961b6c2cb8561096e152c36e861f0dd90d7618c853f106609b212ec31906ba097211bc039022e1ae40aa8117053e00e411b807509e61d0c22d87950f1e06cc1f782db08aa03ec02b826308da14743c9445b804a0b4e343812712bd08de27982d308b500e601c81958cea009435584b312b21aa201cc783046e01d408b81550c52) (q (ReplayFast.packedGroup 6 0x1e2431e84e1076a1f3434682a3035a1b4a009c01703f2135c26a80130122039c07f81f303fa07fc48a811f0032130425683ed07d61aa434e86970bfe0e1c353869b074622dc22e868e80330bdc05385d5100a13a41a18019000204d607789448033177c2a880190d3a1a5c0d2411f83e6121c0a587e703be11042ea880509ce10ec529809f159903fe07380170a8a005c00981f90122047c48a870701fe06340c2856b087604b435a411f87a60fb40aa40ff802e1bdc37e860b0122004c49481a501ae251440c85a70d25039e048801301ce07cc0fe81ff03f6245436f86d90c0e1ba41d18ae681cf0e2c00940918026005c0fc809101ce1c2c3d781f303fa07fc0fd822b026a1bb2073c0910026005c0fc80e701fe07f40ff845a81ff024400b8705069603fc1b8892881cf004c00b8a2503e607ec37380fb069608ac256854309821bac2f585ef079211dc2c985ab05f20e3c138894111161b72048c013002e07e408f80910326039c0a6419389aa135c5348a4c81cf1a1c07386ab06ee076c17b80a706c60004086850308fe12b43e040e783b622fc0ef809f053102460fc801309aa135c00b809103fa07fc0738193095e292a0c9c09103e6039c0c981db097e0bdc05382a905d2053c33488890bbe17542b3880512a60d2427484e707f219cc2fd867903ce0d0c21684310cd61a0c0b4870306720e5a0b4c37909f605a20a7c2e9012207cc0c981db05ee029c1b180af09f6068c0f1808f095e1a8c00080ef029e139c21684a1094a0f240ce87d8829f17c42f585670a32207411c80b1029e13020d1c363097e068c000810d028a29420d1c4af0d45064e25f87e714a1039e1bb850308ee039c04f819314d205fa0c9c3770a0611dc06084ad0d0905fe25685ba8123024423080c10cdd047e00b811f0e1607ec376411f8026005c0fc8a2503f6047c4a041698d82129208fc4d509ae26dc33680c186ee140c0578477003e039a057c2e906c6064a031c31d0fc900ae518825080530f441b68a490b6d004e00b870d03f607fc0fe81f90362004c01484870056068c34082b302d100ae0f982588053004c0d88063002e1c340f981f905ee029c01481dd005602bc262840f098e024c19b40af935a0ab2049c1df098a131c184850303320ee44d4402b8d4a1aac1a584c5113213a420786a70bd6142434d40298026005c38681f30409004e0d881f900c6076c00b870d03fe07f40f98383012600ac06081df011e077426284c702620f24197811f0366004c15480290ce617ec33c867704ba1fca009c1b309aa135c53481d10af6004c2ad8247005a02bc0ac843904b900a61e48487014e0aa4014812d0832020451a8298805306cc01489b9123217c407b834909ce208c21d8530805300a401684230d79047e24381ed10522042060c1f9002e1c340fe81ff00c606c4049802b070607cc26a84d70e9618d43c087370d5a0aa40d9820309ce02bc0f785f107c60fbc3e185670f761d9411c88b701821134367402b83b61c340f9811f03be023c26284c707920cbc0bf822f0c621d1c3be87630d0e00b44b386cd034e2b9401585f10a1e0d2405e88dd0b0908be0ee81df09aa135c0538959110a08a453481d10292014c052422985d20d8c117819282ff1aac4ac8810823f076c26a84d7014e1cdc35687c905d21a241b1819306f2047c4be81e282e306740d384a508b21b3a08fc3790e1a1a2426b84d50e6e07cc0b8817f04520d2408f84e68453135c26a87370d120d8c17487810c6a1d2c0f982f7014e17c42b3823901de0e7c19c8a51127a28a4360842d01821b3a0c9c503073611ec086411f885a135c26a873705d21e0431a874b06f213ec25286c1031e1b3c02c811f00b6143a0bfc19d034e1b3c22c817e81270e0c0d88063002e1c340ff81fd03e6135426b81f9119a1d2c31a87810e6e1ab413b82a90406024c0f781930f85024e00b870d03e607f40ff8063119a1d2c31a878103621ab40fc827709ae135439b82a904ba1a241b181b306ee0e0c10184e70be217b42b38547047203bc0f7809308d2264424740938f8606cc152809304521d920f7c1fd03e606cc27385f10ace08e40ff83d703dd0abe1bb81e3061e04c418d876507de1fca12ec5490a9620142b083491046097213bc37703b6135426b87370f92140c23b847b01ce0284344820f821a0d8c3ff40e786ee24e407341b183f2018c45f81df011e06c42b780990a6a234a0d8c1f900c6077c0d8820f090e28c40538251885608be1bc897c841f07e403188bf119a105a0d8c7e715721fd4466884880c7005c38681fb03fe07f40f984d509ae1bbc4db86df0c0e0aa40d886e701f60d2c27485f10bde159c2d58239071e067416b80630a3e161c1078691034628ac37682e10d66143422c86e9080e12a2107c1f303f606c4373834b09d217c42b387f50dda24cc09486b2836313540fd84d7136e0aa430386d90dbe07fc0fe81f303f20e0c1578691076e1b940d880f7041e09441178349104620ba117c1fd045e07fc0f981ef83de17c42a8842f0a0a2202107c6ed0b1a218410741b18d221b7c17e869107060aa430386df0dda24342c682e90dba218437583dd04ca09dc273842d0d32181c36c86df033a06c4254843d157909de01685f10bd6159c2bb8953090a09da1dbc31d06ee138c3f285030792) (ReplayFast.packedGroup 6 0x1ee2055c3030b1a21842ec405780fa006402b867f015619b40a584bf00c6163405e868709b21a0c0d9870d086a229202bc07d0032015c07b80af0026043437686e7036614e4119410d8296004c0d887af0426157411985610a96187c47e875c81ef06c43ce40af829602bc32783fb08ee248c079c3070a060f040cb8994815f004c0d281b10ab9015e03e814b0032004c05780570dca1e8c0d982330abe201429e84bb0f3e1e84073c8c70539015e00c807d0296018c05e802309c60f241bb831d00260cec07381b30466157c2b188050a8e208c0ae834909d214f44f383430dd21d042128397052a03bc08682d70976170c0c0847100ad039e0a58063017a098c27183c906ee0c7400986ed0f720c0447e8763005a094c073830f084a023c077896f04e902f6463829d04d902be2c6806310c21b9425d87a080fb006403e8669017a02ba060c1bb0d0102f644d8870815f1fd434380130cfe2a84466868113760d2c41288fa815706c4340407d8032029c055807d060602ba058c303109102be0408aab1522046c2d685830fea2ab40a08525054101f6009807d119a06ec01e40ab803202ac18181bf0606226c2ec40ab80fa004c05581bb01b502ae466801880fb28b4351403f896219b200fc80d09cd006601f80190d161f3c00f8a1b00260bdc053807d0f6603ec01382350f96158440e80ab016101f61bb863b004e1f2c060822504461bfc0868001041e0d543bf401f8bd21aba00cc03f003212bc0d88013003e00f401387af00fa130443e84ad079203ca03ec6270ee61cf400985df0baa159c40282350466254c54a80f103420aaa01ecaaf0d49007e009801f0ce617ec33c88890bbe17542b38805046a08cc07880f7017a19ac0948669034210f40968682803f004c17b80a7003e01f40578225044600f40138633021a039c000403d84460894113815f0416008437f810d007a135c26a874f02520e1a01ec29b0079057e355814f8242257a057c37700260bdc05381db0a06136405780e7000203bc41e84ad021a11fc3e040e786860d8c2748193033e17c2057c4d506ee140c26b81db015e120408687e7070e204c355839b122a0ae435340af8332077203ec0af0f461a8c013c1b307da084200fc01305ee029c03e822501ce009c00f86250dfe043410787ff06aa1354525401f829e007c0118312829f089437f810d05e2083c3ff839d06860d5418d84d514d213a40e885eb0af6207443e40278042089437f810d0ffe0d0c26a84fd09d2204c2f580270fc5039e111822506ee140431286ff021a0bc405786a300020d0c27485f10bd6159c40e8233098206741e484a6815f04ec04085c880fb076c26b807d0a0602bc23b847514d207440bf407d89ae0ddc26c84d5029e292a00cc03f0d1205b4009815f00321364073816d0c6e058c11382250dfe043403e82f106ea14040b4855f100a139c274842d068615f4252416984662a540ce817112761b3a073c01301cd058e26b863709aa1cdc05782e909f605c4119855f100a139c216816909421b3c21f87bb07e6293a0afc0130f6203ec11a81a30abd006601f80130f4a0ddc344816d0c6e006411286ff00fa039e3e481b30b3501f631b810d0ffe083c1aa84d50e6d00663d2801900fa121c0d982330abe1584402854b09ce0abc179809f0bc100fe01f84af007e12f4377403f807e0792060c4d701821dfa01fc0130376058c073801309ae135401f84fd09fe07b437786090cda26dc0f384e7085a057c0f441ed802612c431b86890e6e079c273842d02be1f2417988a70865057e0af82e901c212920f3c3630be2079c2b382bb057e08d201fc4d509ae004c01f86e50dde182433689b706ee02bc0f4c6ed122a082c57386e8807f039c00984b109aa135c34480190e6e121c45383630d9e00fc26181e78bca17c42ab856703d2230c11a40e789b2039a0f2ca150f9d06c600981ba834b06ec373415f86c6281205ec0bd0692057a0d1c7cf01321ec2015c3e70b11004e19d802b002606160b287d28123171c56b402b867605940158013012102c6260887d095a0f243b3888b0f8902ae23b81a2812314a4048402b831a00aa049c5c7091900ae04984af0026024c18181f90f9e069426c84d709aa284c0d887cb00561a2c0fc81df011e004c0c2402b802607e418181b10f96077409881df011e0bdc05387b3098e131419783c90ece1a2c4e983630da206bc01586af005a05642a7853b015602c2015c02b03bd06c605381df0c760bdc26284c7081e1a2c1148336830b274c36881851265069600989a28127024c0c6c33b02c9047e40e888881ff0f8c0a94093823e07ec0f2801303f20bdc05387a70de2135c26a8a1301261f3c07f818d0d5e06c44a240ff802607940fd86f101261f3c26b84d5142607e417b80a7034a03fc0d8c0ef01f605d40d6c68b06c61eca07fc0130d5e1f2c04987cf01fe069c4eb4093802607e40ee818d012506963f381a3895a1f120c6c8bf12d90616563856082c71b9c25887b082ab17a4345411f8026024207fc7d911c60f6c1f387670f8a280c3de40e78daa12c438640dd89621f3a048c4cd09b21c3a00cc4d509ae1f243d2868901821cda00bc76f01b9004e0fc833b002e004c38881f303fa07fc0fd86f30032058c3e8401986761c440f9830506761c440f987510c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x94c04b87f510161aa204ac19f0f82201c36580d70f862a2405b86eb098a131c3fa83c9081e1aa43b0802d03420c0c4188793139a14d42a48575012a241c0ab894d0352060c00d41a18706029c1dd8336833f035c3e183a1016e121c142819f00ba17620cfc419098906660e0823c832720fc248411995ba1eda06bc0b709621baa05bc119016e1f0c06b80f1043a22e20a9c3e7030a23d205bc0d7098e02dc262862f0d0a04640de808101e2049c08d871b105a042c190852f0831035e06b8724816f01fc05b85bb0242174a06bc685011602143c980130cbd00be2a885670466054c0ad80d7031200ba0c2c83f0a0d00ae045871d0e5600ac3918081024e1742015c34b005506061f283e1011e1ca20b1c3410a3502e60b1836c810f021c04480b90f36131c1928a728173131c26283250f1a02e425e86e28173131c10e81df03b602e45334163887e28ca043c795010e1a1a05ac0b500f216fa08bc26511e103e625886d681ef00b4576889c811f023c38b899f0e4d023e04781930e45023e0cc89ab01ee1c9c543808e81ef26ac38e825301ee06643908727119213143fa83c907f60a7c04682b103020ea439585b50a2e26640b140f781ee1c7c0c289dc81ef2a1c137872701ee1c7408b872d0e4e1fd434a8303150e192c36b81990e4203e43ed83430696058c39540f984a600b41f4858f0b32165425d85f30a3214b439288c501f2025413c827507f60e14131801b077e083427c4117950e192c39387f50d2a00b41f481990e421b5c08b871d04a6067c3ed8595097614b4392827507f6098c491419f869613343954199950e0664466871e83331f7c38e81930e461c9c181818512b21fd411b419391321c9a0c2ca870c961b5c129809708de00b434a84bb11361c920c0c6b706961044203840f0d2a1c8c38b817f887e07320b8c5b306d902fe21f80be815702ac4df416d950e192a0b5c0250f36004c33341698b6212420b1c4f109a226c207fc1ab01fd057e1ff8886818f134c26880c682bb1c8c395884f0d6d01d60d3807481e7114439586b703ea1bd2052c0df014903c608d81dc813f03cc07380130f321b0c0fb809f0f1e057407884e682bb004c2f885670b2e07e425682d481e304ac078409f8026029c31083771516027c55d8a3f145e0822079c0e70026285a073c0e706ce004c35080e78252039c33484cd01e505560a08a56822f219c07bc3190c9e17da079c0e701e603dc08b80130cfa1a2c33581f7087606bc49985630a8e211433b82db0926123c1e483d508d21dd41df8684822f004c086c67d0fbe1a0207bc0f301ce1fd434340f381ce1a22078c799087e1e42073c01301ce004c040808b1515039e04586a080ef0a44346401381ce0cec346833b02ca039c19d80130fa607dc03b40e78676059400984d908a2275400984d90a8903060f9866e80ab25544e384470d9900661a1821480270cec00c81850676006406086b10026039c3df401380aa0cec00c87510f1218f400983e70982177c2ea8567100a08d4119895301e2068421e40e781ce09bc00c833b0026015406086b1004e1f340d887b5081205aa073c0190676004c02a80c10d621d443c4863d0ed221f42ef85d50ace201411a823312a62a5407881a109ba1b4a02ac0190676061400c833b002601540dd87b481830cec00c87dc80ab006419d80c10f9a03cc35881b301ce1ea43e88013014e099c2b084bd0de603dc3b4832f00a903de1f7820681e7006419d87d10402039e00c833b119a1f42060c33b003203043e8407780ee1b4a060c33b003203043da81b10309030600c83b4816722843df408f811e131a058c4350b39023e4cf833680fb12f43d240198676059400c4057897219fa00cc013014e006402b868b00fa13644e9870f0da202c40d380c10f6603ec11885610a6e02cc0168767133e1f2c04788fd146a25b2047c013034e03ec118855f107e052c3e280e70f7a023c07d81a70026291a047c08f03be078411281270291039e1eb88d08183069c00984c7098a0cbc1e48767005a270c2b088ba80fb015c00c80130de201f43d980b101821f2c4da876709761f1420084bd0e921e9a060c0b100ae006403e86f1018215a44b840c182960bdc05389130c9e0fec23b886101e60cda058c05702aa1aba03ec6f1119a25c202bc019002601f402b80b1018202c400988cd098e131419783c90cee00b405e8aeb0d0d02f64ac8884816312fc00980b1017a136438681bb08861ebc21d85fd117502f600984c511320fec1e4840f03761eac3d6875d005a039c22140b18026233426384c5065e0f2408680b1105202f40d982670abe158440289c30a7a00b43af40bd92ce1d8c36687b9005a069c4968253137216dc1d540b1802603dc26283c9098e0cbc0a580a7083202f4058855f0ac2201408b89c3005a1d8c07286bc822f069c50640b18026099c058410d802603dc26283c9098e0cbc0a580a712b2226405e8787034e200c01689b90b6e12e43db8253087e0eaa07bc4c50792131c197875b005a03dc57587a281ef131c197875b005a13141e4814b014e256444c87a10f3e02f436280e7834e0db44dc85b6817b2aac09280ab822e052202bc0570156004c25e81a48157015c03e814b0032004c05584bd0dda099c2af8805017a14f407386e8817b0c0c2ec40af9142) (q (ReplayFast.packedGroup 6 0xb1c43e85db0a8e039409686be82fb05f4095869c82fb02643c0841f051e0114024804705120a3404c878102fa005c103839d0ed6034c3c2825d0efa0fb426085dd0b560b4418d8365061905f604c84af0f01026626283c907521d54147828d0512012402380450132131c18e876f09720e7c0be409981a61e141ce876b0696092404c85a4875301743b783a3898a12e40f2439f81a61e141ce876b05920b1c12984b9074a098c21a877c859b034c3c282cd058e10d41ef8488873b022c33c42cb851e0a341448049008e011425584af05961e22036c39100da0e2a1ccc31d098d0e361b084f081a7034c1a3c4b30fd10b2e1b2801681a7034c266878882fb00840be40d3873a0e643aa82cb05920b1c2558781004a1c6411784c7098a098c34e83c90efa0e7c1d1876b1002194c0168347071a067406943a3859a0b24163825313b209cc21684f10aea0d0c4d7439f863a2ba21cec28f008a0124144828d008e05f401084ab0f010e6e2d085c68733282c3c0839783ca13121cac059057e0814253418f80c6063a0aec0f302b9068e1ee81a2870707dc515433787060cda1bfc38306fd0df61c1837c80530e740144393873600a21c8c39900510e2e1cb8028870b0e7c0144115822a00a2081c1030051041e083802886ab0d54014435186a200a2089c11300510de61c98028862b0c54014431f863e00a218dc31b00510cc6198802885d70bac01442f185e200a21bbc39500510bbe177802886e30de4014436586ee00a2174c2e900510d8e1b1802886c30d8401442e585ca00a21afc35f00510d5e1b2802886670e44014432f866600a218ec31d00510c9e1938028821f043c014432d801a07442ad42dd840e06a2168c34b04910abe1978028818f28243ca406b818e016403580ce850f0a1c0ac42ab829207720ebc143051500a62b7832d0cb600a43d88681095612b425887b50dce022c0a1878f00260a2c390418f81b6084c0c78994806705540b0803304d5036e03182aa805300a41c2403d83f2232a014c02909ea1eaa014c44305a21e3c0098721007a0b7406d8029097e0db42d885eb0d02213c06d81f501921c340c187ae80530b443c780130e421ed401e82dd0052087449a402981b6075c11e823f0272067401486c7038a06e415d850309aa0aba16ec2d10f1e036c16e8435098a079437c875c85bb098c3d740e78296039a06dc38b01b61c8401287e90f65036e340838b0f621ecc06d808112ca1b1c16e84f109a2133c2628085085a022c51d83ad0cb615bc3c78357058a1eac08d83a30dce075c51e8219018e0dc21d1c1ab05da07943ae838f90aa235216ec7b306d20d6c2678a3a820b0b7408282be87171ecc266859e86af0d5c3d74385865a196a1bac1ed03750b76180823d0432044200dc2dd0035037e11f818f01be01ac02c40058e4e00143d74371860e033a0cfc17308190016002819e86cf00143894183800a060a08cc00502310446002811082c300140b04051800a01421a7c0050ef50d060028540867b00143bc4323800a0cf218cc0050ee10c3e0028882860f001437d4305800a1db2021c00500850c06002852e85fb00143ab424d800a093217dc00510950bd6002871a81c3001407042f3800a1bfa170c0050dc10b5600286c0857f001434f42bb800a225215cc0050ca90166002805880831b5c33680410dd90ace2dc85e30026022c2e542b188f6087c28142af8766263a04ac753012902ae1d980aa82bf057c04a42ad90c20252155c92f012905560aa8094853f0ecc14f42a987661812152ca2f01290a8e3f380948543290c04a4147828e025214eca9b01290a6e4ab809485330ecc3c54295946a0252142c99b012909de40d809484e30ecc42f426d8766224a134c3b3132505860b0809484c7256404a425d9472025212cc9c10129094629380948247048c04a42479116025211bc923012908d623980948463144c04a422f91360252114c9170129089e1a78094842b0ecc23342138b820252108ca270129083e47e8094841b24f404a420b915202520a2c145012908261de8094827b04f404a414382860252103c2690129081623c8094840711fc04a420188fa02520a0c141012907f61d9841883df0fd404a41ed87fe02520f4c4050129079e1d9841a83cb100404a41e187ee02520edc3fd012905261d98148839b0ecc24041bd878e02520ddc3c5012906a61e18094834b0efc04a41a188ee0252031c3f30129008e1fd8094804320a404a4005800a180401081a50c6e226c0de400780260682002c1a90042001430c81bb034a017431b4005814e069431b81db039a18cc01081d50046001c00281e10c5a0794031864d0bea172c17d84cd0c75079631284bd0041078601081a50c6e052c0ea8023152e06f20e6c1cd03b718fc25b8020839b008c0d28637004221840dec4bb012906ee25e862483630aec17a41a9800e00142dc800713d906962588020834700b44a541a192c216e2010c0210c11067e33d87570489066603d816281770c8c05d41838232042c37d86550331046611f8245039e1952072c43b0e65035e0fa80e4812b025408c40b7918a23a44c040958742035c3e180950f5a02dc26284c7065e0a1420c41578e7625d205bc0d70f8602543d680b70fbe1e4a05bca8901ae1f0c04a87ad121a1d8421080b70dd6) (ReplayFast.packedGroup 6 0x1b3c00986c301fa1af202ac66b0d9e08dc3648309060e2b0c347839b0d7a022c361812d0d9a098c13d85b50a2e1f6c1a184f109a201521cdc6cf00ba0e8c36243098612131c367439589761aca184ca0d0d9e0c7436283090d1e12e4117430986121b3c15786bd064e1b0c549831d0d8a121c18380a7029600b42b986b3098a07f414a846a853b052c181826f09760a72184c6cd067e0dbc18486b303b219aa1b7c4c50d9d0c2618486ce8633253c18c84c4867f0c1c0538049067b13dc361432b89b203ca183caa30c890ba601280e70da50b4610e82cb8a06135c1be42b584da090a049c2d701250a5e01288ec81370cec04d88ec850f0d2c4ff427b879e2392124c835101e1d9209ec13d05b900ae0158670846b12ac3464213895612b4346821d0545068e1b688e70345063e093829082c31fa43e940fd8652131a06dc43f09d9027e0a08a3d02c1012e04f804a818f0ec415a84a0813b031c2628797095a0272063c09d0096101c19f409f824e278204ec2bd009604ac0258063013a13143cb409d8d42012c031809d0e3a284411481a1013e09ac26b82350426063c25181c10679027e0258703013e111426b8614813f0684114806304f60ec204eca1105a21b0c0d3804b01b604c404e875907e200b414384c0813b012c24384af140d012e16886c30f22031c3cb824909c2012c38e809d0f3603f432b82970296027a025c0c7009628443cb4195830a175204ec4ab0f2d012e1248195018e1e5c025879105a21b0c04e81cb052f054c350409d83421e4436184e102a61a840f6821304761354232403381360a9404e80328493031c183879683e307d42734195867e031e07e82d10d86012c029871d097e00943fa86a10f22195c06381950eb200b453b8549107e0db41654195933e012a063c26300971e443ca80c70f2e065435084c50096195c12481e50eb20b4436181ab03e109260ca82d1018e1e5c3fb804b011a1314097811b0d861e5435081ab0f2210dc0fe805d15560caa025c0c70f2e23243c6804b096a0b2a025c19505a21b0c3c88795018e1e5c025879b098a09243ac83c9098e10dc35081ab052e0b6c19788790cad0a5e0d580e50b9e19f42a880851302195a124c41503ca0324350404b80961364380404b818e1e5c26287950f220b4436181f5009614940f2404b85a21b0c0fa80c70f2e012c38e84c507921e443ca84370eb2092416d8881033a0ba2124c2d10d86031c3cb8795049206ac3508399052d092606387970732131c197865705a21b0c12486a1052f24c411742498eb21e543c881f19302064c2a4404b818e1e5c3c882d10d861e54012879b03e21c0414b865701ce1a841f1836f0f32012c0c2834704921d621b7c0c7004a13343cd4347855e131a195c89f0dc50a5e3c880c703e21c043cb80250f2a0b4436184c7065e0cac3ac87150b8a20141b741f1804a13643cd40c7818e1c0426c8a10818f1e443ca8297018e07c4255879b043a285a0f8c2d10d8607c4350830701ae00542f5430794161e620f8c23d047e041c02840c78f221e5416886c30e3a031c0f880fd0cae0cec18387d504661b8c0fc83470bd60dbe06b82ca868f05a435084ad05450c1e16886c306761e6c2b081690d421fa404f429781fa0a5a165c7e90f310a5e3ca879107be0b4436186570cfa0a5c38e84ab095a12c43cd82cb0dc50a5e0f882968597272410e82cb060d04d609a8392867f12b43cb432d820e045417e82e104790c2625d802285d30d3c33e42d5843a235c17e823c85a304944f042cd8976098a163c2d5094909b6083811500b1014e029879b0966098a0a4c21905ea131c183811502922a9419b4053898a014c011867d09760c1c3718319129d014e01182c700a60ac426b84c706fa0c24099826c858f13140118399126108d622284530c29002e255800b0a3a1efa0ecc10f0601002e0ec84ab058e12bc45e887d0f521da41058207046a1c0c0a1800b067e28fc2d142cb828a07720ecc4ab03b21f32164c115020e0e52163c4bf120503560ce82d504660dc406a42a183ee10ec44b42498baa15240d989810cae21f40178796846f08dc124428f89660082071c0e304850a361b088ad005f0cbc2634017802e00ba008c01700210a2600b858484ef005c287414982360522139c2a1028223e4135425f828209da12ec3eb0d3509263f484ab0a2908de1a3802082fb014c30e4105820a0c02096c6c907c62a4c35e802d139d038604080850092034c09285d081a7021402480850026020404cc1250bc5012632280130d6d011e0958838808b013c336401781321e0425680990f0204b43bb80170efa0b341ef839a802f02643c0841f025a1ddc00b8755073a1dac1298047008a0ba426b84d50659011e023812d0eee02643c0839d0ed60b2416384ab002e1e243aa81a107ca094c56f83a4808f04b43bb80990f020e743b582c9058e0f240ed875504a609cc02285750fd612ac16583a505f21e24216834303420e4c25280e10a0501160698785073a1dac1a5836f05a1005e0ed80990f020a3c14682890092011c02284ab095e1e2400b8207046d04b604c878102fa1d54095869d025a1df40318249111e0ec4229832d09ae107a124c17d0eaa04ac34e812d0efa018c04c8781073a0ebc12f82b50942068420f412d81321e041f880d30f0a))) (q (ReplayFast.packedGroup 6 0x1da410984c707321e6c19787a9073a199c04b80b3851602ac12f89be812f00b4379829d012e02ca078c4bf0426131c197816a8037094c00d406b8f9605943e582f7044e1f24279836f0d0e115c04081eb12be03c417a82190436042c122806509de01aa0b9c173065501261968048856b0b54024429f858e012206ac0d5009105f60b9817c851b05cc3fb40f382e603ca0aec17302b90a2e18280488087010c024426182e627d20efc2fd009100ee01d8048837306e402441d3889e01220e1c17308c905c60b98462825f05cc097414582e6074a092c45f009103362248048815f070c024400f844e1e543e58005001e1f3416987c9029e1ee425b86ed019a13143b180af03ca0124145812501560a7c13040cd817e185a057c7b90696053c35580bf125a1d8c272817103c9003e3ca87cb000a0d2c11387c9001e131406687b9135a012405781f509b21c32066c2270f92008406687ec815f0f240a786ab01720d640f28762801f1c9c34387950026243a002c2270f921e5400286ed029e1aac2638399065e0abc3d186610ec6025c016829d015d001611387c90f2a00bc33080130e4e089c3e484c7065e13141cc814f137e046c007895f015601e41b9814503be1fdc10d8004851701fc092800e844f2b4411387cb099a2302113c2270d0d097e0a2826c844f1e54009872709621bb4113825986ce0122113c14f0d560b4c0a987b8829f053c34341eb9482133c2688a00838f0384338416983d60122096c26d05620ddc09640d38006198c0b480d304c6198426281e50ca2071c010865d0c8621d40aa816f00920d9c32040d38006198c0b480d304c61982069c64b0006198c0b481c70c86055426281ef03ca197432886410116195c0b780d282d322ac0b480030cc6131c26281c7074207f41908268807300e405542018356122a0f1c4370e65071e553864082ab1fa40aa84ab0cc505560aa8169846e19720aac28d02aa012453284f082ab131c1938657055e19440aa81570cc105560aa835282bf0bbc0ed82c882ab0d844564135828a0ad206fc063018f114c06340038956199c12f84ab0cce000c32580cd843a02860ee80df03bd000e4398657095a12bc32c80030cc212ac33381a102be190c0aa84c10bbe17542b388050142135402a84d909ae07e417986490aa622ec0e38048814313841e5854280ab0d94281402783b6091a001c4af0cb212ac33380550ca2009c1b583650132199443a82db069605e40018388813312ac2668666804f12ac333825f013212ac33382230c92087432581f303f212bc32c84ad004e190c0a088f90621026625586670a0612b4151864300aa194423480990142192c2578659128e12b4255866703ae178a050c87d124a21ea04cc4ab0cce12b410184af0cb2055404c82090516078c32580a10616097c03684d9068619240f985d6813312ac33384ad0402080c1518643095e19640aa84d9099a135c18986490cca154c05082eb01320c3c325409983e604d41a185d680ab12b42578659040e12ac33380550cba082c0f08143048e178c27d8a3e81230d2c21a898680ab12bc32c805506360c5c32b84ab0cce05542668665069610d40664055895a12ac33384af0cb20154321820702aa089c2f181d704b2050c0de864b03c211a432e809101320122048c1690121097e266866480ab050402a88f90bc505562578659095a12fc0aa866107be0b7c1f589270cb9055625786590956199c25681a102aa081c32883e507e2197412f864282ab12ac33384ad0452055432e83e70c850e7609280488737014c3ca439582d600942a6436f8f9a0094047433f8f7e0094391411d823a132219ec01315010c8e00681d1049d0c56009865c86131964009878c81770fa40d582db017509ce3ac834b0ecd039621d80e5103e13b20d6c27306c206b2139ca1306ae1d32091c2730282048a071c22101c6140a183c435125509ee0f781a483d30afc24c8858838b0714024401b805a0f844a6801b04f102fe1a580be825307a4344812900af0e6402b822e825307a4094868b0d1209ec117883100ad0ba609083d884f71a0c21a899d0cf904a63448683024208bc1ec804b04f61334278868d098a29142368129082a0d840248677086e276213dc22f04f60b761cc805684f710b41178683099a1a34262846d082a276433b4213864e131a0f4c213007d052618a830c817710dc39889808093052435984b10091007600e80ba8293052419f821d0da612ac0244149829203c44a3857e8293012425786c4820f08fc083823c81bf037c11e4107820e0afa09ec2b104da0e4a096c4fb06e20afc25240fb83b60b7414a405583d204f2024c307014e0cf417b80550d9a0c24367804906de103c061c337098d012619e80550d9a1b3c18380a70092098c061868f0ad21af444c86c901f61acc17b846b01fb0c040a480f081f703dc18340c38d9e01543fa86cc80ab030c02a86bd00ba1b3a061c0550d7a1b3c1b781e5072a19ac18380a708d6046c555405581f61adc02a86d106121b3c061868f01fa1b240bc86c310622a343698323069e19aa07ec6cf0186223434740c3818609bc19e852b1525030e1f78307005a0c2416d80550da209e42ba87eb01860cf207dc05506120c1c01282e90da61a3c07e83ef005a06cc07d822d09b203cc30d40fd860e) (q (ReplayFast.packedGroup 6 0x19a41eb80710d06010c21d81ab097e0b7426284c7081619dc49585c501c219043f0805e81c3002434380570cd2010c0d5843b05ba0f5c0388683098a102c33b892b0b8e15dc2e2880505b600b42f3867f1062210433e40bf89661a32038c0090d0e015c334804300e2032434689f90b6217ac05ec0d701731364337407180ae19a402180090d0e06ac26281e50cee01c4320802d120e015c33480090d0e0f8c02181ab0a92152c41f85c712ea0c1c0864071898e002434384bf005e05e402f405780e219c425f80250d1a039c3208089111a1a0c038867100ae12fc012868d01ce190433e80b910d219da05cc0090d0e05e405ac4cd0d1502b626c868c80e3223400481290d0d014e269868a809f0ba433e403583ee06bc21d84ed10ca17b41ea8547144609ea011c1a103b608340d2823b09aa135c534827d04fe074417d400980120e640118035090e01c4047800911321974418839b015a038405f80428013008c01a80091315008e2438071011e008c029808b090e01c4047802300a620c405e402384c602b4027802301c20d2c021843f1099013e13180e104de121c038808f006a013c44c80b5029602e43cf883101fa288205cc4b501c502d644c80b4809f038c44c84b70dd1008e2438071011e02e4262848700e2023c2038023009e2b8c0ec8682809f0384129802308220f24056848700e2023c0218399087e1cfc2da8579020a19a425d81d9009d041601681a304ea011413281d90cfd03de15c81150231038e070848700e2023c01a80090cce22643df80e304260e6c12984c50792104401186b1005a0e6408b87a881c71314056848700e2023c071883107360d2c00488990f7e038420886b102fe010a071c009090e01c404780e30a9a014a071c0090f52038401a8667015a22643df826f05ee0d2c129833705f2246c26585950d62008c296802d04ca2532070c99f01c222643af40e1815a12fc2438071011e19dc0c1870d010e010c0408263109e17ac2d8836d106e1a6a05cc21300a502b613184b300120582038c009097e00942c880ad001212fc01280350cce01c405c8383008502e600484bf004a0582056c009097e08b444c833f004a00d40b588670ed2199c2b0854b015a1ac40168a77008502b600484bf004a1f7201ac8990069021e0fa8042806b0b341318009097e131c4008335064a012c01a8769096a092201ac4870012097c0478035020a1b9201ac0090e8a12d43df4009806a2264569808704c6010c05c82f7133e00240568745099a05cc07040ad806a098c2638325097e12e405640b9806a20040254035806a012c0048487011e021c05c8035014a038c1a5801300860444276843f01ed04460048487011e02e401a80a50fea004c3218263008617ac2d8836d01ef19041ae81ea81c707dc021403989720c2201ac0350fea098c4188038806b022c01a40b989e61fa2052c66500261e6204ec4bb0515025e32880130eb1021e2438009011e01c60178263098e084c18e809d002609a2004c4bf0012133426c87f50e1a010c44c84c7133e098c3af869b0ece07d405c82990ffa09ca01ac2a904c5002626b8035001204b41a04009899a12fc26c870d098a098c44c87f504de01c4004883100a604cc052809703d1002604384c704c61fd4137800903a60cda043c4cd00e212fc26c870d04c622643fa826f1002021402981330d0501c613188990f7a01c4400874500a501c63fa82630cca01c4004884280e322643de87f50d5e098c418805301ee24dc378403589aa133425f804309b21c342628263098e22643fa826f092a127424d81c3014a0d3c15b813d006a20c402981330d1500d626384c5093a126c24a80431132133426a81c3056e04f4071834f06fa0ac401a811102c900d62628495093a038c263849b0086226426684d503860adc09e82cb05c20b1405282630fea09bc24380710e8a021c01a413d827a13fc1bc824282cb098c3fa8009055104ce1388043069607d405c83590d3503863b3827301710296052823c816b1fd435340a5812e0684011823b09ae13544bd4097843a2b8a004c99f043a09ac04b82ad08f6002409980a50631002600482aa812f087448882d0811b053c3554077801a0592021c39d008627b4542839d143a010e0218077098a12cc0f24077873a25a403b844b0096094c26283c901b2238404b80a7089601fc2638337008613cc1ce804b06860d2c4b684d3011a05d412c80810202134405a824f06fe0c4a03bc39d14420a3c021c39d00ee0384262839d008607bc510404380fe038402182b5141a2b8a070c21b012e112c025839d04ae0364070425786961fa44b6421b873a112c04b804b014e131c19b84c5081e1fa410d800e81c301741ce89690a22112c02587db0b32146403f839d118a03bc021807680ff112c02580e10ce2112c02580e10896012c009864100fe095a145c6d70dc6004c323425f897e0a5a10dc09112d907ae078879083a7022c154416583a20aca058c1b3016104960928089146d049604180068197094c26f4097898e0cbc109809700960384065864081e30c5439140cb802619c204bc0970093012402140b3911a1a5204bc3470426131c197804b01e2071c04b80b301950236278808d024a074c22a40b3863a052c05984b7008902ce1ce80b2812f03c43ee872d0d62) (ReplayFast.packedGroup 6 0x4e60e5811180ae0912081c16502c20162061c26d02d101de03b8612817f046408b897a8167008c243822d096e0102055c119022e0c8c0d2408f823a0afc0b2800b034a046408b813d064609ac17382c3094101c605f87ce80bb004c056404993ba01240218a87011e0174038872300f20a5410781570e2d01e609785d100f20a9202ec05d0e4601c609389fc80bb0174024808f02da1a54021800900e210dc1c7871703ca02ac0d481a5026211a407f872f021902ae047816d008600240388437071e1c5c02482070b99017609089fc80932a3c02e804880bf10ec0b3805e8093040c02480ab01650126081808f0e2e0f540b6804305ee0024061818d042a1c5c01680710dae04e40ac854b0b8e08dc02440c3950e030a055c14b02061c5c54383990e3e044436b812701550636059810389661c5c047872309721c7c1cc8179019f1fa4395406d872201b40818058800f033c00341038206001a0c1c363000d00ee01d80068217042c003417f86d2001a062c0c5000d05d6279848282e713cc1c0400b8a06002a0b5c37100150596110800a82c3087c005415f844a002a09ec37b001504ce101800a825b085c0054129843a002a092c47b0015047e23a800a823b0684005411b8446002a08cc4d70015045e26a800a82271364005411183aa0a7206fc00901bd043e1f181e2821b0f8c10041058012260a080c00914bd03f60a78948817b0a9c05e406780ce06c207dc76500121d8a078c66300121982045c36500150216116800701160214078408b81161e4207bc34b03ea0e843b280bd06b1039e0d381850abe1cd2026c7c9009a002c178829f0952079c0d040e383e6150a070c205032e06ea06fc34b000e1f3c2678a551305036e32e83e30cc10356496899c8183040400340bf83ea1c3205ec1b700121d941f487ba81730d5400340b586b6001a056c055009502a6052872a810f13442678009141624fc1c6873681071a5400986a080eb0d5c00340498e2e01243954071834e0984393404980921c9a015c72900561a52029c0250e5100d60298694805f0154350804300e2002404684bf00ea1a54009802f0c86020c35781f7069613b42f585ed0b62151c01a869b012a217420589f90d4d020e02a86a100ea063434a407580ea020c3f486ae810712fc03a800b09b21c3402181f500aa1a840c5807500160e64003810f139206fa03ac0550d42020c09380750d4d020e04180811521020e09780428103020400340758086002404684b3098a055c12840718012023421d84370d5e08dc353403d807a1a8a017c6ad002600bc32140358d5a002404681790d4e0b6c1a580430876004c03a892b0c860f2408e803480bf0d2c276405b89621a42029c0130ce9013e1af8006809306ac21d804e8017014c39680490fba1ac402d87e90015016e45e804880af043c003405380aa1e6c00988ee809323bc3e880a700a6015c3df83950e5a0084109891f0f3608dc3e98049000d015e02987d1008600243e684c704260abc3cd81570ed10156045800680a71f44003818f0f7e022c3cd80090f9a13143f487d302f20a1c0f28768809f0fbc495404980121f340428081031e0a443df811b10a220b405480870a4a096c107876880470764003400b80161efc093818f0045011e042800680171f4c00583e7032a0964003403f87ce130421b850a806703dc083400780ae1a2400384ab095a12c4346866d03ae008e01183d90cf9009e0fb80da800f015c34484ad004619f420180330cd219c4003866f0d76009c0fc81fb0cda00fc0ee4027834e009a01fc671004619f40a18124800f069c02b86891112177c2a880230cfa02240418641000e2adc08d8677007e1a1c1508052807f015c34480fb007d00ce011804e804f009c2b08232804f015c08f86888047015c34484ab0d1a02e401986710026190401380570d1222242ea88050bbe159c056868b0046017c33985fb03e612c44f28349104614f43368289008e0a14334805b04ce277c0ff82768067009c02480ad0d16015c3448023111217544028027108210d45068682804f015c34488890baa02d434680ad0d16008c40280bc8047009c33880130c82017c34380230cd2015c344833b0d1a00cc01f402780be1a1c011866903da072c05a868d034208ec01340238d0e017c0118683016a1a340d080df004f135426b874c8047015c34480271112177c28c868700be008c02a80ef0226057c4ae864080ab015c3448301007d008e02b868907ce22242ea883f015a1a2c28380570d12222401385d50d0e08d40e280ad0d160d2c02f8023135e19da013c671015a1a2c01380710181009e056868b00ae1a2444485d50d0e009c34183e7030a017c19d868d0342004c32085df0ace08ac06a84af0cfe135c26a8055056e1d3202ac055063e0d940fc88910721009e009864100ae1a24056868b1112177c2b3805f141a2a5419d81f90d1a08a4013826f04d6232c01f402780be1a340d080570d1219dc01384af0cfd02b626680ac816b015c2558688815b015c11a868880e30cec056405f80ae12b4344405780ae02fc02f80b480af008434180710cfa13140f286770792015c33480090d0e010c0d5843702de00bc43c864080e320043208043042608c433b80210d06015c334800901761a1a02fc0710d060084004868700ae)))) (q (q (ReplayFast.packedGroup 6 0x13437783e7098208ac0f981130da9013602681a7087e229408981530e19013601c804700c100660258009005e010c007816f00321d9c05486f105da025200bc017000100ee348803389621ab200dc047015100660d983e3003210d401c84c10fc2175200cc43707c607dc1a5818501ce009c05880e50a9217c407a82d901fe056c2aa8189002205ea00bc0490055005603a80c2801b12fc03983df01f900063f48001017e005a000c001002e059402881108003005c034801b142a006c00b800d00e6000400d80170066006401d800b02ce00cc0058015095e1e8c256822703ba0824047403b8036000400c8073002e00cc00a816b0116053415f84ad016a04740ed826b026a06f200cc073002e00cc00c800b02ce005c0398015036900ce00a812902ca040c08a8033095a06d4178811d057e02da019c1290033022c4a04015887e00542f581f1022601a451240018036000400b800d80d2016a000c01b002e00040348017001a0064005803304da09040e281b4806704943f68132803305ac0ef804c801b005c09681650206005c116805500760104113816d05e20a7c00680cc800301cc21a801b000201cc1f38017009a06740ef816b0982002c4c685da8003006c019807307ce029c47a8073086a005c0818115025a015400c8000806700cc00b804700d2191a026c057048100ce258801b80aa005c00d80690089006e00d801700ae01cc02580330d5a011c331804d005300a403e404d80e61f3c21f8765017a00b412981a301960eac0ad85b5033a06ac2bc87c904f2047416b80b7097a022c3d240338096002401780470732003c26382af035610dc019838f0bf100ce0ab86508037015400b801b008601a4377401b802e015c021807d011600a400d87c9038a090408182f1009a00cc1c940298116015c18d802907220b9405c806d822e1cda00dc0430d5a01cc1f187cf086a121c01c8017009601f4045830300ae1d9401680cb00da0904005819d03be06e408c811708d207340ac80d10e6e04dc0c1801b072615dc049406d802e05940ef81108073010c540401780aa01b40258013002e01cc03b804702aa00e4059809701f2022c18d80a315760c4207cc06d008e012c00b81490073004c331822f098e0c7401c40b383ee10fc1f2829280ef01b40258013008e01dc001804b00ee028e009806080ef0404025406d80aa1fa406787270e56028c083801700e603e4045806d0e2e104c177831b00ee0e2a036c08b087e03ac1f284ad0166050415282a3023a0d0c1ba830b02be01b207cc0eb095e1c7a067c0eb00e60f7c08384c10baa2014089815c814703e40754077820e02e40c180770c26047c250407f827e028a01ac02f0d59005e0238017006a190a00bc0cf008e01cc03f801702a601740aa40cf819e011c039801700fe192c0b08055090e012c256811d02c61c5c0ed84af048e1c7a0b1c43f095a0f9c0168253075612bc05985b70b6a23c41a685510af2092c30882790ae2162c1714161807e1c9a00bc04701d61fa400b80a580aa029200bc047002e036e0b480ac802f011c075807f015a01cc00980db002d05560aa8664827b04f40564149895e0c2209ec01305ee04e625880030515041e0e380ac8203004c021866281d70124394401783ee069c00b85b70a0d005e2b38017047102160ed808481ab01d427840b7872600cc25240b5823a021611d80dc80e70214374807309621eea042c0850e460284042872300e61eec255812880e7002402180b500e60e6402384c7098a0abc0fe80b7052a0a342d640bf80ae08fa05bc0730732218a039c0550f2201cc3de800901aa010a05ac121144101ce03980b502fe133c4bd407380121ee402180850e46020405f86a703560154023865d09c2134c262807301de03040858059016e1ba410c80a0816f00243dc84bb03ca02dc3af40cd80ae030e040839302c6001a05fc1210b59028e0af81dc810f0d2c2eb40778066067a034c129014100ce00684ab0065013e009804a801b030c161800d0232045c051400d81720b0c00680bf1496021c066400d809e0bbc161844508120c8c00681d1094e0934140828306660cc4034800b020601da027c2c3009e111406180b9014602fc52540a383a20c8c045830d06260c7c00580eb00ee04a405140bf895e00ca027c2c3017e00cc161804f07920d1406ec11d0155013e02782c30232045c4fd404f809e10b41a180b38096094c4234087810e0b0c21481c2811f022c0a440338066013c0048797008e05a2019c023006608b40048487011e12c4020408f89761bba019c08f00661274088408f81860bbc0ed84a70166023a019c139009e012c11680c30686021c0048487006604f425381c5039e04040118041020e040c06e84ab0d5a1eec3b28071017a0d62080c2c3018602ac05c84ab020104f624f811081870b0c2138497018602e408880768187125c08881610586109c061813d014e10b41a180b9035a184c1c381f7034e12ac276859d023a17c41ed8016827b109c043813c8187109c16180090186008c0c68737008e05a41a8804a831b12ac0b3c4ad0239030e02384270586059c061807706a2012c1458169097612ac08e416d897604720b4c009090e03c4009872882cf00240cd81250956041c02941618586109c00480b90e6d04f609581c301b1) (q (ReplayFast.packedGroup 5 0x81c0de8469021a002e0c985c48013002400580550009002600084ab001600240008023096e0062004c001001212ac029400b801612ac000400b801600442708055001d004603580ac801700242d4800b00e610fc4ce400d896e0002005c01b020a00242678a5c800300040398011003a003401384b10003004c0058043002200040168072805f0464036402d812216a2009c00b00861f24009800c803b10d41ef88b0802f005c057801d03bd004e0e2801680231fa44eb800b80160044039803f00250046005801100e6004c08982c10e1900460568011008e004c00581ab00e610dc3f48767071e1992008c0110fd20e5c3e7400b801600342588027845a01a4020400b80e6004c008800d008e03c401384e1087e002c3e4800f098a08c41e480fb005a005c0ce88568017009c0068011001201cc00080130b520474089870d09c20024038843f01be03dc27581db010a17c40ce82bf038215540bd816501ba00dc00582e701d20aec25082c3000d009e3f4801b8f9e00243e54013800201cc3f480130d5e10fc4ce867480270034008801b0026007e2588044803704a41514013803e0032008c4ad00e600343f4801b003e052c00980690021004e009800e803f00d400b81c900a2007608180c1047d006e006848700d212ec00c4017847a0914085810280271f2426284c7065207f2008c2ed008900360098011002e003425684b10dae048403c4013808e004400d80550096004c04c4011801a03ac02381210021006e00d801d008e04f2001c01300050076006801d029e006c00b800100e60154395843f00960d2c00f84ed0bd616c425886d700fe0e9c1e68181013e050438b8031147a016200fc0f309621b5c08d88bf13f90076039801b002e000402380cf014a0f7c0d7805503ee27dc09c401b801a006c0a7804701b5006e075800d02960004039801b059e011c02a804b051602a40bc80970c1e04ec008401b80aa03ac00b81af00e610dc0258013008e199445281130e19005e06c800d8fd20032008c08105650036006805d002d0036006887301120036039800d01de004434a86af0c86006c01782cf15b210fc0fb84af007a007a00dc691005e00ca00cc6ef00121bb2006c019002e012c000807300221abc321802f059e026c56c81f701661a6c25684af10b6021c35183c9001a232c070801c8023005c025800100e6004400d83e70982175440280e3008e044c32440118032005c025800100e6006c01c81a7069610fc0fb8027134e17c42f580f50ace15542a885930e6a05ec0bb81f9030e077409882f902a209540084019802e01cc0008019007601cc02580010036) (ReplayFast.packedGroup 4 0x7611b80008037031c00040198042000200ac1e10001004e10580008023018c000400f8bc20002006c1270001002e095800080132834000c001095600240218ab50013000425580730012121c000802501d60064009814b001600341cc82130096015c088823f02fa06440a2806500de003c12d810903ea0d0c3868007072603140b9400f80020064006800f073229c2006c05500e6004c004800b001a05e400d82bc801b01cc009800907c6002c00784370eb221042f585b10a0d002e00c800b0012004c0d58073001e10dc02384c702aa0c9c025838f0021002e00480730026003416d800b021d003600c8001002a011c0068009002606ac039814b001e10dc36e80ed10620a5409740158032000401280eb001a002400981ab00e6052c0078437009603b40b787670dba131c0508015025e050c14d81bd061609aa00dc009017601ca008c0110ecd004e01a8019002608ba008c001004a03ac004848700ae035426984cf002205c200cc0550031004648480108033003c3b28009090e00040398797059e052c0648975083a16c42e3810d08d212dc3778211082d005600484870002066c2678174802712cc0004011858a0052007c0010012003c43f803500e603241cb400f80e60024000802501d60b3c0648047001a011420b82950286))) (q (ReplayFast.packedGroup 3 0x1a402a804b000600aa000c1410002004c4df400b8106190a003c00b00aa1e5c00d80470016007c00a8017000e060c0174007803e0054089805700220154007808b06720e140338199000d003e00f801500ae0044005839300ce001c03d800e802f007c00a800b00521bba00ac2ff0017282c50a804700aa12ac005802300aa00441138015004213042ea8805002e035c0898a24802b00544a0401f803a007a00dc33d0e51004608e8011003602aa00fc055003e1e5c01287cf0012044c038818a804b007c17f400d801a105a00fc01f008e0154011c4b10515005600a8207028d00864d2808d134a0972000c1230001) (q (ReplayFast.packedGroup 2 0x14000800700aa013c069809c801301540258003000e013c078800903ee017a003c0050092000c3944005800a01a42598000800b011425d8000800712b4000c019001a00740238055000e12ac034800f01520044002804b00060154003800100160fb426085d5100a041c06b81130de9003e00380010956) (ReplayFast.packedGroup 1 0x11c000800700aa013c13480050006001c02a804f0732198a002c00500aa002c00480a88017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h92 h94 h122 h125 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1557,Z2681,Z3900⟩,⟨(R u90 (R u74 Z472 74) 90),Z1865,Z2855,(R Z3973 u14 14)⟩,⟨Z787,(R (R Z2164 u105 105) u122 122),Z3257,Z4056⟩,⟨Z1129,Z2434,Z3665,Z4126⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1589,(R u37 Z2710 37),Z3922⟩,⟨Z538,(R u101 Z1896 101),(R Z2906 u128 128),Z3990⟩,⟨(R u90 (R u82 Z892 82) 90),Z2257,Z3384,Z4072⟩,⟨Z1187,Z2541,Z3754,Z4142⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1656 u94 94) u128 128),Z2773,(R Z3939 u14 14)⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1938 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4007⟩,⟨Z952,(R u101 Z2317 101),Z3469,Z4091⟩,⟨Z1217,(R (R Z2642 u113 113) u123 123),Z3823,Z4158⟩⟩,⟨⟨(R u7 Z343 7),(R Z1761 u66 66),Z2801,Z3956⟩,⟨(R u71 Z739 71),Z2034,Z3158,Z4040⟩,⟨(R Z1021 u92 92),Z2369,Z3616,Z4109⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2659,Z3866,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1562,Z2685,Z3906⟩,⟨(R u90 (R u74 Z482 74) 90),(R u37 Z1873 37),(R Z2880 u64 64),(R Z3977 u14 14)⟩,⟨Z796,Z2203,Z3321,Z4060⟩,⟨(R u7 Z1146 7),(R (R Z2456 u44 44) u64 64),Z3690,Z4130⟩⟩,⟨⟨Z158,Z1603,(R u125 (R u101 Z2734 101) 125),Z3926⟩,⟨Z551,Z1905,(R Z2911 u128 128),Z3994⟩,⟨(R u90 (R u82 Z901 82) 90),Z2263,Z3390,Z4076⟩,⟨Z1194,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3761,Z4146⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1666 1) 37),Z2783,Z3944⟩,⟨(R u74 Z679 74),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4011⟩,⟨Z966,Z2335,Z3509,Z4096⟩,⟨Z1225,Z2647,Z3829,Z4162⟩⟩,⟨⟨(R u71 Z366 71),Z1799,Z2806,(R Z3960 u14 14)⟩,⟨(R u71 Z746 71),Z2051,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4044⟩,⟨Z1032,Z2375,Z3620,Z4113⟩,⟨(R (R Z1470 u25 25) u61 61),Z2663,Z3875,(R (R Z1470 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1580,Z2691,Z3910⟩,⟨Z494,(R u37 Z1883 37),(R Z2884 u64 64),Z3982⟩,⟨Z801,(R (R Z2220 u105 105) u123 123),Z3331,Z4064⟩,⟨(R u71 Z1163 71),Z2462,Z3708,Z4134⟩⟩,⟨⟨Z186,(R Z1627 u28 28),Z2758,Z3931⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1913 37),(R u59 (R u57 Z3003 57) 59),Z3998⟩,⟨Z917,Z2267,Z3427,Z4083⟩,⟨Z1199,(R (R Z2588 u113 113) u122 122),Z3778,Z4150⟩⟩,⟨⟨(R u71 Z322 71),Z1712,Z2790,Z3948⟩,⟨Z705,(R u101 (R u71 Z1997 71) 101),(R u125 (R u121 Z3137 121) 125),Z4015⟩,⟨(R (R Z991 u18 18) u28 28),Z2356,Z3515,Z4101⟩,⟨Z1229,Z2651,Z3854,Z4166⟩⟩,⟨⟨Z386,Z1830,Z2832,(R Z3965 u14 14)⟩,⟨Z764,Z2057,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4048⟩,⟨(R Z1075 u69 69),Z2408,Z3645,Z4117⟩,⟨Z1502,Z2667,Z3879,Z1502⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1584,Z2696,Z3916⟩,⟨Z519,(R u101 Z1890 101),Z2892,Z3986⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2252,Z3339,Z4068⟩,⟨(R u71 Z1174 71),(R Z2484 u128 128),Z3715,Z4138⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z1632 u28 28) u64 64),Z2767,Z3935⟩,⟨Z579,(R u101 Z1934 101),(R u59 (R u57 Z3013 57) 59),Z4003⟩,⟨Z926,Z2273,Z3436,Z4087⟩,⟨Z1210,Z2627,Z3801,Z4154⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1735,Z2795,Z3952⟩,⟨(R u7 Z716 7),Z2025,(R u125 (R u121 Z3144 121) 125),Z4036⟩,⟨(R Z995 u28 28),Z2362,Z3610,Z4105⟩,⟨Z1384,Z2655,Z3861,Z1384⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z1844 u44 44),Z2839,(R Z3969 u14 14)⟩,⟨Z776,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64),Z4052⟩,⟨Z1100,Z2418,Z3656,Z4121⟩,⟨Z1553,Z2677,Z3896,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1558,Z2682,Z3901⟩,⟨(R u90 (R u74 Z476 74) 90),Z1867,Z2856,(R Z3974 u14 14)⟩,⟨Z788,Z2170,(R (R Z3262 u123 123) u128 128),Z4057⟩,⟨(R u7 Z1135 7),Z2435,Z3668,Z4127⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1592,(R u37 Z2716 37),Z3923⟩,⟨Z540,(R u101 Z1898 101),(R Z2907 u128 128),Z3991⟩,⟨(R u82 Z894 82),Z2258,Z3385,Z4073⟩,⟨Z1189,Z2553,Z3756,Z4143⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1657 u92 92) u128 128),Z2776,Z3940⟩,⟨Z628,(R u101 Z1939 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4008⟩,⟨Z958,Z2329,Z3470,Z4092⟩,⟨Z1222,(R (R Z2644 u113 113) u123 123),Z3824,Z4159⟩⟩,⟨⟨(R u7 Z344 7),Z1765,Z2802,Z3957⟩,⟨(R u71 Z740 71),Z2035,Z3178,Z4041⟩,⟨Z1023,Z2370,Z3617,Z4110⟩,⟨(R (R Z1393 u89 89) u123 123),Z2660,Z3868,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1563,Z2687,Z3907⟩,⟨(R u90 (R u74 Z485 74) 90),(R u37 Z1875 37),(R Z2881 u64 64),(R Z3978 u14 14)⟩,⟨Z798,Z2205,Z3322,Z4061⟩,⟨(R u7 Z1148 7),(R (R Z2458 u44 44) u64 64),Z3691,Z4131⟩⟩,⟨⟨Z159,Z1605,(R u125 (R u101 Z2740 101) 125),Z3927⟩,⟨(R (R Z568 u10 10) u44 44),(R u37 Z1906 37),(R u59 (R u57 Z3000 57) 59),Z3995⟩,⟨(R u90 (R u82 Z905 82) 90),Z2264,Z3401,Z4077⟩,⟨Z1195,(R (R Z2567 u18 18) u58 58),Z3762,Z4147⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2784,Z3945⟩,⟨(R u74 Z691 74),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4012⟩,⟨Z970,Z2341,Z3510,Z4097⟩,⟨Z1226,Z2648,Z3830,Z4163⟩⟩,⟨⟨(R u71 Z368 71),Z1813,Z2810,(R Z3961 u14 14)⟩,⟨(R u71 Z748 71),Z2052,(R (R Z3183 u58 58) u61 61),Z4045⟩,⟨Z1041,Z2382,Z3632,Z4114⟩,⟨(R (R Z1473 u25 25) u61 61),Z2664,Z3876,(R (R Z1473 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z1581,Z2692,Z3912⟩,⟨Z496,(R u37 Z1885 37),(R Z2885 u64 64),Z3983⟩,⟨Z803,(R (R Z2222 u105 105) u123 123),Z3333,Z4065⟩,⟨(R u71 Z1165 71),Z2468,Z3710,Z4135⟩⟩,⟨⟨Z187,(R (R Z1628 u28 28) u64 64),Z2762,Z3932⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u37 Z1915 37),(R u59 (R u57 Z3010 57) 59),Z4000⟩,⟨Z918,Z2268,Z3432,Z4084⟩,⟨Z1200,Z2594,Z3780,Z4151⟩⟩,⟨⟨(R u71 Z330 71),Z1726,Z2791,Z3949⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1999 71) 101),(R u125 (R u121 Z3138 121) 125),Z4016⟩,⟨(R (R Z992 u18 18) u28 28),Z2358,Z3531,Z4102⟩,⟨Z1231,Z2652,Z3858,Z4167⟩⟩,⟨⟨Z387,(R Z1839 u44 44),Z2833,(R Z3966 u14 14)⟩,⟨Z765,Z2059,Z3211,Z4049⟩,⟨Z1076,Z2409,Z3651,Z4118⟩,⟨Z1504,Z2674,Z3880,Z1504⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1585,Z2697,Z3919⟩,⟨Z525,(R u101 Z1891 101),Z2897,Z3987⟩,⟨(R u82 (R u65 Z840 65) 82),Z2254,Z3341,Z4069⟩,⟨(R u71 Z1175 71),(R Z2485 u128 128),Z3716,Z4139⟩⟩,⟨⟨Z287,(R (R Z1653 u92 92) u94 94),Z2768,Z3936⟩,⟨(R Z597 u92 92),(R u101 Z1935 101),(R u59 (R u57 Z3014 57) 59),Z4004⟩,⟨Z945,Z2275,Z3437,Z4088⟩,⟨Z1212,Z2630,Z3806,Z4155⟩⟩,⟨⟨Z334,Z1750,Z2796,Z3953⟩,⟨(R u7 Z722 7),Z2028,(R u125 (R u121 Z3149 121) 125),Z4037⟩,⟨(R (R Z996 u18 18) u28 28),Z2365,Z3613,Z4106⟩,⟨(R (R Z1388 u89 89) u92 92),Z2656,Z3862,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1845,Z2841,(R Z3970 u14 14)⟩,⟨Z777,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R u125 Z3251 125),Z4053⟩,⟨(R Z1102 u18 18),Z2427,Z3658,Z4123⟩,⟨Z1554,Z2678,(R Z3897 u14 14),Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1559,Z2683,Z3902⟩,⟨(R u90 (R u74 Z478 74) 90),Z1868,Z2858,(R Z3975 u14 14)⟩,⟨Z790,(R (R Z2192 u41 41) u44 44),Z3318,Z4058⟩,⟨(R u7 Z1137 7),Z2444,Z3670,Z4128⟩⟩,⟨⟨Z141,Z1597,(R (R Z2722 u49 49) u61 61),Z3924⟩,⟨Z541,(R u101 Z1899 101),(R Z2909 u128 128),Z3992⟩,⟨(R u90 (R u82 Z895 82) 90),Z2259,Z3386,Z4074⟩,⟨Z1191,(R (R Z2562 u49 49) u58 58),Z3759,Z4144⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2780,Z3941⟩,⟨Z635,(R u101 Z1941 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4009⟩,⟨Z961,Z2330,Z3475,Z4094⟩,⟨Z1223,(R Z2645 u123 123),Z3827,Z4160⟩⟩,⟨⟨(R u71 Z363 71),Z1773,Z2804,Z3958⟩,⟨(R u71 Z742 71),Z2048,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4042⟩,⟨Z1025,Z2371,Z3618,Z4111⟩,⟨Z1447,Z2661,Z3873,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1571,Z2688,Z3908⟩,⟨(R u74 (R Z488 u66 66) 74),(R u37 Z1879 37),Z2882,(R Z3979 u14 14)⟩,⟨Z799,(R (R Z2217 u105 105) u123 123),Z3327,Z4062⟩,⟨(R u7 Z1149 7),(R (R Z2460 u44 44) u64 64),Z3696,Z4132⟩⟩,⟨⟨Z161,Z1606,Z2753,Z3928⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u37 Z1907 37),(R u59 (R u57 Z3001 57) 59),Z3996⟩,⟨(R u90 (R u82 Z908 82) 90),Z2265,Z3403,Z4078⟩,⟨Z1196,(R u82 Z2580 82),Z3763,Z4148⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1692 65) 101),Z2786,Z3946⟩,⟨(R u74 Z696 74),(R u37 (R u7 Z1974 7) 37),(R u125 (R u121 Z3132 121) 125),Z4013⟩,⟨Z976,Z2346,Z3512,Z4098⟩,⟨Z1227,Z2649,Z3831,Z4164⟩⟩,⟨⟨(R u71 Z369 71),Z1814,Z2811,(R Z3963 u14 14)⟩,⟨(R u71 Z749 71),Z2053,(R (R Z3184 u58 58) u64 64),Z4046⟩,⟨Z1051,Z2385,Z3635,Z4115⟩,⟨(R u125 Z1489 125),Z2665,Z3877,(R u125 Z1489 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1582,Z2693,Z3913⟩,⟨Z499,(R u37 (R Z1888 u5 5) 37),Z2886,Z3984⟩,⟨Z804,Z2250,Z3335,Z4066⟩,⟨(R u71 Z1167 71),Z2470,Z3712,Z4136⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1629 u28 28) u64 64),Z2764,Z3933⟩,⟨(R u74 Z573 74),(R u101 Z1932 101),(R u59 (R u57 Z3011 57) 59),Z4001⟩,⟨Z919,Z2269,Z3433,Z4085⟩,⟨Z1201,(R u59 Z2614 59),Z3782,Z4152⟩⟩,⟨⟨(R u71 Z331 71),Z1729,Z2793,Z3950⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),(R u125 (R u121 Z3142 121) 125),Z4034⟩,⟨(R Z993 u18 18),Z2359,Z3534,Z4103⟩,⟨Z1341,Z2653,Z3859,Z1341⟩⟩,⟨⟨(R u1 Z398 1),(R Z1842 u44 44),Z2834,(R Z3967 u14 14)⟩,⟨Z768,Z2060,(R u59 Z3229 59),Z4050⟩,⟨(R Z1097 u18 18),Z2411,Z3653,Z4119⟩,⟨Z1509,Z2675,Z3881,Z1509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1586,Z2699,Z3920⟩,⟨Z529,(R u101 Z1892 101),Z2898,Z3988⟩,⟨(R u82 (R u65 Z843 65) 82),Z2255,Z3372,Z4070⟩,⟨Z1182,(R Z2486 u128 128),Z3746,Z4140⟩⟩,⟨⟨Z288,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2770,Z3937⟩,⟨Z599,(R u101 Z1936 101),(R u59 (R u57 Z3015 57) 59),Z4005⟩,⟨Z947,(R u37 Z2285 37),Z3439,Z4089⟩,⟨Z1213,Z2639,Z3816,Z4156⟩⟩,⟨⟨(R u7 Z335 7),Z1755,Z2798,Z3954⟩,⟨(R u7 Z725 7),Z2030,(R u125 (R u121 Z3150 121) 125),Z4038⟩,⟨(R u82 Z997 82),Z2367,Z3614,Z4107⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2657,Z3863,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z1849,Z2843,(R Z3971 u14 14)⟩,⟨(R Z780 u14 14),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u125 Z3252 125),Z4054⟩,⟨(R u82 Z1115 82),Z2430,Z3661,Z4124⟩,⟨Z1555,Z2679,(R Z3898 u14 14),Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1560,Z2684,Z3905⟩,⟨(R u74 Z479 74),Z1870,Z2859,(R Z3976 u14 14)⟩,⟨Z794,Z2201,Z3319,Z4059⟩,⟨(R u7 Z1143 7),Z2450,Z3689,Z4129⟩⟩,⟨⟨Z155,Z1598,(R u101 Z2729 101),Z3925⟩,⟨Z546,(R u101 (R Z1904 u69 69) 101),(R Z2910 u128 128),Z3993⟩,⟨(R u90 (R u82 Z899 82) 90),Z2261,Z3388,Z4075⟩,⟨Z1193,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3760,Z4145⟩⟩,⟨⟨(R u7 Z315 7),Z1659,Z2781,Z3943⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4010⟩,⟨Z964,Z2332,Z3477,Z4095⟩,⟨Z1224,(R (R Z2646 u113 113) u123 123),Z3828,Z4161⟩⟩,⟨⟨(R u71 Z364 71),Z1791,Z2805,Z3959⟩,⟨(R u71 Z745 71),Z2049,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4043⟩,⟨Z1028,Z2372,Z3619,Z4112⟩,⟨(R (R Z1469 u25 25) u61 61),Z2662,Z3874,(R (R Z1469 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1579,Z2690,Z3909⟩,⟨Z493,(R u37 Z1880 37),(R Z2883 u64 64),Z3980⟩,⟨Z800,(R (R Z2219 u105 105) u123 123),Z3328,Z4063⟩,⟨(R u71 Z1161 71),(R (R Z2461 u44 44) u64 64),Z3707,Z4133⟩⟩,⟨⟨Z185,Z1614,Z2755,Z3930⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u37 Z1910 37),(R u59 (R u57 Z3002 57) 59),Z3997⟩,⟨(R u82 (R Z913 u66 66) 82),Z2266,Z3424,Z4080⟩,⟨Z1197,(R u82 Z2586 82),Z3776,Z4149⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1698 65) 101),Z2788,Z3947⟩,⟨(R Z702 u94 94),(R u101 (R u71 Z1988 71) 101),(R u125 (R u121 Z3136 121) 125),Z4014⟩,⟨Z989,(R Z2351 u14 14),Z3514,Z4100⟩,⟨Z1228,Z2650,Z3832,Z4165⟩⟩,⟨⟨(R u71 Z370 71),Z1818,Z2831,(R Z3964 u14 14)⟩,⟨Z758,Z2054,(R u125 Z3192 125),Z4047⟩,⟨(R Z1072 u69 69),Z2388,Z3641,Z4116⟩,⟨(R (R Z1494 u89 89) u94 94),Z2666,Z3878,(R (R Z1494 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1583,Z2695,Z3914⟩,⟨Z503,(R u101 Z1889 101),Z2889,Z3985⟩,⟨Z811,Z2251,Z3337,Z4067⟩,⟨(R u71 Z1172 71),(R Z2482 u128 128),Z3713,Z4137⟩⟩,⟨⟨Z247,(R (R Z1631 u28 28) u64 64),Z2766,Z3934⟩,⟨(R u74 Z576 74),(R u101 Z1933 101),(R u59 (R u57 Z3012 57) 59),Z4002⟩,⟨Z922,Z2271,Z3434,Z4086⟩,⟨Z1202,Z2626,Z3783,Z4153⟩⟩,⟨⟨(R u71 Z332 71),Z1732,Z2794,Z3951⟩,⟨(R u7 Z713 7),Z2011,(R u125 (R u121 Z3143 121) 125),Z4035⟩,⟨(R (R Z994 u18 18) u28 28),Z2361,Z3589,Z4104⟩,⟨(R u59 Z1360 59),Z2654,Z3860,(R u59 Z1360 59)⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R Z1843 u44 44),Z2837,(R Z3968 u14 14)⟩,⟨Z775,Z2117,(R u59 Z3230 59),Z4051⟩,⟨(R Z1098 u18 18),Z2414,Z3654,Z4120⟩,⟨Z1515,Z2676,Z3895,Z1515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1588,(R u37 Z2703 37),Z3921⟩,⟨Z535,(R u101 Z1895 101),Z2901,Z3989⟩,⟨(R u65 Z849 65),Z2256,Z3382,Z4071⟩,⟨Z1184,(R Z2487 u128 128),Z3752,Z4141⟩⟩,⟨⟨Z293,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2771,Z3938⟩,⟨Z618,(R u101 Z1937 101),Z3052,Z4006⟩,⟨Z948,(R u125 (R u101 Z2316 101) 125),Z3443,Z4090⟩,⟨Z1215,(R (R Z2641 u113 113) u123 123),Z3820,Z4157⟩⟩,⟨⟨(R u7 Z339 7),(R Z1760 u66 66),Z2799,Z3955⟩,⟨(R u71 Z736 71),Z2033,(R u125 Z3155 125),Z4039⟩,⟨(R u82 Z1000 82),Z2368,Z3615,Z4108⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2658,Z3864,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z1851,Z2850,(R Z3972 u14 14)⟩,⟨(R Z782 u14 14),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u125 Z3253 125),Z4055⟩,⟨(R Z1126 u94 94),Z2432,Z3663,Z4125⟩,⟨Z1556,Z2680,Z3899,Z1556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
