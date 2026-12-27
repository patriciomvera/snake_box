import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1106032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 1477220814650114056) (lf 62129722662957)) (node (node (lf 647215) (lf 102266124582956) (lf 647215) (lf 647215)) (lf 130303739076749) (lf 5839151123) (lf 2089198)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148056213) (lf 1794139) (lf 3473719)) (node (node (lf 10805829783) (lf 15435956326) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 6778806307) (lf 3424613))) (node (node (node (lf 4630683653) (lf 10201194520) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 18143619768329) (lf 2080963) (lf 18143619768329) (lf 18143619768329)) (lf 16711590041) (lf 68725987057741) (lf 3547567)) (node (lf 53330676293657) (lf 1597507) (lf 1062977070778040516) (lf 3482023))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 12618104422856248672278) (lf 3277077)) (node (node (lf 10404369013426501156891) (lf 1695856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104466155454634) (lf 123709890863261) (lf 3342667)) (node (lf 7084274890716363292816) (lf 55531042021381) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833058) (lf 53331750363153) (lf 7986798679)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 119311441666201) (lf 3309863)) (node (node (lf 121506572230805) (lf 125358687682646) (lf 121506572230805) (lf 121506572230805)) (lf 8389140533) (lf 53332690051105) (lf 3277149)) (node (lf 15235113123) (lf 1630279) (lf 136904835899561) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 128106595147973) (lf 68726792429613)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 14698602707) (lf 17114710206)) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (lf 7986470951) (lf 14832853203) (lf 3244349)) (node (node (lf 12819095703) (lf 2031728) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 15369789603) (lf 3359079))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 119860593524930) (lf 139654017630414)) (node (node (lf 14026940553) (lf 109963242962996) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 121510599237829) (lf 3227913)) (node (node (lf 1261021641035644936) (lf 123158724870216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711491737) (lf 68725718556701) (lf 3211591)) (node (lf 88521357631641) (lf 811075) (lf 1062977070777794724) (lf 3391859))) (node (node (node (lf 22541666164741) (lf 116558702215196) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 663631) (lf 974899)) (node (node (lf 29138736029715) (lf 12482895930) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 118761685926038) (lf 3473689)) (node (node (lf 120407060603027) (lf 16913129596) (lf 120407060603027) (lf 120407060603027)) (lf 4362559541) (lf 139103053717661) (lf 3375445)) (node (lf 1335331) (lf 125907840344261) (lf 1071984270166999238) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 11274936360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 16712007896)) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 123709622493337) (lf 3457321)) (node (node (lf 990879889489084564) (lf 17047404630) (lf 990879889489084564) (lf 990879889489084564)) (lf 3557138461) (lf 1585320401457250336) (lf 3277151)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 1117020816129196200) (lf 1105987)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 7969930299079227113608) (lf 139104127393965)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 1744981) (lf 3252619)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 1396180759832051734) (lf 1810525) (lf 3277119)) (node (node (lf 53328528793625) (lf 2081016) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 59930162274341) (lf 3359083))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 6241755205) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189365801) (lf 990910679573217428) (lf 3244303)) (node (node (lf 10805780631) (lf 138551887888456) (lf 10805780631) (lf 10805780631)) (lf 136352328122520) (lf 123709890977949) (lf 3408201)) (node (lf 88521223381137) (lf 1859779) (lf 61029808136231) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 126454307012636) (lf 40134926016521) (lf 40134926016521)) (lf 1333088032240467976) (lf 1712335) (lf 811091)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 123709622509781) (lf 3178785)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959857197) (lf 9298167940976811278492) (lf 3490133)) (node (lf 87650737709102135901454371) (lf 125908377247941) (lf 1071983720075411622) (lf 10470088732))) (node (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1008921229322191048) (lf 2072701)) (node (node (lf 99516071190661) (lf 126456722931776) (lf 99516071190661) (lf 99516071190661)) (lf 837768498751226002) (lf 136904298930377) (lf 3178801)) (node (node (lf 1302559) (lf 16644833376) (lf 1302559) (lf 1302559)) (lf 11658630516849915559964) (lf 1013430876934635680) (lf 3408225)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 109412288176133265261609002) (lf 1695879)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 8560262142083443753096) (lf 138554371571884)) (node (node (lf 3288473609) (lf 11543642156) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 963857191810515078) (lf 2031811) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953493657) (lf 51133398294557) (lf 3440961)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 1603340847750348836) (lf 3375473))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 6912532515) (lf 15906513101) (lf 1657386792662171696)) (node (node (lf 10403094675) (lf 12080513076) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 1761367) (lf 3358995)) (node (node (lf 14563942553) (lf 14362001487) (lf 14563942553) (lf 14563942553)) (lf 105015911276715) (lf 123709890928845) (lf 3539273)) (node (lf 123705863938193) (lf 55531042054213) (lf 13208400238163494748198) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 17046929436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637749925) (lf 53331750395977) (lf 1859795)) (node (node (lf 46732801155093) (lf 16644522042) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912512144) (lf 123709622509769) (lf 3178789)) (node (node (lf 88521223397525) (lf 16644735060) (lf 88521223397525) (lf 88521223397525)) (lf 8389091373) (lf 12913153249393756454942) (lf 3424599)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 136904835915977) (lf 11543830572))) (node (node (node (lf 253969) (lf 16644374568) (lf 253969) (lf 253969)) (lf 95119232770189) (lf 5839167571) (lf 2072812)) (node (node (lf 117110136348821) (lf 17047224384) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 8265118743802991411352) (lf 3506485)) (node (node (lf 4228112407) (lf 15301738596) (lf 4228112407) (lf 4228112407)) (lf 4362592315) (lf 1013430876934635680) (lf 3514795)) (node (lf 55528088969221) (lf 44535120453641) (lf 68726792478821) (lf 15033171975))))) (node (node (node (node (node (lf 1106053) (lf 2031623) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 1477224663142154248) (lf 68727060930637)) (node (node (lf 9961593105864873607174) (lf 105564659515436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 14430150867) (lf 17114710206)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 99517749035156) (lf 6376104027) (lf 3506487)) (node (node (lf 12819112095) (lf 16644882534) (lf 12819112095) (lf 12819112095)) (lf 11732417495893935505438) (lf 7181492323) (lf 3457381))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855906) (lf 1679555) (lf 13503521126143666798638)) (node (node (lf 14026940557) (lf 105565196386356) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 119311307530437) (lf 3514795)) (node (node (lf 18143619751945) (lf 13422420040) (lf 18143619751945) (lf 18143619751945)) (lf 12953395353) (lf 68725987057693) (lf 3178821)) (node (lf 53330676293649) (lf 565315) (lf 1062977070778040484) (lf 3506545))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 127005338427555) (lf 14832738445) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 12618104419007622332438) (lf 3375385)) (node (node (lf 102815008792731) (lf 2031695) (lf 102815008792731) (lf 102815008792731)) (lf 104466155454618) (lf 139103322218653) (lf 3211601)) (node (lf 8265006124671624773784) (lf 97926090784102505085681668) (lf 131407143526599) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 62127843385361) (lf 974951)) (node (node (lf 99516071190675) (lf 109964048269376) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 136903762043033) (lf 3375401)) (node (node (lf 88521223348365) (lf 14362214486) (lf 88521223348365) (lf 88521223348365)) (lf 4362444829) (lf 53332689952801) (lf 3162463)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 128108474212521) (lf 12885426183)))) (node (node (node (node (lf 1204359) (lf 2080775) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 128107668906183) (lf 139104127590605)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 14430134419) (lf 3162371)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 7986470935) (lf 14832853147) (lf 3309885)) (node (node (lf 855771900802187414) (lf 16912449648) (lf 855771900802187414) (lf 855771900802187414)) (lf 140200686117039) (lf 15504007331) (lf 3408231))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 1679437) (lf 131407076245678)) (node (node (lf 11879587985) (lf 12080242740) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 121510599237781) (lf 3326217)) (node (node (lf 1261025489527685128) (lf 125357748158536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105565197238424) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 106113677910173) (lf 1614019) (lf 1892455) (lf 3424627))) (node (node (node (lf 40133852209157) (lf 117658213859356) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 647239) (lf 1007715)) (node (node (lf 46730922074131) (lf 13893058618) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 972895731106496662) (lf 3490073)) (node (node (lf 120409073885339) (lf 2080847) (lf 120409073885339) (lf 120409073885339)) (lf 4362559533) (lf 139103053652125) (lf 3391829)) (node (lf 2617548835) (lf 125908377215173) (lf 1071984270166999206) (lf 10200743943))) (node (node (node (lf 7379454317793297612932) (lf 13892911144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 95669055742114) (lf 123709085556937) (lf 8389615723)) (node (node (lf 86321931657349) (lf 117660629778496) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 136903762026697) (lf 3506473)) (node (node (lf 990879889489084556) (lf 125359358771296) (lf 990879889489084556) (lf 990879889489084556)) (lf 8389042221) (lf 1585320401323032608) (lf 3318163)) (node (lf 55528088969251) (lf 127008023060679) (lf 1117020815994978472) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 8560226109437932765320) (lf 138554371768524)) (node (node (lf 927837191354318982) (lf 123156845821996) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 51132995625029) (lf 3260675)) (node (node (lf 711652314142883974) (lf 917571) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396180759026647062) (lf 53332555817045) (lf 3350935)) (node (node (lf 53330676293663) (lf 17047715964) (lf 53330676293663) (lf 53330676293663)) (lf 1144019871287591070) (lf 1603340847750594628) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 17046896664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154452519) (lf 7315497029) (lf 62129856716849)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 972894631594852500) (lf 3260687)) (node (node (lf 14563877015) (lf 17047289928) (lf 14563877015) (lf 14563877015)) (lf 1116998272785121432) (lf 139103053766869) (lf 3424585)) (node (lf 106113677893785) (lf 1613893) (lf 65427854647335) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 10469900316) (lf 40134926082057) (lf 40134926082057)) (lf 1333091880732508168) (lf 1695943) (lf 811059)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 119311441764553) (lf 3244321)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959857181) (lf 53332690034775) (lf 3539285)) (node (lf 11208532131) (lf 117111747289221) (lf 136904835916005) (lf 11274616839))) (node (node (node (lf 95118293049477) (lf 125355600674856) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 941365585509941392) (lf 8389615709)) (node (node (lf 117110136316053) (lf 12885819456) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 123709622395033) (lf 3375413)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 11658900736126495326236) (lf 123709823844512) (lf 3440993)) (node (lf 55528357437477) (lf 1646665) (lf 1941613) (lf 14228185172)))) (node (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 647245) (lf 1957999)) (node (node (lf 5435957257) (lf 16644407340) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 16711688373) (lf 53332555767885) (lf 3473729)) (node (lf 53330676293661) (lf 12953575601) (lf 130307766132963) (lf 3408241))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 6912598055) (lf 14832738501) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 16644472884) (lf 12013707411) (lf 12013707411)) (lf 62125695672361) (lf 52232641372183) (lf 3424531)) (node (node (lf 14563877001) (lf 15033172047) (lf 14563877001) (lf 14563877001)) (lf 105015911276699) (lf 139103322218709) (lf 3195211)) (node (lf 123708011454621) (lf 46734143692805) (lf 13208400242012120989734) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 94569274638376) (lf 84122371432581) (lf 84122371432581)) (lf 15637815465) (lf 62127843418185) (lf 1859763)) (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 136904298930391) (lf 3309861)) (node (node (lf 88521223397517) (lf 138552693194836) (lf 88521223397517) (lf 88521223397517)) (lf 8389091357) (lf 12913148743045081579550) (lf 3473751)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 136904835915945) (lf 12080021511))) (node (node (node (lf 647185) (lf 138549740404776) (lf 647185) (lf 647185)) (lf 130303739125925) (lf 6107603027) (lf 2072796)) (node (node (lf 117110136283269) (lf 13422362691) (lf 117110136283269) (lf 117110136283269)) (lf 12148170917) (lf 9150562459341049888920) (lf 3522869)) (node (node (lf 6375596055) (lf 16644866148) (lf 6375596055) (lf 6375596055)) (lf 4362592303) (lf 1859683) (lf 3539297)) (node (lf 55528894341157) (lf 1477224663142154308) (lf 59930565189677) (lf 15033491552))))) (node (node (node (node (node (lf 1204357) (lf 2031751) (lf 1204357) (lf 1204357)) (lf 99517145063587) (lf 1477224663142137864) (lf 68727060930605)) (node (node (lf 1187975) (lf 11543273516) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 14698586323) (lf 2089150)) (node (node (lf 1677910035) (lf 14362001475) (lf 1677910035) (lf 1677910035)) (lf 4228276263) (lf 6241869851) (lf 3522871)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 6913024035) (lf 3506533))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 10805715081) (lf 12080144436) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 121510330785989) (lf 3547567)) (node (node (lf 10330320810210796666888) (lf 116561655005256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711688361) (lf 68725718556749) (lf 3195205)) (node (lf 87046200935750735069642768) (lf 581699) (lf 1044961022799544484) (lf 3539313))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 783718705347707014) (lf 15906480269) (lf 974947)) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 12618104422856248573974) (lf 3408153)) (node (node (lf 120407194837147) (lf 2031823) (lf 120407194837147) (lf 120407194837147)) (lf 104466155389082) (lf 139103053717709) (lf 3244369)) (node (lf 8265006124671624741008) (lf 97926681079912863791333380) (lf 131407143526567) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 62128917192721) (lf 974935)) (node (node (lf 99516339626131) (lf 12885549120) (lf 99516339626131) (lf 99516339626131)) (lf 417811) (lf 123709622493385) (lf 3408169)) (node (node (lf 121506572181645) (lf 16644751446) (lf 121506572181645) (lf 121506572181645)) (lf 8389140525) (lf 1585320401457348688) (lf 3211615)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 136904835670185) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 2080903) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 128107668971721) (lf 139104127590573)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14698569875) (lf 3195139)) (node (node (lf 5838675991) (lf 15302418532) (lf 5838675991) (lf 5838675991)) (lf 1396149972701069334) (lf 14698569883) (lf 3326269)) (node (node (lf 1318945) (lf 2080880) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 1035953273856082082) (lf 3457383))) (node (node (node (lf 11074183301) (lf 10201464856) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 5436448837) (lf 139654017433774)) (node (node (lf 14027071633) (lf 13893009460) (lf 14027071633) (lf 14027071633)) (lf 8781505959783715651750) (lf 121510330671253) (lf 3162383)) (node (node (lf 1261025489527668744) (lf 13422690376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136352328220824) (lf 123709890978005) (lf 3342663)) (node (lf 123705863954589) (lf 1630403) (lf 65428391780423) (lf 3473779))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 778319) (lf 1007699)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 118761685827734) (lf 3522841)) (node (node (lf 120409073868947) (lf 2080975) (lf 120409073868947) (lf 120409073868947)) (lf 4362559517) (lf 9298167940976811344076) (lf 3424597)) (node (lf 6644080675) (lf 117111478853765) (lf 1044962122311188646) (lf 10201653272))) (node (node (node (lf 86321394720901) (lf 116559507521576) (lf 86321394720901) (lf 86321394720901)) (lf 102266259734699) (lf 123709085556881) (lf 8389615707)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 119311307448473) (lf 3522857)) (node (node (lf 990878240020267148) (lf 126458870415456) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389042205) (lf 123709890961617) (lf 3342687)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 7449976939) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 8560262138234951729288) (lf 138554371768492)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 46734814781461) (lf 3285391)) (node (node (lf 963853893275631750) (lf 1597552) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396180759831953430) (lf 68725987057755) (lf 3375425)) (node (lf 18143888220177) (lf 1581121) (lf 1603340847750594596) (lf 3285391))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 14027432133) (lf 62129722499121)) (node (node (lf 82814444134824463330082835) (lf 125356405981236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 990909030104334484) (lf 3293455)) (node (node (lf 10268876937) (lf 14227767375) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 121510733455517) (lf 3457353)) (node (lf 123705863938201) (lf 46734412161093) (lf 13208400242012121219142) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 16644276252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1333091880732491784) (lf 1958095) (lf 679987)) (node (node (lf 29138736029701) (lf 126456320278586) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 136903762043093) (lf 3326241)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 8389091381) (lf 53332690001951) (lf 3359063)) (node (lf 11476967587) (lf 125907840311429) (lf 128108608659657) (lf 11275395112))) (node (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 1008921229322190992) (lf 1711436586065690716)) (node (node (lf 99516339626117) (lf 16644571200) (lf 99516339626117) (lf 99516339626117)) (lf 3557187621) (lf 136904298930329) (lf 3391797)) (node (node (lf 4228128799) (lf 17047486560) (lf 4228128799) (lf 4228128799)) (lf 11658900732827557789724) (lf 123709823778976) (lf 3473761)) (node (lf 29139809902597) (lf 44535120453701) (lf 62129722712165) (lf 14362001415)))) (node (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 745551) (lf 62129856929895)) (node (node (lf 5436088337) (lf 138550008840236) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 18143619768341) (lf 16913031292) (lf 18143619768341) (lf 18143619768341)) (lf 12148088985) (lf 68725987057749) (lf 3506497)) (node (lf 35736342700049) (lf 12953575585) (lf 130307766132933) (lf 3441009))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 65426780905495) (lf 3490067)) (node (node (lf 7969714099905612644488) (lf 15301640271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 123709890928797) (lf 3244363)) (node (lf 123705863905425) (lf 55530236715013) (lf 131407277777123) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 62128917192781) (lf 1728691)) (node (node (lf 46732801122309) (lf 17047175226) (lf 46732801122309) (lf 46732801122309)) (lf 434227) (lf 123709622509721) (lf 3326245)) (node (node (lf 121506840682651) (lf 17047388244) (lf 121506840682651) (lf 121506840682651)) (lf 4362510381) (lf 1843297) (lf 3490135)) (node (lf 12013854883) (lf 8412670170696942895236) (lf 128108608430249) (lf 12080701492))) (node (node (node (lf 385055) (lf 17047027752) (lf 385055) (lf 385055)) (lf 130303739125901) (lf 5704933395) (lf 16980476124)) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170901) (lf 9150593986187843141784) (lf 3359031)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 4362592287) (lf 6913040483) (lf 3375461)) (node (lf 55528894275589) (lf 12101424440460528091144) (lf 68727060930661) (lf 15301927012))))) (node (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 119310502125765) (lf 68726792429645)) (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 14295916691) (lf 17114710206)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (lf 4228177943) (lf 6376087635) (lf 3359035)) (node (node (lf 12819095707) (lf 17047535718) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 15504023779) (lf 3539301))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 1794243) (lf 140203773452463)) (node (node (lf 11879456905) (lf 13087703092) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 117112149942421) (lf 3178761)) (node (node (lf 1261025489527685140) (lf 117661166649416) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711688345) (lf 51132995575837) (lf 3227973)) (node (lf 87046201075363972919820304) (lf 680003) (lf 1062975421309026468) (lf 3359091))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 1035923583082487942) (lf 8707854109071898083468) (lf 974931)) (node (node (lf 15944596496403) (lf 109963645616186) (lf 15944596496403) (lf 15944596496403)) (lf 91880723694654925561987088) (lf 118761685926086) (lf 3424537)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 102816283967642) (lf 121510330736797) (lf 3342673)) (node (lf 8265006124671490523280) (lf 117111747322053) (lf 131407143297191) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 109962437656616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 101553310987325458780586000) (lf 16712016089)) (node (node (lf 117108525670547) (lf 13893107776) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 136904298930389) (lf 3424553)) (node (node (lf 720662262378037388) (lf 138552827412566) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389140509) (lf 1585320401457348640) (lf 3244383)) (node (lf 24741763391523) (lf 98531217785703672605851654) (lf 1049465172316979368) (lf 1597447)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 8560262142083443769540) (lf 130307497500845)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 5838725143) (lf 15435874371) (lf 5838725143) (lf 5838725143)) (lf 1396180759832051750) (lf 120960977617050) (lf 3211583)) (node (node (lf 35736342749209) (lf 16913465468) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866543) (lf 1876069) (lf 3539303))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 2751782947) (lf 7315529805) (lf 62129856946257)) (node (node (lf 14027202705) (lf 116560312827956) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 990910679573217476) (lf 3211535)) (node (node (lf 88520954929301) (lf 16644636744) (lf 88520954929301) (lf 88520954929301)) (lf 136351522816152) (lf 139103322218715) (lf 3375433)) (node (lf 123705863954585) (lf 1728707) (lf 65428391780391) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 125354795368476) (lf 40133852274697) (lf 40133852274697)) (lf 1333091880732508196) (lf 909391) (lf 1007667)) (node (node (lf 15944596496389) (lf 117660227125306) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 118211594469526) (lf 3195163)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389140539) (lf 8265136760400524181660) (lf 3473749)) (node (lf 2886000675) (lf 125907571875973) (lf 1071984270166769830) (lf 10469212167))) (node (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 102266259726498) (lf 123709085524113) (lf 8389615675)) (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 136903762026649) (lf 3309867)) (node (node (lf 990879889489035404) (lf 15033303136) (lf 990879889489035404) (lf 990879889489035404)) (lf 8388976669) (lf 123709823844560) (lf 3375457)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 7449960547) (lf 1105999)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 8560262142083443769480) (lf 130307430383788)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 51132995510293) (lf 3293443)) (node (node (lf 963857191877664902) (lf 2031683) (lf 963857191877664902) (lf 963857191877664902)) (lf 12953493673) (lf 68725718605909) (lf 3408193)) (node (lf 35736342732825) (lf 4362592289) (lf 1603336999258325028) (lf 3309935))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 6912548903) (lf 14832771277) (lf 1657386792662171728)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 990910679573102740) (lf 3326223)) (node (node (lf 14563877013) (lf 14228774996) (lf 14563877013) (lf 14563877013)) (lf 94905178124557991190806554) (lf 139103053766813) (lf 3490121)) (node (lf 106113677893777) (lf 55530505183301) (lf 13208400242012121219110) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 138548935098396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879653543) (lf 1712209) (lf 13651140118577370775602)) (node (node (lf 46730922074117) (lf 12483166266) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 119311441764505) (lf 3457315)) (node (node (lf 2214830101) (lf 14227996756) (lf 2214830101) (lf 2214830101)) (lf 3959791645) (lf 52232909938719) (lf 3408215)) (node (lf 12013838499) (lf 125908377182341) (lf 128108608659625) (lf 11543085063))) (node (node (node (lf 918828891648401540) (lf 11275206696) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577771) (lf 1728595) (lf 16980476124)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 3557072917) (lf 136903761928345) (lf 3473717)) (node (node (lf 6375612447) (lf 126459138850916) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 123709555343520) (lf 3490145)) (node (lf 55528894308389) (lf 40136939708425) (lf 68727060930667) (lf 14362402902)))) (node (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 876623) (lf 62129856929839)) (node (node (lf 10805715085) (lf 17047060524) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 13745439023113) (lf 2080835) (lf 13745439023113) (lf 13745439023113)) (lf 16711590057) (lf 53332555767837) (lf 3522881)) (node (lf 53328528744465) (lf 106115624206496) (lf 128108474179749) (lf 3457393))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 13758931085) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 17047126068) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 12618104422856248672326) (lf 3227925)) (node (node (lf 1269787) (lf 917583) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 139103322218701) (lf 3260747)) (node (lf 123708011454609) (lf 55531042086981) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 102265856147496) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 62128917192777) (lf 15168323762)) (node (node (lf 83417800140907063963435012) (lf 12885450816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 136903762043081) (lf 3227943)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 4362510365) (lf 53332690051153) (lf 3539287)) (node (lf 12013887651) (lf 8412670172895966150788) (lf 136904835899593) (lf 12482723847))) (node (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 130304007577765) (lf 6107619411) (lf 16980476124)) (node (node (lf 7822122132367603810436) (lf 1597519) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517816152213) (lf 9150593986187708924056) (lf 3408183)) (node (node (lf 10805829787) (lf 17047519332) (lf 10805829787) (lf 10805829787)) (lf 4228341807) (lf 7181475939) (lf 3391845)) (node (lf 88253503491431971867082756) (lf 12101424440460528091144) (lf 62129722662989) (lf 15436144742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc424cac3cb095d 0xdf44cbc4c10caa 0x16da087c10f0aaa 0x10a24ccc23b0c42) (w 0x130a4cdc5370a96 0x267e332899d821a 0x23344d0c3b90931 0xe7a4d1c8c711a6)) (q (w 0x6b404949a58376 0xcf414349a78372 0x1ab43db86f09353 0x26ae3df86f48de3) (w 0x1cf24d6c53b0ced 0x4210868f0f66 0x14bc29f8428935f 0x26ce3df874a9363))) (q (q (w 0x151421449b58e2e 0x1a9438f49b78a66 0x26e624484ce8e3f 0x1bdc4ddc7a10f05) (w 0x1a3a4dfc595137b 0x1aba348c0010d22 0x4041868d0f72 0x270e3da87189383)) (q (w 0x896002800f0449 0x1c544e2c7c90df9 0x27263e48788938f 0x1ef24e5c48d0cbd) (w 0x75413747bd8f7e 0x2c24e6c28b050e 0x1a8c3a849cf808e 0x1d461d9849c8d47)))) (q (q (q (w 0x1ada4e8c483099d 0x1cb434dc0830d36 0x274e038828a8d6f 0xc4a4eac5110ce9) (w 0x275e33185b70ca6 0x1a9a4ecc0f90605 0x20c02c86ad0f6e 0x1e9e3d3865693b7)) (q (w 0x1be20dec1bd0125 0x1efc36249dd8d46 0x1bd609486f513bf 0x1bea4f0c483098d) (w 0x14c421446fb8d4a 0x8dc2db49e38a82 0x279e2f9867893cb 0x44a4f4c4850cbd))) (q (q (w 0x197a4f5c185017e 0x1e242db49ed890e 0x1c16352870493df 0x132a4f8c7bd0f35) (w 0x1efc3b849f38906 0x1dde3bc877693eb 0xddc34249f78e3a 0x27ee2a4867a93f3)) (q (w 0x12c24dbc9b70cf5 0x162432f49fd8a7a 0x196425185a493ff 0x280e22086189403) (w 0x108435787b90e75 0x1f243614a058106 0x281e09386fd8dfa 0x197a504c7c90f31))))) (q (q (q (q (w 0x16242d24a0b83b2 0x283e4e286e2941b 0x281c1894a118626 0x174c3344a138206) (w 0x13dc2708964942b 0xc8418e8878942f 0x23143f080149433 0x1e063da8780918b)) (q (w 0x24a50dc4870185 0x23d250ec7f3126e 0x22ea191c3290646 0x28861948a1f863a) (w 0x19fa481c9030029 0x183433c4a238c1a 0x1a7438b8398944b 0x27d43a5469d8efe))) (q (q (w 0x286a513c56b13eb 0x1ee43674a2981d2 0x28ae108825c8d9f 0x1272516c5110cf9) (w 0x1a7c3b94a2f88f2 0x105421a83de8d3f 0x12142584a31882e 0x28d61c486849467)) (q (w 0x1e6c3bfc7bf0efd 0xb3e1678092946f 0x28e63a587bf0f35 0x114c20b4a3b8c82) (w 0x1a8437b4a3d88a2 0xa740c18092947f 0x290e3cd86409483 0x29163c187a10e9d)))) (q (q (q (w 0xc3a523c3870125 0xeb420a4a4985ba 0xb7417c4a4b8756 0x10541e38474949b) (w 0x1e843e14a4f882e 0x293e5278a3094a3 0x11d2529c3eb0995 0x28f420a84170792)) (q (w 0x10f421d867694ab 0x28b62f98a2c94af 0x168a52cc5870b49 0xc0a52dc21b0c1a) (w 0x161c2d04a5d840e 0x2986151809294bf 0x298e17782ed0029 0x2272532c3770685))) (q (q (w 0xa12533c35d06c2 0xd844184a6984ce 0x29b6275866894d7 0x1e22537c9dd0939) (w 0x14742b547899412 0xe2c1c680929413 0x26de4db885694e3 0x19ea539c46b0af1)) (q (w 0x3bc09e4a758a86 0x19ea53cc4ed14ef 0xb2c0494a7b8a22 0xd1c0c18a6094fb) (w 0x29fe0bf8a618686 0x4f2523c385148d 0x120c2584a81836a 0x2a160778a838a92)))))) (q (q (q (q (q (w 0xd1a543c267068d 0xe440494a898286 0xd944494a8b871e 0xd2c46d4a8d92e6) (w 0x1cee39d8420951f 0x19fa548c3eb099d 0xf2c2d04a938be6 0x2a5e1338340952b)) (q (w 0x1d32279c4f31501 0x2a063e0874d8f6a 0x2a660d981b511d9 0x2a6e45d81f712f5) (w 0x70e0e18087038d 0xfac52986590b99 0xaac1528340838f 0x11943204a9d8c5a))) (q (q (w 0x15f42ca4a9f858a 0x2ac14f80929543 0x2a961f589e09547 0x12ba553c1310aed) (w 0x122c2634aa9890a 0x2ab624484c69557 0x1692557c5c704b9 0x197a558c21707ae)) (q (w 0x17542d24ab38906 0x12d255ac5870796 0x2ac0494ab7890a 0x1acc3ca87109573) (w 0x2e428581508e23 0x88c003822a9577 0x8ae3e487548447 0x9423aac533156d)))) (q (q (q (w 0x8dc1274ab7846e 0x198c11b830e957b 0x71e2ec81c6957f 0x161c1f585d50b99) (w 0x2b0e22f84029583 0x28520d7c1af0379 0x192c2ca41bd89c6 0x2b1e4e186c6958b)) (q (w 0x1b2a564c3cf0b49 0xdfc18746cb8ef2 0x1d41454acb8466 0x108434a873e959b) (w 0x95239fc7610d2b 0xf442d341f183e2 0x2b3e06c849c8ec3 0x4b2568c07502dd))) (q (q (w 0x177c3344ad380a6 0x2b5e0cc8ad295ab 0x28ba56cc3b90941 0x194424e4adb8772) (w 0x18042ca4add8b2e 0x147c56c4adf8afa 0x6840934ae181b6 0x2b961dc859895c7)) (q (w 0x164a2b0c561024d 0x1dfc3724ae78afa 0x1d2e4ef874a95d3 0x1e8436449df825a) (w 0x1cf42104aeb8dd2 0x2bb622f856a8e7b 0x10141cc89c30e65 0x1b9a577c45f0342))))) (q (q (q (q (w 0x9544e1c3991386 0x2afc507825295e3 0x2bce1708379046e 0x2b5a4fbc9f70ad5) (w 0x10fc2d34af581a6 0x2be610d830295ef 0x1ba2373c7b50dcd 0x1d414446a18d42)) (q (w 0x2bf62ec866895f7 0x1cc257fc0b902a5 0x1abc0414b019356 0x1a9635286cc8d5f) (w 0x2bb2366c7b50d8d 0x1b1c3da8b038ee6 0x1e0e52887828d8f 0x6642b54a518cea))) (q (q (w 0x2c1e3c18592960b 0xb1c378c6f10105 0xb541668092858f 0x2c2e2f085a49613) (w 0x2c3608686650621 0x133a374ca3f0dd1 0x195424d4a3f8206 0xee45734b0f85f2)) (q (w 0x2c460fb8a4c95cf 0x2c4e08481051381 0x1b4400080c7034d 0x1ab43d987b70d1e) (w 0x126a063c0830d62 0x147424d468f8c9a 0x160c2c289ae962b 0x2c5e52285928b07)))) (q (q (q (w 0x2c6623c83b9093a 0x264a58dc7730ad5 0xd8447c4b1d93f6 0x14d42144b1f9326) (w 0xd3c46e4b218a8e 0x2c9632e83029647 0x25345904b278966 0x266c33d4b219242)) (q (w 0x24844a6834d10b2 0x2ca623084029337 0x24844a689b10cf5 0x2cae16e83129363) (w 0x1652516ca2d0b29 0x2cb62be8abd15d2 0xc0a597c1f704a9 0x1d042104b3185ce))) (q (q (w 0x1d061b388f88843 0x12d425b848309f9 0x16e44e486e29667 0x1a7e34f8758966b) (w 0x8ac39747598ace 0x197a59bc3fb097e 0x1ecc3544b398b16 0x2cee08281288d53)) (q (w 0x1c9a59ec10d0251 0x1a2c00047278f66 0x6c40b7468b8f6e 0x154c25f4b3f80e2) (w 0x51c0b44b4188fe 0x2d1613381e29687 0x2d1e10182670505 0x19025a4c1030991))))))) (q (q (q (q (q (q (w 0x11e42614b4b88be 0x2d3e5388684969b 0xb3a5a8c46f0aed 0x7bc43942cf85ae) (w 0xddc55f42d783f6 0x131a5aac68716a7 0x11e424d4b578a12 0x29661088a5896b3)) (q (w 0x13225adc5f30b51 0x12542cb4b5d8222 0xecc2d444958ca2 0xbe4374824e96bf) (w 0x2d861f584c68dd3 0x29c404982cd073d 0x27be3e489ee96c7 0xfc3e884f30f99))) (q (q (w 0xe241cf44f38082 0x2d9e1bb839e96cb 0x59a1efc3ab07bd 0x142c1a14b6980e2) (w 0x59c0398a6296d7 0x104a531c50b16d6 0xb7455f4b6d87c2 0x2dc60fb889496df)) (q (w 0x20a359c7950d65 0xb0c388c3830e22 0xbdc12a4b73856a 0xe244a68a4696eb) (w 0x1fac3f8842896ef 0x1fac3f889e296f3 0xdb41aa883a8fd7 0x278e30d863e8fe3)))) (q (q (q (w 0x1b425bdc36d106d 0x23e25bec6ad0f6e 0x2df40414b7f8d0e 0x18fc30d868896fb) (w 0x125624a84989703 0x197a5c1c3890d0d 0xd544604b8583ba 0x2e260fb8978970f)) (q (w 0x2e2e40881f71051 0x2e362208443050d 0xc4a5c7c1e51499 0x1f243d34b91845a) (w 0x2e4e0a383428f4f 0xbe25cac4390161 0x78a5cbc5950ca6 0x2ac5204b998b12))) (q (q (w 0x1c1e3e487069483 0x10025cdc1350161 0x9bc1414b9d8772 0x1a363468000973f) (w 0x20a5d0c02d173d 0x43426046b38d66 0xfac2e44ba388f2 0x2e9e2be85b6974b)) (q (w 0x2aea4f5c04113d5 0xa94135416182c2 0x1ae01f806a9577 0xfba08ac0410229) (w 0xeb41f643ef875a 0xfc61d683f087db 0x18b22c6c3b10b19 0x1154314462d88aa))))) (q (q (q (q (w 0xf761d583dc8c53 0x123a1edc3ab07b5 0x10c122448f875e 0x18ae22a862a848b) (w 0x45a123c043048d 0x10408941178082 0x46602081188227 0x11d2238c45108e1)) (q (w 0x1144239447588a2 0x1a601f806888a3 0xf62033c03f00cd 0x115455143d98756) (w 0x119e224846688e7 0xf9a1f2c03d07c9 0xf41f443e7807a 0x15601b805487d3))) (q (q (w 0x16202bc03700ad 0xe8c1e14059806e 0x156622685588787 0x18922adc44d0ab5) (w 0xe8c1e24625889e 0x11a62248468878b 0x8f2311c44f0c45 0xba452e423d8076)) (q (w 0x71e26f81c694bb 0x276a4ccc6631331 0x292c51849db806e 0x2460488a7e9463) (w 0x160a53fc4551539 0x199408745838752 0x26de42089b6821f 0x2dca54ec0391625)))) (q (q (q (w 0x109c5314aa38582 0x292e5258a4e94c7 0x234cc6990001 0x1a5c00046938d26) (w 0x1a5e35880828003 0x20a356c6ad0105 0x1af405a40838d6a 0x1ad635d80b48d63)) (q (w 0x74205ac6b90169 0x1e442f841d18dae 0x1ae63d486568be3 0x195a35dc7ab0cad) (w 0x1ebc32b46bd8f62 0x195e3d686568daf 0x17c205ac7c90169 0x1e8439a45f18f92))) (q (q (w 0x1e363d0878c8e6b 0x7423c8c7a10f3d 0x1de439b41d18f42 0x1d763bc875c8e6f) (w 0x1ae2358c7790d61 0x1ed439946b98f7e 0x1ad63da86b48e67 0x1bb235dc7b50d75)) (q (w 0x1edc3b146ed8e42 0x1ab63db86ac8e43 0x1a32392c7b90e49 0x1ee439d468d8f72) (w 0x1cae3d9872a8e77 0x1b7a35fc7b30d7d 0x1e5434946df8f66 0x63b580008d27)))))) (q (q (q (q (q (w 0x1aaa041c76b0105 0x1c4c36a46ab8e26 0x1b7638986dc8dab 0x1a62386c7130e19) (w 0xec400a46998e26 0xeae1d580148763 0x52211c4230029 0xe8400a43af875e)) (q (w 0xeb61d680148743 0x52213c4270029 0x23fc00a47138fce 0x1dae47e80148ec7) (w 0x523bcc8870029 0x248400a479590ca 0x1e8648680148f3f 0x523d4c8410029))) (q (q (w 0x241c00a47ab9222 0x1ebe45380148f5b 0x523d8c8e10029 0x207400a47b39232) (w 0x1ede48e80148f6b 0x523dcc90b0029 0x442144015922a 0x2600484288023)) (q (w 0xf92009c0130851 0xe941f343e5874a 0xfa61d283e887cf 0xf9a1f2c44b07c9) (w 0x112c1f443e78896 0xfbe22983ee87d3 0xfc21f6c45307d9 0x1fa41d043f188a6)))) (q (q (q (w 0xeb602283ac8743 0x1d8a214c0350e25 0x1fb43b544538fde 0x1d8e3ec87788e27) (w 0x1e7a3b5c7d50f29 0x1ff43d04779901a 0x1e7e3e887a88f2b 0x1eb23d0c7ff0f55)) (q (w 0x1fcc48147a98fee 0x1eb63ee87ae8f57 0x1eca3d7c7e50f61 0x1f343da47b1900a) (w 0x1ed640487b68f67 0x523dbc7fb0f71 0x19945d140159002 0x24604580908f73))) (q (q (w 0x292a3dfc847136d 0x443d747c994aa 0x239c00488e704ce 0x1f9e1d584b48fa3) (w 0x109a3f9c0110f55 0xbbc1a3414d829a 0xc4240ec427029a 0x7dc427484185ba)) (q (w 0x197425a4865906a 0x20741768346910f 0x50c1a2481d8a16 0x21da453ca470126) (w 0x286a470c8730bfa 0xb5445348fd85de 0x17405842cd859a 0x110421e84b491ff))))) (q (q (q (q (w 0x241e21f84b49207 0x242e17782ed084d 0xa2a486c9ab0dfd 0x24461eb80310c26) (w 0x245615b85f71409 0x46248cc0710505 0x95205fc185017e 0x10f41ec418583e6)) (q (w 0x24862d285a3123b 0x19024dbc5d30b0e 0x1adc1f44a4b857a 0x79c1284a4f8896) (w 0xac412941e7845e 0x1e72158ca9d0466 0x2c4e3208a558dce 0x2c6a5b9c2bb0c81))) (q (q (w 0xc6c47c4b1b8d9a 0x1c0c3ae84c29747 0x2eae18d88bc9753 0x2a725d6c3bb0941) (w 0x443d84baf845e 0x144c2ad4bb18026 0x2ed64fc8b0c9767 0x2eba5dbc685117d)) (q (w 0x4c3f94baf8466 0x2ee60298ac28fe7 0x2eee4c285d91261 0x2ef600980110f3d) (w 0x2efe00980111189 0x2bd25e0c3eb0821 0x1b1e0cc851f0d8e 0x2b4c20284970ad5)))) (q (q (q (w 0x1d8a24bc05308be 0x125a5e1c0110026 0x1ddc24b4bc58342 0x11745024bc78e66) (w 0x2f2e39a86c89793 0x2bbe02982c115dd 0x17645e6c4df0cd1 0x2f464c28931179f)) (q (w 0x1ec25e9c60115c9 0xcc25eac0f501ca 0x40c2664bd7872a 0x2f6e5e5812c97b3) (w 0x1eba5eec6ed0e71 0x2f7e00980110012 0x4c00880090f59 0xbe4580840497c3))) (q (q (w 0x2f8e23e849a9603 0x15ca5e1c0091785 0x41405a4be589b6 0x12412840b588fa) (w 0x49c0268a9c97cf 0x14c12a4be9825a 0x1340cf812c97d7 0x2fbe48682f897db)) (q (w 0x172a5d8c0091761 0x245df4bf18bb2 0x2fce5d588f6977f 0x2b525fac3b915b9) (w 0x158424d4bf789be 0x8cc52745618f72 0x2b4c1288ac30322 0x1cdc3508bed00a6)))))))) (q (q (q (q (q (q (q (w 0xbe437c86f70d96 0x1a840298ab701b2 0x2fe606c82f90dee 0x1e725fdc57d0b71) (w 0x1a8c2b04bfd8e66 0x1bcc37c822b0d96 0x2fea2b0c10d08f2 0xf9a5fdc663046e)) (q (w 0x1b425ffc6970e56 0x5dc0d385590e42 0x49c3dc8503009a 0x1b2c3ae849b0252) (w 0x11e437f87031366 0xf841fd46d1821a 0x186c2d085c90766 0x1e44320863f0be6))) (q (q (w 0x15d2390c5870e6a 0x186c31c4c0188ae 0x144c28d84209807 0x301e1dc8596980b) (w 0x26ba601c7911805 0x18b2604c0cd01ba 0x18b62e485cd0552 0x1c6439986cd1789)) (q (w 0x168a5e2c71d0eee 0x126a605c5870ba6 0x1e8a606c0d30a3e 0x28dc31c4c0f8eee) (w 0x1e8c3528bc69823 0x117c31f87a50f3a 0x130411586c2978f 0x6845e283989827)))) (q (q (q (w 0x65c4264bc58582 0x186c3404c158342 0x165260cc639182f 0x22b45f04c1b83e6) (w 0x1b144d98ad8915b 0x30763bf873097c3 0x34c28f8be115e9 0x307e3c686f697c3)) (q (w 0x4a2610c1ef17d5 0x2dc2611c039006e 0x245de4b7183de 0x238c2ec88f0977b) (w 0x1654572857d184b 0x239e4738bde984f 0x2f7e2ec857d11a9 0x1a8c17c8655159d))) (q (q (w 0x165c3c387850df6 0xddc342895c9853 0x1fce00487f29857 0x23e047808705b1) (w 0x93c2bd822d0b95 0x15ec2ca4c2d8b2a 0xf242ea85a0985f 0x11ec289849a9863)) (q (w 0x17d42bf85949867 0x30de05c8100986b 0x264a61cc4f115a9 0x7dc5fa4c3b8d0a) (w 0x4c008876a987b 0x1cea435c86b0012 0x30fe61a8599077e 0xf120d3cb7d034d))))) (q (q (q (q (w 0x11f424d849d0862 0x1ab435787230d1a 0x11ec281849a96fb 0xafc0ce83989883) (w 0xe9c1d1849c9887 0x126c218849c988b 0x12401182548863 0x11242268568988f)) (q (w 0x1c2e000870a9893 0x190414a8591049d 0x18e2625c2b50c7e 0xa4c14b824f0b22) (w 0xec432f4c4d856a 0x18344bc4c4f875e 0x1124227863e98a3 0x31562c285b898a7))) (q (q (w 0x315e449821b12d5 0x1a44357861f0e79 0x3d43d94c598d1a 0x6c1294c5b81ca) (w 0x2b340094c5d849e 0x3d44624c5f840e 0x7ac2ca4c6181ca 0xc4c08f825298c7)) (q (w 0x220a632c22f05c6 0x1a0a633c2bb0582 0x1e4460c4c6986ee 0x31b6157839e98d7) (w 0x4c00480110029 0x31be30889419282 0x65602681950259 0x1ed23f9c9370fe5)))) (q (q (q (w 0x252400980090022 0x11f4065849c926f 0x17d42c884210d32 0x17fc39d45f58bfe) (w 0xc422ffcc35187e 0x187c31c4c3f8702 0x9540e582528c3f 0x31ce039803298e3)) (q (w 0x31d602481f904a9 0xec263bc5890b4d 0x67434b4c798b12 0x30fe0848c3e98f7) (w 0xc42100c6d90401 0x7c236cc30f175e 0x122432f41f18092 0x161c2ea85a298fb))) (q (q (w 0x318e2c08c6298ff 0x3206224844f0c6d 0x1262641cc470789 0x1902642c3a70746) (w 0x19d204ec2c3013a 0x1eda643c5250c06 0x322642680e501ea 0x4aa295c73f0a55)) (q (w 0x126239fc1910212 0xb8455f4c8b88f6 0xd3c1aa88a2991b 0x1abc0f4868c991f) (w 0xf040fc8adc9923 0x5ba649c77f1366 0xba463088c500e6 0x34c181883b05d6)))))) (q (q (q (q (q (w 0xc1c1294c61818a 0x1cf42c08690992b 0x187e15a861e992f 0x30fa100c68b0401) (w 0xb845654c3f85c2 0x32662bf85929597 0x4a25b3c2af16cd 0xa441274c9b82e6)) (q (w 0x3943d54c9d852a 0xd3c4744c9f81ea 0x328e16a89d29943 0x15ac24c842d08d1) (w 0x1e82652c1a10a3a 0x1282653c85101ca 0x197a654c7c10e9a 0x1a5a655c48d05d6))) (q (q (w 0x15ca656c38106fe 0x22da206c575081a 0x1f02657c8a90bb2 0x117c33a84050e66) (w 0x14c1dc8cb18a3a 0x17bc3d34cb38bfa 0x11e433285530e76 0x64415a8a4f0d5e)) (q (w 0x190431b8565013a 0x1e443bb84971586 0x1f0c3e286a50e66 0xed43dd87c70f82) (w 0x147422f8cb10cea 0x67c504409d80a6 0xba43d845ef88ca 0x1cd43a74cb185d6)))) (q (q (q (w 0x314c5fe8402996b 0x19d265bc4490896 0xc0a654c51d1952 0x17cc04e4cb981ca) (w 0x329a04ec5ab1816 0x22fa653c85101ea 0x1f043a6849b01b2 0x32ee23c851d0cea)) (q (w 0x74c605891d0b49 0x17243138245000e 0xc4a48ec5870b9a 0x11e41f1810d1752) (w 0x174c48e4cbd8cc6 0x34c0cb8ad2997f 0x164c32884989983 0x1d2c0944cc38772))) (q (q (w 0x19a2663c49d198b 0xaa41224cc989b6 0x332e2e685c90553 0x2812666c6091835) (w 0x333e2508c33076a 0x7ac4cc8c6117d1 0x272435281e503f2 0x19d43dd87c7165a)) (q (w 0x147416088c91186 0x22041b088a10342 0x33462be85fd06ca 0x334446385d911a9) (w 0x26645f44cd19966 0x1d243a989c90d4a 0x7e40f58c61162a 0x23244618b2d03ca))))) (q (q (q (q (w 0x334e2fe81a10582 0x268c51dc45f1475 0x334c46a85d9118e 0x17f4668864b0c9a) (w 0x220428e82c10b1e 0x23341b088a106ca 0x334636687729347 0x2c6e22f8b1b15a5)) (q (w 0x177c10d88c718c2 0x228444089a311a6 0x14740d0836106ca 0x8dc12949a3919a) (w 0x334e333857298c3 0x41c085823118b1 0x16d41dd83b508c6 0x10042018b4d0b72))) (q (q (w 0x14c39c875f0f1e 0x334c468423187c6 0x22824d1c9a319a7 0x335e0fb8cd58636) (w 0x31a41874cd98b2a 0x198c11b85b70c36 0x1f0c33a864f19b7 0x1df44dd89c51392)) (q (w 0x15f42fe88dd19b2 0x177c46985d911aa 0x147420688d099b3 0x3074202440d99b2) (w 0x32cc1dc864b0b26 0x32ce22f80530bfa 0x333c551811d0629 0x16b415a861d02ee)))) (q (q (q (w 0x17bc2b2856b0b62 0x1ddc20186410c6e 0x2714399874d0f22 0x1eec3e087c30f8a) (w 0x232446187df0cea 0x231c22f851d00a6 0x2d3a2d6c8cd102e 0x32f45fc81e51946)) (q (w 0x1b1c41d823705ba 0x232c18d88a10fbe 0x17cc30288810fc2 0x32cc46985d311aa) (w 0x27144e48cda969f 0x36458a8749197b 0x192c326831b1142 0x23545a785ad0c9e))) (q (q (w 0x205c65988d30ba6 0x33522d6c8c7119a 0x16b46694b4f81b2 0x235c4d188c1081a) (w 0x103646e88cd102e 0x10822d6c7590f71 0x1d6633a866b0cda 0x16944d1c6590965)) (q (w 0xb943464ccf8796 0x18045964cd385c6 0x1a5a66cc1f30576 0x1204348873d0aae) (w 0x26ba2abc4c3098a 0x15ca23fc47f0902 0xbc1ed4cdd8a5a 0x1c02670c4b119bf))))))) (q (q (q (q (q (q (w 0x6040894ce38f1a 0x339e576898a99cb 0x259a513ca2715b1 0x49c081810d099a) (w 0xfbc56c87530d4a 0x20242f285db1262 0x1ade35b83e499d3 0x49c0ca810d0212)) (q (w 0x272435289990b72 0x8dc33187490ea6 0x259c50984c899d7 0x30345ac84770caa) (w 0x15f4331823719d6 0x24c42ec898b130a 0x201c674887b17c2 0x66428f8667128e))) (q (q (w 0x21ea509c0d312e6 0x17844c589310d8e 0x25cc509897d0bbe 0x1b2c5a481269427) (w 0x33a61af88f69693 0x16dc2da82350d6d 0x30a60fb8c288d6f 0x33b62c981eb0be9)) (q (w 0x1bb43bf8c93049e 0x1cf2677c78f0f16 0x16e430e83e50e56 0x149c28c8cef0b6e) (w 0x8dc67584a1145e 0xb042be80d30cc6 0x30a45d588f7032e 0x34c4a3891b100e)))) (q (q (q (w 0x305c4c945278afa 0x198c4e48ceb8b6e 0x264c634839899df 0xb743744cf18c36) (w 0x33c42db4cf383ee 0x1b8c37389c90e32 0x8dc331857d157a 0x119c31d4cf18582)) (q (w 0x272434c87990e8e 0x49c4cc8621020a 0x1aba5f4cbe9032a 0xc4c18a8cd306fa) (w 0x2664129804d153a 0x1b244e289c90d42 0xb0411b86630d86 0x7ac2c88be919eb))) (q (q (w 0x201c0cb82c119e2 0x157406989471236 0x149c1df83c10afa 0x2c445d5452787e6) (w 0x26fa5f4c78f0df6 0x7dc6798b110c62 0x23dc5f485b71756 0x179c33182370a4e)) (q (w 0x284c06985ab0afa 0x149e2c782491316 0x1944537ca6f05f1 0x2fa60fb8c290ca6) (w 0x2fce3658cc117e5 0x146432881f919d9 0x34c250849d17ea 0xc6c47b4c298772))))) (q (q (q (q (w 0x1d4c3528cc119db 0x22f45f987851852 0x176449883b917d2 0x246c4038527130a) (w 0x149e4c580d3128e 0x2eac47b82c118c1 0x14c2e989851316 0x149c4be85df1262)) (q (w 0x14c6304bab8dd6 0x41c2c1823097e7 0x10c45a685190776 0x11e41f18b59145e) (w 0x8ac35280d30cc2 0x41e36289b30d86 0x42408281f51921 0x8dc16e8313156e))) (q (q (w 0x2fcc16182b50cc6 0x14c4a3891b100e 0x146626d84cc8463 0x1c0c37582311755) (w 0x24c42e989851316 0x8c6293897d0bbe 0x2d6420185111801 0x14644b3458387c6)) (q (w 0x4a40c681030b06 0x1a8c02980d315a6 0xfbc11886cb0e6e 0x174c2ef89851262) (w 0x284c404852712fa 0x149e60885928463 0x1cd42da862f07f5 0x28bc3a4874f1392)))) (q (q (q (w 0x15f433083e31632 0x62408945838772 0x1334245862f8d0a 0x2fce26d8bab898e) (w 0x25f42c189671326 0x1784498898507de 0x8c443d85e50bb6 0x20240698a131316)) (q (w 0x13544f042318236 0x284e1778b928b07 0x1ed454bc2ed152d 0x745374b939426) (w 0x7f417c4a6f8036 0xbe40118ace83fb 0x4b436289ab1366 0x1662600c0d514de))) (q (q (w 0x30461dc8ad9148a 0x1c6a614c72907c9 0xd3c4504c918f22 0x13b42594cf186c2) (w 0x33e629d867a99ef 0x12c267dc545177d 0x14cc67d4cfd8cba 0x33fe2c385cc99f7)) (q (w 0x131a680c8cb177d 0xb045f54d0389aa 0x341e39a87749a0b 0x34262b58c0f0c81) (w 0x2bae12a8aeb0255 0xb0446b4d0b80a6 0x2afc4e383989a1b 0x343e0cc8126938f)))))) (q (q (q (q (q (w 0x2a7267dc8cb19f5 0x33244674d119332 0x33ec33d4d1391a2 0x117c0cd8d0899f7) (w 0x324431c4d098a3e 0x345e27886689a2b 0x2efa5f4c0d917d1 0x2faa68cc53f0a5e)) (q (w 0x34763c38d1b8dda 0x346633d88cb1a31 0x2b942ca8bdf118d 0x126268fc9bd17bf) (w 0x34862c98a45948a 0x1a1434082ab0c55 0x1c0a692c8dd1a47 0xee45f44d278d46))) (q (q (w 0x19a2695c8d31a53 0xaec5f54d2d89ce 0x43402981289a5f 0x3642b08b109a63) (w 0x302c30688809a67 0x1d5a69ac1e503de 0xc9442f4d379366 0x205c068883a9a73)) (q (w 0x131269dc4ef0a92 0x1d74201812b0ac6 0x1c0438187350d96 0x198c1f1810d0626) (w 0xc4c37e81289a7b 0x2a7416188d68dfb 0x2adc14781e903ea 0x1c0c3758abf04a6)))) (q (q (q (w 0x8dc16e88c31192 0x1c2c1b94d3f80a6 0xbe40f781e903ea 0x2d9c129470b81b2) (w 0x1bdc4e286a1157e 0x4b40c6870b0de6 0x41469f86cb15ea 0x1f7c46180d90dfa)) (q (w 0x228416e83950ce2 0x346446886630636 0xc9442f8053046e 0x1c2e4638327102e) (w 0x23345b3c4d50cd1 0x14c69e88cf0e16 0xc9440b885f046e 0x346446888c7064e))) (q (q (w 0x1c2e18d88a105ba 0x22045ac85111445 0x1bfc0f788d31366 0x158418982f91622) (w 0x198c16e88d1021a 0x29b446680d9046e 0x205c18d88a11a32 0x233c69c870b064e)) (q (w 0x234a385c70b179a 0x158417c8b111a6a 0xb7468c88d101b2 0x161c58888d29a7b) (w 0x8b436285cd1356 0x34fe16e86fd0252 0x14c69f8d3b0cf5 0x233427588c707da))))) (q (q (q (q (w 0x12e4332810d1a7a 0x19a418d88a10fc2 0xc9442f8327102e 0x235a69dc70b11aa) (w 0x34a44698d3517f2 0x137c26a88c7119a 0x205c42f8d3b119e 0x23543348327064a)) (q (w 0xc6c45082dd0e16 0x1c2e68c88d10fbe 0x101412883bd175d 0x1cdc350812917da) (w 0x14c37c86f70d96 0x231c58881f708be 0x174c2ec88d311ae 0x2a7269ac8c31192))) (q (q (w 0x94c0f481f5051e 0x1a8455f8bed156e 0x1be437b89c50d96 0x198c02986fd0de6) (w 0x220269dc2dd046e 0x2c440f788d3144a 0x230c4648d3b05f2 0x1c2c69a88d505ba)) (q (w 0x165269dcd1911a2 0x26ec2db8d3d8c62 0x33cc37986f71392 0x235c2be8b1103ee) (w 0x34ec46385df11a6 0x34d446a8663046e 0x33ce3858d1911a2 0x20ec46684d51505)))) (q (q (q (w 0x33cc06280d101b2 0x14dc2a58bbe99e7 0x335269dc67b1196 0x147c5134cf399e6) (w 0x117c513c0d30332 0x33ce6798d389a83 0x1a14340838b0c55 0x33cc19388169a87)) (q (w 0x35162d585e699e7 0x1d3c4dd89e717bd 0x29ec5ac4bdf8e16 0x7dc06c8bdf1a8f) (w 0x233c469831b1142 0x2334193881719e6 0x6640838ad297bf 0x231c46a883b01a6))) (q (q (w 0x2f7c2ef85d31a76 0x23443ef88c31192 0x33cc467870b1a32 0x233446b8327102e) (w 0x1e242da41079a72 0x41e67d81068e17 0x20ea5efc1a10731 0x34644688d091a76)) (q (w 0x17cc08388c10582 0x110433d4cf38cf2 0x19e46a5c6171a93 0x353e27b86689a9b) (w 0x30346a8c74b15c5 0x353c40b810d01a6 0x353e5e688cf08f2 0x20ec6a785d91a49))))))))) (q (q (q (q (q (q (q (q (w 0x234467988c71a76 0x33ce08388c11a32 0x233268cc4eb15f9 0x18e2679ccf319f6) (w 0x117c31f4cfb8c02 0x34ec1af883a9a4b 0x2282083c1071182 0x33cc42f8107063e)) (q (w 0x33ce01883d8820f 0x144e289851b1811 0x146e32a86470db1 0x2b5a69dc1f71541) (w 0x41c46b4d4f81a2 0x2f262328bc8820f 0x302a6a9c483095d 0x11e425f4d558422))) (q (q (w 0x27d64fa8498897f 0x18f61cc8c910c79 0x16826aac60d1aa9 0x137c1f74cf399e6) (w 0x2dd40964d5787e2 0xf7a5bac6e70d9a 0x1c143bd4d598876 0x2dd65ba87729ab7)) (q (w 0x15a2503ca071081 0x182c1ec4d5d88be 0x357e2c485a50b46 0x139c07c853d096d) (w 0x35861d983b9119a 0x164a6b1c1e50605 0x13c446984110766 0x115c1fc88c70bbe)))) (q (q (q (w 0x234a1fcc3e1008e 0x19d446d4d659816 0x16d450281070bda 0x157c22c846111b2) (w 0x100c32686510aaa 0x1cd45a084c3098a 0x1b2411589c90f7a 0x68409586c30d8a)) (q (w 0x19843ef88c31192 0x2a8a22cc05307c6 0x434586812b0322 0x234446388cf00a6) (w 0x23342738d1909aa 0x228458880d905ba 0x19a4193831b102e 0x1bec3be89c50fbe))) (q (q (w 0xb0446087870d4a 0x8dc2e988d48b6b 0x17b6597825311a6 0x174c46783ef0999) (w 0x4a44698103021a 0x1bac4d586cb1622 0xfcc06c87e10dca 0x7a454e4b4180a6)) (q (w 0x8dc55b86fd03ea 0x359e02982dd0cc6 0x359c46a85d31a55 0x2d042f682c3056a) (w 0x19a446188c900a6 0x7dc68f4b4181b2 0x2b5446985fd1622 0x228406c8b41118e))))) (q (q (q (q (w 0xc9c18d885f102e 0x41c46d8669064a 0x347e1f184029683 0x2b9c50487770f09) (w 0x2332695c5fd08be 0x32d42024d6793c2 0x2c526b4c4a1196b 0x176c2e74d6b88ee)) (q (w 0x83c0398b9e9adb 0x11e406c8b14973f 0x35960f28d649adf 0x12d26b8c6210c7d) (w 0x7dc1274d738766 0x147426d88d09aeb 0x236c51784a1119e 0x192c33a4d77820e))) (q (q (w 0x34ea6bdc5931af3 0xee459b4d7d8bfa 0xc9c67888c0966f 0x205c190810711b6) (w 0x164c60e83fa9aff 0x360e0fb8b2c9b03 0x10426c2cad511a5 0xecc1f084570cce)) (q (w 0x164c2dc8641008e 0x26ec3c6879104a6 0xb0411b86630d42 0x15f408388db0bfa) (w 0x233a6c3c5df11a6 0x2344086851117ca 0x2f7c18a8675031a 0x1c6c38087c30732)))) (q (q (q (w 0x8dc3318d7f1b0e 0x177c46985fd0582 0x19026c4c10711b6 0x234412985b907f2) (w 0x1dfc350878d0f22 0x271c37f87010342 0x35fc6c4864f157e 0x17f416082370cc6)) (q (w 0x234c2be810711b6 0xf9459a43f98bbe 0x1a34026872904a6 0x198c082810d153a) (w 0x3140924b35846e 0x1abc1cb804d0606 0x2cd418982db19a6 0xdec1be8d870e02))) (q (q (w 0x7e40f58cf507f2 0x360c59688a103ca 0x177c46985fd0afa 0x1f7c46188c907e6) (w 0x198c6bf810711b6 0x13321cbc2c1046e 0xc5408183f98cce 0xf8c467868706ee)) (q (w 0x198c2db85b90c36 0x23742d587e107de 0x94c37189c51392 0x8dc1cb88c700a6) (w 0x234259acd7f0582 0x1a1c30d8d250a32 0xddc081810d119e 0x2cd43298abf0626)))))) (q (q (q (q (q (w 0x1b9c4e2879d11ba 0xfbc02982530dc6 0x1f841608397118e 0x8dc33185ab1afe) (w 0x199c2bb439791ae 0x19040c688d108ae 0x1c643ce839917be 0x234c2fe8d7f0dce)) (q (w 0xb0408388db0ba6 0x2cd61cb88d511ae 0x2c9607c8b2513f9 0x2334065847d198d) (w 0x1abc6b0868d164a 0x63c46886671076 0xe645ef8baf06ce 0x1f7c46188c91886))) (q (q (w 0x31d4638810711b6 0x94c11985d311a6 0x17b44508d0503ca 0x14c46b82c1166a) (w 0xe5c46a85d9118e 0x6342064cf59afe 0x1244661812b0a22 0x17f46bf80530236)) (q (w 0x103608388db11ae 0x139c59283671075 0x23445d7840d119a 0x1e44320845f08c6) (w 0x1c6c4d9877f0d9a 0x228467a87170e32 0x341463a85ed03ca 0x230c4648b3504a6)))) (q (q (q (w 0x35fc2ec88c700a6 0x236c2e988d30bfa 0x235446b82c1020e 0x10d42bc440d872e) (w 0x1a0c3138bbf134e 0x3e44fe84b7090a 0x1f84273832b0a7a 0x232e6bf811b1196)) (q (w 0x1a943768c950255 0x117c32087a5164b 0x2cd616080530342 0x2efe3208bfd0809) (w 0x330c64c85171409 0x2ff61dc87530f0e 0xc1c34680cb0251 0x1bb41298c7118ea))) (q (q (w 0x118c3578bfd0d4a 0x23341dc8bbf08b6 0x20ec59a88d11196 0xdec1be88dd06ce) (w 0x17f4160840d06ee 0x231c46988d700a6 0xe5c46a85d90ba6 0x236c3ef88c31192)) (q (w 0xe546bf8249020e 0x32c06b868c872f 0xc1c3578129081b 0x2c941298c71033a) (w 0xdf41bd86a50dda 0x141429481409197 0x50623e80b50936 0x234c20083e11239))))) (q (q (q (q (w 0x50434681f9188e 0x1b0c36486a11a0a 0xc1446a840d0252 0x236c11b822f060e) (w 0x12441f98249020e 0x1d4c39c88dd06fa 0x1f7c6bf80531196 0x50636788c91186)) (q (w 0xf8423b84cb119d 0x12746bb8a2f0206 0x35c1dd81290802 0x332446843059afe) (w 0x4340d08d128a0b 0x35fc029812915a6 0x233c24b85048d9f 0x4766bf810d023a))) (q (q (w 0xc4c0d086651a25 0x334c367811d0256 0x1bac4e286cb060a 0xe5c0a082530dc6) (w 0x232c3bd87530e72 0x230c3ef8d7f00a6 0x118c5c0411d9192 0x232c3d2811d0d5e)) (q (w 0xddc1bd837d11ba 0x14c3ef88c31192 0x283c18a411d9afe 0x17f4293414184a6) (w 0x234c2bd861b0772 0x235448e85cd0b9e 0x4340a0822d046e 0x136c46783ed0cca)))) (q (q (q (w 0x41c46d87e10cd2 0x35fc02983f30492 0x2f1446888dd0922 0x4766bf8397023a) (w 0x341406282db1ac5 0x1c1437681290622 0x18e2182c0530d4a 0x161c30d88d30bfa)) (q (w 0x1e9446a85cd0b9e 0x504182822d046e 0x1f8446783ed021a 0xcac1f9810711b6) (w 0x46c1ca839700a6 0xe5c5b382491afe 0x233a182c11d119a 0xe5c182866516ce))) (q (q (w 0x19a2182c11d119a 0x359446a4497872e 0x11642f985fd15d6 0x233c0d08b35021a) (w 0x125c27384d511a2 0x474466830506f6 0x35fc029810711b6 0x7ac4d7411d91ae)) (q (w 0x195426143058bf2 0x476686811c88b3 0x63c24bccd30d5d 0x1bb4621839918ea) (w 0xb0431c87a50e3e 0x186c46988d70bfa 0x23542e685cf0b0e 0xc5411682370466))))))) (q (q (q (q (q (q (w 0x1f7c46188c9161a 0x19941cb810711b6 0x2f7a293cd7f021a 0x1c5468b88d11a1a) (w 0xe5c6bf8527138a 0x159a293c11d118e 0x233a2b3c1a10a3a 0xe5c29386cf979a)) (q (w 0x29b2293c11d118e 0x232e08e88c7072e 0x26cc5a48b59119d 0x14745ef87170e3a) (w 0x35fc08388db0342 0x236c6b588cb119a 0x26cc46588cd020e 0x24766bf8bdf0e2e))) (q (q (w 0x106446a804718c1 0x126446783b307d6 0x247406b851b133e 0x1ddc2f78a0908ae) (w 0x271411589b30dce 0x1c5438b87190e3a 0x23240d0851d17be 0x35fc08388db1186)) (q (w 0xf8408e88c7072e 0xb0446588cd0a4e 0x233c23c899e923b 0x247438a84df0456) (w 0xb0468b88d117be 0x47446383971afe 0x232c466852707c2 0x1244ef8b148a4f)))) (q (q (q (w 0x19541718cd3081a 0x149e29388d69197 0x11a4326842f0ce9 0x1bfc3de89b3194a) (w 0x147438187770ad6 0x141c24c442f8342 0x17f42fb873b1906 0x10bc160845d0eb2)) (q (w 0x1abc34d87250e8e 0x1a8437f87bd1366 0x1ddc2b585670e02 0x10be0d0851d0e06) (w 0x1ddc21785ef11ad 0x1f7c46188c90e06 0xdf41bd810711b6 0x231c2938d1711a2))) (q (q (w 0x10be6bf8397023a 0x235c2f78b250ef5 0x41c46d82bf009a 0x149c68b88d10342) (w 0x35fc1cb811d118e 0x35c2fe83c488d3 0x141c61987590932 0x159c2b5855b08ba)) (q (w 0x1b344d987bd0ee6 0x1db428e81a10d8a 0x47436788c6878b 0x34dc5ac445d872e) (w 0x8bc1f3840d169a 0x11740868313046e 0x1abc465842f0a3a 0x231c68b88d10342))))) (q (q (q (q (w 0x236c6bf8397023a 0x1a6c39688c3020e 0x149c1be837b08d2 0x2822217c7df1192) (w 0x105422b83b313ea 0xf140958047082e 0x235426f83eb11ae 0x1994331830b119e)) (q (w 0x1a6c392842f0c8e 0x232428e84690d5e 0x41c46d87df1186 0x23440d0837d06f6) (w 0x47446385271a2e 0x2312185cd7f072e 0x23321e2c2e905d6 0x474463830b14da))) (q (q (w 0x194c2dc411d872e 0x1d6c382878d0626 0x16e2185c6630ebe 0x1954328831319c6) (w 0x4341f1830b0986 0x424388430b8cc6 0x8dc3318313157e 0x26cc5a78b14872f)) (q (w 0x41c46d86511afe 0xa3c0118a9c882f 0x94c12884050bde 0x1cc43b88313157e) (w 0x117c20b86ff0dca 0x135426d88cd11a2 0x41c46d88c31192 0x14c331811d1182)))) (q (q (q (w 0x35fc11b830b119e 0x230220bc5850ca6 0x359c20b811d1682 0x8dc18588cf082e) (w 0x16ac3f083ef118e 0x2d046b344179afe 0x1f841f7811d1182 0x8dc18588cf0b56)) (q (w 0x3352217cd7f118e 0x2fb4688445d85ba 0x1dbc3bd89c90d4a 0xad43cc8d7088d3) (w 0x17bc6888a9d1392 0x7a40fa86fd08d2 0xc6c4508bf901b2 0x2334468845f08ba))) (q (q (w 0x105c21784d509b6 0x236c3ef88c31192 0x198c08e88c1020e 0x231c18588cf00a6) (w 0x105e46b8d7f046e 0x16e408183e10995 0x10be4e289c90626 0x1bfc3bf8d7d1b09)) (q (w 0x236c467810d0626 0x8dc3318d7f020e 0x117646b82dd082e 0x11a658889bd1af9) (w 0x11a62348bf711a5 0x35fc08388db01b2 0x141e22e88d7082e 0x105c083846911b5)))))) (q (q (q (q (q (w 0xe5a234c45d11ae 0x1df416182b5138a 0x234c2fe8d7d1b06 0x11a406284b30796) (w 0x117428388cd0906 0x1f7c46482dd11ae 0x4746bf810711b6 0x4744608cd5082e)) (q (w 0x35bc6938312872f 0x335422ec10d05ba 0x137c46888cd119e 0x105c1cb84f109d6) (w 0x41c46d8663046e 0xe5e08e88c11afe 0x228408e831b1181 0x32d4567441785ba))) (q (q (w 0x169404e83b30c9a 0x2fe446981e50b0e 0x230c464845f1966 0x235408388db0fbe) (w 0xc6c4508417072e 0x35fc029811d1182 0x233c5b388cd11ae 0xf6a04ec8cf0a0a)) (q (w 0x12bc2bc80f7086a 0x11a629e89fd0376 0xecc2028c1d0b31 0x34d422f80c50966) (w 0x120c3f8846911a2 0x34a42fe81f7119a 0x199c2e988d711a6 0x236c1f98053013a)))) (q (q (q (w 0xe5c46a8d7f020e 0x230418d88a1119e 0x2f3c463409d823a 0x233c1cb88d5013a) (w 0x34a427888c6813b 0x35fc69988d10cd2 0x92c0944505813a 0x1d4c17c86a50a0f)) (q (w 0x199458a845d0ac2 0x117606c8479021a 0x231c1f680531a7d 0x234c22e88d11872) (w 0x236c3f080d90a0a 0x105c1cb88d5020e 0x27408686650972 0x3344095445d9afe))) (q (q (w 0xe0e03c83828a0b 0x2bac2fe85b50b29 0xe0c388819111ae 0x8cc08388db1192) (w 0x8bc346870f0af6 0x34fc06488c301aa 0x47469688d100a6 0x1f7c6bf8665021a)) (q (w 0x17342c388d303ee 0x12e43f083ed045a 0x235468c88c7013a 0xe0e22e88cd072e) (w 0x13041db85f908fd 0x1dfc3ae85970b2a 0xe0c58686ff0e06 0x15ec2c388d303ee))))) (q (q (q (q (w 0x2324116822f0b9a 0x41c46d87df1186 0x14c69f80d5082e 0x233468c83ed118e) (w 0x235425c87e108ba 0x274332810d072e 0x14446b945279afe 0x235c22f8565080a)) (q (w 0x1d743bb84c108ee 0xc4c38087030e6a 0x34fc06284170a4e 0x34b446888c700a6) (w 0x11744668d1907da 0xe5c46a84b90fc2 0x35fc04e8665021a 0x2c341c183128a4f))) (q (q (w 0x2740868665082e 0x8bc4e043839afe 0xbdc12845678466 0x1b2c095819f0ace) (w 0xe0c38087030d42 0x35406485270aaa 0x231c1f680531a7e 0x233469688d11a32)) (q (w 0x1f7c46188c908ba 0x12e41cb88d50fc2 0x35fc04e810d0cca 0xe0e08e88c119aa) (w 0x4ac32087910d91 0x1c4222ec19f0586 0x10146ae8c4d0aaa 0x1cd43c88773161a)))) (q (q (q (w 0x1b2436689c50d42 0x117c22e812b0d86 0x2c32293c10d00a6 0x33522dac9c51546) (w 0x16d436181290192 0xef462586af0d1a 0x1e442028c630c82 0x230c35087351376)) (q (w 0x14c22f845d1182 0x17f42938191021a 0x174c469810711b6 0x235446b85d9118e) (w 0x105c04e8383072e 0x35fc46487df023a 0xc4c11987108b6b 0x6442da8701161a))) (q (q (w 0x232422f845d0a4e 0x199420b811d0fbe 0x17644638053021a 0x234c2fe8d7f013a) (w 0x23541c188d70ba6 0x117608388db072e 0x8bc06380cf034d 0xc4c094812b0466)) (q (w 0x33e38086c9018f 0x324293c6f51621 0x1abc346831b1142 0x101463183bd1896) (w 0x1a8439a89bb0f22 0x1f7c46188c9019e 0x14c0868665082e 0x17644638d7f013a)))))))) (q (q (q (q (q (q (q (w 0x235c2e988d30bfa 0x236c1cb88d50706 0x474460845d020e 0x1bb42f68cd4819f) (w 0x35fc02986410f4a 0x234c2fe85d9118e 0x23541c188d70ba6 0x230408388db072e)) (q (w 0x5d458645b5823a 0x43435287050256 0xdb4281852a8bdb 0x192c32886750982) (w 0x22840fb8595186a 0x10141dc83b70636 0x1ce43af87870f8e 0x16d416180cf0bda))) (q (q (w 0x199420b88c31192 0x35fc04e8053021a 0x234c2fe85d9118e 0x23541c188d70ba6) (w 0x117408388db072e 0x15ba067c11d1182 0x233433584e713aa 0xef41fa83b90aae)) (q (w 0x19943ef88c31192 0x23446bf809d021a 0x118c22d845708ba 0x1d7c2ec88c7019e) (w 0x17f43c38c630f8e 0x234c08388db11ae 0xe5c46a83830ba6 0x14ac66b85988a57)))) (q (q (q (w 0x174c46985fd00fa 0xe5c46a838311ae 0x474460810711b6 0x1d942ac407d8f0e) (w 0x1304281873b0aaf 0x326432586510cea 0x15662fe86650b26 0x14ac261861f08fd)) (q (w 0x1f42ac83bd07ea 0x1e1c3d287c718c6 0x1f7c46188c90ebe 0x35fc04e810d0cca) (w 0x236c2e988d30bfa 0x33c22d845d020e 0xe0c2ec88c711ae 0x31a03ec39711aa))) (q (q (w 0x1f435287050bda 0x230c46480cf08c6 0x199420b811d0fbe 0x231c02988d7021a) (w 0xe5c46a83830bb2 0x1f622e8d7f013a 0x6442aa8c130255 0xb143018914813b)) (q (w 0x33e2f08668818f 0x34e208ec31f19e1 0x474460438380fa 0x236c03e885f0706) (w 0x17941f7407d820e 0x136c5f986690bb6 0x120c26a84b0820f 0x8dc32985b68707))))) (q (q (q (q (w 0x5142874397957e 0x26c04b856887eb 0x105e03e88d88137 0x161c56082a91749) (w 0x59c221807688b7 0x6ac049445d82d2 0x7dc2cc452b836e 0x16d60f686908ab3)) (q (w 0x16de148828d0b6d 0x17b6313838b0d05 0x10cc34587230785 0x187e2bf8c968867) (w 0x16442fa847b0939 0x127432885928b23 0xb7c06482f88d9f 0x1a3c33a42df83ee))) (q (q (w 0x141e28383128deb 0x313a387c3cd164d 0x440048b7905e2 0x1044dc42f18026) (w 0x1c8e21387a9075a 0x78a222c44515ed 0x2ae2153c2a3054e 0x182c5d8472582fe)) (q (w 0x211c5de47df928a 0x211e17383428fc3 0x217e4d9877f15b9 0x230e1dc863f0f36) (w 0x208a464c36d19d1 0x89a465c0db01a2 0x2d62467c005001e 0x13b425b48d98a52)))) (q (q (q (w 0x684569491581de 0x2f2431985f0923b 0x1a343b2855a8be3 0x1d9617587ae8c67) (w 0xeaa4dec5fd1541 0x270625884af01d2 0x277e47482bd111d 0x213a4fac43d07bd)) (q (w 0x1de2504c79501ca 0x19d2536c2050426 0x147431c89f193e2 0x1e2431c4ab98bfa) (w 0x2b7632c84b48f13 0x197a57bc2111105 0x10ec1ed4b358b1a 0x225a0c4b30962))) (q (q (w 0x23f25a7c5470a6a 0x305c31b4b67828e 0x1c2e3858636974b 0x1a025dec06d02cd) (w 0x1141f78bbf8b82 0x2ff631586809793 0x2b62609c75d0f09 0x30761dc845f196a)) (q (w 0x1b5e261875d0dad 0x282642780f51411 0x20c440a83611031 0x311e01783d89887) (w 0x312e1db83bd135d 0x1312626c4610809 0x51c0b6469f8d3e 0x11840d1856a98c3)))))) (q (q (q (q (q (w 0x2b7e0fd8ade9907 0x126264ac65d098d 0x3dc3d64c97996a 0xfb602283ec9933) (w 0x16922c8c1ed0b21 0x1d462bd86510ea2 0x19d2652c0751399 0x102c2644cb58f7a)) (q (w 0x5740a8440b899e 0x9ec1a180b1088e 0x14018802704e6 0x120c4b2406f80de) (w 0x10d42284cd592b2 0x33a638c839899af 0x1de22f8c6350be1 0x18d64a680130022))) (q (q (w 0x49a67ac2370615 0x117c1fd4d0d958e 0x343e0868d0e9a27 0x10ca693c0a900cd) (w 0xb7c2cb859501aa 0x1bfc4d5877f1622 0x89c16e81c90626 0x794405891f117e)) (q (w 0x4aa219c87d12fe 0x11840cf84031796 0x2c3438286bc88c3 0x3645f783129a6b) (w 0x12424b4bef85ba 0xb041274497809a 0x34fe3a58c0c9a73 0x18d64a680090c69)))) (q (q (q (w 0x5a403981470ef1 0x1141f74d6182de 0xfc602283f087df 0xf126abc0451aad) (w 0x25145d843c585ce 0x22364468bc2928b 0x316a5d8cc511131 0x3e464f4bc381da)) (q (w 0x246043809098a3 0x293a62dcc6f1131 0x161c6184a4f807a 0x327e1758cb89863) (w 0x116a05ac2e50169 0xe9c23f445b8baa 0x2e7e0038b9e88ff 0x1f2265cc0071abd))) (q (q (w 0x37453747c9947a 0xe5e3318396947b 0x159a1d3c3a70a35 0x19944cb451b8076) (w 0x265e1d18c4a8acf 0x244224bc037092d 0xb745fc49118056 0x2fe62278c5894df)) (q (w 0x2df22f8c4490be1 0x32c05a4b7d988a 0x11860278460816b 0x18aa488c3d31221) (w 0x14cc33b4c4b8112 0x357e0a5850e98b3 0x16e26b1c14b02d9 0x198c11b8b11183e))))) (q (q (q (q (w 0x1c143c34c1f8afa 0x270e4e182529acb 0x2d3e2588b4f1681 0xbb42c582031689) (w 0xde409189c6968b 0xc0c46d82db15e6 0x7940fb88bd1662 0x30e44be898b0582)) (q (w 0x34e406285d9130a 0x8dc2be8cef0dc6 0x25f44c585d9130a 0x1e3467541239872) (w 0x15f41708abf0e02 0x15e2579c2370cc6 0xd1c4d3846f02c2 0x99c1c8838f1516))) (q (q (w 0x327c07a87b51726 0x2cc417388091292 0x2a2c237856e99d7 0xd1c1a0818702c2) (w 0x3ec07487b504ce 0x33ac42b823112b6 0x20244a482e71662 0xde4579494989e2)) (q (w 0x22f444e894911b6 0x34e458881e503e6 0x48c67786e30de6 0x261443d857d046e) (w 0x17642f2898b12fa 0x63c28d41239872 0x2a74094812b0196 0x94c202823308c6)))) (q (q (q (w 0x14c36186e30e5e 0x1a042e084c69293 0x2522675c65d15e7 0x25f41178c750772) (w 0x271465f81410d42 0x2c344c282c10e02 0x9240298cf51316 0xfb449889471236)) (q (w 0x259c086866512b6 0x252418f887a9293 0xb84190883106f2 0x18045748ae49293) (w 0x32fc4be81f3030a 0x33d415c898b130a 0x24c44b3887b00a6 0xc7c47b849107da))) (q (q (w 0xddc28d814098eb 0x2bac5c9818f033a 0x2cc442b81e50432 0x31406580d301ae) (w 0x32fc4be83b9198e 0x33d44c589850582 0x246c18f887b00a6 0xfb44988479128e)) (q (w 0x105c4b3810d0cca 0x22724a4c4911292 0x25261ca894918ea 0x48e27881230cd1) (w 0x8dc26681030281 0x31d64c283ef0cc6 0x27e463a8bbf1755 0x21ec4c580530582))))))) (q (q (q (q (q (q (w 0x2524664810709b6 0x46c40481231262 0x1a244c9412399da 0x2f145e383770c36) (w 0x25264c582c10342 0x92408d81230655 0x25244b983951326 0x13742b949499262)) (q (w 0x162c2f68244978f 0x1a4263ac5cf0b92 0x2d72676c1f503d2 0x52c1a14b5d8916) (w 0x359e132828299df 0x1bd26b5c9b3161d 0x4aa6b8c9b30f7a 0xa2a6b9c19f009a))) (q (q (w 0x82c1814d7780e6 0x361628e84a09aff 0x221a6c3c02500d5 0x10d425b4d8987ae) (w 0x36361c283449b17 0x2f8a6c7c3890681 0x35c6494be38196 0x364606c849a9927)) (q (w 0x3640fe859105f1 0x5ac0388b628b23 0x52c4858a8696c7 0x5b404f8076950f) (w 0xb043114d9382d2 0x20c346879718ba 0x19e2311c44f0d5e 0x13dc1f647979a92)))) (q (q (q (w 0x24644534d9589c6 0x365e0e981db0486 0x36661e38547095d 0x16626cdc361117d) (w 0xd8445a4d9d8bfa 0x36861b0885c9b3f 0xf6c21e8a0b15f5 0x282e13382ed000e)) (q (w 0x12bc6d1c5470025 0x1c5438a0b1b4b 0xf440094a0b801a 0x1c5438a0b1b4a) (w 0xb341c94a0b801a 0xb746b28abe9b4b 0x369614e8da49b4f 0x2a1c5058d990025))) (q (q (w 0x4a6ccc00d000e 0x81c4ec4da98c1e 0x36b621c84709b57 0x4a6d7c2c11659) (w 0x152433f8db18c22 0x36ce0068007150e 0x1c41438dad0161 0x34195839d148e)) (q (w 0x1ac1768dab04ce 0x26f44bf4dad800e 0xb041cc87170efe 0xd8445b4db5931a) (w 0x4a6dac8f91b6a 0x36de0068007150e 0x4a6dacdb51325 0x36b45a38db980ea))))) (q (q (q (q (w 0x36b60068007150e 0x340038a871b71 0x174424183ec9b73 0x21826ddc65f14fe) (w 0x217443d8dbd86c2 0x18f6160863c9b7f 0x3706454836111c5 0x370e45c836111e5)) (q (w 0x37160d08a6b1029 0x24c26e3c2dd1619 0xd844764dc99b82 0x5ba6e5c9731166) (w 0x36e40038a871b46 0x37360068dad1482 0x1c5438da302d5 0x37141cc4dcf801a))) (q (q (w 0x371469888189b8b 0x1e9438f86a51b7e 0x34c66e4845f0c82 0x4340d08665140d) (w 0x34c441688b911e6 0x20b448e892c9a63 0x2d2c6e44dbf90ee 0x1c6c36687911b7e)) (q (w 0x36626dfcdc50e32 0x23aa6e4c48309aa 0x372a698c8ed1a62 0x37340628d311b7e) (w 0x37246d982ed1b56 0x99c16682af06ee 0x61c14e809305a6 0x36b46dc8a411b9e)))) (q (q (q (w 0x2172698c00d0be6 0xd8440a88a917d6 0x20c26dfc7190dce 0x21ec498898b1a0a) (w 0x36fe38c86e71b7e 0x36ac6df8dc51b95 0xabc1bb8db305da 0xa7404982d3059a)) (q (w 0x345208dcf030e 0x34c414481e51b5a 0x2c4a6dfcdb904ce 0x17f4589cbeb08be) (w 0x238c47b88ef10c2 0x36fc47688f31032 0x34c414481e50412 0x373c0c3809305a6))) (q (q (w 0xabc520829d059a 0x99c0068db91b5a 0xb044b74d319b66 0x183c3b04dad90e2) (w 0x34c454b47618412 0xb4c5458da49a63 0x36e4133800d168e 0x29c05f813c9b7f)) (q (w 0x61c520829d0126 0x373e2f386689b9b 0x21726e8c4ef1b76 0x2cfa6e9c8b90582) (w 0x74c6e88a8b1b46 0x373414382831b52 0xd1c6dc81871b7e 0x13bc50586590682)))))) (q (q (q (q (w 0x1c5438d3101de 0x37241768267001a 0x36fe2738dce9a63 0xbb414181d31b75) (w 0x2bc0494dbb84ce 0x36ec520829d0ae2 0xd041a38187001a 0xcaa2b8c2ed04ce)) (q (w 0x269c0b780ef0712 0xa226ddc53d071e 0x36fa6e6c2091b52 0x196429e8dbb0ae2) (w 0xd046dc8dcd1b56 0xbb469884e71416 0x340038a8704ce 0xb4c15380928ae3))) (q (q (w 0x61c2b88203168e 0x19641a083471b72 0x3469884e71416 0x78a2b8c26705da) (w 0xbb41018b4704ae 0x29e4195425784ce 0x12940b74a0b817e 0x29c5054a79894e)) (q (w 0xa9c52082cd0126 0x37246d5800d0506 0x36e412b8347030e 0x196417682670682) (w 0x282e2b884eb1b32 0x106420885d907e1 0x29c0578a791a63 0x13ac520829d0126)))) (q (q (w 0x15f408684329b77 0x20cc4c38665046e 0x35f2219c97f12d2 0x369e45188ef1b4e) (w 0x2a1c69884390025 0x61c6dd8287000e 0x29e40068dc9068e 0xbb413383411b72)) (w 0x36ee2b884eb1b32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,119860593524869),(8,119860593524883),(9,119860593524899),(10,89070240825456),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(51,756688309946753156),(52,900803498022609028),(53,900812294652502148),(55,2431064375634437656085536154981390103377748101),(62,16711630906),(65,14942214005766452543494),(71,105564995911839),(72,102816283893919),(77,1585320401456734217),(78,292183168932578180672694435848),(90,1860033377093230611),(95,14362566807),(99,20771479616322655426023469252228661254),(103,136904567357609),(131,77078208492409442245214342),(135,12618969115633971109919),(137,86871620378770),(138,117657945956498),(139,117658348617879),(140,117658348609682),(142,1121498573139058753),(145,631425591549671619974199418905),(160,35665599291092025290702856),(166,8080516166485946712196),(176,121506639339669),(194,10920927381589718278152),(202,10330361344806667583505),(211,1947304459941199242945950717706246),(215,8301962670360853946502),(222,1121523316177952921),(225,1008911880453062808),(227,9187518998432269516950),(232,128451984121095870547787811),(243,1333090231465041928),(248,10920688689159931633669),(254,11363649242107861958661),(256,2028404384168011847711556643110916),(273,1026919682631073957),(274,1026915284316102803),(277,3383639),(280,76171514163677233965932569),(286,10847144907794660253730),(290,95668787273890),(291,126455515512999),(299,8338770589566134149260),(339,8338788606713825362083),(340,131402915176610),(344,402907283746100504507686421772908233818116),(355,1582186420220897410657437207363590),(358,510089633756252594936701231238),(359,7600927850414539522182),(363,1026913077574344741),(367,11363649242107258019859),(376,981897982156161204),(386,1393944954803470532306562123364968728857985028),(389,463918595274227737),(401,11342651456),(449,1121517267924459668),(459,13209264933140576059433),(464,89070240825411),(467,767547912445664095210085416964),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(481,11953868503918762827780),(482,99517815881786),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(498,179226167279687),(499,179227241021511),(500,179227241136199),(502,14362935495),(503,15436677319),(504,15436792007),(506,990912328638914717),(508,1121524414749917334),(517,1049456924771819670),(518,118780098020886115820675078),(523,1523770),(528,15053020595190753755202),(529,923326993851793540),(531,986377388634980484),(532,89070240825351),(535,8377170021392622137647634810552358),(536,1531270608053706772),(537,2832507737878295163595901475765282497718976553),(546,1031448573240443021),(552,114912656949392),(553,89070240825423),(556,12618104419006816870422),(557,8523427204579470934178),(558,51989713908682455394680964),(560,3578997151557035933713),(563,12396644407632368042000),(564,564568667961439550270378352797),(568,123159329734856),(569,1076457628526428294),(570,123159329734800),(575,262469585527588075253608267780),(583,981902380739747986),(586,881516070392514679996881862677),(587,193138595286318047908881178633),(607,12618104422856248696902),(633,8301940138067320078360),(642,1589788262325731336),(643,6288240259219174182084450382430228),(649,17614238568164229386743450646725435398),(652,1121520016703406230),(653,193138594917351635189179219972),(659,30527332484802529967898632),(661,7600927848764735201414),(683,1765463836863447070),(684,13134568224770857803817),(685,1576312102422495262),(688,11400524734550818103316),(691,12618969113984703643670),(696,616558522464973237013074698397),(705,136903627808966),(710,126459139874978),(712,3791545930403809003446374208012030985399115782),(726,29319919527919615060738073),(730,982954919004746136508650536964),(731,13208400238163494576175),(758,140203236270255),(759,106390084321065884673318929),(760,37726371512884956802973384372658518878577282498566),(762,31058169933765299298639091808047630361364256571396),(767,7971868421698958719153862389284900),(783,2048768509300306193827614299308036),(785,27039018126270913460266185815902247087309601243142),(786,1648378493627318318),(788,17047609574),(789,16040902830),(790,1144041864204927174),(791,140197934325906),(793,1927051767548320303795608844550148),(794,17047437516),(798,279807698323392388059248271392),(811,15643388478538002350130),(837,14351864145614343290884),(838,14499438098204019703812),(839,1531291499445788692),(840,14647012050793696116740),(841,14794586003383372529668),(842,14794766178158820032578),(843,14610172612439680614406),(844,15089733908562725355524),(845,15089787958356128956422),(846,1607820805260312608),(847,13023932792477858709526),(848,3481897),(849,3514709),(850,3547417),(852,3252489),(853,3350793),(854,14351918195407746891782),(855,14462598659850004201478),(856,129660319644891343849947155),(857,14794640053176776130566),(858,127242468005662085500534803),(859,3991994022093142498183660141172383771250524166),(860,15385134061506068627506),(861,15532708014095745040434),(862,15938536383717355175986),(863,3252501),(867,34155733455309677091069977),(869,3514649),(870,3449113),(871,107606942218116409841975316),(872,6308067097520485106224008974770196),(874,3350817),(875,302093036513265115335368261654),(876,51509978354137316664296981290180280324),(878,3350821),(879,3252519),(883,3449129),(884,16020112000496532172603412),(886,3547433),(888,11252865191024542220294),(890,114860497212369227316109332),(893,3547445),(894,35665156524189462820978696),(898,3547447),(899,3383611),(901,292188005484523999757662289990),(902,3350845),(903,65289853477488417613971589),(904,193137991266184144307630505990),(905,900808995714924616),(911,3547457),(912,1052319159613538030652645515312),(913,986377388634964054),(914,7600855791170697257094),(915,3252549),(917,3252551),(921,3449161),(922,3481929),(923,3514697),(925,14499618272979467206722),(926,14610298737421724516418),(927,1261061224058265608),(928,139650862653469),(933,2793753),(934,3449173),(936,102767254987908162347769876),(938,1139531116543770772),(940,1010273924621906151859196362818),(942,3514711),(944,8449626716386507464867),(945,774708206148550700),(946,7084364974254185283648),(949,756693807639068712),(955,3514721),(956,139648849559684),(959,3416421),(960,3449189),(961,3121509),(964,1616854396015837232),(966,3481959),(968,3481969),(970,1026909785281298532),(971,2072781),(975,729668911339962396),(976,1035916984536039526),(979,15237560108916392214578),(980,963859390498111574),(981,954852191243370580),(982,810737003167514676),(983,864780198695960640),(984,136350314676356),(985,729666712316706840),(986,1134996176338190460),(987,1008895386771816544),(988,1540282755446382617),(990,3416445),(991,117108458356764),(996,574471886044213639015920894084),(1000,65893984305373307922112576),(1007,1139547061073256666),(1008,119860458913820),(1011,544758000333823975430472908932),(1013,123709890470023),(1016,102265051390005),(1017,119860996178004),(1038,8154447271713762754692),(1056,1396180759832076310),(1059,104466155479194),(1071,15385039467769938346004),(1074,8412471988114417819676),(1077,119860459012136),(1091,990909029164671124),(1094,119860459044908),(1107,510089633756239082487679156358),(1110,119860459110452),(1121,2292184662549794793656540073328660),(1122,837758600931737658),(1124,138551350435869),(1125,954846687443263509),(1127,1026919682362613907),(1132,12544348967910376710164),(1136,1026913082406707240),(1139,119860459208768),(1150,7859155233203050152083),(1151,62870636635070970534658181),(1153,1067470223769706644),(1155,8117526774615312072845),(1157,986391134744920196),(1158,2548021),(1160,9298118388183951843461),(1162,8117526769666905841817),(1164,6494033130150792765585),(1166,84628386370172851560062996),(1168,70126147164364328548991108),(1179,138553096503420),(1184,14631403632),(1186,16644784332),(1188,623997042811358791786505248793),(1226,8449599696438547857609),(1227,2150185509078721673959301611405318),(1228,1612350795918622767),(1229,139654955802683),(1230,12618104419007622332441),(1231,1540278906820018201),(1232,12544240884268099321929),(1233,1022435876964696212),(1234,1013416031782568093),(1235,8301962670360853979270),(1236,71333670855769177309012108),(1237,3416373),(1238,139104060448981),(1239,2150158270771006118228631549427716),(1240,17047724257),(1241,3416405),(1242,2793793),(1243,75264155698213596261810308),(1244,120410953269398),(1245,3481957),(1246,13134644792563942072356),(1247,1391671665264181284),(1248,544758907139085341769740632196),(1249,19647332181198188725927944),(1250,3383607),(1251,31132238211056951399620640),(1252,3383655),(1253,124259512238227),(1254,8707700969090300878988),(1255,7674638256168252833801),(1256,118211795796118),(1257,8707655931444088512657),(1258,1711489362825265260),(1259,13209264933140575862806),(1260,959366238378950813),(1261,193140408490553001469529890820),(1262,2793781),(1263,7822284272946888998961),(1264,118761685950662),(1265,1657456062095818800),(1266,13208400242012121219113),(1267,2072685),(1268,124259512524978),(1269,10403119255),(1270,124259109585043),(1271,15237542090120171896870),(1272,1661896990164615260),(1273,972895731307823254),(1274,1067478470241067140),(1275,1445708812874547232),(1276,2089023),(1277,16980287645),(1278,8302007727800892760212),(1279,125908175700131),(1280,8560320693827207323812),(1281,138554371711148),(1282,2150158270771006118235229424582662),(1283,35665599313605074752815124),(1284,8412530538214551486492),(1285,616558522464914682520733507741),(1286,1044961020786016419),(1287,2548009),(1288,1337633963870830614),(1289,104466155282579),(1290,136904701681880),(1291,119310501748822),(1292,12147957800),(1293,7859114700806403817619),(1294,954858789118541908),(1295,136350784495668),(1296,11342651444),(1297,139103590645933),(1298,16980418733),(1299,30528955996469640005132313),(1300,7859128224799693914259),(1301,70126146939162904623366280),(1302,13135221246718840119332),(1303,1531271707766587412),(1304,574473094970082794893887996036),(1305,990912329042010260),(1306,17114341563),(1307,3023205),(1308,3023189),(1309,12581188424407945125936),(1310,3136315816840481808389),(1311,118211594469399),(1312,927846538478362758),(1313,1873559574641508400),(1314,1607835650211070020),(1315,7600927858112328761478),(1316,1396180759832076326),(1317,13577312604387119996973),(1318,169328347742228),(1319,3763523139640452431888),(1320,1607853794636169308),(1321,8523368657784919367830),(1322,3023145),(1323,16980222149),(1324,8560329707622390669481),(1325,9335097462319832539309),(1326,99517413482644),(1327,1062977070912282820),(1328,62266579594166224563601542),(1329,4482954797575102453441908524089478),(1330,102816283836479),(1331,138550008356917),(1332,8707705472689861066915),(1333,1134990673343586328),(1334,1144013822497169554),(1335,18777313047144870041012963846696148998),(1336,9408767325230800699526),(1337,8302025743848334500000),(1338,16980385949),(1339,65289853292827638014066824),(1340,7859263343234278203532),(1341,2072669),(1342,62266210636771150550663302),(1343,139654017278130),(1344,3121493),(1345,9335025397028340605076),(1346,9335025397028340605081),(1347,66195588485396870957416580),(1348,842270998262964381),(1349,9408767324131020636294),(1350,1135030262943187009),(1351,1135009369000779821),(1352,1040449725517078678),(1353,16980344941),(1354,8707908163813708046537),(1355,104466155413667),(1356,725165861937872960),(1357,1117018063993380901),(1358,193138595101796555179694358532),(1359,13577312604388260847633),(1360,1603340847884836900),(1361,279798025256529416402686427142),(1362,1040450275608535241),(1363,1013428677374058647),(1364,990912329042010308),(1365,118761685827731),(1366,120411020517574),(1367,591805464999241495041939898504),(1368,8560320698775009304709),(1369,124259244089522),(1370,1040457422299799716),(1371,1333122117302255624),(1372,309521886228302927063826473008),(1373,131403183644834),(1374,1333122117772058660),(1375,1396172513494843433),(1376,1040457422434017446),(1377,12101573072442572193800),(1378,1603349094557589540),(1379,2629913),(1380,8560320698774203957381),(1381,1396180759630700585),(1382,8707786537483153735837),(1383,12544168821175362166809),(1384,8117490725474308169876),(1385,10330505466592283009044),(1386,136904567357641),(1387,84628386370159656615223316),(1388,12544240884268099248148),(1389,12544240881519320178708),(1390,1022438075987951764),(1391,13134590743870720876589),(1392,102762421346442267177951261),(1393,10330613566177009647636),(1394,13134568224771998818340),(1395,13134568225872584286281),(1396,2924841),(1397,14508622630536774728990728),(1398,12987016787981905764384),(1399,279803768023152512159233417241),(1400,19647332181198188591710216),(1401,9408888943313138933970),(1402,84628386424220445135052825),(1403,8449473569807235809324),(1404,1031423832416952468),(1405,8707786535833684967581),(1406,136904701575369),(1407,981886983952621717),(1408,198092471690864723261254696968),(1409,15495773982006404784160),(1410,12986944727638283100185),(1411,1715930838434857028),(1412,7600927850414807957638),(1413,9187509997279993208996),(1414,1396163717401821209),(1415,102770058275970783453151252),(1416,1387164214124421140),(1417,279807093454622676578401026073),(1418,12544348973407935283220),(1419,1535786853340037188),(1420,32644723813298474989461524),(1421,279803768724151291762180300820),(1422,139652272201852),(1423,139654889734197),(1424,139652809531549),(1425,139650460000321),(1426,130868544479232219815288840),(1427,7969952814327443783828),(1428,12101501001654192971784),(1429,1396180759227973654),(1430,3984960646211441074212),(1431,10920927384338698674184),(1432,102816485245076),(1433,614085967448973804700899147924),(1434,1035953272715100322),(1435,2393574425531799634104970014957638),(1436,127007687327907),(1437,1261021640901419016),(1438,1261055726097432584),(1439,8117346601489669456017),(1440,68916741670855888258367620),(1441,8117409653533988520083),(1442,8523238030303229690019),(1443,6899875012220888047756),(1444,129665264115498192266797076),(1445,13577312604388260913200),(1446,12618104419007823659030),(1447,564565947767651439914572292244),(1448,1013428676904353937),(1449,1396220894757929001),(1450,11438129874453697806377),(1451,995415928669397190),(1452,1531274456680013844),(1453,1044961020786016365),(1454,118761685459091),(1455,1062977070777532485),(1456,1040450275608510665),(1457,42373605005846630055969309873677746310),(1458,1148524020402356384),(1459,7859155234852317593747),(1460,6383294111765882896529),(1461,995415926924337330),(1462,8560226109437798056007),(1463,1396172513494868009),(1464,1026915276597567525),(1465,13577312604387119833129),(1466,106689659152058162130133000),(1467,869299743993495686),(1468,14631403655),(1469,774704906203734060),(1470,3791262810821603970887542994623255882623926276),(1471,130854770163776),(1472,13577952160616398061616),(1473,140203706032315),(1474,124258908168355),(1475,864793391425650741),(1476,1026882291248734245),(1477,8412471985915394564120),(1478,995408229403304106),(1479,169335864074260),(1480,1396207701625028630),(1481,76169337240737896247361660),(1482,71636418769958504596865160),(1483,107605761626495690282926100),(1484,8449410519962276364451),(1485,62870636594534725866102924),(1486,12101519022649973981192),(1487,56221544649715656646959237),(1488,460566893770470655403062558853),(1489,139654688317504),(1490,1657464858189070416),(1491,13208400242012121243686),(1492,11474406286437630132246),(1493,1148536666665304216),(1494,12544200348022356475909),(1495,193138594917351632440735694852),(1496,1139541005369638956),(1497,105784588312523450102751262),(1498,1396256078056275993),(1499,12752158772),(1500,99136086609449551411879961),(1501,9298280537558256238664),(1502,5903665253400882323589),(1503,140203370799303),(1504,69823436044572959950012552),(1505,815240603533221912),(1506,279803768465896887926399508505),(1507,1013430876867133593),(1508,140203370545351),(1509,2695449),(1510,136904768676041),(1511,136904701567177),(1512,9298280527662651588680),(1513,107598567364772951415431204),(1514,1116992224263118997),(1515,136350717378625),(1516,118761685827607),(1517,1481701871268823048),(1518,2695465),(1519,11806353092076257017881),(1520,30528955996465789566951449),(1521,1531274456545304595),(1522,1121520017039089824),(1523,10920657160113913798661),(1524,3726625146244608368665),(1525,10920801280799883427865),(1526,10330613552982870097937),(1527,35666447863835764665294870),(1528,9187550532427432140966),(1529,9408960997608574730392),(1530,107606942186582415551791124),(1531,136904567349449),(1532,153826074712310752356334116195437035700228),(1533,1612345298226036777),(1534,17114644654),(1535,252563344724350988826827685894),(1536,25692699171557228517990405),(1537,1914161240856166448),(1538,123314344747336099095494722),(1539,13134536697925339783204),(1540,17614096571487847502513096721686503430),(1541,1121526065091354788),(1542,12544222866021097381913),(1543,3023201),(1544,32644723786275776908001300),(1545,2924887),(1546,1008892082800304153),(1547,2089071),(1548,1657464858189070384),(1549,13134568224772871004201),(1550,279804977834523939713377796104),(1551,3800484181232996130836),(1552,89463204114834492072730649),(1553,153933305774087),(1554,9187527992980495990848),(1555,7221154383466571819022865914134564),(1556,215510050996295),(1557,14227767359),(1558,59156649995001022158925768255099707428),(1559,1603406269162233892),(1560,1062976521022054601),(1561,1531277205727518740),(1562,1603343596932341796),(1563,7822230220408129495172),(1564,136904567431369),(1565,16912990332),(1566,881516070392483148201413910548),(1567,1396180759630569497),(1568,1531276106215890964),(1569,1135012671294472216),(1570,186922681524244),(1571,954875284611965077),(1572,193520556695584),(1573,16040902801),(1574,12101501001654058754056),(1575,801729803912790148),(1576,815240603533221972),(1577,202317723459632),(1578,13208400238161615437859),(1579,8264956587270854148140),(1580,139104060399829),(1581,1139541012483276844),(1582,1333091880732508165),(1583,584373592600742293711931859101),(1584,8117409651884117090444),(1585,1603340847750127651),(1586,767612289221235049716290625557),(1587,864785694038827049),(1588,17114710079),(1589,1914170036949188656),(1590,106115624075313),(1591,1139541012483776624),(1592,1333091880732483592),(1593,59243748473242993550229637),(1594,77077802695573816066187432),(1595,1062975419295498403),(1596,1031449119036588164),(1597,980472087565787576298069237766),(1598,124259512541362),(1599,1062976521022021796),(1600,202317723697231),(1601,12986944727637813633041),(1602,186923151433795),(1603,14020088513050473832525),(1604,8264956585624875040796),(1605,1531274456948449348),(1606,1396172513494917161),(1607,105565196886075),(1608,3023169),(1609,15385039467768126316549),(1610,118761685827763),(1611,27808430166968156451012616),(1612,64381941452015000288903220),(1613,10330325317109160247304),(1614,1333126515751460900),(1615,99516809453715),(1616,954868682508107835),(1617,8707732492637753811089),(1618,71334187360099641616343197),(1619,8486317514509389709340),(1620,37783433354953238614933524),(1621,124259512262803),(1622,14610172621787475607558),(1623,9187527986383426224180),(1624,136351590015108),(1625,309519165702428380786294333465),(1626,1878069772278399068),(1627,508950193501503496),(1628,76473118411316372855619747),(1629,5152177735525100379534804260659225),(1630,15238159079420495020073),(1631,631424684191242153794815443112),(1632,84627943648315082530856985),(1633,107606942218116410311876681),(1634,1535741218305245192),(1635,25692699239097478362071048),(1636,136904768757975),(1637,8560329705973257404578),(1638,13134644785966536302633),(1639,70126147119328882098208916),(1640,2892057),(1641,1769950940862922756),(1642,136353602519124),(1643,114912388489360),(1644,508963389520060457),(1645,108210298985309547463589929),(1646,1013430327178862752),(1647,1026932878649893013),(1648,564567156804165031984178462917),(1649,2941239),(1650,88520887820434),(1651,106394769843600203270660128),(1652,1891547581784653856),(1653,9408888943313138933939),(1654,119988322805682997972582406),(1655,986392784549593245),(1656,102266662002753),(1657,584377824689863854081204355237),(1658,463918595274252313),(1659,7859258841836089974932),(1660,16980386005),(1661,13577312605488040771629),(1662,990910679572963476),(1663,1044962122512515238),(1664,119860459159610),(1665,1121514519011147974),(1666,89464679944441726964629529),(1667,2892105),(1668,279807093454676733519435530269),(1669,22064667280065436634521622),(1670,1445673074249875476),(1671,10330613578271906013204),(1672,487303126865555190616567798156596986642436),(1673,12101573072442572193860),(1674,1445717610175758384),(1675,136904768757961),(1676,136904701550793),(1677,15975209156996300570649),(1678,13171304057792448725017),(1679,12101528030949210136584),(1680,32644723813301223768604740),(1681,2089190),(1682,13577312605487772540976),(1683,941344691298836612),(1684,3726625148993387438105),(1685,309519165776233378077517357088),(1686,136904768757973),(1687,89464679944430731848351769),(1688,75263602228335191608819848),(1689,30528956005479586696863769),(1690,302093036513265115334831390745),(1691,2810197),(1692,10920981434130827100196),(1693,13134568225872584024105),(1694,107598567409817745459912740),(1695,10367507065323370291225),(1696,34155881083312061513179161),(1697,17114644673),(1698,1049464070926041191),(1699,1531362967366049812),(1700,16980484301),(1701,139104127582380),(1702,16980410540),(1703,84628386370166254490329113),(1704,12581116343169574944788),(1705,990910679707459780),(1706,9335174024613210726569),(1707,136904634474695),(1708,1026942225304035460),(1709,2892087),(1710,12987016787982039982112),(1711,990912328639144093),(1712,628940037776913479627451900052),(1713,8117553783565471350924),(1714,2924855),(1715,6899875013320668119180),(1716,27808430157957108569636872),(1717,126041880303552395066245140),(1718,9187550532425552830630),(1719,102763306790158905553362969),(1720,15385147566806989971476),(1721,10330613552982870114321),(1722,10920927384338698674214),(1723,8707655931444088512645),(1724,1711436585126092892),(1725,114861087508179586625798212),(1726,107599010140683813456879657),(1727,1031423832416870548),(1728,32644723813294625893433412),(1729,3984960646211776675881),(1730,12544348973407935168532),(1731,900812294652600457),(1732,8449599694786998206597),(1733,8117540287063730528404),(1734,869297544165146778),(1735,1148524020402372778),(1736,12544200348022960726041),(1737,66498447125092136012382340),(1738,136903761911961),(1739,38385637032569177014461660525797548166),(1740,534854480019739113057173135517),(1741,139650057347137),(1742,13134644792563807584292),(1743,1026919679476400193),(1744,810740300292562984),(1745,8154442782410202701981),(1746,42207167515499050028812074520858042502),(1747,4624864813013940520325661843767337),(1748,8744788135113588580515),(1749,7859128224800969089181),(1750,1008898681950707761),(1751,34156139364759486767374372),(1752,9335119974269313196195),(1753,76472417331445034755842205),(1754,42208100602912533112996075512787140640),(1755,7600977395508267212957),(1756,7600900826617349382285),(1757,5050847416032581079209298938273928),(1758,864783495820910632),(1760,900825490670985288),(1761,105565196886128),(1762,792357794110791564582921420848),(1763,1396163717401845785),(1764,616559127186164482957359997085),(1765,1135030264286052448),(1766,69219046881190300020400268),(1769,810740296265924657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca6d3cda711e1 0x24542194dbf86c2 0x29e46d183f30922 0x373432c82571416) (w 0x37246cc82671b72 0x1c54382ed1b56 0x21f42b884eb001a 0x36646dc865904ae)) (q (w 0xcaa219c57109d6 0x10cc545838900c6 0x3432c82571b56 0x13ac6cc83411b72) (w 0x36ec13382ed0ae2 0x2a2c0d8832a8867 0x29e61b088f0922b 0xe7448a8db510f9))) (q (q (w 0x79468c8433031a 0x36e46e682571416 0x366432c834106ee 0x2a1c6d9857109d6) (w 0x36ac133800d000e 0x366c47c425785da 0x26422b8c9930867 0x17f44c749159b1e)) (q (w 0x23ba505c97b1312 0x2e2445c4d9986c2 0x7942ca4b8990ee 0x366e14382830be6) (w 0x345a382d314f9 0x2d1611f8b4494fb 0x263c45d836111e9 0xd8448a88f49b47)))) (q (q (q (w 0xbb46d582571176 0x363c4c9491584ce 0x36cc48a898e9b6b 0x115c4e7425784ae) (w 0x17cc0f2864104aa 0x2dba48ac2870506 0x20ba4e7cabd141e 0x3343464db381b2)) (q (w 0x137c5e04dbb990a 0x22cc1dc8aee9783 0x2bbe40a88a9115e 0x254c4b58bc510e5) (w 0x4a6e4c8291256 0x340038a870a96 0x34a44714dcf8cfa 0x1dfc24a4dd19032))) (q (q (w 0x3494461879b1366 0x25cc22f86810c36 0x21c6d280130a82 0xabc0f2829d05b2) (w 0xee44c58287059a 0x25f412b895b1262 0x340038a871b9a 0x36e413382890406)) (q (w 0x230e54b85111b9e 0xf7446184470025 0x1c5438dcd04ae 0x230e6dc8267001a) (w 0x2bc16c829d152d 0x3414382cd1186 0x36e413382890406 0x20c469989729187))))) (q (q (q (q (w 0x2c426eac87b1a2e 0x3141d9849d13ba 0x375427b813d1a62 0x2bc23c8347017e) (w 0xb644b380ab014e 0x172c2e6829f07d6 0x74c17688c30bb2 0x256c14382cd03b2)) (q (w 0x2a1c6e6897d04ae 0x22f44c7800d000e 0x80c6e7887b040e 0x2fe6dc82670512) (w 0x26141a08377139d 0x22f443d80bf053f 0x81c10182af1b9e 0xbb4144828703ca))) (q (q (w 0x2a5a05fc2671b72 0x8b452448c386ee 0x16542bd864503c6 0x1b8c37289c50efe) (w 0x162c14f4dcf83ee 0x373c127822d03c6 0x99c17681f71186 0x194c322830e9b9f)) (q (w 0x27143bf85951bab 0x8b412786e30dca 0x2cb44c2858b03c6 0x259c1f0899e9baf) (w 0x164c1d98bc10826 0x29c05783a71baa 0x8b414d82d9012a 0x251c2c585d903c6)))) (q (q (q (w 0xabc6eb81f90492 0x1dfc371822b138a 0x4346144dd98dca 0x2afc2dc831519a6) (w 0x26142be82370cc6 0x1b8c4e289c91bb2 0x7e41f9891b100e 0xdd2614c2af1bae)) (q (w 0xc3c17286910e12 0x26721bac91b100e 0x259c1f08dd988f2 0xb640578bc10826) (w 0x162c2ec81e30536 0x264c09189729bb7 0x376c4c28d1115c6 0x1b2c3ae85930766))) (q (q (w 0x1c04381877f0f1a 0xcd40e483750dfe 0x7e4124891b128e 0x94c02680471bae) (w 0x2524614898b055e 0x48e17688bd11ee 0x137c1f585d91461 0x19943318967130a)) (q (w 0x434571897286eb 0x1d7c4b384f10d4a 0x2bc6ed8bc10832 0x78c14d82d9014e) (w 0x30a647b858b0bb2 0x26142be82370245 0x252417682491852 0x29c033412391ee)))))) (q (q (q (q (q (w 0x2524461812306ea 0x2cc406280ed1062 0x5541248dcf117a 0x256c1338271000e) (w 0x48e47b82af12fa 0x29f21bac44102d5 0x9fc091887b1512 0x263c2f982ed059a)) (q (w 0x95c05f89f51b62 0x2a1c1338db91b9a 0x34ea091c007001a 0x1e4448a4a898efe) (w 0x2a2c58886f70d42 0x262c160897d1326 0xd0443d88bd11ee 0x36c46e6816f018a))) (q (q (w 0x340038a87017e 0x48c1418207168e 0x245617682671b72 0x2454614cb8d0025) (w 0x340038a870246 0x1a74572491584ce 0x25f42e585d91262 0x21ec47b898b0582)) (q (w 0x259a34ec18d06ee 0x20c44a48d331782 0x10e40d880a512e6 0x189c0098a8b134e) (w 0x256c2f9869d14fe 0x95c4fa898f12fa 0x7945a3887b1b9a 0x81c45e81d903a6)))) (q (q (q (w 0x23dc6dc81230506 0x1c54380bf1b62 0x99c48a8341001a 0x23dc160829f05da) (w 0x2d1c43d898b05da 0xa0c10388bd03ca 0x36c41338db90246 0x340038a87017e)) (q (w 0xbb405f8db11b6a 0x340038a8704ce 0x48e10388be817f 0x2b9414fc51114a1) (w 0x17f41ee88a9088e 0x13c453943dd915e 0x186c55c8dcb0a82 0x19c41ee85d90b96))) (q (q (w 0x8cc31243dd915e 0x27143ce830f0c72 0x1cec3be87810f26 0x192c336866b0b2a) (w 0x2bc1ee864f0c86 0xddc5208a8b0856 0x22ac09183410026 0x7640f282ed114a)) (q (w 0x95c0038a871b9a 0xa1c16682af0b56 0x81c133800d1b72 0x2c421eec0bf0bfa) (w 0x1f8c47288df1812 0x1e1c1b086fb11d2 0x192c336866b0b2a 0x27540b744478bfa))))) (q (q (q (q (w 0x1bec3e08b11018a 0x18962fe87870f02 0x2f0434ec48f1671 0x367457283b311c6) (w 0x23a405380af0c4a 0x290414e836105b2 0x17f4101800f0682 0xa1c166842b088e)) (q (w 0x340038a871b72 0x99c12b80bf03ca 0x370c1ee81c905da 0xb3410380bf1b6e) (w 0x99c6dc8287001a 0x111e3c0859487bb 0x18961b08dd111d1 0x304234ec00f0d39))) (q (q (w 0x372c45787938a3a 0x23b248ac67106c2 0x370448a88e90f26 0x5bc062869d17ca) (w 0x228a34ec1e50362 0x5bc4d3862515de 0x2a2c614869d0202 0x10cc1a08377071e)) (q (w 0x9fc2f982ed001e 0x1c543826707ba 0x95c05f8207001a 0x13c42bc427f9b72) (w 0x123c1768b388867 0x1c5438257001e 0x17642e683eb001a 0x40213fc1d904fe)))) (q (q (q (w 0x1d345874625864e 0x19d43e387c10df6 0x2a5a34ec0d90a3a 0x1e4e006852b070a) (w 0x95248acb8d0a99 0x2e6c52349498dca 0x36dc21c89d5873e 0x24540b78101050e)) (q (w 0x81c54380bf0ce2 0x99c6dc82cd0506 0x3412b8007001e 0x30a40b749158f26) (w 0x2a1c1668793018a 0x99c6dc800d000e 0x2574572893294a3 0x2ae637b89bb12fe))) (q (q (w 0x22a402983b9192d 0x293445a88af102a 0x197c22b84771572 0x29fc5f8806b0162) (w 0x291c080816f0a22 0x162c00789a5064e 0xa1c2f98d971b1e 0x81c48a879303ca)) (q (w 0x95c5a282cd0506 0x340038a871b9a 0x294417682671b72 0xbb41338d8f1322) (w 0x99c5a28d8f10fa 0x36f405f479385da 0x9fa48ac793168a 0x106213fc1d30f26))))))) (q (q (q (q (q (q (w 0x238c528c4f10bb2 0x5bc57284410a9a 0x2ac05380af0efe 0x1ba416c86e5018a) (w 0x27d4116829b1aea 0x9fc141828903c6 0x162c33882ed11ea 0xb7412b88e9168a)) (q (w 0x245447980bf0bfa 0x36e46e6879311de 0x340038a8704ce 0xa0c13f88f494ff) (w 0x23bc4798a7f055e 0x2a1c1338db91b9a 0x24543c9800d000e 0xa240e983dc94ff))) (q (q (w 0x29fa1eecdb904ce 0x366253fc0bf06c2 0x373448a8a7f03ee 0x1c54382671b72) (w 0x24563c980bf001a 0x123c5f28bc11b91 0x2cc459c832102c2 0x27d45a2800f12f6)) (q (w 0x25e410380070512 0x99c1a08377068e 0x1c0068a8705da 0xb6405580a7015e) (w 0xa0c0f1829b011e 0x373417688b5040e 0x1c54382671b72 0x2d142c58257001a)))) (q (q (q (w 0x1b3a53fc9150f26 0x94c37289b30efe 0x2a5a55cc0530772 0x1e4c04480870726) (w 0x78c14d82d88113 0x224091829b8506 0x162c6dc826705da 0x22648a8793168a)) (q (w 0x334c02b81050619 0x1d143a186a90d22 0x1b4c0d24123806e 0x1ad402b81730d52) (w 0xc3235ac2e5016a 0x484186c3150c92 0x1ad434586a700ae 0x119c32087990f3a))) (q (q (w 0x37542c984930246 0xdc38f87050732 0x11f408286b0862b 0x1a44669870300ae) (w 0x1d143a181230d52 0xc543d2864108ce 0xf046ce4315806e 0x1b540d2449383f2)) (q (w 0x119c5fc8747016a 0x190431c803902e6 0x1b9c4e2879d061a 0xc544e182530dc6) (w 0x14942fe82c10926 0x119a01cc51d0a2e 0x94c62e86410246 0x1e044e286ed0f3a))))) (q (q (q (q (w 0xb0401c877d0f0e 0xe628e85250bfa 0x245c4848a5111f5 0x2bc0b780c50072) (w 0x74c14180ab014e 0x2540e48155045a 0x22ea01cc51d0a22 0x2d648a820704fe)) (q (w 0x48e45d80ed0661 0x94c24e86a30dd5 0x123c5f2882700a6 0x3c0768b3908ee) (w 0x13d42bc4173818a 0x5cc45981a58202 0xe40b783b90246 0x1c00785110a3a))) (q (q (w 0x69201cc22d0582 0x48e003800f02c2 0x6960b784410025 0x1dfc661427f8246) (w 0x117c320879b1366 0x17f4160827f1166 0x171c340427f915e 0x9fc4548caf0826)) (q (w 0x27d42d588af0072 0x2ac6e6813f000e 0x2c5218ac0af014e 0x207c4948bdf136a) (w 0x127a2e3c2c1124a 0xe41dc81731476 0x11dc11685fd0582 0x2f7a0b9c0c51672)))) (q (q (q (w 0x2544411891d158e 0x2f045f285c702e6 0x123c062816101da 0xc5459c8b3108ee) (w 0x24543c98b45001e 0xe4412b89f50582 0x2ac0f18347027e 0x2d414180af014e)) (q (w 0x2a1c6e680bf0b16 0x2a2c6dc8a7f000e 0x22417682670682 0x35c438b40b5801a) (w 0x484129417397be 0x1bfc3728399061a 0x3b44178d710e2e 0x256401c81a5018a))) (q (q (w 0x27d41168347027e 0x78c14d80ab015e 0xbb410382830512 0x2a1c1338db91b9a) (w 0x162c12b800d000e 0xb0448a8793168a 0xe605f8a7f0bfa 0x6964bb81f7116d)) (q (w 0xbb40f182a7048d 0x81c6d0431584ce 0x35c45214315862a 0x21c4433851d08be) (w 0x197c2478be51782 0x3c062816110f2 0x2714186416190da 0x68402989c2893f)))))) (q (q (q (q (q (w 0x2f945e0896f125a 0x171e4c4865f091e 0xb3447781f71145 0x2cb2358c1e50506) (w 0x1ad645a88b70bfa 0x22e2369ca0f1579 0x369a36ac981139e 0xd8435a47439186)) (q (w 0x373405f87430582 0x1c54382671b72 0x35c43c546b5801a 0x13dc20883e10b72) (w 0x372c28e827f1152 0x31408088bb0246 0x2904545816f014e 0x19c40078341068e))) (q (q (w 0x17cc1248283011e 0xa2421c844113ea 0x22bc2be8db703ca 0x7dc331823704ae) (w 0xbb405f86b11b3e 0x36e46e686b5034a 0x340038a8704ce 0x1ac46cf81f7117e)) (q (w 0x99c6dc8dcd0d6a 0x2fc0068007150e 0x5ce28e81728247 0xd0414e8bfd1b49) (w 0x48c1038283011e 0x341338db905da 0x33d449641238492 0x25bc5f2843312c6)))) (q (q (q (w 0x20b4062898902e6 0x5bc4ab88f31302 0xddc2f984410872 0x1b520b9ca41055e) (w 0xa240d2c1e5040e 0x95c1338db902e6 0xddc0918db7017e 0x6920b9c00d055e)) (q (w 0x69615783770246 0x26040768b891659 0x17cc220816f12f2 0x29040b981a50512) (w 0x99c6dc8dcd055e 0x36dc0068007150e 0x370a0b9c1230492 0x99c6dc8283040e))) (q (q (w 0x2a5a091c123017e 0xc52091c12302e6 0x2d1c141886103b2 0x14743ac417384ce) (w 0x7fc21986dd10e2 0x164c573802310ce 0x21a43bf87bd1542 0x21ba011c57d10c6)) (q (w 0x1d1c5f284671632 0x6840c7869b10e2 0x1e6c1cc89990c82 0xcc401187170f16) (w 0xd8442e80ed1022 0xa24220816f018a 0xc5404a80af03b2 0x72443b88e105b2))))) (q (q (q (q (w 0xddc215826704e2 0x21a40b9829d055e 0x21d42be88610fa6 0x290412b886d10e6) (w 0x2fc6db812302e6 0x1c54382671b9a 0x8e0068a971b72 0x29f4144814306e9)) (q (w 0x5cc52080230406 0x99c6dc8123152e 0x8e6db80bf001a 0x2c40b781350201) (w 0x3c15688a70a56 0x10e45c68257000e 0x81c0e98db7050e 0x36e400682cd0506))) (q (q (w 0x2754080412384ce 0x48c52381b702de 0x2e3421c82070c52 0xb346c782870506) (w 0x36e4176800f0046 0x95c006800704ce 0x6341cc40239b6e 0x48e0bc81268203)) (q (w 0x4d641680ed02dd 0x23ba044c0890045 0x99c6dc8dcd14fe 0x1e4c0068007150e) (w 0xe447a41738046 0xd0443c83771176 0x8c5a28793122a 0x4d201cc2ed04ce)))) (q (q (q (w 0x27d4220822d0b8e 0xabc52080a7015e 0x81c141828903c6 0x21e401c88f31172) (w 0x2241a083771516 0x95c6db82ed001e 0x2a1c1338db91b9a 0x2d142c5800d000e)) (q (w 0xe601189150f26 0xf74044c8c30169 0x2d6011803902e6 0x14745718d710d89) (w 0x29444b1896f021a 0x4d641689571782 0x20b409a8ab91259 0x17cc05f80b512ae))) (q (q (w 0x2a1c6e6825713ea 0xabc21c8007001a 0xa6c05381e3045a 0x1e4c6db817307ba) (w 0xa0c011858b168a 0xbb419082671b72 0x81c01c8b31018a 0x2c5469b899e816b)) (q (w 0x23ac47683e108f2 0x17645e08a510826 0x23a440c8ab911c6 0x29c19080c5016a) (w 0xa6c59882af045a 0x2fc103828303c6 0xbb45a287930b16 0x373412b89f50be6)))))))) (q (q (q (q (q (q (q (w 0x3454382671b72 0x5cc1ee8439000e 0x2d66db80230072 0x2d445c80891145) (w 0x24543c9817307ba 0x58201cc0390046 0x2ac0b5858b05da 0x21dc14d808f014e)) (q (w 0x17cc4fa84410872 0xa0c1448b31055e 0x245401c885d040e 0x8c2c58b450f26) (w 0x373412b80bf1b6e 0x1c54382671b72 0x18da01cc2ed001a 0x1e043ce808988be))) (q (q (w 0x120c4ad40a795ca 0x4d63cb8634816b 0x58622a86811299 0x5ce2a585370025) (w 0xc4a0d2c659099d 0x94213fc2e5020a 0x40c18642ad83ee 0x83c6bb42d9899a)) (q (w 0xdd611b830c862b 0x2cc21eec1a30d35 0x13444f044338436 0x15c354869688ab) (w 0x171e648863e88cf 0x19d20edc1db0489 0x17f424c86299502 0x121c1d746a98772)))) (q (q (q (w 0x1cf2358c20b043e 0x2dd46ae46b599da 0x1b560d082c100a6 0x5b236ec51b0625) (w 0x57c144474380e6 0x436d81fe82bf 0x7fe34c872c8003 0x344a36dc3b30825)) (q (w 0x171c1cc474587c6 0x1d1e1dc8ace8b8f 0xd7c4c789fb10a9 0xe0c4ad475986c2) (w 0x15143f047d392ce 0x24da431c5490a66 0x229e42b85470a6a 0x15244c748b792b6))) (q (q (w 0x3642461c95910aa 0x238632380d9198a 0x226a484c35f1095 0x165a48ec35d1446) (w 0x14bc4a2494d95d2 0x270e33d89b58a7e 0xf624e7c6011835 0x273a4eac02b088a)) (q (w 0x277417c49cf8c8a 0x1be43518b1493eb 0x34a417c89311252 0x7dc323864901b2) (w 0x290e2448d5e9477 0x7dc2fe89bf05f1 0x26524dfc6450c92 0xa7c1c14a5189a6))))) (q (q (q (q (w 0x26fc2fe80c50b2a 0x190c47588ef03ee 0xee458b429f8c8a 0x3642540c74714fb) (w 0x192406c89f50c8e 0x18a63148b14950f 0x337a550c9bb0b25 0x2ae625784b114ae)) (q (w 0x2b1e29985451289 0x3140688a8310a9 0x12bc01784b095df 0x2b8e06c8ae2961f) (w 0x18d258bc3b3096d 0x216458cc7970a6e 0x14bc3f04b478cf6 0x19ec3cb8a7516eb))) (q (q (w 0x2f3c53789329713 0x14cc4c3896912ba 0x18d4331866503ee 0x202c4ba897f131a) (w 0x2e6e31a852f10fa 0x34a44258bcf1085 0x2124426884f1a66 0x14cc6a18537106a)) (q (w 0x105c17883530a5e 0x19ec5128b9b146a 0x46c179832b0f2e 0x2a1c4ae4b9b82c2) (w 0x7bc1b4885913f6 0x19ec288887d113e 0x46c179832b146a 0x14dc1784be59736)))) (q (q (q (w 0x105c1a88353106e 0x19ec3cb8b9b17ca 0x20f25cdc16105e6 0x2f96464885706c2) (w 0x8745f8c3d50b51 0x3dc1e984b697f3 0x2fe63078bf89813 0x299c47b836b1105)) (q (w 0x25fc2e985a49853 0x2c543a986fb1622 0xb4017895d12ea 0x59c29a8531018a) (w 0x99432d852b02d6 0x18d40a583450686 0x261c509877900e6 0x20341b6866310b2))) (q (q (w 0x2a5c323887d1326 0x19944b34c9182c2 0x3316332884a9987 0x337e0b0852b16c5) (w 0x197a648c6851921 0x7942c389190672 0x257451d8a8712fe 0x5ac28885350a62)) (q (w 0x2f3c31a814b0912 0x2164038898712d2 0xdb404986630cca 0xe6c43e8993101a) (w 0xe241c38385073a 0xbcc1958b9b1922 0x5ba1c3c1610236 0x1d41418b8d005a)))))) (q (q (q (q (q (w 0x29bc481895c9233 0x794016898d12ea 0xa0c143865d134a 0x202c43e8341059a) (w 0x284c3bc8075101a 0x26fa481c161152e 0x302c0b3897f018a 0x9dc139898d0286)) (q (w 0x994295839f1612 0x1d45e789331206 0x199442c898712d2 0x264c406836d0cc6) (w 0xbcc1958b9b10fa 0x1a140b083870236 0x2c421b816a9207 0x2696211806b028e))) (q (q (w 0x59c220802d1945 0x269448c833d02d6 0x261c4b48793179e 0x198c332885900e2) (w 0x264c406836d148e 0x240c1c4839d0736 0xbcc1958b9b070e 0x11c21c3c1610236)) (q (w 0xa0c11385d31992 0x1e4e038826f179e 0x25f432f8d290169 0x4a05ac20903ae) (w 0x2d414181df18fa 0x2c205ac1610b16 0x1c45e7806b0f26 0x5bc285815283bf)))) (q (q (q (w 0x145d0879382ce 0x46c17980b503be 0x14ac5e7893110f6 0x58403888090bda) (w 0x5bc57f8cde816b 0x2d421289cd0882 0xe6c1c68a7100e2 0x20242f6852b1876)) (q (w 0xbcc19589931986 0x58433189850236 0x105c1aa835310ae 0x264a05acb9b070e) (w 0x105a0efc89f06d6 0x22741a88387946a 0xd541c3490383be 0x2d40ef8903070f))) (q (q (w 0x46c1798b9b0656 0x240e58c867a816b 0x2c7c4d2c35f168d 0x2d41928a3b91f2) (w 0x186c3c88088948f 0x2f3c2e4874f0e26 0x1e843d48d910bb6 0xec43db86630cca)) (q (w 0x446378b79075a 0x27ec29b87f30012 0x1444323803914ea 0x58433c85f30cf6) (w 0x2bfe33288ea8113 0x18da5a3ccc506be 0x212422f87471472 0x213c4298843109a))))) (q (q (q (q (w 0x238c54088e89473 0x186c51c835f11de 0x332433484d50d02 0x191c32285db179e) (w 0x214251cc6790be6 0x198c4784a818cc6 0x28e4540835f171b 0x2241784a39968e)) (q (w 0x19ec5128a390a6e 0x2260b082f30f2e 0x28e6661836115fd 0x1aa25cdc60f17e1) (w 0x2e8632386430a3a 0x339a53cca791309 0x1d1c288874d0ee6 0x161c49b897d0a1e))) (q (q (w 0xbbc0a3848b0cbe 0x133a5f8c1a10c8e 0x44c169805d155e 0x1a1434083911516) (w 0x1ed410789370912 0x202401c811b17e2 0xadc6e24aaf82c2 0x2b8c0f68a9d1316)) (q (w 0x1c7c37d86a505f2 0x161c4be87470ea6 0xbbc24580950cbe 0x2e4c3da83771516) (w 0x246c01c811b05e6 0x300406c89471012 0x58432486470342 0x4140ff83e897e3)))) (q (q (q (w 0xbe457183fb03da 0x1d3c37d86a50e6a 0x117c1dc87470ea6 0x83c5cd898b12fa) (w 0x3646008aaf17e2 0x25cc498895b0342 0x1924403891b11ee 0x7fe33184b90c8e)) (q (w 0x23bc2f985870b45 0x79447986a90cea 0x14743a68a870f82 0x238c47480d9162a) (w 0x13540ff836111da 0x190c6648669179a 0x176c51c8be50c8e 0x291c044866314f2))) (q (q (w 0x23da0ffc0b5064a 0x105c1a48a79991e 0xbcc04481ff150f 0x22652380b5064a) (w 0x22320ffc6651121 0xd7c41b8a478a6e 0x2abe33d879706ba 0xda441e853711cd)) (q (w 0x1e5c33d8aaf1106 0xc940448aaf9852 0x14bc31a4089816a 0x269e0b089a6816b) (w 0x2982049c1610125 0x5840d74a6182c2 0x29c60b08a70835f 0x2902545c1611515))))))) (q (q (q (q (q (q (w 0x5840094a4182c2 0xb360b082cc8027 0x42571c1611611 0x584004401182c2) (w 0x2c260b08c5e8013 0xbc2295c1610a55 0x58439242f182c2 0x95e0b082568e4b)) (q (w 0x2d8a05fc161017d 0x5846d44b6382c2 0x2fc60b08db09737 0x2d3a167c161059d) (w 0x58448a4b4f82c2 0x29fe0b08a7e922b 0xe2011c1610045 0x5840b9403982c2))) (q (q (w 0x15ac281855a82c3 0x181457b8c0a82e7 0x2dc442d45038be6 0x7dc68242d785ae) (w 0x2606331898095ef 0x197a5b8c0130f51 0x5240614c019402 0x317e4f385949877)) (q (w 0x3246475866111e1 0x25da66fc54511cd 0x74c60049778cc6 0x198c4aa4c0183ba) (w 0x339e331898492ab 0x21aa689c66312d9 0x14dc3f94d378a6e 0x21246bbc7970cf6)))) (q (q (q (w 0x25f4694895a9b2f 0x367e69488949b33 0x132a625cc4b0125 0x18a26d0c041008a) (w 0x198c43a46298a3a 0x224179833290eb 0x2b1c5284da58236 0x134c2634a518906)) (q (w 0x14d42a389449b4f 0x36c652784009b53 0x23ca6dac3cd096d 0xd8443d4db78bfa) (w 0x36f633189829b73 0x37062a585371289 0xd7c48e8dc390aa 0x37261b0898f123b))) (q (q (w 0x19ea3dfc9fb0f7d 0x37360448dcb958e 0x373e044866512c9 0x317a604c5471811) (w 0xbe437b89bb0c8a 0x2944577897b1536 0x134c04482f30c92 0x39c12b87b094a3)) (q (w 0x215420b889b01ee 0xdb41aa836b0966 0xf341d54aef8796 0x19d428884b71426) (w 0x226c3e0838904ae 0xdac42a8781082e 0x314068859506aa 0x25ec54d8a0b137e))))) (q (q (q (q (w 0xbcc322864315de 0x2624044898f1322 0x36942698da114a2 0x26fe04489590906) (w 0xf5c07b8da91665 0xe2412b8a130f62 0xdac42a84171136 0x16a2528c36d06aa)) (q (w 0x2942577c3d10c1e 0x37344c789910236 0x36944ac8dcf137e 0x173c4c14a518112) (w 0x8b41f085b30c36 0x1e741288bb90c6e 0x1e143c086ed0e6e 0x282c2f585950f0e))) (q (q (w 0x14c322897b1536 0xbcc528892f08be 0x25646e789bf1b9a 0x2244c4808912e2) (w 0x14dc1b488548b67 0x19e451287df1136 0x17546de49bf8cf6 0x1ec42f983cf0b52)) (q (w 0xe2454b8a130cea 0xd541b6841710aa 0x79404489910c86 0x1bec3e0889b05f2) (w 0x2c543a9874d06d6 0x19244df898f0a3a 0x282e06c80890c8e 0x2c546c88a2d131d)))) (q (q (q (w 0x1be437b86a31376 0x282c4bd8a9b05f2 0xbcc32386450c92 0x282e06c80891b4a) (w 0xf8425e84cd12c9 0x40c39a89891772 0x147458a88e10e9e 0x34a44bd89bf131e)) (q (w 0x282c49784ff00a6 0x25c42d9849101b2 0x12f6044811b0c8e 0x13fe3cb85330c69) (w 0x182c33b45b38cf6 0x4c1d548e18a8a 0x28b65bc8a0b8022 0x1692528c3d707a2))) (q (q (w 0x2400982210756 0x1e5c29b8b790022 0x1e52110ca250cf6 0x1eda599c0110012) (w 0x317e00880090026 0x368604489bf131d 0x2dc6004801116e1 0x26426e8c35310ad)) (q (w 0xfac5d54dd78112 0x24bc33184d91306 0x259467c89591a52 0x46c4c7897b0cca) (w 0x12f46eb8da10112 0x2eae1d98a5e897b 0x29ce29c84e514e5 0xe246d0c355082d)))))) (q (q (q (q (q (w 0x375c1c384bc9bb7 0x362c2bc44bd9b4a 0x22425e88789b17 0x369629b867a897b) (w 0x5b40c0809f0389 0x357c4a24ddd82d2 0x226c20b867f0c22 0xd741a488551186)) (q (w 0x373c241898f06be 0x230e04488f50922 0x230a6e7c5551ab9 0x230e04488f506c2) (w 0x151c6efc5350021 0x124443188b69bc3 0x37962a28c5e9bc7 0x9942958da902dd))) (q (q (w 0x3dc10780730506 0x2d1450982d10f62 0x215420b889b0712 0x20141b6835506d6) (w 0x22425e8dcd131e 0x36f2461c8c31bae 0x2d92461c8c30112 0xdac20b889b05a2)) (q (w 0x18444a24da986aa 0xbcc08d832c9b9b 0x30dc0b74de78112 0x37045cf807116c6) (w 0xd4442a889b0a56 0x29c4167841706a6 0xbcc342838d0712 0x379c08d85ed100a)))) (q (q (q (w 0x22425e8dd71186 0x9942958b64859f 0x1ec40f280730506 0x2d1450982d105f2) (w 0x105c44d86fb0712 0xd541b588550ea6 0xb3c4c7836d162a 0x201425e86470c92)) (q (w 0x230c4ac80d912e2 0x36f46f380891bae 0xd4c41e42cf8112 0xd844ad45ed9182) (w 0xd5446648c391d2 0xc3d04b4592b6 0xd2441d4b638016 0x2a1a2f6c5ed06be))) (q (q (w 0xd4c42a4a8785e6 0x1a141c4841714ea 0x6ec42a4b9f9322 0x263c6d48c3786da) (w 0x2244c884bd173e 0x2062044cde7059e 0x3843d742cf94d6 0x29ae3228c06897b)) (q (w 0x2e7e2ed85e507dd 0x34924d0c6471341 0x17cc5d54c078582 0x176468b4bab8932) (w 0x3ac07087b09b53 0x379e179832a9baf 0x19ec29b866516e1 0x37925a3cb470f2e))))) (q (q (q (q (w 0x26b64d6867718b2 0x28e267fc5d319fd 0x138c3344a39968e 0x2d1e6f38a390bb2) (w 0x1a9c487822f0d15 0x37401d80570b5e 0x95454f8639019a 0x1bb43ce82f91aea)) (q (w 0xb043c387810df6 0x255468989810b2a 0x19e45428a750be6 0xd841af8ce71502) (w 0xfcc04486450c92 0x2e345fb897703ee 0x21d451c8de709c6 0x29fc59940cd968e))) (q (q (w 0x16be42788950a6e 0x1ab443ac1930731 0x15c64e86a70612 0x314c01b801908be) (w 0x25243208a9f0c72 0x317a01bc2c10112 0x31f42668457154e 0x186c2de85c10c76)) (q (w 0x35d401b8ceb0d02 0x1bec376879d05f2 0x1e1c3c0877f0e3e 0xb042d781f70b2a) (w 0xde2f986450c92 0x31ba02bcd371069 0x214c44c85af8a6e 0x6f433d8057006e)))) (q (q (q (w 0x138c33487970cf2 0x120c0778b4e806f 0x379c51c84e3037a 0x14443a8a4e8d5b) (w 0x2cbc1fd83090466 0x1c7c37687371aea 0xee453587870f0a 0x14622f81f70582)) (q (w 0x12e402886ad1185 0x24c40de897d0b56 0xd7401b8be510f6 0x1f46f38a3906be) (w 0x24da184c3610692 0x2a2c5e3846d0a62 0x25cc34281b50aee 0x20245f284e30612))) (q (q (w 0xd741a4807d006e 0xd846f38a3906be 0xd2403e80371316 0x28e41b0835f06ba) (w 0xde0668a3b1bce 0xc26334848915e5 0x357a178c79705e1 0x4c3ca46ad94c6)) (q (w 0x239a43ac0090022 0xc2627183090f2e 0x12cc17783d70f5d 0x243e24180ef0cbe) (w 0x1f0c3a78bab0ce9 0x30ea4a4c6470c86 0x44424582ef01c2 0x87430787af11ce))))))))) (q (q (q (q (q (q (q (q (w 0xfec1d985a50b42 0x230c28e89490e6a 0x161c66583e1121e 0x245447b84e30ba6) (w 0x4465438be51852 0x23bc14f8ba11185 0x218425c845f0222 0x14c4004411191ee)) (q (w 0x15dc5e387af086e 0x4444768a9916ba 0x2f946148a87122a 0x379c51c84e30612) (w 0xdc4718a3b11e6 0xde51d8d23019a 0x20c2066c5db1799 0x2abc6aa81118652))) (q (q (w 0x29f44d0429f8112 0x1444414881f1046 0x19ec19484d50be6 0x22432286690cf2) (w 0x127417b85968613 0x191c32289b30efe 0xa7c184811085ef 0x2241b08a39019a)) (q (w 0x2092066c0370bb6 0x6c404941118cca 0xc2600887b2853f 0x22406683231031) (w 0x198c41540cd806e 0xdc06683291057 0x183c4a240378112 0x117c1dc8d80819b)))) (q (q (q (w 0x131c1f083eb125e 0x17cc30889450912 0x3ac639490f8c8a 0x320c5d9809a922b) (w 0x1aac3b3805500f2 0xfa451e872d0e56 0x1cc43b883fb080a 0x15604486470c92)) (q (w 0x19e433d890f0b5d 0x256448e897b00f3 0x1d644c788551136 0x23d41b0835f06ba) (w 0x19944b286631306 0x2a9455c45af806e 0x2f1a324c483158e 0x1a0431381af136a))) (q (q (w 0x1a0451d46ab900a 0x14c41b688548eb3 0x15dc5e38437128a 0x20143ac8627035e) (w 0x16bc4b886ab131e 0x198c4c1866512ca 0xdc51d8089105e 0xdc6e488f48b5f)) (q (w 0x14417b80548eb3 0xee4332866308be 0x25c43ac897b1312 0x138426e8959125e) (w 0x19944b285af09ae 0x22401b882f11ea 0x1461938832806f 0x1e143518a7b1341))))) (q (q (q (q (w 0x146044805080ab 0x203c17bc35300f9 0xbcc34282210712 0x8861938089064a) (w 0xecc2d085f31749 0x252439a879107f6 0x14741f0858708be 0x208c1108831105a)) (q (w 0x135440f8827197e 0xc940888bf71992 0x174c2c38a15064e 0x442110c0510112) (w 0x15453544dd8112 0x19a426a80559046 0xe2417b44e18112 0x27ec2e0880f0d06))) (q (q (w 0x154333808913c2 0x1445e7881f09c2 0xc945c584dd1052 0x14202ac0890442) (w 0x22402a8831070e 0xc9c044882b064e 0x8742d34051806e 0x1532110c3d700ab)) (q (w 0x1444c842f78876 0x137602889be870f 0x2154270cdc10cf5 0x199432489648b5f) (w 0xe1a324c05109ba 0x1e442a47598d0a 0x25ec1a883531136 0x19944b286ab12e2)))) (q (q (q (w 0x2564044882f09ba 0xe2420b80510c92 0x1e601b83870eb2 0x105c59f83511135) (w 0x1444342838914e2 0x1a8c57089a110aa 0x24bc4ac8a6b0f0a 0x1e409b8a1709ae)) (q (w 0xbcc19188791536 0x201426e897b072a 0x25943558971006e 0x22441783870cca) (w 0x376c3ac407980a2 0xdc4c88079131e 0xde0288dbd00a2 0x239a028c54b0011))) (q (q (w 0xc2203cc5370a96 0x30a044c0090026 0x3ec6274137828e 0x151c456430981d2) (w 0x3ac3d543878a6a 0x3ac3da44d781c2 0x1d3458144dd81c2 0x38c07887b08c93)) (q (w 0x33c454388bc8d57 0x26cc24a8ad88eb3 0x144a24ac3b90efe 0x12545fa857f0b02) (w 0x36e442e45138b2e 0x22f41b2887e9057 0x7dc289490f94ce 0x144e1dc877f1366)))))) (q (q (q (q (q (w 0x1a4226bc0ef09ad 0x112c5ff491d83d6 0x255607587ac9293 0x1eba4bbc3671325) (w 0x59a4c0c20b043e 0x20da4c1c793030e 0x2da404949a186be 0x1424dac00b028e)) (q (w 0x6a40b340518a6e 0x285e29b8c5e937f 0x15f41dc8a450b2d 0x28ee1b388589473) (w 0xa7a51ec34d082d 0xebc3f3429f8352 0x242648488b08fcf 0x3332531c3cd0065))) (q (q (w 0x50c4df4a678afa 0x29ae286848e937f 0x195a53ec53319bd 0x87448a41d183a2) (w 0x2d0401884b28caf 0x4de2458136922b 0x22224c0c9810605 0xbda53fc8950772)) (q (w 0x5bc0b380330a16 0xf042cb42f780e6 0x1c0e989b6950b 0x2a662c38ccb0b9a) (w 0x2a6e3a7864b1541 0x2a7e00880090e25 0xaa2550c2e70cbd 0x74e2e685c903a6)))) (q (q (q (w 0x17cc2888a450ab1 0xe4a154c6790cf6 0xbbc09b41838306 0x12f607584bc8727) (w 0xf6a522c5d31531 0x64c1ee4a998056 0x17542c38a5a8327 0x2a962998de487bb)) (q (w 0xc0a3a1c0eb0e85 0x87c3d84aa78432 0x7e45424aaf8416 0x29a61038a68950b) (w 0x60a570c237174d 0x1445114af38546 0x1d429b80109607 0x9940c1816702d2))) (q (q (w 0xbbc0a38a13068e 0xfb4522418381c2 0x2d1e17789ca9667 0x146a0a8c18702a1) (w 0xd3c440418785ca 0xbb432f42e5913a 0xd040a883469103 0xebc604800882a3)) (q (w 0x95e12b8485090e 0x15325aec2ef0cbd 0x5a403a8279103a 0x1dfc2cb427982ce) (w 0xb2c6b34b8b8dfe 0x2e9611f85cc9743 0x12820fec0dd03f9 0xf040fe89dd93ba))))) (q (q (q (q (w 0x72c11e43c181ba 0x52c29b8742974f 0x180422f8a4a8e87 0x2eae6708d529497) (w 0xf9a5d9c5d70b49 0x184433e4bc78e52 0x18d45ffc54b17eb 0x2fc0c187790e86)) (q (w 0xd741a4889f11ba 0xd7c42c867111f2 0x1b4c55f40bf91f2 0x1b4e5e38b4c8307) (w 0x2e923a1c2371a71 0x2cc25d2c5db0b16 0x1ac42594bc783ca 0x2642358c3cb156a))) (q (q (w 0x2c7c05f88bf0642 0x2d6e0f28b5a817f 0xf3c63c4c098766 0x30ee2ef85a90b46) (w 0x264405f8321117d 0x314e4d58d6a817f 0x1c5c4d5877f172d 0x2225cbc2c10732)) (q (w 0xb222a5c54b0a6e 0x2dac2a742c98de2 0x31ce2888c528de3 0x1bc633d87970de1) (w 0x972024c0490259 0xc3c096822d008e 0x1c5438c89c50d9a 0x320e5f588e298f3)))) (q (q (q (w 0x1ad264ec61111cd 0x1ad606c8c3317c6 0xd02521c5371485 0x334c36c4cbf85ce) (w 0x11944fb839899bf 0x3d43b54465858a 0x20d442d803901ca 0x338607a801493ef)) (q (w 0x33a219bc25f066d 0x2fb415f8ce78d9a 0x3946704ce98342 0x33ae686839899c3) (w 0x1b944e28c9319bd 0xe45e14d0d8dc6 0x2f5601c8bd49787 0x2152024c0d70091))) (q (q (w 0xf625eac89b17aa 0x4dc4af402b8056 0x4209bc103021a 0x31840618075091a) (w 0x1aba689c1471bba 0x81c3b54d37833a 0x1d8a69cc85b0432 0x34e410682050426)) (q (w 0x86410387b09a73 0x255607089549aab 0x35ae29885410021 0x5a46c0c07114c1) (w 0x51c6b58c611b73 0x2cc410c87a11b7b 0x8e0118b63194e 0x545b1c00b1b79))))))) (q (q (q (q (q (q (w 0x329e6708b310432 0x94a6deccef126d 0x35ac0b44dc980a6 0x51c3d64ddb828e) (w 0xe40b7816900e6 0x37964d3816a9bbb 0x37a61d183a90b25 0x2cc410c8b630f29)) (q (w 0x213c44a80391412 0x27dc5984a0985ce 0x37ac5b18d389bd7 0x329a5b1c2e713ee) (w 0x214c653c2e70072 0x341442f86e49bdb 0x63c63d485f8772 0x2144011889698f7))) (q (q (w 0x1d4008402385ce 0x8645984d0598c2 0x37c60a3816a9bdf 0x9426f9c05b0161) (w 0x343628d86af1a1a 0xacc686891d18f5 0x63c0ce851b0282 0x31ee67a8984923b)) (q (w 0x19ec3cb852f1159 0x2ccc26d8a149a1b 0x1f841b1888c9beb 0x37de33d87970a5e) (w 0x2fd26fcc35f1711 0x2dd433d4dfb8a7e 0x22245f88a9e96eb 0x37de53a8df6953f)))) (q (q (q (w 0x26fec60b1119 0x1b3c02585810196 0xee457284050b26 0x63e0c78d368003) (w 0x16464d589b30b21 0x34de194831f1029 0x37fe0cb80d319d5 0x168c490860f0011)) (q (w 0x30ec1e480109c03 0x183c4564e038b52 0x1eb448589ca9c0b 0x2f5421949cb8fba) (w 0x381e45d889b082e 0xd3c44c8ca711ad 0x1cc3d848d786ca 0xd9c7034ca782de))) (q (q (w 0x235601188d49c0f 0x235e1b388d710a5 0x6760ce82c50731 0x38260cb80d3024d) (w 0x76a705ccd30621 0x10fc54c41db8542 0x2a661748daa8543 0x1d62552c53b1549)) (q (w 0x3b44aa4759872a 0x292601b8a4892ab 0x1d82420c0371081 0x14dc51147618b12) (w 0x29662eb8a589b57 0x2eca4a4c03d1291 0xdc5f74bb38b0e 0x362e29c8d8a97df))))) (q (q (q (q (w 0x281a02bc44100ad 0xe46b04a07806e 0xea61d4861e9ac3 0x27230fca251bed) (w 0xbbc09b409d8216 0x4de3328d348217 0x2b82037c08700dd 0x68c23240878cc6)) (q (w 0x37606e8dba8347 0x1ba232c5df1c05 0x287c417406f884a 0x99c0a84a1f90f2) (w 0x329e6eb8ca695c3 0x34d60048013189d 0x17d2060c0c114d5 0x1dfc24e86cf08f6))) (q (q (w 0x1b140f581f91366 0x34c1dc8cc110be 0x14c02689488beb 0x78a42fcb4d0256) (w 0x10340c7494984c6 0x33061068b3094d7 0x16326ddc89b17aa 0x4fc19b4df783c2)) (q (w 0xcde3038592827f 0xee01e803b0b71 0x181e07d80e90f65 0xd9440b84331025) (w 0x37846894e03869e 0x383e01883aa9c1b 0x314208cc1190279 0x39c1d5413d8072)))) (q (q (q (w 0x27f4708c4af161e 0x2c3c4e04e138a7a 0x385601c8e129383 0x1f7427382571c25) (w 0x11645864e138072 0x339e673812a88b3 0x385e0b782a1096d 0x49a70ac2571c29)) (q (w 0x121c5a04e198d86 0x387607b816e9c37 0x1162708ce110961 0x116608689c50456) (w 0x74c6658a011101 0x1eda70fc5d30b0e 0x1c52710c0fb01d2 0x1d46f24e23893e))) (q (q (w 0xd841b28e069c4b 0x3a43d84e07869e 0xb9c4ec4e2781f6 0x38a64f5850e93b3) (w 0x14cc4564e2b899e 0x212c67a88509c5b 0x38c62ed86689c5f 0x19c0138025199d)) (q (w 0xf2c20a840f0152 0x12bc1e38a2c804f 0x177c0134067961e 0x1624184402789d6) (w 0x28b6552867a8153 0x2a72552c20d0661 0xc3c188823b0472 0x2c00187b2961f)))))) (q (q (q (q (q (w 0x145e28b8c8a999f 0x205a645c35f1179 0xd3c40788131786 0x310c701836706ca) (w 0x168a5e1c3951062 0x10fc0154c4399e6 0x10fe0c68ad28057 0xb961728365151d)) (q (w 0x3792547c3671915 0x33bc1a380730546 0x1f7432c865d1396 0x5b24e5c14b0072) (w 0x36046ed4c8b9b72 0xb9c00580e518c2 0x165c182859299e7 0x1162182c5170752))) (q (q (w 0x34e46f54d8187c2 0x36e641a8a131a73 0x25ba6f2c31f1b75 0x37946dc4ded9bda) (w 0x379618f88709b73 0x2aec701c1e10cbd 0x284c3418341091e 0x123e173883719de)) (q (w 0x281648287f51409 0x284c3bc80f51bdd 0x27e444f8859152e 0x2aee1b2836706ee) (w 0x105a553c0f5154d 0x12fc49c4e33869e 0x27e45914e358896 0x33444d4abb9576)))) (q (q (q (w 0x1d2e3a58b58819b 0x48a502c9391409 0x113471a412382ea 0x2aec4fc85709647) (w 0x17c22b8c3950ce2 0x7424e864d0ca2 0x156c2b48d5d13b6 0x1da4619812d188a)) (q (w 0x15044b9401d8d66 0x7cc127449d90ae 0x2de40088d348be3 0xa96152862a8d67) (w 0x2aee3cb85370d65 0x197a622c7971159 0x2a941814c2f985e 0x34d66d28c44954b))) (q (q (w 0x724e1c9c312e1 0x1b2c37980d90582 0x68437c87770d46 0x38d62f28bcc803b) (w 0x295e52b860b14bd 0x27e42b889b11325 0x1bc40a581349363 0x22fa09ac2e7108e)) (q (w 0x26c409a86f1934a 0x15c44c983770922 0x4d64fc837911ba 0x312a2b8c0470db5) (w 0xe3c34080450b82 0x1a146648bf30722 0x284c1c789a68db7 0x2a9c3d480e51bb6))))) (q (q (q (q (w 0x269617387f70072 0x26c661c8df507dd 0x2fee55f8ce317f5 0xc0c48e81e51a15) (w 0x331c06280cb01ae 0x26146fa897d0772 0x12444988cf500a6 0x246c4a38807026a)) (q (w 0x43423c887b0582 0x51c6b58cf2923b 0xe455387b51897 0x25f44c28cd9113a) (w 0x247468b8c390bb2 0xb9c36d89671986 0xc7c4c5887b0236 0x2fec5df898499c7))) (q (q (w 0x2fcc1f089b112fa 0x21ec248811b1992 0x4a41198a6a97f7 0x4d4029814118e2) (w 0x35cc0c34a6b8582 0x434586810f061a 0x61c5e68966830f 0xcaa638c9850bb2)) (q (w 0x33ce27886690bca 0x37d44218bf31c5d 0x20d408d8c391362 0x2dd63cb8b749363) (w 0x1162635cc6b0e35 0x12247154ddb8cca 0x38de29b88ac9c57 0xc006872316f1)))) (q (q (q (w 0x34a443847238016 0x19ea71cc96b1252 0x26cc6a34a17942e 0x195632a8c0c9c77) (w 0x2efe5f98bbf1991 0x249c43785f512c1 0x1fd449c890512c6 0x382471d86c48beb)) (q (w 0x23623fac0d3021a 0xadc35748d981a6 0x1b144d988d89993 0x1d2e3a58d0e9c13) (w 0x38ee4af87f512e5 0x292271ec7f512c5 0x16ac315490d921a 0x19ec6fd80b49c7f))) (q (q (w 0x2d8432c862c816b 0x25a42ec83eb09be 0xe9a316c187130e 0x2c542508c490776) (w 0x1b344e289b30ee6 0x33a456986c30d8a 0x2d8628e81a1026a 0x33aa674cd5116b1)) (q (w 0x354608681a1026a 0x22444448cf510b5 0xe42458b349bf7 0x20d442d8d39166b) (w 0x2adc6d84e4185ce 0x1cc415f82b30e7e 0x125457886c50dca 0xee4062830303ca)))))))) (q (q (q (q (q (q (w 0x68409a805316c2 0x83c01942b38a3a 0x36ec5eb405d80ba 0xd3c20b836506ce) (w 0x37ac10d8e4095e3 0x2f144444bd790b6 0x36c609a8a8d1132 0x3140728b610e25)) (q (w 0x21cc24a877096c3 0x86c0d0851d15da 0x379443b886703ca 0xd941b3885b1bd6) (w 0x7945754867863e 0x26d4598810b031a 0xe3c1c88c890f6e 0x36b401c8aa700a6))) (q (q (w 0xb9c42689290d0a 0x2f1415989788217 0x1dfc2ca42b3826a 0x2f7c32f87170af6) (w 0x1c4c2fe82c10916 0x794159892b125a 0x2a9c5b08b310866 0x12e417381350072)) (q (w 0x214c5e288428567 0x42c1598873826a 0x46c36d88671b62 0x42e18f836506ce) (w 0xace41a8b6310b5 0x24ae0c7840d198d 0x2ccc119822f14fe 0x14c46a814119ce)))) (q (q (q (w 0x222c6fd8479021a 0x7fc3eb88851112 0xb0409a84911122 0x10341dc8cc683ff) (w 0x8bc599818f1412 0x50446a8ce70466 0x4343328cf500a6 0xe84229871308f2)) (q (w 0x2a9c62589a50852 0xb9c09a84910072 0x7fe15981ff0582 0xee4119822f1255) (w 0x14c504814119ce 0x26c46628479021a 0x1f3c422884b1086 0xacc16081ff107e))) (q (q (w 0xd9c09a849111ae 0x50618f834f06ca 0x51c673818d04f1 0x32243db810d1662) (w 0x12443fd895f1b5a 0x2a9c01c8367026a 0x1b1409541ff85ce 0x25e40f2810d092a)) (q (w 0x2f14598843312c6 0x7fc0d0851d16c2 0x2a9c01c813500a6 0x7fe1b28db105ce) (w 0x35c38a851b093d 0x68c5ef8555093f 0x4342d680b319d6 0x1c4c0d0851d0582))))) (q (q (q (q (w 0x24b449388fb1246 0xe455381ff1252 0xd946d882e7026a 0x7fc439884c83ff) (w 0x50418f836710ce 0x2d44049410b8216 0xe3c1c8800d134e 0xd9c248848f0ec6)) (q (w 0x5061a7841706ca 0x6342b985111ae1 0x4341ba8ceb0dfe 0x39407a8141134a) (w 0xc0c06284f1026a 0x36a40118b2d03ca 0x30e4504831f0566 0xd941b3811b15e2))) (q (q (w 0x5061a7841705ce 0xdd43408c030e01 0x17f40a0884b021a 0x36a41608a090046) (w 0x235c36d82b31872 0xc7c1b28367026a 0x105c08d8af10216 0x2f3c5eb4023869e)) (q (w 0x31946ea8d108283 0x198c11b8375162a 0x2f3c0248897074e 0x27244d986cd0dce) (w 0x1c5438b8719138a 0x147416081a317be 0x2264442888b0342 0x7fe1b28135151a)))) (q (q (q (w 0x2942c68d591781 0x344c4da865f015a 0xe3c1c884330916 0x1a1464487b71516) (w 0xb9c55380390ff6 0x1c5c3278cb4891f 0xb042fe8bdf138e 0x2cd400a87950f42)) (q (w 0xe409a8bf7179e 0x2a9c247851d0342 0xd9c24883950236 0x7fe173810b03fe) (w 0xdd432982e31a21 0x12454088510db2 0x27144e486cd179e 0x68c5ef87150e32))) (q (q (w 0x211460a851d0582 0x7fc4268853107e 0x5040858367026a 0x42c18f836506ce) (w 0xd3c20b811b15e2 0xadc4ed41418046 0x1c54095839903ff 0x104c1f08ddb0d86)) (q (w 0x4421d8d310cce 0x30c2aa80d7091a 0x16b467480ad014a 0x68c0868279022e) (w 0xe4454581a10a3a 0x21bc55381471a26 0x27dc6dc8de510ee 0x216c4348d391bd6)))))) (q (q (q (q (w 0x12441ca87d5106a 0xc7c1b28367026a 0x2bc408583f305ce 0x5041a784170236) (w 0x32c24f448f8046 0x16b46748bdf0aaa 0x147408682c10346 0x2214445849f8342)) (q (w 0x4d454688911132 0x360466547a186ca 0x25b438a86590bb2 0x45c59683990186) (w 0x9e41c885fd031a 0x51c50981e518ae 0x32243db86651662 0x1fec4af8ded1b5a))) (q (q (w 0xd9c09a84910236 0xe4085831f06ca 0x219e17387a1154e 0x34c44cf866716d9) (w 0x44381843b0eba 0x30c28d848d061a 0x2b40528117012a 0x9e41c88a8b01ae)) (q (w 0x284c6898ce90aaa 0x16b459880b3028e 0x338400a8479021a 0x244c49f880112c6) (w 0x4d424883950236 0x1e8455380390216 0x219c28e81a105ce 0x21ce56286748217)))) (q (q (q (w 0x10cc0f289610bfa 0x2c543d480c5193e 0x12462483a7030e 0x1ef43668777190a) (w 0x271411589b30efe 0x1c5438b87190e3a 0x42c16081a317be 0x2a9c43381a10a3a)) (q (w 0x1e8417381350072 0x211424f884a8217 0x42c4268853107e 0x21ca085c367026a) (w 0x123a0c3c77f0f7a 0x105c01181410216 0x8e08d8af1069e 0x8c418f8d171239))) (q (q (w 0x1b6c42b89671986 0xb9c4c5811b19c6 0xb8c0268d108217 0x271c1ba8dd504a6) (w 0x31c40a0c2c1046e 0x272436686e70092 0x1c5438c89c50456 0xb045e28bdf1262)) (w 0x25cc0d0831f10f6 0x246c4a381350216 0x10b9316 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,266421887006840849718593560452976438587475356809371654),(4,14631403653),(8,14631403667),(9,14631403683),(10,89070240825456),(14,1894249054010280769721254320918230318320922867877923651590),(17,77078318974666017237114905),(19,75264081839173659937538200),(21,116561655931021),(27,974901),(28,102815948365981),(29,1612353544697692167),(36,10330559509787811454981),(40,139103053258885),(42,8707894651363544899717),(43,9335119975916029411356),(44,9740205152083120300036),(46,59243748495756043683463301),(51,8117549295912521187529),(52,900803498022609028),(53,900812294652502148),(55,34564086254850300066267488124841107589),(60,1139532214645792832),(62,16711630906),(65,14942214005766452543494),(67,1612349146651205673),(68,119860458881048),(71,105564995911839),(72,102816283893919),(73,95668115996806),(77,1585320401456734217),(78,35666890738840109945397256),(83,279807698323486981245152862244),(84,69219378954113222767190150),(90,139654957113517),(95,17047224473),(96,117661972979867),(99,20771479616322655426023469252228661254),(102,1117023015085490220),(103,136904567357609),(110,973123632967559884220785664006),(128,1441240395807178800),(131,77078208492409442245214342),(133,5172638445973507958279039714074649),(135,12618969115633971109919),(136,117657945694232),(137,86871620378770),(138,117657945956498),(139,117658348617879),(140,534854780406303417868022333576),(142,1121498573139058753),(145,1261042532360593428),(154,5704785983),(155,36875853451942888619786265),(158,6899897530218219479124),(159,94906986324346615494041650),(160,32704556153697824910507316617624347140908743073796),(166,8080516166485946712196),(168,8043622687135627444370),(175,71333006696414731956347029),(176,139103053308061),(185,871615572245220233130392420382),(193,3800308529852076859428),(194,10920927381589718278152),(195,15385147566807594008612),(199,118477608307068424572575750),(201,123616244075262640916799494),(202,10330361344806667583505),(206,11806425149670294757393),(209,4169401060404111065105),(210,124808999780502),(211,1947304459941199242945950717706246),(215,1013405584475758726),(222,1121523316177952921),(225,1008911880453062808),(227,9187518998432269516950),(232,2474746155116483213256017660117027),(233,8560329705973257404581),(237,11476992167),(239,139654889570357),(243,1333090231465041928),(248,10920688689159931633669),(254,11363649259700249575429),(255,18776927646694034044683919624002150404),(256,2028404384168011847711556643110916),(272,8707894651364685750405),(273,1026919682631073957),(274,1026915284316102803),(277,3383639),(286,10847144907794660253730),(290,95668787273890),(291,126455515512999),(299,65289853522527713026613382),(316,2810198823243954803970044866788049616926457988),(319,1396180758221234195),(333,37554585544326720830197337870600110220),(335,783714856385847430),(336,125357748953229),(338,16040902827),(339,8338788606713825362083),(340,76468284715779237496660009),(342,10920927384338228887560),(344,402907283746100504507686421772908233818116),(345,68008977250850352933437468),(355,1582186420220897410657437207363590),(356,2271823009066154195719340926566406),(358,58337570675921678262050950),(359,1135012669414613016),(363,1026915284315185189),(364,11437954221430222077990),(367,11363649242107258019859),(370,138550948757569),(376,139102852169908),(379,41875225651914936720597174290861850757),(386,32522202727454306824080022823246494179316704788484),(388,7859128224800230776966),(389,463918595274227737),(390,170428463366166),(394,8707655931444424056965),(401,11342651456),(411,13134644785966536564804),(442,1396172513494769686),(449,1121517267924459668),(451,995412627718119476),(457,7932942211147155800211),(459,13209264933140576059433),(464,89070240825411),(467,767547912445664095210085416964),(468,250093812170447533423001124868),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(480,3726656680787848871941),(481,11953868503918762827780),(482,99517815881786),(492,954875284611965060),(493,1026932878649892996),(494,9335092958718527447213),(495,1026937276964839556),(498,179226167279687),(499,179227241021511),(500,179227241136199),(502,14362935495),(503,15436677319),(504,15436792007),(506,990912328638914717),(508,1121524414749917334),(517,1049456924771819670),(518,118780098020886115820675078),(523,1523770),(528,15053020595190753755202),(529,923326993851793540),(531,986377388634980484),(532,89070240825351),(535,8377170021392622137647634810552358),(536,1531270608053706772),(537,1031427131153162388),(543,10330901800952281636884),(546,1031448573240443021),(547,1896074823529676836),(552,114912656949392),(553,89070240825423),(554,123709488275654),(556,15237542077473573290009),(557,8523427204579470934178),(558,51989713908682455394680964),(560,3578997151557035933713),(562,75264340165657631959318662),(563,1582206226354241226135316910358532),(564,564568667961439550270378352797),(568,123159329734856),(569,1076457628526428294),(570,123159329734800),(575,262469585527588075253608267780),(585,107599010140682712871411717),(586,15385039471619370197028),(587,193138595286318047908881178633),(590,9298154421375527026716),(606,7084279393766033498176),(607,12618104422856248696902),(619,729669461565677652),(622,9297888682611179692156),(624,16980574365),(633,8301940138067320078360),(639,139654957080789),(641,5050891988825503265088757771903040),(642,1589788262325731336),(643,6288240259219174182084450382430228),(649,69288058043844768866875220448814374918),(651,1531292598890307652),(652,1121520016703406230),(653,193138594917351635189179219972),(659,30527332484802529967898632),(661,869290396399935622),(677,1139532212296941592),(683,1765463836863447070),(684,13134568224770857803817),(685,1576312102422495262),(688,11400524734550818103316),(691,12618969113984703643670),(696,8560226109437931724809),(705,136903627808966),(710,126459139874978),(712,567609765580598555372132990649780322639878),(726,29319919527919615060738073),(727,16980574236),(729,17047724245),(730,982954919004746136508650536964),(731,13208400238163494576175),(739,34156213048133198765490208),(758,105565599793205),(759,106390084321065884673318929),(760,10920927381589718278182),(762,4624919288421884473514156823388185),(767,7971868421698958719153862389284900),(771,7859128216003466666008),(783,139103590686785),(785,27039018126270913460266185815902247087309601243142),(786,75263454559791613104767108),(788,37783433354953238615048212),(789,16040902830),(790,2096685895023524306031046855396500437795203736093170278404),(791,140197934325906),(793,1927051767548320303795608844550148),(794,17047437516),(798,279807698323392388059248271392),(804,12581188418360295628832),(810,12544222866019017007129),(811,69218235075823471862808709),(837,14351864145614343290884),(838,14499438098204019703812),(839,1531291499445788692),(840,14647012050793696116740),(841,14794586003383372529668),(842,14794766178158820032578),(843,14610172612439680614406),(844,15089733908562725355524),(845,15089787958356128956422),(846,309521886043776930732528926745),(847,13023932792477858709526),(848,3481897),(849,3514709),(850,3547417),(852,309521886228262389718572482633),(853,1116992224263086229),(854,4442367695447091975749065837281414),(855,14462598659850004201478),(856,571997517122971441599870042246),(857,14631403698),(858,31058091864822055346328412373163492962974998667270),(859,3991994022093142498183660141172383771250524166),(860,15385134061506068627506),(861,15532708014095745040434),(862,15938536383717355175986),(863,3252501),(867,34155733455309677091069977),(869,3514649),(870,3449113),(871,107606942218116409841975316),(872,6308067097520485106224008974770196),(873,970648358311206202707257393174),(874,279803768797938281252567457817),(875,302093036513265115335368261654),(876,51509978354137316664296981290180280324),(877,9408960997608574640280),(878,421969742677092894486811320950697526165508),(879,3252519),(883,3449129),(884,16020112000496532172603412),(886,3547433),(888,139654956744769),(890,114860497212369227316109332),(893,3547445),(894,35665156524189462820978696),(898,3547447),(899,3383611),(901,292188005484523999757662289990),(902,3350845),(903,65289853477488417613971589),(904,193137991266184144307630505990),(905,900808995714924616),(911,3547457),(912,1052319159613538030652645515312),(913,13691314262),(914,797232802361991302),(915,3252549),(917,3252551),(921,3449161),(922,3481929),(923,3514697),(925,14499618272979467206722),(926,14610298737421724516418),(927,1261061224058265608),(928,139650862653469),(929,10920981455023158665252),(930,99136086636484344456749124),(931,102762421292397422382063641),(933,29319845718424218815897620),(934,3449173),(936,102767254987908162347769876),(938,1139531116543770772),(940,138550948823105),(942,3514711),(944,1031441426414936227),(945,774708206148550700),(946,7084364974254185283648),(949,756693807639068712),(955,3514721),(956,139648849559684),(959,3416421),(960,3449189),(961,3121509),(964,1616854396015837232),(966,3481959),(968,3481969),(969,56220954281838906400981132),(970,1026909785281298532),(971,2072781),(975,729668911339962396),(979,15237560108916392214578),(980,963859390498111574),(981,954852191243370580),(982,810737003167514676),(983,864780198695960640),(984,136350314676356),(985,729666712316706840),(986,1134996176338190460),(987,1008895386771816544),(988,1540282755446382617),(990,3416445),(991,139102516117532),(996,574471886044213639015920894084),(1000,65893984305373307922112576),(1001,76171514105143635567362132),(1007,1139547061073256666),(1008,119860458913820),(1011,66498779121444518171295876),(1013,123709890470023),(1016,102265051390005),(1017,119860996178004),(1018,9334444361198220845081),(1038,8154447271713762754692),(1045,1135006073418686504),(1056,170428463489046),(1059,104466155479194),(1071,3813808564807869967316026606505688819296313366),(1073,139103053717532),(1074,8412471988114417819676),(1077,119860459012136),(1081,114861087508179586625798180),(1082,125358956970084),(1088,124258908332195),(1091,990909029164671124),(1094,119860459044908),(1107,1135028616427438108),(1110,119860459110452),(1115,1135028610454421532),(1121,1135023667215499317),(1122,837758600931737658),(1124,138551350435869),(1125,954846687443263509),(1127,1026919682362613907),(1132,12544348967910376710169),(1136,139103590588621),(1139,119860459208768),(1150,7859155233203050152083),(1151,62870636635070970534658181),(1153,17047724189),(1155,8117526774615312072845),(1156,963869286773473345),(1157,986391134744920196),(1158,169878707675174),(1159,138550546104385),(1160,9298118388183951843461),(1162,68916741670855888258506900),(1164,61963942288379895728021637),(1168,70126147164364328548991108),(1179,138553096503420),(1184,14631403632),(1186,16644784332),(1188,68310876637341842658328739),(1190,1337624621243465764),(1194,729669461565677620),(1211,139654888693789),(1216,69218087537911223741988928),(1217,57733070796056225020788876),(1226,8449599696438547857609),(1227,2150185509078721673959301611405318),(1228,1612350795918622767),(1229,139654955802683),(1230,12618104419007622332441),(1231,1540278906820018201),(1232,774704902177202220),(1233,1022435876964696212),(1235,1013405584475791494),(1236,71333670855769177309012108),(1237,3416373),(1238,139104060350560),(1239,2150158270771006118228631549427716),(1241,3416405),(1242,463042169349179571497212215443),(1243,75264155698213596261810308),(1244,120410953269398),(1245,3481957),(1246,13134644792563942072356),(1247,6899798442230055862412),(1248,66498890031626628634001542),(1249,16980574304),(1250,3383607),(1251,31132238211056951399620640),(1252,3383655),(1253,4564086920635385404881237875859508),(1254,8707700969090300878988),(1255,13134617770966043172905),(1256,118211795796118),(1257,8707655931444088512657),(1258,69219342056131922356371597),(1259,13209264933140575862806),(1260,959369537115160733),(1261,193140408490553001469529890820),(1262,1391662868097171476),(1263,7822284272946888998961),(1264,118761685950662),(1265,1657456062095818800),(1266,13208400242012121219113),(1267,2072685),(1268,124259512524978),(1269,10403119255),(1270,124259109585043),(1271,15237542090120171896870),(1272,1661896990164615260),(1273,972895731307823254),(1274,1535756613347213332),(1276,2089023),(1277,16980287645),(1278,8302007727800892760212),(1279,125908175700131),(1280,8560320693827207323812),(1281,138554371711148),(1282,529870376669163829950157144080),(1283,2287634973514098982932),(1285,981896882174345348),(1286,1044961020786016419),(1287,2548009),(1288,1337633963870830614),(1289,104466155282579),(1290,136904701681880),(1291,1139533864718540896),(1292,12147957800),(1293,7859114700806403817619),(1294,954858789118541908),(1295,136342931832856),(1296,11342651444),(1297,139103590645933),(1298,16980418733),(1299,30528955996469640005132313),(1300,7859128224799693914259),(1301,70126146939162904623366280),(1302,16980287584),(1303,1531271707766587412),(1304,574473094970082794893887996036),(1305,990912329042010260),(1306,17114341563),(1307,3023205),(1308,31133566511757491043901476),(1309,139648446734401),(1310,12482781213),(1311,118211594469399),(1312,105015240040582),(1313,1139531116677914781),(1314,75264155698213596262088872),(1315,9335047908976412041260),(1316,170428463489062),(1317,111225344823623436009480237),(1318,169328347742228),(1319,3763523139640452431888),(1320,125908712857797),(1321,8523368657784919367830),(1322,3023145),(1323,1139538264577581261),(1324,1040457421158719657),(1325,9335097462319832539309),(1326,99517413482644),(1327,1062977070912282820),(1328,6899884012822066233478),(1329,64382716224268346938425477),(1330,102816283836479),(1331,13134644787066249257001),(1332,8707705475438841536675),(1333,221519073735324078328458101711494872403127083974443014),(1334,1144013822497169554),(1335,18777313047144870041012963846696148998),(1336,1148524020670529670),(1337,1013427027905683616),(1338,16980385949),(1339,65289853292827638014066824),(1340,1135012671293751355),(1341,2072669),(1342,1139532216055365696),(1345,9335025397028340605076),(1346,13134536697925339521029),(1347,138551351525429),(1348,15385071002865149321257),(1349,1148522920890466438),(1350,1135030262943187009),(1351,138550545227805),(1352,1040449725517078678),(1353,16980344941),(1354,8707908163813708046537),(1355,104466155413667),(1356,959366238043398301),(1357,1535795100147032132),(1358,193138595101796555179694358532),(1359,76473302829213116002795564),(1360,124258908332213),(1361,279798025256529416402686427142),(1362,74960485181080713999614100),(1363,815249400700051589),(1364,990912329042010308),(1365,118761685827731),(1366,120411020517574),(1367,1117018613817319570),(1368,8560320698775009304709),(1369,124259244089522),(1370,1040457422299799716),(1371,1333122117302255624),(1372,76472970796833586428920008),(1373,139103053430941),(1374,1333122117772058660),(1375,1396172513494843433),(1376,1040457422434017446),(1377,12101573072442572193800),(1379,139104865722581),(1380,8560320698774203957381),(1381,1396180759630700585),(1382,8707786537483153735837),(1383,12544168821175362166809),(1384,8117490725474308169876),(1385,10330505466592283009044),(1386,136904567357641),(1387,84628386370159656615223316),(1388,12544240884268099248148),(1389,12544240881519320178708),(1390,1022438075987951764),(1391,13134590743870720876589),(1392,65893357053016709761564818),(1393,869292046472691846),(1394,13134568224771998818340),(1395,13134568225872584286281),(1396,2924841),(1398,12987016787981905764384),(1399,8560320691627646886052),(1400,1116992223591768129),(1401,1144019871287566497),(1402,84628386424220445135052825),(1403,732894659137920337414279471129),(1404,1031423832416952468),(1405,8707786535833684967581),(1406,136904701575369),(1407,117660630048832),(1408,198092471690864723261254696968),(1409,1139536611417235589),(1410,12986944727638283100185),(1411,1715930838434857028),(1412,71334666952927559860641949),(1413,9187509997279993208996),(1414,1396163717401821209),(1415,51509978416037945553652839655667793924),(1416,1387164214124421140),(1417,279807093454622676578401026073),(1418,12544348973407935283220),(1419,990910679572709445),(1420,139654957080733),(1421,279803768724151291762180300820),(1422,139652272201852),(1423,139654889734197),(1424,139652809531549),(1425,1540348728224424015),(1426,130868544479232219815288840),(1427,7969952814327443783828),(1428,12101501001654192971784),(1429,1396180759227973654),(1430,3984960646211441074212),(1431,10920927384338698674184),(1432,102816485245076),(1433,75264155698214696579039400),(1434,569521334775935183010126864531),(1435,2393574425531799634104970014957638),(1436,127007687327907),(1437,1261021640901419016),(1438,1261055726097432584),(1439,8117346601489669456017),(1440,68916741670855888258367620),(1441,8117409653533988520083),(1442,1135023666812846133),(1443,124259512311955),(1444,129665264115498192266797076),(1445,13577312604388260913200),(1446,12618104419007823659030),(1447,68916741670855888258441364),(1449,1396220894757929001),(1450,11438129874453697806377),(1451,995415928669397190),(1452,1531274456680013844),(1453,1044961020785565733),(1454,124258908332179),(1455,1062977070777532485),(1458,1148524020402356384),(1459,7859155234852317593747),(1460,6383294111765882896529),(1461,995415926924337330),(1463,1396172513494868009),(1464,119861130395734),(1465,13577312604387119833129),(1466,139103321686044),(1467,869299743993495686),(1468,14631403655),(1469,774704906203734060),(1470,3791262810821603970887542994623255882623926276),(1471,130854770163776),(1472,13577952160616398061616),(1473,140203706032315),(1474,124258908168355),(1475,864793391425650741),(1476,16980385820),(1477,1400675016026652708),(1478,126456723071040),(1479,169335864074260),(1480,1396207701625028630),(1481,76169337240737896247361660),(1482,71636418769958504596865160),(1483,18777536190782666353022592745950412820),(1484,8449410519962276364451),(1485,1067479020399337635),(1486,12101519022649973981192),(1487,136904835653801),(1488,6899870508621260685452),(1489,139654688317504),(1490,1121523314097201315),(1491,10847144907794660253733),(1492,11474406286437630132246),(1493,564567156804174040833103331528),(1494,12544200348022356475909),(1495,193138594917351632440735694852),(1496,1139541005369638956),(1497,1040457421158686884),(1498,1396256078056275993),(1499,12752158772),(1500,99136086609449551411879961),(1501,9298280537558256238664),(1502,5903665253400882323589),(1503,9408961000907780841624),(1504,75264155635161002522738824),(1505,1135033010379825176),(1506,279803768465896887926399508505),(1507,102816485113893),(1508,140203370545351),(1509,2695449),(1510,136904768676041),(1511,136904701567177),(1512,9298280527662651588680),(1513,107598567364772951415431204),(1514,9150427333206057779228),(1516,118761685827607),(1517,1481701871268823048),(1518,2695465),(1519,11806353092076257017881),(1520,30528955996465789566951449),(1521,1531274456545304595),(1522,138551351279669),(1523,10920657160113913798661),(1524,3726625146244608368665),(1525,10920801280799883427865),(1526,10330613552982870097937),(1527,3136185204204011462678),(1528,1139541012483776675),(1529,9408960997608574730392),(1530,139102986543277),(1531,136904567349449),(1532,1044961021390069893),(1533,347129889992101586895544394977544331739161),(1534,17114644654),(1535,139101979648157),(1536,70126147164367078200500387),(1538,123314344747336099095494722),(1539,111225344864155832655814697),(1540,1044961014946766885),(1541,1121526065091354788),(1542,12544222866021097381913),(1543,3023201),(1544,32644723786275776908001300),(1545,2924887),(1546,1008892082800304153),(1547,2089071),(1548,1657464858189070384),(1549,13134568224772871004201),(1550,279804977834523939713377796104),(1551,3800484181232996130836),(1552,89463204114834492072730649),(1553,153933305774087),(1554,9187527992980495990848),(1555,7221154383466571819022865914134564),(1556,138551351410741),(1557,14227767359),(1558,59156649995001022158925768255099707428),(1559,13135027634266732011556),(1560,1062976521022054601),(1561,1531277205727518740),(1562,1603343596932341796),(1563,9150598476589773594677),(1564,136904567431369),(1565,75264340165648283627307142),(1566,881516070392483148201413910548),(1567,1396180759630569497),(1568,1531276106215890964),(1569,71335183677961896250147016),(1570,139102852120628),(1571,954875284611965077),(1572,193520556695584),(1573,8301877105817029943443),(1574,12101501001654058754056),(1575,801729803912790148),(1576,815240603533221972),(1577,15384998935372285378580),(1578,13208400238161615437859),(1580,139104060399829),(1581,1139541012483276844),(1582,1333091880732508165),(1583,123159933714528),(1584,8117409651884117090444),(1585,1603340847750127651),(1587,864785694038827049),(1588,17114710079),(1589,1445795675702657072),(1590,106115624075313),(1591,1139541012483776624),(1593,15385579899724216172564),(1594,77077802695573816066187432),(1595,1062975419295498403),(1596,436961110308485313193571974546629096316948),(1597,76170812696489731849265177),(1598,124259512541362),(1599,1062976521022021796),(1600,202317723697231),(1601,732920956631763835270667206681),(1603,14020088513050473832525),(1605,544750141135454404167666401414),(1606,1396172513494917161),(1607,105565196886075),(1608,1035945574925262912),(1609,15385039467768126316549),(1610,118761685827763),(1611,27808430166968156451012616),(1612,64381941452015000288903220),(1613,10330325317109160247304),(1614,9335119974268373672000),(1615,99516809453715),(1616,954868682508107835),(1617,8707732492637753811089),(1618,71334187360099641616343197),(1619,614084756788930541569180901522),(1620,37783433354953238614933524),(1621,124259512262803),(1622,14610172621787475607558),(1623,9187527986383426224180),(1624,136351590015108),(1625,309519165702428380786294333465),(1627,508950193501503496),(1628,76473118411316372855619747),(1629,5152177735525100379534804260659225),(1630,15238159079420495020073),(1631,104466155479210),(1632,842272647731814548),(1633,138552827412599),(1635,25692699239097478362071048),(1636,970579145832127085209616252934),(1637,8560329705973257404578),(1638,13134644785966536302633),(1639,89070643503128),(1640,2892057),(1641,1769950940862922756),(1642,136353602519124),(1643,114912388489360),(1644,508963389520060457),(1645,108210298985309547463589929),(1646,1013430327178862752),(1647,534975390778069401881089139322836465270788),(1650,88520887820434),(1651,19647332181193240051105800),(1652,240188176125331220331042619412),(1653,19647332181193240051105812),(1654,119988322805682997972582406),(1655,986392784549593245),(1656,102266662002753),(1657,9187491969137320034456),(1658,463918595274252313),(1659,7859258841836089974932),(1660,16980386005),(1661,13577312605488040771629),(1662,990910679572963476),(1663,1121523316177813670),(1664,119860459159610),(1665,1121514519011147974),(1666,66498963701488990584733843),(1667,2892105),(1668,279807093454676733519435530269),(1669,22064667280065436634521622),(1670,139103321882676),(1671,10330613578271906013204),(1672,487303126865555190616567798156596986642436),(1674,1445717610175758384),(1676,136904701550793),(1677,15975209156996300570649),(1678,13171304057792448725017),(1679,12101528030949210136584),(1680,32644723813301223768604740),(1681,2089190),(1682,13577312605487772540976),(1683,941344691298836612),(1684,3726625148993387438105),(1685,309519165776233378077517357088),(1686,136904768757973),(1687,89464679944430731848351769),(1688,75263602228335191608819848),(1689,30528956005479586696863769),(1690,139100301795380),(1691,136900539482136),(1692,56523960545023601475387420),(1693,13134568225872584024105),(1694,107598567409817745459912740),(1695,10367507065323370291225),(1696,34155881083312061513179161),(1697,17114644673),(1698,1049464070926041191),(1699,1531362967366049812),(1700,16980484301),(1701,139104127582380),(1702,16980410540),(1703,84628386370166254490329113),(1704,29319661241965288624431124),(1705,990910679707459780),(1706,1116992225001382034),(1707,136904634474695),(1709,2892087),(1710,12987016787982039982112),(1711,990912328639144093),(1712,76774906955189633609343124),(1713,8117553783565471350924),(1714,2924855),(1715,6899875013320668119180),(1716,27808430157957108569636872),(1717,123709890470035),(1718,9187550532425552830630),(1719,102763306790158905553362969),(1720,15385147566806989971476),(1721,10330613552982870114321),(1722,10920927384338698674214),(1723,139102449279060),(1724,1711436585126092892),(1725,114861087508179586625798212),(1726,107599010140683813456879657),(1727,1031423832416870548),(1729,3984960646211776675881),(1730,12544348973407935168532),(1731,900812294652600457),(1732,8449599694786998206597),(1733,8302007727800557240468),(1734,869297544165146778),(1735,1148524020402372778),(1736,12544200348022960726041),(1737,66498447125092136012382340),(1738,136903761911961),(1739,139102448680988),(1740,623990696393527666154492207129),(1741,107600891978832145730543714),(1742,13134644792563807584292),(1743,564552644860652118851946094617),(1744,12483272757),(1745,138555109671092),(1746,16980336797),(1747,968391031967523014),(1748,136904701649097),(1749,1139536614504374429),(1751,34156139364759486767374372),(1753,1116976276176281621),(1754,8117540287063193190533),(1755,864759855247564864),(1757,9150427333207399956508),(1758,76169853763090456987803772),(1759,1008905280966885441),(1760,139104865722525),(1761,139104865722396),(1762,792357794110791564582921420848),(1763,1396163717401845785),(1764,10920801280799883444249),(1765,16980574421),(1766,1139547061073166509),(1767,106389641527145023242764319),(1768,1134992876326314037),(1769,810740296265924657),(1770,170430946590758),(1771,1116981778567078037),(1772,12618104419007823659033),(1773,1860034479557951513),(1774,544750141209241382111973376052),(1775,995412629328732307),(1776,121510330343571),(1777,121510330073116),(1779,105564391800885),(1780,195720318328899),(1783,842272647731642501),(1784,8117409653533988511884),(1785,62870636594534725597626501),(1786,75264155698220743892992168),(1787,126459139874987),(1788,139103320940597),(1790,9335119980317432447020),(1791,25692072022790019326615574),(1792,574473397570499607670585401508),(1793,115460667695267),(1794,8744788135111843749940),(1795,136354810798145),(1796,10367633167212649619481),(1797,973114566983057902888948908036),(1798,37222704510648721182580007225554796691),(1799,887299847174111366),(1800,66498890031626627358892166),(1801,616562149500627947289085976628),(1802,68010047306132270181752966),(1803,564567156804165026483667181716),(1804,1855500640340590612),(1805,68916741670850387210559620),(1806,8117526747124300087429),(1807,616563963479788305723994628264),(1808,8265100711259184210016),(1809,176475777318934),(1810,557139516162448719983586525318),(1811,1117009817724272789),(1812,990912328638857367),(1813,990912328974778520),(1814,9335047913926362038324),(1815,69521130536906402029600793),(1816,136904701575337),(1817,12483272769),(1818,136903627710633),(1819,9335047908976948912180),(1820,564568365139486111591265902617),(1821,554661819706424668393457295385),(1822,76472453801538734860247065),(1823,16040444007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6845e289c717a1 0xb0409a8bfb12e6 0x4aa118c98b10f6 0x21a247c05314d6) (w 0x25f44c2849f982e 0x25ca3d0cc391b52 0x123c49887a117be 0x1a843c686cb0e2a)) (q (w 0x2c343808703138a 0x8c44b38cc3021a 0xb8418f887b0582 0x251c09a810b082e) (w 0x263c4c588071236 0x17cc6b840238046 0xe4c54580c513a6 0x334c587410b9426))) (q (q (w 0x84408587ad002e 0x1f6c3318d2b116a 0xe445288ab0fba 0x2b6445a448f8a3a) (w 0xe4c08580c50422 0x42e4d9851d0fba 0x19b41fe83b50841 0x35c433a811f0cd6)) (q (w 0x42c3d683150be6 0x1abc395848f07d2 0x40c08486970d36 0xe445288ab0fb6) (w 0x1ef422f851d0972 0xe4e2f08a2a8217 0xe4c45a85fd0001 0xc34095822d008e)))) (q (q (q (w 0x371415782b70216 0x1a944d9877f0e66 0x1dc43b989c50e3e 0x117c576876f0ef6) (w 0x243c13887590236 0xd8441c88a50fb6 0x68c0d0882b151e 0x2cd2000c1350a3a)) (q (w 0x38d4454410b85de 0x46c36d88b30002 0x20ac1b088b90eb2 0x14c44e58d5e8003) (w 0x1eb44d38df08727 0x150403a8bf91742 0x1f742f08211115a 0xe3c71243fd8072))) (q (q (w 0x51c6b58a130022 0x10e42a08574891f 0x2e844d3828b0c26 0x1a123d0c20f00e6) (w 0x1eb43d082d31516 0x1f741c983fd091e 0x33246e243938072 0x35c4e2871f1c16)) (q (w 0x33a43b7877b0aaa 0x147457681a30b5a 0x22a41c988b30342 0x243c3ac81350236) (w 0x20e445288ab0fb6 0x4341b088b9151e 0x7fc6e243938cca 0x46c36187150256))))) (q (q (q (q (w 0x8ec1f341ff8342 0xc3470587290d5e 0x35c0ff89c51bb6 0x68c2d68ce90aaa) (w 0x33cc45981a10a3a 0x434332839307e6 0x46c41580011162 0x22ac3ed8135072a)) (q (w 0x61b088b9114a 0x46c00082490655 0x8c1b088bb072a 0x4a41fb8b4c8003) (w 0x26cc365875d159e 0x24c442086ff0e06 0x259c6798479021a 0xdc404811b020e))) (q (q (w 0x133a083c8bd01b2 0x7fe245858707de 0x1a5c52681fd0b69 0x42416e82b7003a) (w 0x36409a8a07020a 0x26ac5c743938342 0xe4c6e2871718f2 0x7fc4be810b0bb6)) (q (w 0xb4c1a3865f04be 0xbbc0a3848b012a 0x46c5c987b51516 0x201c404891b128e) (w 0x2a3c42b8039006e 0xb7425c890f0eb2 0x22f406c8a070206 0x4d408389730342)))) (q (q (q (w 0x356c6ae410b872a 0x14040e5855b1492 0x1db400e8937149a 0xa0c34d8a9d04be) (w 0x251c15782b7058a 0x281c08488071236 0x760d080d9026a 0x30cc6ae81cb0c65)) (q (w 0x26cc3bb8a49149a 0x1c5c38e89c51356 0xe4c4be41cb8e2a 0xa0c18a825f0c1e) (w 0x37140ce82af003a 0x5c10780730396 0x281c08481050216 0x246c4a3890f0236))) (q (q (w 0x3645478857100e 0x41c4b981a1117a 0x12e44988395026a 0x281c08689671c6a) (w 0xe5408389730342 0x22f406c898b026a 0x24c45228c7a803b 0x25cc36d896707da)) (q (w 0x46c4988d99178a 0x41e4c581350922 0x281a085c2dd0461 0x33cc08689730342) (w 0x259c45e83950236 0x7441581070216 0x44c788bd01b2 0x609a80230eb2)))))) (q (q (q (q (q (w 0x10f447f815900b9 0x24c16983150872 0x994456814300e6 0xd0467783430f5a) (w 0x7601c87dd1426 0x26cc3bf85910d9d 0x2a4c320402381b2 0x1e443bb8aed0a22)) (q (w 0x117c1cc871b0e3a 0x25c44c482bd0342 0x4d40aa8a751b76 0x41e45d8001125e) (w 0x117c5138a2512f5 0xd8c44d89c31312 0x4497810710aa 0x105c1a685ae820f))) (q (q (w 0x2083c001020e 0xd7c42a810b89c2 0x171412e4107820e 0x31f43408d230b7a) (w 0x19433c8611128a 0x20143428a8b05a6 0xd8c44d820d05ce 0x19642a834d082e)) (q (w 0x147c032874b12c9 0x42c42a89c301a6 0x19608380011176 0x2594083c10d140d) (w 0x25c44a281a11486 0x36409a8a7517fe 0xd7444d835f10aa 0x40328349082e)))) (q (q (q (w 0x19418f8d3480cb 0x350445a419d8002 0xd8c43f8a251172 0x343445988a91072) (w 0x8c671a81ff863e 0x20e445880d30e95 0x7fc18f8cf31166 0x19ec28883950236)) (q (w 0x4032819d0462 0x8e0118770833b 0x114c57683b905ba 0x21d400484290742) (w 0x289401c801118de 0x144433c8a9f111a 0x68433d853706ba 0x38d40838b7083ff))) (q (q (w 0x14dc62f81a103fe 0x36433d8797026a 0xee401141ff9bf2 0x242471a884315da) (w 0x214c42782dd020e 0x20dc4268c15144a 0x7fc41f87cf108a 0xd741a48df9082e)) (q (w 0x67417980d906be 0x4d4032867b0a22 0xe9c24d40238002 0x1b3402488791286) (w 0x1c5c38c89c51366 0xb040d183990e2a 0x34c4e189890a3e 0x21e40858855032e))))) (q (q (q (q (w 0x1960118001026a 0x14dc3cb82e70d65 0x1e5c45680010cf6 0x42e000867b0a6e) (w 0x6761608c6b0731 0x15c62f81a118b6 0x4d408584170696 0x19e42f987970046)) (q (w 0x19ec29b8a7502aa 0xe5408d8de70002 0x2efc691410b8046 0x2cc46c380b08347) (w 0x9f413d827708e2 0x1c8c0f08a8b04d6 0x153c2858c7d068e 0x1e5c25c81a30386))) (q (q (w 0xe3c17386790cf6 0x2e243fa85f48347 0x42c34281a30c3e 0x1244000802300ca) (w 0x179a0e1c11b072a 0x1a04550859b0b7a 0x153c27c85090cd2 0xe5408d81a30386)) (q (w 0x19ec3cb80230922 0x194342810b0cf2 0x2f3c69141a38002 0x1e5c29786b28387) (w 0x21320ffc2e70cf6 0xb046a842319c76 0x8c41a88531096 0x1fd443742778216)))) (q (q (q (w 0x12842b8812c862b 0x1c5c38c89b30d9a 0xb0431e839908ae 0x8c413b8e3d062a) (w 0x2cc42ec85c3018a 0x784135827b0c56 0x1a0455083470c36 0x30542a785090a16)) (q (w 0xe3c0d181c303fe 0x4d424882e70d0a 0x14443cb80230ce2 0x19433c85f30cf6) (w 0x46c195810b0002 0x672032c023072a 0x2dd441a8853182a 0x8c09a8417069a))) (q (q (w 0x42c00086790be6 0x27c0b4400180ca 0x2e6c2d3402382da 0xd9c1a7883a80cb) (w 0xd8c1ae8838813f 0x42c4d0887e8217 0x7600e885c8217 0x6764e680710125)) (q (w 0x51c5098af3068d 0x327c0a38c4b04f2 0xe4553877901ca 0xe544c98365113e) (w 0x4173880d0922 0x252c0a0862c8347 0x27145e28933123e 0x1b9c38a89c90456))))))) (q (q (q (q (q (q (w 0xe6438c86cd0092 0x21f44c682c1026a 0x29d400089750342 0x44c881a3063e) (w 0x3d407287788347 0xd8c05a889e8387 0x68c42c83671326 0x2f044c340b58002)) (q (w 0x252c086814112d2 0x27244e28001123e 0xe6438c86e70e2a 0x11c22b81350582) (w 0x124096856b0766 0x26cc36687770942 0x37fc38b87190e3a 0x2f1416089330732))) (q (q (w 0x4d418f898d10fa 0x25d428f80d3032e 0x40d18859016a 0x12400089908093) (w 0xd3c4cd89928093 0x126000804911ba 0x36ac58180110ef1 0x243417c40b58072)) (q (w 0x1bbc13081ed039e 0xb1415b83930106 0x263448f894b1016 0x23745ff80b512fe) (w 0xb741ae889f0692 0x4d45038109020e 0x29d44ba80d90342 0xe5458f835f10b2)))) (q (q (q (w 0x5060008049117e 0x1a9c2ad809b00b1 0x72c348868b0ece 0x7f4619812d03da) (w 0x26cc3668777149a 0x1c5c38c871d1356 0x41408481410732 0x4d416e8a07020e)) (q (w 0x68406c891f1016 0x25fc53a8975131a 0xd2446e8bff016a 0xd7c42c835d113e) (w 0xe5402488bf163e 0x31cc33e40598002 0x2e5c1cc85f30e2e 0x25fc02c81f70582))) (q (q (w 0x26345ff81a1016a 0x36409a8a7512ea 0xd7c42c8395163e 0xd2446e835d113e) (w 0x60008049117e 0x226c024c365131d 0x26e18f890e80b3 0x26c43d836510b5)) (q (w 0x27ec4ac405980b2 0x21b204dc0590002 0x2d633d8549063e 0x2d41ae89fb115d) (w 0x26e00080590136 0x16404d89fb111d 0x33744a240598002 0x1641b188548137))))) (q (q (q (q (w 0x2e7c2c140b59136 0x41a09ac4d50cd2 0xc7c085414193f2 0x223a05ac0b500b2) (w 0x3440a0410b86c6 0x68e2758ad48283 0x2d441a836310b5 0x278c340405980b2)) (q (w 0x372c4ac40b588be 0x21aa0e7c0010397 0x46c57841e18a66 0x29442d341ff931e) (w 0x7fc1b088ba8463 0x17c53141ff931e 0x73e0e781fe80bf 0x22ba0ffc5fd12a5))) (q (q (w 0xe544618001063e 0x986000886d039e 0x27ac089818102cd 0xe45098c9884d7) (w 0xcfc392828284ef 0x83c0398ba102da 0xe1c00e87e71bba 0x1f7401c8a1304ee)) (q (w 0x9de18f88bc803b 0x8f42af85b10c6d 0x1a5c06386df0cea 0xb8c2a9828d0592) (w 0x159c087830d0c9e 0x11643de8791161a 0x1b1436489c50456 0x68467581270d86)))) (q (q (q (w 0x20e2063c10d0cca 0x22cc709823d86ce 0x25409a88b1018e 0x22ac45287dd0126) (w 0xc7c1c783910fb6 0xddc0e7805904e2 0x98413b8685023a 0xe1c01140c7839e)) (q (w 0x2d9c3d6411d867a 0x1c408e8283041e 0xe44545811705a6 0x8f43ee8039003a) (w 0x46c18f88bd026a 0x3140e7826100b2 0xc7c3ac401d818e 0x105a00ec1cf003a))) (q (q (w 0xd843da40c78cde 0x8f607b80e7023b 0xa0c315833d0d05 0x12dc1508ba102da) (w 0x38c412c825b047a 0x46c29e866919e6 0x33c01c82f3072a 0x1cc488803284b3)) (q (w 0x95e12b8b4e84b7 0x9de01f80850f91 0x10ec6ef83ad0756 0x9e601c84b30962) (w 0x121c1d783ad04ed 0x17a13bc03904f2 0x17e13b820f00e6 0x17a12bc80904ad)))))) (q (q (q (q (q (w 0x8f41b082570bca 0x73c13080cf04b2 0x17e02c8039003a 0x3832067c5351ac5) (w 0x244049425785de 0x151c02e888702de 0x1cc5d0800307a6 0x1cc0678009041e)) (q (w 0x139c11e8257023a 0xe5408d803900be 0x7413081cf00b2 0x2a1c00e839517ca) (w 0x10ca00ec01d072a 0x20d202ec2e70152 0x27a4570405f86ce 0x1744ec80e90612))) (q (q (w 0x176173821b0866 0x3e469c82b304ad 0x46c02f827102aa 0x21ec1308059072a) (w 0x38cc00e882b003a 0x22ba00ec01d10f6 0x35dc424831f06be 0x38b433d40598002)) (q (w 0x16418f805f8f2e 0x218c0a08b708123 0x1e5c33d8c150a66 0x24409a89fb19f2) (w 0x1660e7801d00b2 0x21b43cb81e10cf5 0x166000801d00b2 0x2102048c02314c1)))) (q (q (q (w 0x12140a940a982f6 0x87c1d6411d890e 0x230209acab50416 0xb9447b888306b2) (w 0x87c10583ae8283 0x220c0f9886082f7 0x3a459841cf91de 0x8f6073825683c3)) (q (w 0x354a12bc2bb0be1 0x29f447b425989a2 0x9de40e815084c3 0x354a13cc3571105) (w 0x81c13c42b389aa 0x20f401680e90f5e 0xdbc41e427981f2 0x5442128616858b))) (q (q (w 0x230416288f70cfe 0x75444180f904f2 0x1ebc10382ff0416 0x9da13cc02d01d2) (w 0xd5c46042778fca 0x75413c82771106 0x3e43d7883d040e 0x9de01682ff01d2)) (q (w 0x1eba13cc9e902a1 0x2f9461480e70412 0xb1613b88a3005a 0x19fc29985450fa1) (w 0x2f942f6834704f6 0x1ebc05c80bb01ce 0x9dc451802d0406 0xb2626a83ec8173))))) (q (q (q (q (w 0x23c45d28ab307d9 0x7640eb888315be 0xb407387af0406 0x8a2172c2771146) (w 0xb9407e800f0172 0xca452686f71376 0xfcc01680c503ca 0x3f647782771146)) (q (w 0x2a1a13cc2790bd9 0xb96451803913f6 0x9e217fca7d0cf5 0x7640eb827985ca) (w 0x88c11388cf03aa 0x9dc451802d01fa 0xb1617f82c481fb 0x228a07ec8f501fa))) (q (q (w 0x7640ea827704f2 0x18c455e41d583ae 0x233c0ea41d7810e 0x9dc0168223044e) (w 0x76668c88f083ab 0x76205cc0b903a9 0x293437b89bb15be 0x314101888311ea)) (q (w 0x23bc0ea80fd11c6 0x3f60f282771146 0xb407e80b90451 0x183c00840b984ee) (w 0x23cc16280b881fb 0x7560ec88e28173 0x7664ae80011065 0x3082101c0d31a1d)))) (q (q (q (w 0x3632111c88318ce 0x260a114c52b04ca 0x141c48a7100da 0x28542738df480db) (w 0xb1667a894e84f3 0xb961a082a50d05 0x414171861d0c45 0x37544cc83970212)) (q (w 0x27243738375061e 0xc5638a8719138a 0x19d21abc5ab1a45 0x19d21c9c66b0bf2) (w 0x31a41ba4397960e 0xfde70482028743 0x125a1fec74b11d5 0xdd40438313052e))) (q (q (w 0x1c141894429846e 0x34fc10144598d7a 0x35c5d6448f88f2 0xb8461f86dc892f) (w 0x2854251865e8937 0x67c09544a38b0e 0x8dc22c44e1809e 0x7bc12744598afa)) (q (w 0x140630788e6849f 0x94a053c61b014d 0x8d42dd455f8586 0x38545f242358c42) (w 0x159e3f28c29150e 0x12ba125c24b174d 0x2400883ab075e 0x19a2b8cb790026)))))))) (q (q (q (q (q (q (q (w 0x29cc2b840678cb2 0x166e64e88828b23 0x14f40b4811d13f9 0x22f41ad8838823b) (w 0x16b43f88dd08b5b 0x105c1ce811d0b5b 0x4762728389071a 0x12cc20486691b45)) (q (w 0x115622a848309ca 0xe440d780630231 0x29e2031c38f1516 0x1aca08cc4170eb2) (w 0x6bc1778cdd14e6 0x18e1c784e500c6 0x18c3f28a8f09e5 0x368c67984550236))) (q (q (w 0x2022031c11d0232 0x4663f287dd06c2 0x18e3428cf900c5 0x4761e683c71415) (w 0x22ec4c78c371b45 0x11ac272809a835f 0x4bc05b8ce48137 0x13940d78576825f)) (q (w 0x33e40d78cf90136 0x20f42fe8dae8137 0x215c41c886510a2 0x2a3c427883510a6) (w 0x6bc2b388a2835f 0x30e4272832b01de 0x16b420b41af9a32 0x17940d786850712)))) (q (q (q (w 0x18c04d8d2d19f2 0x6ec66e859088ab 0x17940d784550a7a 0x1394031809b1a5a) (w 0x1b84125406399f2 0x25c4ed808307c6 0x48c14985070036 0x2d3417c8129024e)) (q (w 0x1bec3528dc70626 0x1d243a989c50456 0x43406c82dd006e 0x20e14c826e8037) (w 0x5a403981470f5d 0x24204dc03902de 0x12f404d4091828e 0x26e5438c290072))) (q (q (w 0x164a048c2ef0121 0x1941d741af8bfa 0x31da032c659090e 0x79c158424b9736) (w 0xac6114816a83cf 0x261a22ac0731c39 0x129c03244bd9a46 0x1dfc4e74065890a)) (q (w 0x13ce15a8252894f 0x19d22b3c60516e5 0x28a228ac66d0a2a 0xddc188459185d6) (w 0x3c607883028b5b 0x8a4132815b050d 0x37840b445b18a56 0x5660ac82288b6b))))) (q (q (q (q (w 0x16ee28e85fd0de9 0x21ca2e1c6a30d1d 0x1522e2c7c50f0a 0x179e32d890b005e) (w 0xa122f6cc17180d 0x1044e845f184de 0x34a43fe45f5808a 0x185e51287628bf3)) (q (w 0x2de230ec60d0ec5 0x202230fc5450a66 0x14d45bc46238cf6 0x11d4208462d8a8e) (w 0x1d8a31ec3df0c67 0x1a143bc467d9446 0x341bb80030016 0x1a9e628879e8d17))) (q (q (w 0x19ea36dc053156d 0x27ec3cf461f8c3e 0x1e5c2978b788dbb 0x11402085188dbf) (w 0x1e5c08c4519900a 0x362c0dd879e8dc3 0x287429380c501a2 0x1ffc50a87fd1a52)) (q (w 0x14643fb8cf5021a 0x21400680030016 0x1f74029808d0116 0x1172377c8050636) (w 0xe6c1ce8153159a 0x3443cf86850712 0x1fdc0868527018a 0x89c6948a1d0b06)))) (q (q (q (w 0x22c04280450ffa 0x14c1248425011a 0x2034402831b0fba 0x1c7600680030016) (w 0x17c61cd85f10ec5 0x1a0c0f281ef0712 0x1fdc4f987ab14de 0x285425e862b19ea)) (q (w 0x1f7437787b70e3a 0xc020800b0636 0x2340228035001a 0x1bbe402880d1002) (w 0xaec3cf8ca50ec5 0x1b2c6e48af5055e 0x2c38087030d42 0x2004046800d0006))) (q (q (w 0x23141708b55046e 0x291425e862b1706 0x2fcc26a87b70f56 0x11400680030016) (w 0x20144068249011a 0x1bbe37783f30236 0x2ccc2e983d114bd 0x1bbc3fb8cf50ffe)) (q (w 0x1bbe1f98249100a 0x314068845d0f3d 0x149c1378153050a 0x89c1c4839b073a) (w 0x2c18d86850fba 0x22c042800d0006 0x20341248425011a 0x1bbc3fe8053100a)))))) (q (q (q (q (q (w 0x18b4568426f821a 0x6340cc80c50f3e 0xc005812b0252 0x9bc3fb445d801a) (w 0x18b618d87dc84df 0x1eac65986791011 0x9bc5f985830f6e 0xc00586ef0ffa)) (q (w 0x20344008045001a 0x1a0a137c11b100a 0x89c66c8b830be2 0x71c18d84bd0c56) (w 0x3400180410016 0x924400808d0086 0x18b2113c58f100a 0xc00587b71a66))) (q (q (w 0x89c3fb8805001a 0x17c6406826f0fda 0x34c43ee83b317d1 0x17c4278846b0636) (w 0x2034402803f044e 0x2ff2113c26f0fda 0x2141138a1d1a32 0x2014406808d0116)) (q (w 0x2ff2113c26f0fda 0x1fb411387fd1862 0x89e406808d04de 0x1f34137c3271009) (w 0xc844024227844e 0xd5c3bc45f18dc2 0x18b6006800b0006 0x1bbe3e682270be1)))) (q (q (q (w 0x1b241bb87911701 0x117c0d0812b19ce 0x34001800b0ef2 0x1a9c6c5471d821a) (w 0x1a2c673818d032e 0x1fdc086871d0ff6 0xb04022804113e6 0x28743f680531002)) (q (w 0x89c3d786ef0002 0x22c006800b0006 0x1fda345c085011a 0x139c26a87b70e3a) (w 0x201400680030016 0x2340458001143a 0x1a2c19546a7810a 0x1bbc08d80530d4e))) (q (q (w 0x200416082490fda 0x2c00182270f5e 0xddc675468b801a 0x43406281a10d12) (w 0x1fdc25b87b70c56 0x27cc21b846b0bb2 0xf1c2758411082a 0xfc0208001143a)) (q (w 0x2340458085008a 0x34001800b0ef2 0xc84370462b900a 0xb04345862b0f9a) (w 0xc00582270f5e 0x89e4008805001a 0x1f54315c3251009 0x1de2345c2270d13))))) (q (q (q (q (w 0x34001800b00b2 0x1f3419488048d4f 0x1a2c370c7af0d4e 0xc00582270faa) (w 0x2ff43bc4227801a 0x9bc2f887cc8d17 0x2a6c24c426f8f9a 0x17c61dc851d0d52)) (q (w 0x92467a8a450ffd 0x1aa61f98805008a 0x1e9411b86ed1b91 0x291415d8567097a) (w 0xdac3ee831f0faa 0x182c30788090fb2 0xfcc1138805008a 0x1edc22f849104de))) (q (q (w 0x159e00680030016 0xc5c65480d90fb9 0x32cc2f887d50c9a 0xee400087e50be6) (w 0x11042b386230ffa 0xc00587b7044e 0x159e400826f001a 0x2014022804319fd)) (q (w 0x1a2667a86888c47 0x12ba311c623097a 0x173c2e886590cce 0x1b243c886370c36) (w 0x18ac3ea805308ba 0x188c30a86890ffe 0x4342f980450086 0x110421e82b30fee)))) (q (q (q (w 0x22c2b38a1d044e 0x9bc4028085011a 0x2c3db880108be 0x1c72021c00d0006) (w 0x1ebc35382c100a6 0x117600680030016 0x200422e867b0085 0x159c50e82b30fee)) (q (w 0x2014046808b010a 0x1edc113843d0882 0x9bc00680030016 0x104c2ec868a8087) (w 0xc00580430fda 0x234022803f001a 0x89c21c843d100a 0xfc27884108087))) (q (q (w 0x10e421e8805008a 0x15ba137c043044e 0x10c11384390882 0x1f7435485f8844f) (w 0x2014192831b0faa 0xc3d580010fca 0x1fdc159c00d0016 0x13d427384db199e)) (q (w 0x10c402800d044e 0x17a2021c26f0fda 0x16ac1f742278b56 0xfbe2d583f084df) (w 0x16321f8c5870979 0x16f425e44138b56 0x161e2df84bc8acf 0x12f22c6c5c90979))))))) (q (q (q (q (q (q (w 0x172c25e45bd8b9a 0x17262e784bc8b7f 0x91a2e5c5d10979 0x175425e42478b56) (w 0x173e2ec84bc8b9b 0x12f22e8c5dd0979 0x175c25e45d58bb6 0x174e2e984bc8baf)) (q (w 0x12f22e0c5c10979 0x189c25e458b8b16 0xfae1f584bc8bb3 0x12f211fc23f0979) (w 0x90c25e42418482 0x176e50a84bc8487 0x12f22eeca530979 0x71c25e45e99582))) (q (q (w 0x17e655a84bc838f 0x12f20dec1bd0979 0x1c8425e46239672 0x1a265e784bc8c4f) (w 0x12f2345cc2d0979 0x31fc25e46a99816 0x1c7661884bc8ddf 0x12f2390cccb0979)) (q (w 0x346425e47239ada 0x116e22d84bc8e4b 0x355a3a5ca5f0979 0x16ac6a147598b56) (w 0x1db64db84bc8ec7 0x12f23b7ca910979 0x296425e47a198ea 0x1f362d58b8c8f93)))) (q (q (q (w 0x3242281c5030979 0x291425e47d18b56 0xf761ee84bc8fab 0x12f23eccb330979) (w 0x2ecc25e41d383a6 0x1ac635884bc8fbb 0x12f23f2cafd0979 0x38c425e47ed9c3e)) (q (w 0x1fde2d58e2e8feb 0x12f23fdca570979 0x16ac1724135826a 0x128e25184bc85cb) (w 0xa9213cc2790979 0x16ac6fb42a58b56 0x1e7c1b387b4897b 0x11442b787eb0dbe))) (q (q (w 0x1ebc1f98043010a 0x1146006800b0006 0x18b42e787251461 0xfc228871315aa) (w 0x340058805008a 0x8dc2e744518006 0x7dc50e8a3117de 0x1eb40318795021a)) (q (w 0x146418d8c390f52 0x2340458085008a 0x114419387b30ed6 0x2c0018805007e) (w 0x340058779001a 0x14f43cf40638006 0x149c06280d1096e 0x28742c187a9021a))))) (q (q (q (q (w 0xf6c18d87ad1a52 0x22c04280450f2a 0x1c4c0298043011a 0xc9c3d9876b00c6) (w 0x2c001880508a2 0x13343d443db801a 0x1c4c1ed827919ea 0x1ecc3b5804500c6)) (q (w 0x20140208451064e 0x18e006800b0006 0xca43d943db8c56 0x9241ed87af0d4e) (w 0x34001800b00c6 0xacc3d94063900a 0x13c427a87a90e26 0x2c03184db09ce))) (q (q (w 0x18e402800d0006 0x1ed428881ef0cf9 0x158458a8d9105f2 0xb7406c87950036) (w 0x11e418d87ad1a66 0x1dac40287ef006a 0x43d780630f6e 0x214046808b143a)) (q (w 0xace006800b0006 0x7940f7861d0b51 0x1edc01a801514de 0x20145fb871300c6) (w 0x34001800b0f52 0x1040d2892087b7 0xc4028bf7008a 0x2adc62986e4834b)))) (q (q (q (w 0x11440f281a488a3 0x287403187b70a3a 0x2c042808d0116 0x1ed20d2c00d0006) (w 0x287406c81a507b6 0xf64042808d0116 0x2fdc38980530086 0xc00587a9100a)) (q (w 0x2fdc3ea83f9001a 0x1ea43b580450082 0x1ebc18d87ad0566 0x2340458a1d0002) (w 0xc0068805010a 0x137c31941a58016 0x1e541ef8d290e26 0xfc18d87ad034a))) (q (q (w 0x18c4028043008a 0x287400087af0ed6 0x1ea4042808d0116 0x3400580030566) (w 0x17cc60b863a834b 0x185c3da42b38cf2 0x144c3ca836106ba 0x1edc3f487ef006a)) (q (w 0xc005800d00c6 0x1edc3cd85ec87b7 0x34001800b00c6 0x1ebc3b5801507b6) (w 0xc843d68327017e 0x340d287b3100a 0x22c50e800b0006 0x18f2045c085011a)))))) (q (q (q (q (q (w 0x22c38984f715aa 0xc00581a50f66 0x214022803f001a 0x22e03188050086) (w 0x1ecc2c1845d0f51 0x201402281190642 0xc00580630f6e 0x2361ca8671001a)) (q (w 0x1e7c3d984ef14ed 0x1040c6819b0342 0x18c3db8805007e 0x10600680030016) (w 0x171a046c08d0115 0x187c04540bf93f2 0xd5418d87ac8233 0x1de43428389082e))) (q (q (w 0x4643da808d0f5e 0xc006800b100a 0x340058003002a 0x1d0c1d9894c811b) (w 0x11d42be81f70822 0x1c9456a8795002a 0x10c0428045007e 0x23438984eb0ed6)) (q (w 0xc9c19087ad0f5e 0x3440280630116 0x271a08cc00b0006 0xc520d2c2e106f2) (w 0xd45ef8ce7009a 0x1ecc08686650fd2 0x8dc2fa87a90232 0x1dac16080410e4a)))) (q (q (q (w 0x201400a80630f6e 0xc04687130116 0x1de44fc800b001a 0xd6005800d0006) (w 0xb740fb8b8b0625 0xd43d7831b0f5a 0x15f423a84110766 0x4343ca8725046e)) (q (w 0xfc08c87b3004e 0x18c0218085008a 0x17d43d486650ed6 0x2c046871309d6) (w 0x22c402800d0006 0x2c31586e0804f 0x9c124800d0006 0x193432883968007))) (q (q (w 0x14741dc85fd0be2 0x436e87aa8017 0x1eb43d7835f0f5e 0x9e5508d00801b) (w 0x43d5834d10c5 0x108c2138026806b 0x9e00183af0762 0x3401380350cf5)) (q (w 0xd843d6400d872a 0xd3c00687b5004e 0x9c00687b4804f 0x378c26b87e6801b) (w 0x9e00184910f3e 0x24a01ac4eb0965 0x26a4132833f00de 0x57457189190516))))) (q (q (q (q (w 0x10dc22080730286 0x7fc4ab403f8006 0x14c0f381288083 0x10e37686a5032a) (w 0x962022c3e518a9 0x174c2d240638a76 0x199c390408587e2 0x1854571825a8117)) (q (w 0x3dc1eb80310052 0xc049408d8006 0x4660018b768127 0x11ca0aec00314c1) (w 0xc53841958006 0x7fe0018a8a83cf 0x108a12cc0031481 0xc16643158006))) (q (q (w 0xe5e001881c859b 0x109a1d7c003075d 0xc1d543b18006 0xf6e0018ae28757) (w 0x5321efc0031215 0xc627414d8006 0x1046001852a87f3 0x1ab2184c0030611)) (q (w 0xc3f344238006 0x11460018c3a884f 0x270222ec0030d61 0xc23244738006) (w 0x11d60018e1088cb 0x17226bc0031915 0xc0ce405d8006 0x1b6001806c833b)))) (q (q (q (w 0xa7a28cc0031c1d 0xc08e429f8006 0x8a60018228823b 0x2420bdc00302f5) (w 0xc15840918006 0x19600180648563 0x562295c0030b61 0xc2f341598006)) (q (w 0x151429989408007 0x99c01c81508a77 0xc6c3124151801e 0x1a6a003c007001e) (w 0x1cb42db82ad009a 0x1bdc1f289c90d42 0x1ba408681090de6 0x3645f78a4d183e))) (q (q (w 0x8dc2be82dd006e 0xa3c04c84668b57 0x2dbc0bc8abd055a 0x8dc16e80370626) (w 0x1bb46368dc88133 0x13c5944179846e 0x2d346098ae688cf 0x2ee22d8c3e30cc2)) (q (w 0x25ca2dbcaed1a0e 0x16ac34445c7945a 0x36400d8d468bcf 0x25443fc893b12be) (w 0x17c64b985c7104e 0xfcc5fb85e712d5 0x25ba2fac7f91276 0x1a842fa89291a5e))))))))) (q (q (q (q (q (q (q (q (w 0x21c40f78a4d0dee 0xc9447645f581b2 0x1d8c3448e388c2b 0x18542fa8893144a) (w 0x23b44a888270be2 0xc9c4b985c712ea 0x32e439045c791da 0x365427b832903a6)) (q (w 0x17c61f885db0ba6 0x171a2fac4f70fc9 0x2ffc50b461586ba 0xd7c42646179126) (w 0x25cc2e386150c2e 0x93e15d824e8b8f 0xe7a30ac1190685 0x44e08981890302))) (q (q (w 0xb922e3c5c712e1 0x14cc33d461786ee 0x134e26985dc8c3b 0xade15b837b0731) (w 0x197a2eec4bd0681 0x864078461f87e2 0x18961388d4c81e3 0x2f4a315cd1d15c9)) (q (w 0xc6c459462d83e6 0x209a319c9710b8e 0x2544000863d8642 0x19ec3cb8c5f0a66) (w 0x23b44b985c71166 0x1622e3c9710c66 0x9bc2c146338492 0x1a9e1b3884c8cfb)))) (q (q (q (w 0x4d609a80e908b9 0x1ab6243817b1401 0x1ac62c589e902a1 0x1b762e38a990d4d) (w 0x8643db823d0d4d 0x46c36e8e211662 0x171c476834f082e 0x19c418d88ed151a)) (q (w 0xc6c476423d8b8e 0x18f411e89510002 0x9d40a182b0847b 0x16f231ec2cd07b6) (w 0x2e442de46a7845a 0xddc50946dd821a 0x178e2f18ac88dbf 0x24a370c3eb098d))) (q (q (w 0x8f44b847a98286 0x8c0ae81688f6f 0x5761aa88b28047 0x24a2dac1470b69) (w 0x572165c2d30596 0xb320aec5c70f6e 0xf6c6b3427384e6 0x25d23dbc1ab0822)) (q (w 0x5760ae88d1146a 0x23b44b8823d1b7d 0xd020aec5c702ba 0x14ac0468265110e) (w 0x18f422a81ab0822 0x8f607d8dee811b 0x171e1f885d303a5 0xb2639282c90cd1))))) (q (q (q (q (w 0x252a3f3c9df12ad 0x15f438547e986ae 0x1644a5470b8bfa 0x2084124832511ca) (w 0x11e459b47eb8652 0x24d42f88939127a 0x112c22484ef09c6 0x1fbe2fa8923089a)) (q (w 0x1e746038df902b9 0xee41fd47f98e66 0x176c49e844b0892 0x27ec42247fd8fd2) (w 0x1fe43fe893506be 0x17d4491893f0fde 0x21a43f4844f006e 0x1fbe19388e50fd6))) (q (q (w 0x23943f78361128d 0x13c40ae47ef864e 0x1a94382850689e3 0x4342b0875f05f2) (w 0x21a401b89391646 0x208406c82dd0fd6 0x2c4449e47f98fde 0x5743af8c390df6)) (q (w 0x1a2449c87f9097e 0xdc392893501b2 0x21a43f4844d0896 0x12fe3f788210fd6) (w 0x13143ad87350805 0x112c2248037021a 0x12fc4918053089a 0x1fbc41087eb10d2)))) (q (q (q (w 0x2a0c6ce89468ff3 0x34425988450766 0x1bec3bf8b11018a 0x1fbc41087390e62) (w 0x24f40fb893f0906 0x1fe449c84d50bb6 0x1ff63f588690fd2 0x18c422836d128d)) (q (w 0xffc0ae83b308d2 0x176c49f87fd1772 0x112c22484d50906 0x12fc49180530fd2) (w 0x1fbc41087eb10d2 0x24fa031c7f91272 0x9e40ae844b1772 0x18c49a8d29127a))) (q (q (w 0x21a43f788211246 0xffe3f487eb097e 0xbc014860d05ed 0x1aa42d2876d1116) (w 0x7940f78845031a 0x1a9417c8ad715a6 0x5741ff87390df6 0x24f41f885d304f2)) (q (w 0x18c49a80d91a52 0x1fa416e84bf1246 0x1fac43487ef1042 0x24fc57b893c8053) (w 0x112420140638ba6 0x1b5449f42798896 0x21a42268d2d02ba 0x24d439289230fd6)))))) (q (q (q (q (q (w 0x208401488e50002 0x1bb403187e90fde 0x248c02982790e72 0x239400089350e4a) (w 0x21a43f788210052 0x250c014c7e90fd6 0x9e61f585bc80c7 0x114a17bc4830dc1)) (q (w 0xffe00980110012 0x572201c60b0e39 0x6ec0ae446989ca 0x12fe273815c8377) (w 0x57226dc4db02b9 0x13a40ae44e589ea 0x13a62a1815c89cf 0x5720dcc1b902b9))) (q (q (w 0x14f40ae41b5836a 0x11ae235815c89eb 0x57229ec53f02b9 0x14e40ae453f8a82) (w 0x11be237815c8a73 0x572236c46d02b9 0x13640ae45418ada 0x1346268815c89b3)) (q (w 0x572296c52d02b9 0x14c40ae452f8a5e 0x6b60d6815c8a63 0x5720dfc1bf02b9) (w 0x15bc0ae45438af2 0x15be2b9815c8adb 0x5722b9c57502b9 0x1574238415d8aee)))) (q (q (q (w 0x13e62ae84f888e3 0x153227ec55d09f9 0x15742a7454d8aba 0x15462ae85508a9f) (w 0x23ca0e2c55d0389 0x18c28945038a06 0x15762fe85c48a27 0x2c3a22cc66308b1)) (q (w 0x198c21445758cc6 0x14f429783fe8853 0x320449f43ff8cf6 0x1dd43c886790be6) (w 0x113422485110aca 0x12ca1ffc3ff0cf6 0x20822bbc483023a 0x22aa2bcc8e50002))) (q (q (w 0xaac71f45c58636 0x15bc27a88448fd3 0x2fa3f5c18d032e 0x15b205fc44f0892) (w 0x369a2b6c56f015a 0x112438547ef87d6 0xffc4a3844f0896 0x17341f88a948893)) (q (w 0x87c0798d26889f 0x117420a840f042a 0x11a409a83cb0bf2 0x1fac05f894a826b) (w 0xc8447288210582 0x12fc18f831b10d2 0x250c49f80631156 0x2fe2e6813480c7))))) (q (q (q (q (w 0x363a09ac4831755 0x53c0e0809304d2 0xba407980f902fe 0x12c42b6850f001e) (w 0x1214296856f08e6 0x250c01485c4829f 0xe0c29a85768383 0x23941b3884501f2)) (q (w 0x1ec3328a050382 0x107420d808100fe 0x22ac1ff8947083e 0x1ee4a184eb0052) (w 0x1fe4a184eb05ed 0x114a040c449127d 0x3ec0748301141a 0x22ac1e585df006a))) (q (q (w 0x70624189430052 0x1fc0e080811279 0x1a7c624407f80f6 0xc6c47281a1021a) (w 0xa4455844d0896 0x1fc49c80631286 0xc84410406380f6 0x250c01488ab00c6)) (q (w 0x23941608cb680c7 0x21a4029831b127e 0x22ac1908821063e 0x18c49189430052) (w 0xc6c190857880c7 0xa44558063126a 0x6fc0ae40299286 0x4441406388de)))) (q (q (q (w 0x58433d407b9026 0x24a040c83100ff 0xd3c40b416184c6 0x3943d980390383) (w 0x204076800101ea 0x39407a80010f66 0x1eba040c0ed00f6 0x9a607280f500fe)) (q (w 0xbde040831f11e9 0x58604780ab02c1 0x4c2228afb02d6 0x81c584808f02a6) (w 0x23d21ffc5890072 0x4a207c3d908a2 0x23bc63b83ff0876 0x23cc13488f70bfa))) (q (q (w 0x39407a87af040e 0x380c14443ff8be6 0x31da0b2c1650a12 0x103e3d78491081e) (w 0x23bc6db867f11ed 0xffc2128165081e 0x1ebc17482070be6 0xa221ffc0e501ea)) (q (w 0x5860b1828b02c2 0x2c5220dc50d0cbd 0x2c3437f86d11366 0x2304170847906ee) (w 0x24c1218948883b 0x5ac038841d0316 0x5942c581610836 0xb84086861308b2))))))) (q (q (q (q (q (q (w 0x20640aa80c5022a 0x2184174820701da 0x19bc23c84b9084a 0x2304477826911ee) (w 0x39407a87af0072 0x24c131829a822b 0x5960b181ad0372 0xb8408686d10625)) (q (w 0x9f40f1822d15fe 0x14c40b2841b02d6 0x103c47b866f0c52 0x11e408a85891b56) (w 0x20640aa80c50972 0x2304174820701da 0x39407a87af0072 0x45621283ff10c2))) (q (q (w 0x3d43d782e918f9 0x57a0b2c8eb01ca 0x162c25e850f0c26 0x1ebc10381650b12) (w 0x122421280e501ea 0x14c433d88eb0a62 0x16242ef85a482bf 0x124c1dd88ef11c6)) (q (w 0x2b2c5f686af0d1a 0x1bfc3628781187e 0x19d46b883b30f82 0x18a4323847d1952) (w 0x19bc28e88f511e6 0x3140af807f11ee 0x237c07688190fc6 0xe446082070392)))) (q (q (q (w 0x218407280f50f5e 0x456014811507fe 0xa0c12c819516fd 0x6b40dc809304c6) (w 0x39407a87af040e 0x137c5a4415f82c6 0x11e447187c511d6 0x2c47a867508ee)) (q (w 0x23bc337851d0c52 0x58464e850111ee 0xe446080c511e6 0x3b440c815f031a) (w 0x39407a87af040e 0x239a0afc11507fe 0x54c0b541618a7e 0x336c47c4163811e))) (q (q (w 0x1af435c87050f16 0x596170857d0f9a 0x62e00984390ae5 0x4c584807502c5) (w 0x4540b0818b0072 0x39407a87af02be 0x23bc249868c82bf 0x2fb412587810d5e)) (q (w 0xecc3e08c3f1596 0x191c23e86ff0d8a 0x18a46b88ca90cea 0x19bc479815f0a3a) (w 0xffc08a807f11ee 0x3b440c87e3018a 0x230410381c911be 0x39407a87af0072))))) (q (q (q (q (w 0x20417b802910c2 0x46203fc0ed00f6 0x36cc4ac408180e2 0x57e0148a9c822b) (w 0x1a5a0b0c0291545 0xa439e41638052 0x6560148bae8317 0x1a6a0d6c0290d5d)) (q (w 0xa421041c98052 0x92e014873a8487 0x17fa12cc0290d29 0xa45be42638052) (w 0x9f601486d884d3 0x32b20d3c029034d 0xa435b429b8052 0xffe0148d1085ef))) (q (q (w 0x11fa207c0290e21 0xa41d3441d8052 0x107e014851a874f 0x265a210c0291809) (w 0xa416344458052 0x64e0148192858f 0x1ad21d4c0290751 0xa466f44498052)) (q (w 0x63e014818e8897 0x26ba226c0290ae9 0xa418244538052 0x1176014849a860b) (w 0x6a214c0290851 0xa4021401b8052 0x11fe01485aa8087 0x179a04cc0290131)))) (q (q (q (w 0x14f447340298052 0x17d40de87d88937 0x20f403c867a837b 0x25e04b81a68a37) (w 0x19e430683691105 0x15de45185758a36 0x12042aa869102c5 0x347c26184c50096)) (q (w 0xf8c22f87370eba 0xbfe17f88e88097 0x15ca240c4bf0cd1 0x3cc52e44c388ae) (w 0xf0c393818a898b 0x364c483816c8787 0x16ae5ee8bb88af3 0x7bc15d85c597d6))) (q (q (w 0x17fe2b08a4c8bcf 0xfb2011c14b0045 0x41a34ac4f109b6 0x208c0cc88cb1856) (w 0x41c5e6894e820f 0xd7c6cb41078bbe 0x106234bc8e91186 0x256a20cc4f70b9e)) (q (w 0xb14492469b8cf2 0xdc50882ac858b 0x136c16246af85ba 0x7fc34242c589e2) (w 0x256c3cb87f28d6b 0x4046288b688d6f 0x1e94424871f028e 0xb04020863906ce)))))) (q (q (q (q (q (w 0x9ec1cb404192ae 0x256c35b869b0cf6 0x86c10387ab0082 0xddc340861b0432) (w 0xc7c436868503fe 0x1064ac831b11d2 0x17cc2978d1517bd 0x256c35b869b0cf6)) (q (w 0x1a141bb86810c36 0x23a416083211046 0x256418f886d0636 0x212418d88e906ce) (w 0xb9c0208303027a 0x19ea020c95712b2 0x1044ae41018a5e 0x4f61f58b568083))) (q (q (w 0x1a0234dc4250c25 0xc6c4ac46b79c7e 0x233418d8ca08d73 0x23a235ec9590082) (w 0x23344ac831b069a 0x256c6bb88490082 0x27542d340418d7a 0x1bba35ec3f10dde)) (q (w 0x35344ad46d98436 0x1c2e020888f06b2 0x19ea388c45702b9 0x21241b2895b1576) (w 0xb9c020888f0216 0x42c38588cc8217 0x42c35c88e88217 0x1c2e1de841e8217)))) (q (q (q (w 0x1b9c1868c5d07fd 0x1c5438c89c51392 0x2f7c04a865305c6 0x8dc1bb81ff138e) (w 0xffe17382e50342 0x223c480834b119a 0x257402087e712ae 0x1ae4474831f10da)) (q (w 0xd2e4ac83211046 0x1b8c4e289f905b1 0x9bc1858dc9129e 0xd2c1628ad5124a) (w 0x257402087e7046e 0x1ae4085831f10da 0xb164ac83211046 0xb6634a84f10fa9))) (q (q (w 0x189c4fc871b17bd 0x1043f3892508be 0x174c190882312ba 0xc7c16285db05b2) (w 0x1ae4474810b12b2 0x376c38a434b92ae 0x1f9c1f089f917be 0xc84411895d0082)) (q (w 0x23a418f85db05b2 0xd2c344894f0d72 0x189e4ac82c50216 0x8b44fc8e2317bd) (w 0x253c08686270b7a 0x176c16c834b0d12 0x208c16283f10ba6 0x1f9c4ae831f0642))))) (q (q (q (q (w 0x1044ac86b911d2 0x48c20742c58216 0x131e26d84c68697 0x1de2313cb571c55) (w 0x264a35cc0eb01c2 0xc5c47c47198cf6 0x1c6e18e88330002 0x25da393c4ff1325)) (q (w 0x257407c885909fe 0xd94393473b8e36 0x1c6c4ae8cc1113e 0x1cf61a789928e4f) (w 0x1cec39388dd09fe 0x13fe47c871b12ba 0x15e238cc34f0e31 0x84c5368487028e))) (q (q (w 0x216407c89d91982 0x264c38d895d0e82 0x13fc38c88dd0cf6 0x157a109c31711f2) (w 0xc6c45f404d809a 0x2caa2afc1f709ff 0x23e427f8579806e 0xdf6084830d06fa)) (q (w 0x16fe2e983f10b7d 0x115423a84870ef1 0x20ca23ac4bf1532 0x1c6e0d087198642) (w 0x65c42c84f508e9 0x1c6c190883303b2 0x7e45f34197831a 0x34cc014896888eb)))) (q (q (q (w 0x304449983271066 0x25fc40581f701b6 0x14bc28885f3144a 0x2c6442c87970c6a) (w 0x13fc4c9867b0cf2 0x13fe192887c81b7 0x13fc2d980db12b9 0x360c45f40db9326)) (q (w 0x25fc4c6831b0576 0x1c6e27f81a30e4a 0x25a40148bf712fd 0x293437c86a316b2) (w 0xc6c45f80d903de 0x1c6c4ae83f31016 0x17cc28880db113e 0x264c27f86790cf6))) (q (q (w 0x15742e1869c8053 0x147406c81f70bfa 0x193c4fa868e81b7 0x170e28e80d90d3a) (w 0x57c22d862105ed 0x6c283812312d2 0xdc48f880b04fa 0x7a41f9824901b2)) (q (w 0x364325868f03ea 0x9a41f2823485ef 0x1d34042872d0322 0xecc34c84df1692) (w 0x11f44b487c10f8a 0x32ec33a8ca908ee 0x7d417a82f70c52 0x2fb42e181e503d2)))))))) (q (q (q (q (q (q (w 0x35c437f878b0d8a 0x36401b891f1016 0xdb442c80390a3a 0xdac44f835511ba) (w 0xfcc45f80db12fe 0x1cc5098778846b 0x1d4a134c0390516 0x14fc499844902f2)) (q (w 0x247c405863508ca 0x2c844ae86a90a22 0xbd60018cee82f3 0xbd40bc86b91065) (w 0x1aa416e82370dd2 0x180c2fb88bf12fe 0x264406281c30bfa 0x263458c81671326))) (q (q (w 0x21f413a81ab0286 0x18f416683db0232 0xabc13982d505a2 0x1de20bcc0390be6) (w 0xfe01c8147007e 0xb36139852b073d 0xfe0a5803f0c69 0x24cc56c861f12fd)) (q (w 0x132426784df0eb2 0x1a8c6e389690a22 0x293437986f9138a 0x38405e80b71066) (w 0x70c01688bf0ef2 0xa1c0b38339018a 0xddc08c899100e2 0xe40f28273059a)))) (q (q (q (w 0xfc1148b2112ba 0x24cc3cd8b4a816f 0x25fc0bc84651ae2 0x1444212853f01b6) (w 0xb4443e898d055e 0x5e6651811904d2 0x14c400180db12fd 0x20cc0bc863519de)) (q (w 0x70c4c888bf0d72 0x21f44c68167018a 0x9a41a282d104ea 0xe405b8ca30232) (w 0x2c844ae8b191326 0x3722001c03f0452 0x24cc084819502c2 0x8d40fa850704fa))) (q (q (w 0xb7401b891f1016 0x17bc27f88bf0b86 0x1bfc36286e50ee2 0x20cc4c8898d1ae2) (w 0xcd406281c30d72 0x2c644c985110072 0x14c42f98b2112ba 0x2de00184410c6a)) (q (w 0x2dc211808102cd 0xc22086350a12 0x2572001c03f0452 0x21f44c9808d01b6) (w 0x18444c688bf12fe 0x18d410c821d041e 0x52c1c287b70ef2 0x10440ad8833028e))))) (q (q (q (q (w 0x6cc11481bb0a56 0xc31e80391ac2 0x10e40588092807f 0x2464012828b04ca) (w 0x51c0a18779005a 0xb601c807502d6 0x1c403983df0c29 0xb431a814b0562)) (q (w 0xc31e803f02b2 0xb639f841e8007 0x164c54283bf08a5 0xe4c63186750c96) (w 0x57c3958044807f 0x116086810902c6 0x2060fa80d51499 0x77c46e800310b1))) (q (q (w 0xe338835506da 0x7cc5338ae90db5 0x1c7c5928bde811b 0x14c16080b78f4a) (w 0x56612c87688233 0x25e09380970251 0x178a0adc3f10b45 0x33b40b14179842e)) (q (w 0x70e273856e82c7 0x77e2c5823f04f1 0x85e24383cd075d 0xe3c1c881b11369) (w 0x8a60708a1303fe 0xeba11ac7e90d09 0x13444f04259890e 0x14d42a3894084d3)))) (q (q (q (w 0x15442b8427390a6 0x155a13ac3b1062a 0x9e62188c410496 0x172a143c5c10d01) (w 0xd4420b42b187da 0x1a8c4dd86ce859b 0x1f9216ac6f90dee 0x18cc44f42f589e2)) (q (w 0xca4441881305ef 0x226a19cc89b064a 0xc8448743458652 0xe16277866886a3) (w 0xd4444d43df9136 0x220a1a8c6711026 0x204c44d8351064e 0x108e193889a86a3))) (q (q (w 0x167444685331551 0x66c4fc89c6884b 0x109433b8549106e 0x226c44f88e10bb6) (w 0x1514446443185ba 0x10c46a5867718b2 0x319c190887f145a 0xd4444e84231106)) (q (w 0x226c277834510b6 0x2ae21a2c81307be 0x22621a8c533090a 0x243c4414345868a) (w 0x226c40983270642 0x108e274867a87bf 0x2bb2218c9e71b05 0x1e5c52344398336)))))) (q (q (q (q (w 0x1d8c2f844538cf6 0x226c1ef889f1a9a 0x20da1a2c3451026 0x220c1ef835f08a6) (w 0x226c190887f068a 0x120c26343459026 0x114e67a889087bf 0x176c444826f07be)) (q (w 0xbdc42d88950346 0x46c03d888f097e 0x119644d8883068a 0x1ec267ca2d111d) (w 0x2222273c3450236 0xecc3928d9d1a3a 0x3e40f284b7165a 0xd9c41b89d909ea))) (q (q (w 0x223c25f834f082e 0x319c44d811b00f6 0x220c1a282f710b6 0x139c44e84650bfa) (w 0x22642738883121e 0x176c25f87d888cb 0x92425c83f319ea 0x21fc694888e89cf)) (q (w 0xd1444d831b0b06 0x141e4488465112a 0x150a295c6691135 0x13d46a98135086a) (w 0x4d643f8b7b0376 0x12dc66b80a302dd 0x20dc0dd84f50a86 0x43429380c501a2)))) (q (q (q (w 0x34a444781351122 0x14c1f9887f112a 0x9bc4f0413590b6 0x139c44883f30ba6) (w 0x216c18d852b026a 0x226c1a28465064a 0x3645ec86fc886b 0x224421a8549911e)) (q (w 0x174c273826f046e 0xd141f98053026a 0xb7401b832510b6 0x14ac232831b10fe) (w 0x32f43be41359136 0x22542be8d7d113e 0x4d444485df0b9e 0xc9442d88990a56))) (q (w 0x119418d887f05ba 0x139c6cf41359136 0x12fc4488889111e 0x21fc09a84db09e2) (w 0xd14192831b10b6 0x9ac89b08ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,139650929762357),(3,1121512868401143957),(4,14631403653),(5,4612194980717128228937),(6,729663412841750553),(8,14631403667),(9,14631403683),(10,89070240825456),(13,12581071318170296590342),(14,1148556447806980121),(17,8117553783566880710804),(19,64381277328689901643726876),(20,9372067496265539092505),(21,116561655931021),(22,46524947409624087877944253865619685380),(26,9187437930890198024340),(27,974901),(28,102815948365981),(29,1612353544697692167),(31,4237626170582691997731959762066670667411111942),(32,116560380665940),(33,8782464117575845374360839639957508),(34,3991994020929439167933892302186721367629545476),(36,138555108630573),(37,321026691471165795757430551742639771259846994690179078),(38,10920981420936486133777),(40,139103053258885),(42,8707894651363544899717),(43,9335119975916029411356),(44,140192094945305),(46,1031441425207042221),(47,139102516576308),(49,972888033383817312),(50,69218862436267560658968708),(51,8375812721243422630089),(52,900803498022609028),(53,900812294652502148),(54,77076142303920562069733509),(55,34564086254850300066267488124841107589),(60,1139532214645792832),(61,864785696656367660),(62,16711630906),(63,7084364962158684577836),(64,1387137825039917061),(65,102266461053090),(66,1121522214451314790),(67,1612349146651205673),(68,119860458881048),(69,75263971176721964908953702),(70,37782732347140043436269593),(71,105564995911839),(72,8117409654083744333971),(73,11678236816),(75,46524927122264234894378948426043916294),(76,421999318507146011408559947161235359842308),(77,623988277804180849720545509429),(78,35666890738840109945397256),(79,102265051390017),(83,591769494917767521491613196324),(84,1396168115448356895),(90,13577952118284126593072),(91,913629067842029222539531853832),(92,959372284820365376),(95,8449568162992670687328),(96,117661972979867),(99,12483272827),(102,1117023015085490220),(103,8080633273820288024716),(109,309519165702428380784952156185),(110,973123632967559884220785664006),(120,815249400700018821),(126,1067479020399337619),(128,16980336736),(131,5050887031927743355022222180130845),(133,125358554128468),(135,12618969115633971109919),(136,117657945694232),(137,869291495307534482),(138,1117009266021408789),(139,117658348617879),(140,913633904726011904959069814809),(142,119861063262405),(145,1261042532360593428),(151,10805764245),(154,94566389383212),(155,36875853451942888619786265),(158,8154447287659701805158),(159,94906986324346615494041650),(160,138551351525548),(166,986391133604241540),(167,9408825884671816933472),(168,981887535050760355),(172,1580821749363736642),(173,1062977070777532518),(174,118761215754336),(175,19948973277232295430979588),(176,34154478955102280763031558),(177,1338770269389334223521617679613958),(178,475405851123568459581896482857),(185,871615572245220233130392420382),(188,1031448572972048517),(189,1031440325292630162),(193,3800308529852076859428),(194,10920927381589718278152),(195,15385147566807594008612),(197,1783483732595408962),(199,14462540113055049785350),(201,15089873537195483340806),(202,19948788832309556472315908),(203,9372067485269080154145),(206,71333486338787744800817309),(209,136904567333065),(210,3800322045598761295904),(211,237703832053155936910962720774),(214,1765436344710070278),(215,13134644792563807830084),(218,88521223381088),(220,88521223315552),(221,106113677893728),(222,9187509989581532635238),(223,106113677795424),(224,837753101963763736),(225,990909026748538976),(226,7084274890716094791777),(227,9187446933139301253222),(228,1841997538375368710),(229,16980574292),(231,8412580083309285474341),(232,2474746155116483213256017660117027),(233,8560307172579944472678),(234,9187437920987948580928),(235,886454532808438869036070412324),(236,139652205051969),(237,11476992167),(239,8560257634633377931366),(240,959369537115160723),(243,140200686117008),(248,10920688689159931633669),(254,11363649259700249575429),(255,140200551866512),(256,2028404384168011847711556643110916),(257,10330613578275664142361),(265,17047134377),(267,959382732597141666),(272,8707894651364685750405),(273,6004068663643959567901621242634265),(274,1026915284316102803),(275,1117020814115668071),(276,9408681745840482754707),(277,3383639),(280,8707894651365021622436),(282,17114718311),(286,959369537115234437),(287,92919941062758),(288,96218610196582),(289,1837526928123854914),(290,95668787273890),(291,95668787273831),(293,1769972933713297474),(295,10920981427534025793574),(299,10920981453922304860198),(300,117112149655684),(301,5111694635776075894001662027694213),(304,995412628523155520),(305,973128469445673671771711619108),(308,118211795796064),(309,5792962269311220727948),(311,13423403111),(313,121510329974812),(314,623987069653133492836201693281),(315,7859177766045600620608),(316,6896281737547621379736501791997972),(318,6287839150930852826277568493780996),(319,1396180758221234195),(323,140203370537062),(333,1783460091014545414),(335,95668317429913),(336,125357748953229),(338,16040419431),(339,8338788606713825362083),(340,76468284715779237496660009),(342,10920927384338228887560),(344,8781668110262699606118),(345,13577952195251014336560),(347,1441214007527989280),(354,14228562004),(355,158471136067117589551607054342),(356,1121523864859893862),(357,97318390276254),(358,12482682925),(359,1135012669414613016),(362,11400574281843300925460),(363,1026915284315185189),(364,75264081857194103747166304),(367,11363649242107258019859),(370,1148522371134931047),(376,139102852169908),(378,136902687375456),(379,774712049002709017),(383,139101106503744),(386,3969995450128699563485726152974098370364751876),(388,959366238378934421),(389,463918595274227737),(390,170428463366166),(394,112710814679172),(401,11342651456),(411,13134644785966536564804),(412,11544109100),(418,11543085080),(421,5679233164390217935802705354293254),(424,9335079442423094091976),(427,2089063),(442,1396172513494769686),(446,11438125376897022156825),(449,1121517267924459668),(450,136904768659609),(451,995412627718119476),(457,1711436585059000412),(459,995415926722871428),(464,11438129874453697732630),(467,93694813458895715388489732),(468,30529029805961730265759748),(469,108312768168068),(470,109412279795844),(471,116009349562500),(472,120407396073604),(480,3726656680787848871941),(481,262470492258837264976979705860),(482,99517815881786),(492,954875284611965060),(493,106114751766686),(494,9335083936124767674470),(495,1121514519011049568),(498,179226167279687),(499,179227241021511),(500,179227241136199),(501,118210990497894),(502,14362935495),(503,14362927207),(504,15369789542),(506,990912328638914717),(507,4612122915425703141401),(508,97867407704196),(510,4340911053476388766155747727974420),(511,347119088635154648984420889447330971197465),(513,1139536613565079654),(517,1049456924771819670),(518,118780098020886115820675078),(519,19345137664821423367127046),(520,106114550341789),(521,125359560605799),(523,1523770),(524,75263307021876616808693862),(525,124259512238235),(526,32039744327097051387052036),(527,19948788832312304915841028),(528,15053020599040051159106),(529,16979828832),(530,5132036483730872461741496353521708),(531,8117526748223207784580),(532,59489240613398293235165277420060327945),(535,8377170021392622137647634810552358),(536,9334516427587546644521),(537,1031427131153162388),(540,106389641527147772022104093),(543,10330901800952281636884),(546,262473817026188621641226010630),(547,1896074823529676836),(548,3791270979592536053018000194117692018309406726),(549,65304613132084923109185258211422289924),(550,767553956632040315534732034052),(551,1062975420436652134),(552,9187541524126987747474),(553,64683877493254913679237145),(554,8117526754271327133829),(556,36876037982434019693109270),(557,8449577170191053504614),(558,51509978324424639326387677559229906948),(560,3578997151557035933713),(562,105564659777580),(563,12101501001654193037329),(564,119311307448416),(565,114912724066400),(566,114912723607648),(567,114912455172192),(568,114912656949345),(569,8117540287063797440674),(570,10920927377740957687813),(575,2089338278756387937152903298621446),(576,136904768659552),(583,436896998315237401),(585,107599010140682712871411717),(586,15385039471619370197028),(587,12544200348022356516869),(589,9335047916674335113280),(590,9298154421375527026716),(591,1612428861244219433),(593,9187509990133234810982),(595,15385120547958608470057),(606,125359560679527),(607,136903762026592),(609,120957017260113),(610,959366238043398297),(611,1121514518809722976),(615,1139505270167863340),(616,119311441764448),(617,7933059333877948137574),(619,66497819962824023946248340),(620,119311441666144),(621,136903762042976),(622,9297888682611179692156),(624,10330613570575056158737),(626,136903761535072),(627,75264081312189822982758425),(628,139103053258848),(632,136903761928288),(633,10920981424235222450184),(634,121510330343520),(636,8006850814871858249825),(638,9150562459340244189281),(639,139654688415784),(640,8744788135112649056320),(641,616563357651603215788301664320),(642,1589788262325731336),(643,564560506088316683702361227305),(649,8458014897930269614547881758629894),(650,1711436585126076507),(651,1531292598890307652),(652,108312969625746),(653,139101106339868),(659,30527332484802529967898632),(662,121510733455456),(663,139103053766752),(664,121510732996704),(668,121510330736736),(669,139103053717616),(670,139103053652064),(671,121509793472608),(672,121510599204960),(673,990910679237263456),(676,2408773159505417537653268519732765128831213576),(677,1139532212296941592),(678,9298154428528259072097),(679,8154442781860312612961),(680,9298154428527721807969),(684,13134568224770857803817),(685,1576312102422495262),(686,15790975939177983213604),(687,9372067491861317885989),(688,11400524734550818103316),(691,131407277744230),(694,120960775757920),(695,120960775880800),(697,120960239009888),(698,1139536612691542069),(699,1139536612692492352),(700,170427859386390),(705,136903627808966),(707,128108339978342),(709,15235047526),(710,1071984269831225446),(712,959366236768223379),(717,9335119974268372779052),(725,89766911507436175307907097),(726,1396220895764561942),(727,16980574236),(728,32644797613785568709779478),(729,17047724245),(730,7859155236502054797459),(731,279803768724151307705702940697),(733,940937193163751233120312664084),(734,1044959371652808806),(735,1121527164468248678),(736,131407277514854),(738,279803768023161510011229995033),(739,9187509981884951339110),(740,1071984267951915110),(741,1071980969417031782),(742,128108474212454),(743,136904835670118),(744,128106594902118),(745,136904835899494),(746,136904835407974),(747,128108473950310),(748,140203772993638),(749,136904567357542),(750,8412737719193124094055),(755,279803768023161512760277540889),(756,1031442525658071142),(758,111230583752983565050585129),(759,106390084321065884673318929),(760,9335174023512558084198),(762,136902687793254),(764,1031441426146426982),(767,29319661241958690749358100),(771,7859128216003466666008),(779,1148520721262895167),(782,16980336853),(783,125908175700070),(785,115460667629670),(786,16980410413),(787,986407080079966360),(788,37783433354953238615048212),(789,267425576998862690459324809241),(790,107598567364772951415431209),(791,140197934325906),(793,140199074471961),(804,12581188418360295628832),(810,12544222866019017007129),(811,69218235075823471862808709),(830,1121514519011065959),(836,136903627710566),(837,59156649995001017620999704524785786916),(838,14499438098204019703812),(840,14647012050793696116740),(841,14794586003383372529668),(842,136903761911904),(843,116561118134325),(844,15089733908562725355524),(845,138554371768539),(847,13023932792477858709526),(848,3481897),(849,3514709),(850,3547417),(851,1044959371652284455),(852,1121526064956604518),(853,1116992224263086229),(854,8560320693827207323829),(855,3726481016212118749192),(856,7859155246398733312102),(857,14631403698),(858,17114292368),(859,17114185831),(861,15532708014095745040434),(862,8707894643664815759462),(863,3252501),(867,34155733455309677091069977),(869,3514649),(870,3449113),(872,6308067097520485106224008974770196),(873,970648358311206202707257393174),(874,279803768797938281252567457817),(875,302093036513265115335368261654),(876,8707894637618642919526),(877,10920936402532599889945),(878,6288121449621860498231775407259673),(879,102814874492991),(880,972895731106521190),(883,3449129),(884,16020112000496532172603412),(886,3547433),(887,1062975419631042662),(888,139654956744769),(890,114860497212369227316109332),(893,3547445),(894,35665156524189462820978696),(898,3547447),(899,3383611),(901,2048704130070959921577917788864528),(902,3350845),(903,65289853477488417613971589),(904,118757994004561),(905,900808995714924616),(908,139654688317464),(910,1062975419899781222),(911,3547457),(912,8560307172579944448102),(913,9187550514281664790630),(914,136903493492838),(917,3252551),(921,3449161),(922,3481929),(923,3514697),(926,139654888693819),(927,1261061224058265608),(929,10920981455023158665252),(930,99136086636484344456749124),(931,102762421292397422382063641),(933,1062977070777794662),(934,3449173),(936,102767254987908162347769876),(938,1139531116543770772),(942,3514711),(944,1031441426414936227),(945,17114341479),(946,7084364974254185283648),(949,756693807639068712),(950,75264081834669508272357478),(951,968389382095683686),(955,3514721),(956,139648849559684),(959,3416421),(960,3449189),(961,3121509),(964,1616854396015837232),(966,3481959),(968,3481969),(969,56220954281838906400981132),(970,1026909785281298532),(971,2072781),(975,729668911339962396),(976,77077802695555673788579942),(979,15237560108916392214578),(980,842268798367260816),(981,954852191243370580),(982,810737003167514676),(983,864780198695960640),(984,136350314676356),(985,729666712316706840),(986,1134996176338190460),(988,1540282755446382617),(990,3416445),(991,139102516117532),(996,1031432078418583654),(1000,963875881360351296),(1001,76171514105143635567362132),(1002,75264081834669510554353766),(1004,75264081843683307013079142),(1006,1031432078150107238),(1007,1139547061073256666),(1008,119860458913820),(1010,136903694819430),(1012,16040583271),(1014,616563358574138617994792992870),(1015,968391031967522918),(1016,102265051390005),(1017,119860996178004),(1018,136903694557286),(1019,64683287197444554772152345),(1021,1139538264443166822),(1045,1135006073418686504),(1056,170428463489046),(1059,104466155479194),(1071,3813808564807869967316026606505688819296313366),(1073,139103053717532),(1074,8412471988114417819676),(1082,125358956970084),(1088,124258908332195),(1091,990909029164671124),(1094,119860459044908),(1107,1135028616427438108),(1110,119860459110452),(1115,1135028610454421532),(1122,837758600931737658),(1124,138551350435869),(1125,954846687443263509),(1132,12544348967910376710169),(1139,119860459208768),(1150,7859155233203050152083),(1153,17047724189),(1159,138550546104385),(1162,68916741670855888258506900),(1168,70126147164364328548991108),(1179,138553096503420),(1186,16644784332),(1194,729669461565677620),(1216,69218087537911223741988928),(1226,8449599696438547857609),(1228,1612350795918622767),(1230,12618104419007622332441),(1231,1540278906820018201),(1233,1022435876964696212),(1237,3416373),(1238,139104060350560),(1241,3416405),(1244,120410953269398),(1245,3481957),(1246,13134644792563942072356),(1247,6899798442230055862412),(1249,16980574304),(1250,3383607),(1252,3383655),(1259,13209264933140575862806),(1262,1391662868097171476),(1266,13208400242012121219113),(1267,2072685),(1269,10403119255),(1270,124259109585043),(1271,15237542090120171896870),(1272,1661896990164615260),(1276,2089023),(1277,16980287645),(1279,125908175700131),(1280,8560320693827207323812),(1281,138554371711148),(1287,2548009),(1292,12147957800),(1293,7859114700806403817619),(1295,136342931832856),(1296,11342651444),(1297,139103590645933),(1298,16980418733),(1302,16980287584),(1303,1531271707766587412),(1305,990912329042010260),(1306,17114341563),(1307,3023205),(1308,31133566511757491043901476),(1309,139648446734401),(1310,12482781213),(1311,118211594469399),(1316,170428463489062),(1317,111225344823623436009480237),(1318,169328347742228),(1319,3763523139640452431888),(1320,125908712857797),(1322,3023145),(1325,9335097462319832539309),(1326,99517413482644),(1330,102816283836479),(1332,8707705475438841536675),(1335,18777313047144870041012963846696148998),(1341,2072669),(1342,1139532216055365696),(1347,138551351525429),(1348,15385071002865149321257),(1355,104466155413667),(1356,959366238043398301),(1362,74960485181080713999614100),(1363,815249400700051589),(1365,118761685827731),(1366,120411020517574),(1367,1117018613817319570),(1368,8560320698775009304709),(1369,124259244089522),(1371,1333122117302255624),(1375,1396172513494843433),(1377,12101573072442572193800),(1379,139104865722581),(1380,8560320698774203957381),(1381,1396180759630700585),(1382,8707786537483153735837),(1383,12544168821175362166809),(1385,10330505466592283009044),(1386,136904567357641),(1388,12544240884268099248148),(1389,12544240881519320178708),(1390,1022438075987951764),(1394,13134568224771998818340),(1395,13134568225872584286281),(1398,12987016787981905764384),(1399,8560320691627646886052),(1402,84628386424220445135052825),(1404,1031423832416952468),(1407,117660630048832),(1408,198092471690864723261254696968),(1410,12986944727638283100185),(1413,9187509997279993208996),(1414,1396163717401821209),(1416,1387164214124421140),(1417,279807093454622676578401026073),(1418,12544348973407935283220),(1419,990910679572709445),(1421,279803768724151291762180300820),(1422,139652272201852),(1423,139654889734197),(1427,7969952814327443783828),(1430,3984960646211441074212),(1431,10920927384338698674184),(1432,102816485245076),(1437,1261021640901419016),(1438,1261055726097432584),(1439,8117346601489669456017),(1440,68916741670855888258367620),(1441,8117409653533988520083),(1442,1135023666812846133),(1443,124259512311955),(1445,13577312604388260913200),(1449,1396220894757929001),(1450,11438129874453697806377),(1452,1531274456680013844),(1453,1044961020785565733),(1454,124258908332179),(1455,1062977070777532485),(1458,1148524020402356384),(1461,995415926924337330),(1463,1396172513494868009),(1464,119861130395734),(1473,140203706032315),(1474,124258908168355),(1475,864793391425650741),(1479,169335864074260),(1481,76169337240737896247361660),(1482,71636418769958504596865160),(1484,8449410519962276364451),(1485,1067479020399337635),(1486,12101519022649973981192),(1487,136904835653801),(1489,139654688317504),(1492,11474406286437630132246),(1496,1139541005369638956),(1498,1396256078056275993),(1499,12752158772),(1500,99136086609449551411879961),(1501,9298280537558256238664),(1502,5903665253400882323589),(1505,1135033010379825176),(1507,102816485113893),(1508,140203370545351),(1509,2695449),(1510,136904768676041),(1514,9150427333206057779228),(1517,1481701871268823048),(1519,11806353092076257017881),(1520,30528955996465789566951449),(1521,1531274456545304595),(1522,138551351279669),(1525,10920801280799883427865),(1526,10330613552982870097937),(1528,1139541012483776675),(1530,139102986543277),(1531,136904567349449),(1535,139101979648157),(1536,70126147164367078200500387),(1540,1044961014946766885),(1542,12544222866021097381913),(1543,3023201),(1544,32644723786275776908001300),(1548,1657464858189070384),(1549,13134568224772871004201),(1550,279804977834523939713377796104),(1551,3800484181232996130836),(1553,153933305774087),(1554,9187527992980495990848),(1555,7221154383466571819022865914134564),(1556,138551351410741),(1559,13135027634266732011556),(1561,1531277205727518740),(1562,1603343596932341796),(1566,881516070392483148201413910548),(1567,1396180759630569497),(1569,71335183677961896250147016),(1570,139102852120628),(1571,954875284611965077),(1574,12101501001654058754056),(1577,15384998935372285378580),(1584,8117409651884117090444),(1585,1603340847750127651),(1587,864785694038827049),(1601,732920956631763835270667206681),(1603,14020088513050473832525),(1606,1396172513494917161),(1607,105565196886075),(1609,15385039467768126316549),(1610,118761685827763),(1611,27808430166968156451012616),(1613,10330325317109160247304),(1614,9335119974268373672000),(1615,99516809453715),(1619,614084756788930541569180901522),(1620,37783433354953238614933524),(1621,124259512262803),(1623,9187527986383426224180),(1624,136351590015108),(1631,104466155479210),(1632,842272647731814548),(1635,25692699239097478362071048),(1638,13134644785966536302633),(1640,2892057),(1641,1769950940862922756),(1642,136353602519124),(1644,508963389520060457),(1645,108210298985309547463589929),(1656,102266662002753),(1658,463918595274252313),(1659,7859258841836089974932),(1661,13577312605488040771629),(1662,990910679572963476),(1664,119860459159610),(1665,1121514519011147974),(1666,66498963701488990584733843),(1668,279807093454676733519435530269),(1669,22064667280065436634521622),(1671,10330613578271906013204),(1674,1445717610175758384),(1677,15975209156996300570649),(1679,12101528030949210136584),(1680,32644723813301223768604740),(1682,13577312605487772540976),(1684,3726625148993387438105),(1689,30528956005479586696863769),(1691,136900539482136),(1693,13134568225872584024105),(1694,107598567409817745459912740),(1698,1049464070926041191),(1699,1531362967366049812),(1700,16980484301),(1702,16980410540),(1703,84628386370166254490329113),(1705,990910679707459780),(1706,1116992225001382034),(1714,2924855),(1716,27808430157957108569636872),(1719,102763306790158905553362969),(1720,15385147566806989971476),(1721,10330613552982870114321),(1722,10920927384338698674214),(1723,139102449279060),(1724,1711436585126092892),(1725,114861087508179586625798212),(1726,107599010140683813456879657),(1727,1031423832416870548),(1729,3984960646211776675881),(1730,12544348973407935168532),(1732,8449599694786998206597),(1740,623990696393527666154492207129),(1741,107600891978832145730543714),(1742,13134644792563807584292),(1744,12483272757),(1746,16980336797),(1754,8117540287063193190533),(1758,76169853763090456987803772),(1760,139104865722525),(1761,139104865722396),(1763,1396163717401845785),(1764,10920801280799883444249),(1765,16980574421),(1766,1139547061073166509),(1767,106389641527145023242764319),(1769,810740296265924657),(1771,1116981778567078037),(1772,12618104419007823659033),(1776,121510330343571),(1777,121510330073116),(1780,195720318328899),(1785,62870636594534725597626501),(1790,9335119980317432447020),(1792,574473397570499607670585401508),(1794,8744788135111843749940),(1795,136354810798145),(1803,564567156804165026483667181716),(1804,1855500640340590612),(1805,68916741670850387210559620),(1811,1117009817724272789),(1812,990912328638857367),(1817,12483272769),(1819,9335047908976948912180),(1823,16040444007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a21ac01b0e8d 0xd143eb83f308fe 0x21fc0fb8135113a 0x1194192885b0636) (w 0xc2c283452b9136 0x163c295888904de 0xc9442d8237068a 0x1092283c89b08ca)) (q (w 0x22442a489ad0c16 0x2224137830b00a6 0xb7428388950bbe 0xc6c42d887f046e) (w 0x198c1a28669064a 0x119444d8135113a 0x22540808dfc884b 0x22741a2810d0b62))) (q (q (w 0x222426d8891026a 0x109425f888f09e2 0x227433c85f31136 0x34a42674425826a) (w 0x176c18d889510fe 0x222419c885b068a 0x4d444e842505ea 0x21fa09ac89b08ca)) (q (w 0x225469484cf8636 0x216c1a282f51112 0x223c23284250672 0x1f5444d8135097e) (w 0xbd409a8695097e 0x4d644d84250672 0x19e433d85371bf9 0x372414781628673)))) (q (q (q (w 0x1a845b78ab7009a 0x1b240848105138a 0x14c6a786fd0d86 0x174c44482371132) (w 0x226c44287d70bbe 0xd140688037026a 0x2ec45af410585ba 0x7d40af804d189a)) (q (w 0x372414781e503d2 0x8dc5b78ab70dfa 0x14c16e80370b1e 0xecc0e985a483d3) (w 0x117c561840507c2 0x1cd40f483f11132 0x1b0c36489c50d42 0x221444480531a9e))) (q (q (w 0x4141a280d1026a 0x6c5ac410590b6 0x2fdc28f889103d3 0x34408281a3020e) (w 0x20dc09a811b0fae 0x133c1a2889b0672 0x353444d83251136 0x147c0698c1c820b)) (q (w 0x1e5c299888c820f 0x46c03d888f0cf6 0x105a03dc105068a 0x1c94487834f07fe) (w 0x1ec44e88851112 0x4447889f026a 0xbdc42d82c11136 0x68405b4105868a))))) (q (q (q (q (w 0xd1417b885b026a 0xb0408280530bda 0xd1417b889f10b6 0x8dc04240b7826a) (w 0x101444a81e50766 0x1ccc5978beb04a6 0x226c3d2879d0dda 0xd14029813508be)) (q (w 0x105c5c1889e820b 0x186c05b888306aa 0x1ec44e81050c7e 0x1d2a082c13508be) (w 0xb240e941f58ba6 0x224416e86dc85ef 0x174c1f884d50592 0x226c01b83450bb6))) (q (q (w 0xffe11b85788673 0x135424184cb0206 0x9bc1a2889b08a6 0x176a19cc33907e6) (w 0x160c44883e30fda 0xd54561841707c2 0x227419c87010e6a 0x14c124813500f6)) (q (w 0x111219cc89b068a 0x318c2ac8c350a2a 0x26ac3bf87bd05be 0x65429344258bfa) (w 0x1cfc0cac41f0192 0x1cc41288405077a 0xb5c21286c50dca 0x227444287d7112a)))) (q (q (q (w 0x92409a845f00f6 0x11161a2887f00a6 0xe7c0d683770895 0x1b14569818d0322) (w 0xd1444287d70dfe 0x17dc224444b826a 0x112c4d98c531ae2 0x22143eb83bb076a)) (q (w 0x36415a82af006e 0x111419c888f0a3a 0x2dc44181050586 0x1ec44e813510fe) (w 0x36428e8d69068a 0xb0c2228339111e 0x1ec44e887f020a 0xd14029813508be))) (q (q (w 0x2dc441889b0636 0x414192885a820b 0x41605b88831136 0x8dc6be8d650af1) (w 0x22740d18725112a 0x216c082888900f6 0x226c18d887f064a 0x35ba19cc0b71106)) (q (w 0xce444783b58036 0x4d41a287d7021a 0x220c44d831b10fe 0x111603d889d016e) (w 0x1bec19c80810089 0x223c15a82c31392 0x36c596877d0f0e 0xb5c11b8d7d0bfa)))))) (q (q (q (q (q (w 0x22445fb8689112a 0x216c43f8037088a 0x41444483250636 0x22143eb80b71106) (w 0x227409a83451136 0x1bd203dc89900f6 0x1eec5268d851812 0x2de28e86f30e92)) (q (w 0x94416180c9083d 0x1bb402985c5149a 0x2ee439c86fb0102 0x4162e881de81b7) (w 0x94209ac217096d 0xc1200cc019003e 0x7e328847d066e 0x62e335866d0315))) (q (q (w 0x13220efc17b0605 0x162444042179c52 0xcde0dd856e85af 0xce624184d10961) (w 0xc4a1a2c5231609 0x13442644445883e 0x120c27e44498906 0x35da225c4b5096e)) (q (w 0x14bc24d445393f6 0x11f6431867a88cb 0x1ef45f18515007d 0xfe28e89b30efe) (w 0xb8c394840d0c51 0x267c5da83e70c9e 0x11e401f86ff0eae 0x1141d0449b8bfa)))) (q (q (q (w 0x266402684750c36 0x1bfc3c586e5010e 0x1162be82370cc6 0x186c2ec8789010d) (w 0xd02265c38f0d06 0x1a0445f44cf871e 0x22a43f288bf046a 0x2c1c388ae846b)) (q (w 0x13f429f88ac89fb 0x59c0b7814b1172 0xe4038829f12aa 0x243c1c781ff1072) (w 0x22d411a8cf106ce 0x228a27ec8bf0ce2 0x22b227ec4fd064e 0x1e5c33d85078a5e))) (q (q (w 0x1ddc21c88388a57 0x2d2c45687a30a6e 0x19ec288879713ce 0x22e445182350a56) (w 0x141e29e85068873 0x34dc4518dd30871 0x46c27e88bd064e 0x11d40af4439976e)) (q (w 0x22f2183c307009a 0x13f645e867b0a0e 0x133205ac1190169 0x22c4263848b0226) (w 0xfcc40a826f19ea 0x440a4113846a 0x141e26a84e3115e 0x228c319811b0655))))) (q (q (q (q (w 0xfc42e9858c8a57 0x1b8c4e28b548a93 0x228417082371b92 0x94a2abc52b1706) (w 0x152411683e10b56 0x14c45c85570b7e 0x155c30d8d248aaf 0x323445045579172)) (q (w 0x156634283770712 0x155c3cc89c50a56 0x16762e380848ae3 0x10141f083b30ae2) (w 0x155c3ce87331772 0x14c45c824908be 0x16f40628adc8aaf 0x43411683870252))) (q (q (w 0x1354458866704a6 0x1ddc37683451072 0x22bc5dc83e10f46 0x10141d988b50772) (w 0x22e422f879d0e66 0x14c2ab87a50d4a 0x17e02f88bc8ae3 0x10141dc88af0ae2)) (q (w 0x22e422f879d0e66 0x15c62ab88b500a6 0x22f22d5c5fd1695 0x22e422f85ab0566) (w 0x22ba159c557116a 0x101445883b909aa 0x1e742b887331a3e 0x14c2ab88b50566)))) (q (q (q (w 0x14aa159c8b908be 0xace159885d064a 0x12a2abc7630a55 0xc2c08682390476) (w 0xf8c39b84670cc2 0xc4417088a08097 0x19ea11cc3770712 0x22f441c8bff1c6e)) (q (w 0x41e03d800b020e 0x6740388b950c25 0x2d940f3838d00d6 0xe1c208839f08aa) (w 0x303c31b431193f6 0x20e402f85fd068a 0x176408388af0622 0xaec03d86810c36))) (q (q (w 0x155c192885d00a6 0x117c1f9811b0b1e 0xacc157852b1172 0xc46192859c80bf) (w 0x22c426a8af5115d 0x10141d9831107c6 0x16dc352873307c2 0xd14291877b0ee6)) (q (w 0x22f4029845f0332 0x217415d807b144a 0x22d429582b3064a 0x57a2b8c8b900be) (w 0x27244f289d70b0a 0x161611b8663138a 0x1e6436d8b5b0c6d 0xecc1dd85850dc6))))))) (q (q (q (q (q (q (w 0x1cbc32889ee8777 0x14741dd8405192e 0x8dc45884d5115e 0x117c4528cf50cc6) (w 0x1b21ddc85d00a6 0x11c4058806b004a 0xe340ce80710c1e 0x10441cf8b6503ce)) (q (w 0x46c30d83bb0bb2 0x22f415a82c307e6 0xaec333807b144a 0x17c45a832510ba) (w 0x20e415982af1172 0x96340852b0ae2 0x1f6c192849b10b9 0x17e29588b9114a))) (q (q (w 0x158c15a855510bd 0x1d7431b86390982 0x1c0438187910d96 0x22841708bb508f2) (w 0x21743d0861b146a 0x17c45e832513ce 0x22bc29588b9116a 0x17e6578665021a)) (q (w 0x20e4284841102d1 0x774247841b0cbe 0x17641e480070026 0x152418885bd0e42) (w 0x14ac02f832507e2 0x1e65788af1152 0x14ac02fc2390d09 0x1d7c3828665021a)))) (q (q (q (w 0x155c00383e1133e 0x137c45788b108f2 0x1e01288a909d6 0x1e1439b84c30809) (w 0x12642888525060a 0x1112012c3b908f2 0x6bc0bb84630ca6 0x26ec260812b080a)) (q (w 0x1d3c11586a50e6a 0x6ec01287490ea6 0x35c06580d31072 0x22943ed8053198e) (w 0xee4332810d08f2 0x434332805e804b 0x14ac00384db1162 0xc94273885c80db))) (q (q (w 0x32c29283a8833b 0x126428b81af01ae 0x11e44d9877f15b6 0x1bfc03642b38772) (w 0x67445a84fd0566 0x22bc29588b90fb6 0x22c427888a9097e 0x2172003c00709b6)) (q (w 0x8d42958cf5064a 0x1bfc012406d800e 0x963ed800b0566 0x117c33d8511192d) (w 0x14c01288bd09fa 0x22d41dc832510ba 0x22e423c806d0bb6 0x9600382350a56))))) (q (q (q (q (w 0xfcc45e83511889 0x217467a85db115e 0x14ac11a8025064a 0x63470b406d800e) (w 0x676094812b018a 0x18dc30d82390d05 0x1b0c36489c50f22 0xe1c0ce423988be)) (q (w 0x22d42fe83f30472 0x6642828344833b 0x117c0ce88390473 0x271402f419d80a6) (w 0x17e332810d0d86 0x4a609481570255 0x14c086883900be 0x17c27a833680bf))) (q (q (w 0x33d42ed806d033a 0xc94086866510ba 0x14ac45c8025115e 0x22b2012c007046a) (w 0x217408985c10c4e 0x1a0408d8669064a 0x574057856d086e 0x1a140f38007037e)) (q (w 0x17e29580251162 0x1b6029862d020d 0x8d433483f31791 0x2b3441c40af800e) (w 0xaec03d8e050d8e 0x1b6c12981e5055e 0x1562083c23700a6 0x22b408386e3138a)))) (q (q (q (w 0xc9442e88b90bb6 0x2bc2c188af0c4e 0x8d401288b100be 0x41e08d852b000e) (w 0x1014398877f00d9 0x22bc08388b50772 0x217402980af0b06 0x22c402f845f064a)) (q (w 0x14ac0038235004a 0xc9c40a40079172 0x13dc11a4025800e 0x176c21c405f9152) (w 0x2be19481bc80db 0x12643a787910bd9 0x22f4510885d14f6 0x2bc45a800b0772))) (q (q (w 0x139445888af08f2 0xd5c036850709de 0x17c01288a31172 0x156a003c007102a) (w 0x19d42b285f702b2 0x14743e18775190e 0x17e00f8498804b 0x26cc3bf8c93003d)) (q (w 0xee464b84050e62 0x324c02f401f80a6 0x17e1dc89b30efe 0x19d2036c007117d) (w 0x15403d41078a3a 0x44e26d866880ab 0x15a20abc3651145 0x1f820acc55502ea)))))) (q (q (q (q (q (w 0x12720bac93709d2 0x15420bac1750a7a 0x20620cec3150762 0xd6c47b41bd8642) (w 0xd3445b41bf907a 0x2dac03e81bf069e 0x104c09e81170312 0x1544285865f0b22)) (q (w 0x121c2598b410876 0x54209ec491033a 0x8f41848267072e 0x20420c4c2e71662) (w 0x110c144419d80b2 0x99c1cb85510882 0x8f40f084ab04ea 0x61c3cd41bf9662))) (q (q (w 0x2cb4392881f0b56 0x79e41682c10bfa 0x7cc20b818900f5 0x20a40f3834f03ca) (w 0x62641885111786 0x6260c4831f1021 0xb20f3c21100f5 0x198c217402d9ae6)) (q (w 0x105c2ee865e8423 0xb6c1708377046b 0x259c086831306ea 0x8dc4e286630b1e) (w 0xc5634085b2860b 0xec6c1835502c1 0xcde2fe86630afa 0xd46160831b11d5)))) (q (q (q (w 0x19a457384bf0215 0x1e741f98b4b1a8a 0x1b9437383e50efe 0x7ac34c83070e5a) (w 0x1c1a88b2d03f2 0x9fc2c78249066e 0xe944cc803b138a 0x27242be86630b72)) (q (w 0x43408485fd046e 0xb6c17082348217 0x27142c7810b157e 0x57c0fc8b2c846b) (w 0x7fc47580950582 0xb8417184170712 0x43411a8377157e 0x16e41d28999138a))) (q (q (w 0x15f433182371392 0x186c4e283a10bfa 0x49211ac9c9010e 0x23e436580c5031e) (w 0x157c3758b3119a6 0x2cb412981e503f2 0x1b4170841702c2 0x10a42bc831306ea)) (q (w 0x8d44b4837d021a 0xe944cc803b138a 0x198c11b89c90b72 0xb1201dc5fd0afa) (w 0xc5447581258002 0xb7420b80070712 0x27143418cdb05c2 0x21c30d89690afa))))) (q (q (q (q (w 0x54412c41619392 0x44a7823d090a 0x105c003831b11d6 0x63e32e82e105ba) (w 0x1ec0c7810b061d 0x5844b3803b19b2 0x198c08689c512d2 0x188431c403b846e)) (q (w 0x17f4631815f056a 0x42e11b8475009a 0x48418d82b711d5 0xad46ba82531162) (w 0xec37182370e2a 0xc6c4584121821a 0x944475811f1622 0x4840af81eb0e86))) (q (q (w 0x1b8c379804d08ea 0x43448282370076 0x48600088288077 0x215403d82291aa9) (w 0xd9c1b28303082e 0x441d6415f869e 0x1f20b0c0130012 0x82403d418f86aa)) (q (w 0x8260008bc283d7 0x263a11ac6d900f5 0x87c65842b79b96 0x4345d48b0c860f) (w 0xb642ed431588f2 0xcde298817485b3 0xd46086840d0da5 0x18da1bac06d1175)))) (q (q (q (w 0x23e2148c6410522 0x288c03d437d89fe 0x87c2e68ac8870f 0x86e10d807a8743) (w 0xe962f986050b4e 0x19ec297853d0111 0xf9615d8cfa8777 0x6b2206ca2500f5)) (q (w 0xba46bf426384c6 0x5ce0b985688823 0x19ea00cc0190131 0xb1445744138a76) (w 0x1bb400c8b108853 0x7dc3c786fb0e0a 0x327200cc237010e 0x10be33c867b0a5e))) (q (q (w 0x212a21cc437126d 0x109a221c80f021a 0x115407c8a99193e 0x19c40018b1e884f) (w 0xa0e141807a8007 0x2922054c17d0151 0x1ea0bec295052e 0xda403d426584ca)) (q (w 0x2445a14295944a 0x1116534807a852f 0x3032238c0cb1675 0x1764343449b874e) (w 0x4190882c893b 0x255c255c31b11e6 0xc6c4c444c19312 0x836106807a8987)))))))) (q (q (q (q (q (q (q (w 0x1ea169c2d300f5 0x86403d421d843a 0x81e103807a8433 0x1ea107c20f00f5) (w 0xa2c03d44e58c1a 0xa16142807a8517 0x1ea274c61100f5 0x1d403d44f78c1e)) (q (w 0xa26144807a80eb 0x1da136c27104d9 0xb4403d407784e2 0x99e133807a85a3) (w 0x1ea039c07300f5 0xa0403d427b84f6 0x13f613886188503 0x1ea038c07100f5))) (q (q (w 0x2cfc03d450594ba 0xf6e1ed807a8a0f 0x1ea285c27118cd 0x2e4c03d451794b6) (w 0x14ae3b0807a8a4b 0x1ea037c06f00f5 0x366c03d453b952e 0x152654c807a8a7b)) (q (w 0x1ea2a8cb9b00f5 0x2be403d455597e2 0x10ce219807a8aaf 0x1ea01cc03900f5) (w 0x9c4614455995de 0x157e32b807a8ab7 0x1ea2b1c271121d 0x380403d4569994e)))) (q (q (q (w 0x15c6553807a8adb 0x1ea26bc4d700f5 0x373403d405d80ba 0x96e12d807a8b0b) (w 0x73a2c8caa500f5 0x9c40a041cf84e2 0x3f607e807a8283 0x1ea111c2710445)) (q (w 0x9c411245018a02 0x9c61388a02844b 0x1ea22ac45500f5 0x19403d43dd87ba) (w 0x16763e4807a80cb 0x1ea165c2cb00f5 0x1ac403d415182a2 0x8f611e807a8b63))) (q (q (w 0x1ea078c0f100f5 0x341403d44c5898a 0x106020807a8b73 0x1ea110c22100f5) (w 0x8a403d45c197ea 0x65e0cb807a8453 0x1ea2e1ccc100f5 0x10bc03d41bf837e)) (q (w 0x1ee213807a885f 0x12c2213c4ab1311 0x12ae27a80f9097e 0x121c25b85190605) (w 0x13d407c85490cba 0x168a255c4bf0956 0x8c2dc45518aa2 0x155c1378c948047))))) (q (q (q (q (w 0x28b44c945b98bb6 0x764255885906ce 0x23ba2e3cba30642 0xd9c40741218242) (w 0xa8c14e82828ba3 0x13042bd81ae853b 0x28e43a781d31376 0x794248831f0932)) (q (w 0xa5c20b41af8772 0x1444294880f069e 0x209440f8479035e 0x136c27886950cce) (w 0x6be18083211062 0x2b943c0879d1831 0xb0459687e5103e 0x1ecc0d784c10bfa))) (q (q (w 0x86c10c82070242 0x206424885c703ca 0x20c418f88110636 0x1fc2e841af8642) (w 0x20641a784171662 0xc8441883210636 0x107c27941af835e 0x10140bb8463034e)) (q (w 0x32c06b87b90256 0x1b14372873101a6 0x4341598cc70eae 0xee4029800108f2) (w 0x5de1438c948197 0x131c39b83e11739 0x1ebc572848b0f0a 0x1414181857103ca)))) (q (q (q (w 0x5720d3c31b00fe 0x17c22b86c5087e 0x20f429480d3003e 0x44c26d8177034e) (w 0x14c2fe80cb11d6 0xbd416c88e30242 0x237c24883210b8e 0x23cc18f88610fc6)) (q (w 0x105a065c31b0002 0x42c22e830d0c2e 0x9fc3bf804d08ea 0x272438286ed0f32) (w 0x198c24f878f0f16 0x2f4317404d846e 0x16e413784c7099a 0x136c2e3832115aa))) (q (q (w 0x1e640858312817b 0xb6c38286ed0efe 0x1343c7878b1392 0x171c05e8121093e) (w 0x198c46f88f30642 0x443080cb046e 0x1162026c31f0636 0x42e16d82e7018e)) (q (w 0x1120d3c9b30089 0x7944de82878efe 0x236441e807f0606 0x2b54090810b034e) (w 0x43467a88e309e2 0x32c02688eb08f2 0x237c3f188f710c2 0x171c0d7800111e6)))))) (q (q (q (q (q (w 0x136190831f0636 0x54420b866f02c9 0x1aca065c477090a 0x32c257852d0a72) (w 0xbf407d80e90f5e 0x164c0f283b3164e 0xc7c43084bf137a 0x15f418d88f30bfa)) (q (w 0x1df44e4849e8197 0xc7c43085c70196 0x139c47540cb8636 0x23bc56a80bd11c6) (w 0x21840de84bf0196 0x4a205ec31b063e 0x105a065c1bd0d4a 0x4a65e3810b86b6))) (q (q (w 0x12cc0b2c21904b1 0x4a46ce83b3164e 0x1e1c47788f30a0a 0x1ebc2d8810a8253) (w 0x4a417e80fb01d2 0x14c255883d0196 0x12fc2ed831f10c2 0xc6c47181bd021a)) (q (w 0x197a065c0bd0e4a 0xf7c241858702ee 0x23dc05e80cb11d6 0xb1425f86690636) (w 0x27a05ec5c7009a 0x13416280bd0956 0xc2412c8b408197 0xb9c094c23d0b62)))) (q (q (q (w 0x12fc39285db0196 0x1ada065c04d058a 0x171c17382e5071e 0xb14255809f0196) (w 0x4a204fc0bd009a 0x17417384bf0e4a 0x1d0c18286e28197 0x10240f282691316)) (q (w 0x25f425983031682 0x54402e830904b2 0x19a4173823d0196 0x53c18f80bd033a) (w 0x171c02682c5097e 0x28f4190809f1062 0x13416284ab10ae 0x10ba026c0bd013e))) (q (q (w 0x13451683bb024a 0x262a026c31b0642 0xb0405a409f8826 0x674392809f1262) (w 0xc8441881a1063e 0x14cc359409f809a 0x27c05ec67b0f2e 0x378a04fc41705ce)) (q (w 0x12c2065c09f069a 0x14c49884eb026a 0x2c3438186cb0256 0x152406587d3021a) (w 0xde40d0805901f2 0x11f4418885705c2 0x134190809f069a 0xc246da40598922))))) (q (q (q (q (w 0x13ac239865d04b2 0xc2410c8302813f 0x22a065c65d04b2 0x3ec10c83030cb6) (w 0x27c23984d507da 0x46416085aa824b 0x3184421884f10a6 0xd3c20b805d0542)) (q (w 0x49400680e9096a 0x68400e86330196 0x27c02680590ce2 0x203c04885b480bb) (w 0x8f41fc83210612 0xd3c02c409185ce 0x17602e8091082e 0x38cc048c2e90b61))) (q (q (w 0x17602c805d0197 0x17208cc00d0f65 0x16202ec05906ce 0x9cc02e412586ce) (w 0x2d44214129824a 0x8f404883f91bc2 0x1c941a7841705ce 0x4a416081250342)) (q (w 0x1741908189003a 0x7602c8671009a 0x340c137821700cd 0x203a02cc4d50cb2) (w 0x7202ec8430fee 0x2408c401d86ae 0x59418140678022 0x54412c40918a0a)))) (q (q (q (w 0x14cc00440b5847a 0x3ec10c870e824b 0x4d600e85b28253 0x197424280b51c65) (w 0x53e00e81351326 0x59600e81350e79 0x11cc0748de10279 0xe5410d8207001a)) (q (w 0xc84419804d026a 0x5de11e814f003a 0x5dc0f081510ef1 0x740b28417047a) (w 0x5de1738e3282cb 0x155c48a83cd0279 0x197c18489a30606 0x5941ca84730a6a))) (q (q (w 0x264c190814f02ee 0x4f6026801d026a 0x264c09e85491475 0x32a09ec01d026a) (w 0x21f4275893319ea 0x25a419088330426 0x4d44c9813d09aa 0x1c2c2cb40cb803a)) (q (w 0x342c128857b057e 0x78433381e503a6 0x43c065800d0166 0x2714115877f0d42) (w 0x1b0c36286c912fe 0x105c095823d0fda 0xd3c086805319ea 0x13ac4b483ed1266))))))) (q (q (q (q (q (q (w 0xc84419813d09aa 0x84c43e891f032e 0x13400e81351326 0x29f2065cba3003b) (w 0xd6c3cf410f803a 0x3ec17483c50f6a 0x2b4a09ac0f901d2 0x6641a2886119a2)) (q (w 0x20f4471845f063e 0xc6c47981bd11ee 0x31400e804d09d6 0x1944ca413d81f2) (w 0x16c45a9853a829f 0xd6c33a84170c9e 0x1b0c36289c50f7a 0x16455941658a46))) (q (q (w 0x343c47584830dc2 0x53c47785fd02ca 0x148c4308b1b11c6 0x9dc41e831f0332) (w 0x9d447981bd11ee 0x3e409a813d0636 0x13406280fb01d2 0x16633d8321003a)) (q (w 0x4d644380910969 0x1ec0b7821b0541 0x1ce4352812b031a 0x14c11c883d080a) (w 0x23ac471810d08be 0x23cc0de88f710c2 0xc7c33d801d009a 0xecc282809f0706)))) (q (q (q (w 0x16618d8059026a 0x23dc39282871b39 0x23bc17583f3017a 0x79410d8519122a) (w 0x6f447984a50766 0x12a418d87e311be 0x35ea03dc01d0196 0x1dfc3de82610bfa)) (q (w 0x117c02984050e62 0x4a41eb88e311de 0x1ec18182eb0f5e 0xc6c47981bd10c2) (w 0x7402683b30952 0xc7c28280590a22 0x23ac67a808a80f7 0xd426a88e307da))) (q (q (w 0x141432d865d0966 0xc7c43081bd00f6 0x378441e408b803a 0x238c3bb845f068a) (w 0x86401a855d0f5e 0xc0c04888ef03ca 0x43c47b808b0aae 0x7402688f3037a)) (q (w 0x1ec28280590a22 0x42c47b40358636 0x9dc087883d037e 0x16401a80f90636) (w 0x2b2200ec01d009a 0x26e447540358bbe 0x169c1378cf50a02 0x9202cc8e3010a))))) (q (q (q (q (w 0x1cbc39a89c5187e 0x1014323847b08f2 0x9ac02c83b3192e 0x19bc1ad883d00e6) (w 0x23cc22f88df0a3a 0x9601a88e300a6 0x2184012840d11ed 0x2cc420b8321063e)) (q (w 0xc0c17587af0cb6 0x6f400e88e90a0a 0x40c70c4025809a 0x123c475840b0422) (w 0x238c2e7857d046e 0x20f4069819917c2 0x166333867b00f2 0x2f844718bcd07f9))) (q (q (w 0x144403c883d01a6 0x218402c807b8cf6 0xfac390408b85c2 0x2c3455f88eb0b9e) (w 0x2f8c63186910536 0x1f042f7874d0f02 0xfc33a86ff0ee2 0x147433785fd11c6)) (q (w 0x48404588f70016 0xbac3d78017004a 0xb84181865b0cba 0x237c1908b31082e) (w 0xc7c43085050fc6 0x23cc0de801d11d2 0x1b7c20b4025809a 0x190c337883d04fa)))) (q (q (q (w 0x19d406980d70c9e 0xfc37f851d0b76 0x22e3f188df0bfa 0x23cc0058bcd11c5) (w 0x1f041d48446813f 0x35c2a9808b077e 0x11e45ac87b90932 0x1a8c2fe80b30fc6)) (q (w 0x15743bb85ef0eba 0x1e0c04540bd8a3a 0x23ac04f85cf137a 0x1a8c3bb85ef017a) (w 0x2c28e855d11c6 0x4840f2831f10c2 0x8643d783210436 0x744748505004a))) (q (q (w 0x22e02688f3037a 0x142441e865500b1 0x19ec2cd807900f6 0x48402681bd0cf2) (w 0x7447483210436 0x17cc613807a80b3 0x23a402681bd0cf2 0x1643a789bb003a)) (q (w 0x86c090808b11ee 0xc7c430802503ca 0x9600e832111d2 0x16600e832103b1) (w 0x186c03ccd150731 0x203c34089f90336 0x20b42f982c10a96 0xc84418867b0cf2)))))) (q (q (q (q (q (w 0x16602c8001009a 0x22e1a381470ba1 0x8bc2c082e303a1 0x1b0435f86930316) (w 0xefc045825f01be 0x11e458a84990042 0x1f2c34488250222 0x4005881f1036)) (q (w 0x17f4596834f082e 0x14742ae86a30582 0x86408c83670166 0x105c1738b3103ca) (w 0x16428282f3069e 0xc8400e84c1009a 0xc7c19088108043 0xb1401280010042))) (q (q (w 0x8241624021803a 0x962068025003a 0x9402cc12112a5 0xc6c1908021003a) (w 0x4190880e8043 0x1fc1b3801d058a 0x9600e82c50042 0xc7c40882c100f1)) (q (w 0x17cc34089f90c36 0x203c41886790336 0x4010807f03b2 0x94026801d058a) (w 0x7426040258642 0x159c03d4025804a 0x103447782fd0cbe 0x38fc18f88610a12)))) (q (q (q (w 0x153c34286810556 0x23e4010807f0f2e 0x6f400e82c50cf6 0x11203cc025009a) (w 0x1a2447785fd007e 0xfdc47188eb17ee 0xc7c43088f91636 0x147c0cc807911ee)) (q (w 0x23cc46f87e3107a 0x13403f8025037a 0x741628021018a 0x13942d3401d8636) (w 0x19ea012c21b0043 0x4c033404588ca 0xf40fb847e809b 0x10d201ec0d9183e))) (q (q (w 0x4492406788f2 0x44ad4079903e 0x9645ae407b9062 0xd6400e806c80ff) (w 0x120416c408b86aa 0x2ce2978174813f 0x155a05ec5ad0685 0x155a065c2eb01d2)) (q (w 0x35e07d82210cb6 0xe46eb8b430ad1 0x43e5f2806c81bf 0x203c41e863310b1) (w 0x1032088c329064a 0x27e2e9809f0bce 0x213c2c18d291091 0x210c4078111106a))))) (q (q (q (q (w 0xbcc3b1832a8243 0x172094c8590222 0x336442781a30cfa 0x74088883510a6) (w 0xc6c41e80011092 0x21644078129000e 0x2140ee84a2800f 0xb2439081d30b7a)) (q (w 0x28ba02ec5d307e2 0xecc42581298036 0x1f3c3ea831117ee 0x212406c8001107a) (w 0x215a095c11100ba 0x210c04f8a35031e 0x20f4088883510a6 0x2e3a04fc3e10002))) (q (q (w 0x101c42580850ac2 0x364095809f17ee 0x441e831b00da 0x176c02e884905b2) (w 0x1c42c880f0222 0x34cc091827880bb 0x371c3dc8c3508f2 0x1b2c35189bb1096)) (q (w 0x1bdc34489c50456 0x2c4442186f30df2 0x1b406c88651a52 0x20fc000883d0636) (w 0x1744278007101e 0x27e088883510a6 0x28b442b8a350fe1 0xef416181948257)))) (q (q (q (w 0x1cfc20282ad165e 0x1bdc36587370d42 0x4f622f80530df2 0xedc20f841d0139) (w 0x101461a82c307d2 0x1cd44dd8b2f1586 0x117c01b80530d42 0xb7c11786990e5a)) (q (w 0x138204ec13d0102 0x36c20f83e9021a 0x1cb404e86c90e7e 0x204029822f0d32) (w 0x36a040c13d05be 0x110c084812107c2 0x219409580810d5e 0x20fc3e7806d0656))) (q (q (w 0x214c02e884f10b2 0x2124392884300a6 0x20d44078007013e 0xd9442b40818222) (w 0x1b9c3ce8a4b145a 0xaec0f9883d17d6 0x210c040801d0636 0x203c04f88490e4a)) (q (w 0x214c02e884f000e 0x19ea003c111106a 0x215a02ec6710166 0xc84036805d06c2) (w 0x2060038327107a 0x1c1938321021d 0x1b41ae840c813b 0xc9c41e809d0642))))))))) (q (q (q (q (q (q (q (q (w 0xb04218409f800e 0x214c41a8327107a 0x27c4278111013a 0x2ce003832100da) (w 0x1e6c28987bf1091 0x17d442189e71696 0x19c404f884f0166 0x20fc3e78081013a)) (q (w 0x214c08888350582 0xc9c41e832100da 0x1c341214007800e 0x18246bc408186e2) (w 0x2763de877f199a 0x181a04fc48309a5 0x3cc07480fb001a 0x2ce17489fe801b))) (q (q (w 0x5ea05ac4850169 0xa3c52440db890e 0x3a60be8639051a 0x2642003c00710a9) (w 0xd8c00e41098636 0x43e08488f91322 0x43c00383651639 0x7408488f903b2)) (q (w 0x264438c811b1322 0x53413d83468213 0x43e17385051662 0x2572088c1bb000d) (w 0xa5445f41218b66 0x18145a5412b8212 0xc4c9413d8576 0x42445f8903029f)))) (q (q (q (w 0xc45f4165800e 0x13d400341758212 0x4240a788be82ef 0xa63388028829f) (w 0x5f61b48453000d 0x53a0c4c039000d 0x2c4427f41218242 0x53e4c88109117e)) (q (w 0x24ca0cac37d1321 0x264c0148195187a 0x22fc06c899102ea 0x1a8c00088f90212) (w 0x53c37c86f71376 0x23e408488bf01b2 0x4ac4c940298002 0x22fc014897f0006))) (q (q (w 0x2642014c1650212 0x424378412b864e 0x29245078d74829f 0x596160823306f6) (w 0x264c095814f11f1 0x22fc00180291066 0x3dc12d40038212 0xe00181208053)) (q (w 0x1a077c0ef000d 0xda402e4109836a 0x4ae17486228243 0xc6c430819d0005) (w 0x21e40bac321029f 0x8e6f08022832b 0xa7207cc0f9000d 0x99425b83410a32))))) (q (q (q (q (w 0x23cc00588e2832f 0x55c45e419d86c2 0x6860d886b482af 0xa0d3c2110dc5) (w 0x1a0c00141a18342 0x6ee3428002835f 0x6fe0ff833b1779 0x23ca0e8c13d11e5)) (q (w 0x1a120ecc2b90a16 0x3ac0d08003037e 0x16841ea8c428343 0x74447b41bf8cb6) (w 0x55419b41d191c6 0x7dc010879483bb 0x172a010c3ab03ca 0x17d41228713014e))) (q (q (w 0x10343ca84310996 0xb0412483ad0042 0x17cc1ae8003002a 0x9c3da87ab0cf2) (w 0xb9c3d6865b02aa 0x68417682ef0f62 0x68417387ad06c2 0x1daa00ac2ed05de)) (q (w 0xc9c3d780150652 0xbbc17681a10f62 0xd8421187b4802b 0xb9c3d68a350f5e) (w 0xbb417781a1002a 0x1e447140158006 0x15fc2fd85948043 0x4bc19c8116804f)))) (q (q (q (w 0x6d406f40798302 0x45e03d88f6814f 0xa02ac3cf00a9 0x1764001412f93f2) (w 0x68629a80068303 0x1a0dac367000d 0x14dc00341e183ba 0x8261ac8416840f)) (q (w 0x1ec2108c71d11cd 0x14fc4a242139732 0x2abc10942178a62 0x11042a642139962) (w 0x199417086ba8433 0x8e60b780068467 0x14ec10982a7048d 0x1aac071858904ce))) (q (q (w 0xc741738b3101e2 0xd3400340e38436 0x105c121c0ed0427 0x91618c88f501c6) (w 0x145c2728055044d 0x91e1a7898e844f 0x155c32d8cb1044e 0x38c20b831d048a)) (q (w 0x1e4a071c31911ea 0xa64076829f193e 0xa241458007011e 0x23d418e8335069a) (w 0x124410d86bd0632 0x99c355408f81c6 0x89e10d8b310512 0x1af4113808f082d)))))) (q (q (q (q (q (w 0x23e10d849101c6 0x106c3558267068d 0xd3c20b82e71662 0x23c27280cd131e) (w 0xc6447a80e307e2 0x20c145408f8436 0x105c33c82468107 0x7fa071c31911ea)) (q (w 0x14ec22282890142 0x1aac59840a184ce 0x28600180e30142 0xc0417d815f0005) (w 0x19e44c7831911ea 0x91c47a40a18142 0x86406f40e38632 0x1a6c16084cb053e))) (q (q (w 0x28641b380071312 0x1244047897b11ea 0x105c4c780a10be6 0x23e18c800301c6) (w 0x23d40da8217014d 0xc644c780e3082e 0xe5c33d408f811e 0x3c408786ab04ce)) (q (w 0x23c050858505ce 0x6940cd8006814f 0x37e282862301da 0x37c3d881490425) (w 0xb0405085850a1a 0x262405384171432 0x23c078831911ea 0x4c40b3821281bf)))) (q (q (q (w 0xc0c24682810186 0x2842c286ab0f62 0xc6447a80a7082e 0x30e06f808f01e2) (w 0x105c06182430a09 0x30e18c88f5014e 0x63414e81a50939 0xfd403985690126)) (q (w 0xd340038dc10a0e 0xba465882fd05d6 0x1614061865d05f6 0xc4c482c10142) (w 0xc6447a8a19011e 0x161408080a7082e 0x57a047c0a1011e 0x23c4ac82e701e6))) (q (q (w 0xadc18c88f50006 0x72a050c08f12b2 0x28420b8247011e 0x242047c31911ea) (w 0x242050c4b119fa 0x2e0c00140918cba 0x30e51a8002814f 0x256400e869700d9)) (q (w 0x1a0400140df872a 0x3b613284ce81c7 0x37e06f835d0851 0x3b414f8df30125) (w 0xe6422b82af0006 0x1cc00a81930ad6 0x57e1ae8374821f 0x263a0c9c2710969))))) (q (q (q (q (w 0xdac1ba419b86d6 0x3dc07387b4834b 0x8e1778022836b 0xd7c1b088a700f5) (w 0x12d41e980088397 0x1cc06784830396 0x1ec0da80230f6a 0x2a1c1b0835d0072)) (q (w 0x72e1af8007072a 0xe540e284bf131d 0x12ec68541c580f6 0x84e16086d50b8a) (w 0x84c49884eb0665 0x72c4b382cf0372 0x20ac0f28455031a 0x12dc17987b5041e))) (q (q (w 0x1ec0da80230a32 0xd741ca8a870072 0x6e61b0835f000e 0x24c0e28cfd032d) (w 0x1cc0b6845502fe 0x1ec0da80230f6a 0x6e44c5417f8072 0x5fc05580730506)) (q (w 0x6d401187b508aa 0x2a1c01c836100f6 0xd7c003835d072a 0x24dc0378028832f) (w 0x1cc067833f067a 0xe40da80230f6a 0x29405680ab032e 0x1cc22a816d02fe)))) (q (q (q (w 0x1ec0da80230f6a 0xe54543803906c2 0x22dc1ae835f000e 0xd7c1b0807b0922) (w 0x1bc21d80328047 0x12ec1f44029886e 0x21041fd85650e5a 0x1bfc3988771021e)) (q (w 0xee424a845f0e2e 0x5940c184191262 0x157c019897d03ca 0x16c49b84370876) (w 0x26fc0b380930296 0x8a414f87b500e6 0x774001898f01da 0x13744038511116e))) (q (q (w 0xb7400380150072 0xd7c1ca8a870046 0xd844c582c106ba 0xa037c2f31056) (w 0x50c04980a581da 0x1374037850709ae 0x8c00a835d0072 0xe54543835f000e)) (q (w 0x16c014406f86c2 0x149414f809302de 0x50c03a80ed0682 0xddc5328dbd0006) (w 0xa600a803909ba 0x59c058814b0871 0x18428381b105a6 0x16e01c84dd00e2))))))) (q (q (q (q (q (q (w 0x7fc07687a90685 0x1bc02d80150006 0xe5454380230052 0xd7c003836106ba) (w 0xfe2014c67b0047 0x5401c802900a2 0x1c01184170452 0xc1ae834906be)) (q (w 0x13a46d2804c802b 0xd7c00380150cf2 0x170200ac02306ba 0x13dc02640238a8a) (w 0xe630d81ae8053 0x37c08d80290441 0x13bc2ed40298002 0x79c5854051815e))) (q (q (w 0xfc405f82b080b7 0x1be06f88e880c3 0x53a047c01d011d 0xb9c05a40ab863e) (w 0x2be00e8bd4815b 0x54205ac3f10741 0x19740ef40cf85da 0x43e18f82d881db)) (q (w 0xf20a7c1eb0aa1 0xe8c1e1403d9a52 0x26e04d8be482a3 0x16c20b2c0150445) (w 0x199418a416f85da 0x65e26f86e082ff 0xcc20d8c01d0b21 0x436841b5803a)))) (q (q (q (w 0x25e61180968373 0xd4204cc1f70131 0xe2400141c58cca 0x7761c580028397) (w 0xa0efc38d0005 0x51c00340038722 0x5260a48006828f 0x1a0a1c143000d)) (q (w 0x52c0034145828a 0x7fe2a380068297 0x1a03ac075000d 0x39c00340e581ca) (w 0x386070800681cf 0x1a0d9c1b3000d 0x3d400341b7836e 0x3de07b800681eb))) (q (q (w 0x1a075c0eb000d 0x1c4003407380e6 0x6ae0d5800680e3 0x1a0d4c1a9000d) (w 0x14fc003420f8a62 0x5a60b480068427 0x1a0b6c16d000d 0x59c003416b82d6)) (q (w 0x3fe0aa80fe800f 0x38607580e10f5d 0x26ec5f58c250d15 0x376447540eb8d42) (w 0x1e6a0aac3e107d6 0x1fa40dd41679ae2 0xd43d7421781c6 0xc0c208865b05d6))))) (q (q (q (q (w 0x3d407287ae8433 0x193c0a380bc81eb 0x18141ac81071182 0x2f428d88f6817b) (w 0x2bfc175801d11e6 0x80c0de88eb021a 0x1d5c35287050f7a 0x23ac23c899f0ebe)) (q (w 0x23cc2e288e308b6 0x21840ec81bd042e 0xf84087800f003a 0x8942e983f103a6) (w 0x79410b801d0922 0x55464140bd863e 0x1e643d2822b0dda 0x306c2bd81d28447))) (q (q (w 0x1b94115877f02aa 0x3aa112c8610dc6 0x5541f2875b0c36 0x129c11240eb8446) (w 0x88e43086010dca 0x18ac471821701d5 0x6f400e81d90c02 0x28dc1f240eb91e6)) (q (w 0x17242bd861b1836 0x95c11680eb03a6 0x18ac47185cf0446 0x85c0f281d90c02) (w 0x218447981bd003a 0x18ac471868915fe 0x23cc4c088ef0c02 0x7640f281bd042e)))) (q (q (q (w 0x2f400e831f10c2 0x10845f140bd85f6 0x35cc22e80270392 0x1c144d9877f05ea) (w 0x1d5c1c0837f0d4a 0x554086817f0ebe 0x1c844758aff07c2 0x18ac47185cf032e)) (q (w 0x1f8c47781cf0c02 0x6f410b88f311be 0x9e00e886103b2 0x18ec27e845f0089) (w 0x94c11685bf0c36 0x1ce439986ed0f3a 0x10f402983e10802 0x238c3ea85f30766))) (q (q (w 0x8642e981bf010a 0x23043d78017004e 0xbac17382e903b2 0x218432d82db0cba) (w 0x23cc05e831f0606 0x85c0de801d0922 0x3fc28d84fc804f 0x1f942038721001e)) (q (w 0xfc42e9801d0642 0x214017843d07b2 0x85c24885d302b6 0x2bfc07540bd804e) (w 0x18ac471821707d6 0x6f400e81d90c02 0x162c35340eb91e6 0xdbc37280f504ae)))))) (q (q (q (q (q (w 0x180446f87e3007e 0x3d431288f681eb 0x85c0de801d11e6 0xbd407588ef004e) (w 0x180431588e30b9e 0x76405e88ef039e 0x85c00e88f310c2 0x9c180831f037a)) (q (w 0x63432484a0804f 0x5b40038511041e 0x23cc06c8a870296 0x23dc01388a306da) (w 0xbc47380bd91c6 0x1db41d9843d0056 0x15d4248815b010a 0x3ae01388a30bc2))) (q (q (w 0x23dc075836b03cd 0x3ae01388a30aea 0x206207ac55b03cd 0x23aa075c0eb0652) (w 0x206406c87e30252 0xecc01388a30652 0x41455587ae8253 0x21409483eb09be)) (q (w 0x3d41f880eb02f2 0x3ae01388a30aea 0x9c45185750ab5 0x9c2bb40f583ce) (w 0x228c3f183b4820b 0x1142094c819004e 0x5560a3814b0a02 0x17840948bcd11d5)))) (q (q (q (w 0x5e608288f70652 0xecc015802f0179 0x12442d289210ada 0xddc51f8840817b) (w 0x2f432c865b0686 0x3d42f080b7138a 0x5e4137881901b2 0x4a4475836b01d6)) (q (w 0x228c543832911ee 0xa2a05bc105004e 0xb2c28088e700ea 0x2a1c05b81430296) (w 0x9c451836b1192 0x2de08288f701ea 0xf8c5ac86730dad 0xdc23c801b021a))) (q (q (w 0x23aa082c2dd01b2 0x2f42bd81050226 0x156c47b88190fc6 0x238c01388a3008a) (w 0xca407a80eb0bc2 0x11c59e4105816e 0x19cc3d384150d86 0x2b3c5ac87510766)) (q (w 0x12e423c801b07de 0x11e16e80d9006e 0x1404094c20f0a1d 0x4a447341798b52) (w 0x168a094c1790792 0x4a432c84890a02 0x554278804711d6 0x2324543855b020a))))) (q (q (q (q (w 0x206405b804511ee 0x178407580f50652 0x11601388a30fc6 0x11e2f284f10cd1) (w 0x23ac06c801b1a8d 0x1f8c1948bcd1032 0x2de2f280271146 0x15f422689990695)) (q (w 0x48c074840e81d7 0x1e6c36286ff06aa 0x17f46b887710bde 0x71a074c0d90a3a) (w 0xc3c420822d0206 0x1dc42f780eb01d2 0x23ac37f878b0d8a 0xed41aa8d710782))) (q (q (w 0x237c3f1881901b2 0x17f4023851d006e 0x11447780b711ee 0x9c45182dd11e6) (w 0xb5452640478652 0x9fa05bc60103f6 0x1ca42de868d045a 0x164c2ea83e90af6)) (q (w 0x279c1f083b915ce 0x26ec52683fb03da 0x1d3c4e286fb0e6a 0x2b641e087490ea6) (w 0xdc46f867b0a22 0x19c06c82dd0772 0x117c3f183231032 0x23bc479800b11ee)))) (q (q (q (w 0x228c02388e3008a 0x2b9c3fa40e9804e 0x19c47580e909b6 0x206402388e30fc6) (w 0x228c02288ef0646 0x2e7c26340eb804e 0x1a8c3a384770226 0x23ac07480eb0f0a)) (q (w 0x23bc191881900ce 0x9c45187e3008a 0x23da033c04711c6 0x3a403385fd085e) (w 0xc8c40c80d9016e 0x23bc02388e30772 0x23cc01388a3008a 0x46c013832b008b))) (q (q (w 0x19e4f388f6808f 0x9c4518121085d 0x84c10788e6816f 0x23dc1b681090136) (w 0x206405b80271146 0x7f404c409b808e 0x26645187e305ba 0x1d1433484e311d5)) (q (w 0x2de47188f31a8a 0x166c06e822f049d 0x138c55687290d46 0x165447583e90f0a) (w 0x144432884791822 0x19e433d82a90be6 0x1cc41fd83e1016e 0x144c22f88f70dca)))))))) (q (q (q (q (q (w 0x1f8c471819d0772 0x7dc479858f11be 0x11443080271146 0x26e04d80471032) (w 0x26c02385f51031 0x1bec3768098816f 0x9c3be8787138a 0x26c1f9804510c2)) (q (w 0x19a023c0b7008e 0x2dc0238d3b1afa 0x218401388a311e6 0x3041a14047808a) (w 0x124416c40678cbe 0x26602388ef008a 0xfc45a385010421 0x53c02a87ae8137))) (q (q (w 0x87401a40558a02 0xd1c13380358f5e 0x174c04d80550296 0x3840b6405587e2) (w 0x10ec53781471032 0x310c0f2802b0a32 0x14040a7856d03ea 0xfc443088f30fc6)) (q (w 0x15d44648a870ab6 0x2642e980271146 0x1143ec84b911c6 0xae248804711de) (w 0x1c27181310991 0x21405e802f1032 0xb5c3d7821d00e6 0xac5a3814b0912)))) (q (q (q (w 0x156c1f884910fb2 0x228c2ba88c9150e 0x11402388ef0ba6 0xbb401a402b804e) (w 0x2324015805505de 0xfc42ba855b150e 0x11c47780271146 0x326c5694027842e)) (q (w 0x68c037402b80a6 0x9c17f4035804e 0x3141d98b00808b 0x11e26a83831aa6) (w 0x2104054869f02b1 0x154647840e80ab 0x1c0c18f88a31082 0x12c43084610476))) (q (q (w 0x1f8c67a810d0616 0x23dc277881911be 0xf8c3e8845f008a 0x23ac47984eb11c6) (w 0x9c03784bf09aa 0x17f428188ee8097 0x15602288f711e6 0x117c38087910521)) (q (w 0x1bc25f84eb11c6 0x12c02a88f3004e 0x15e414988408133 0x26604c831f1146) (w 0x16ac2f981f511dd 0x117c02288f70522 0x1bc25f84eb11c6 0x26e02588f3004e))))) (q (q (q (q (w 0x95447781e50109 0x238c029804b165e 0x1bc277881909d6 0x64c0fa40a9804e) (w 0x2de00e85d30d5a 0x7405b818511dd 0x2a41a2837501f2 0x1e943d186ed0eee)) (q (w 0xad420283b30136 0x206404c886100a6 0x117c02288f709de 0x1bc25f84eb11c6) (w 0x26602588f3004e 0x11447b85fd0521 0x12fc27588e308be 0x26e479802700de))) (q (q (w 0x18fc28182b510c1 0x117c02288f70522 0x186c47984bf11c6 0x13ac1f683f10b1a) (w 0x174c013806f09aa 0x1e74025809b11de 0xdd204cc0990e66 0x1e644e285790156)) (q (w 0x13bc12480550c6e 0x23cc25f88e308be 0x16f4116858d0c36 0xfb402585d307e2) (w 0x9c03784d509d6 0xfc4007872080ab 0x1bc26a84eb07da 0x3e02585d3004e)))) (q (q (q (w 0x228c0e88a5502c9 0xf5c04280b7043a 0x238c25f804511e6 0x1bc277881909d6) (w 0x16f204dc04b004e 0x12c2e983f11802 0x1bc26a84eb07da 0x2e404240a9804e)) (q (w 0x9c03783d70136 0x3c3d7409b8096 0x15443080a90136 0x7fc0d088e6801f) (w 0x186c33385c880ab 0x1e6c1288637045a 0x1f8c0fb84250dca 0x12fc22f84d507da))) (w 0x3c47785fd0096 0x14c479804511ee 0x13bc40c84eb11c6 0x4dc02700de))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,12819325087),(3,720660612707876892),(4,14631403653),(5,4612194980717128228937),(6,959366237305086017),(7,9187509992331921588246),(8,14631403667),(9,14631403683),(10,532533),(12,272377942209205328381365911558),(13,12581071318170296590342),(14,16711589932),(15,20771236185315939186819436293623324678),(16,954873085051469896),(17,139102516781100),(18,9335083949869669720108),(19,136902083256384),(20,69219342083116677621710873),(21,10330505466592215900180),(22,46524947409624087877944256064777158660),(26,1121522214787088448),(27,974901),(28,1556591),(29,616558821264896846508677341207),(30,3800484189479333339161),(31,69288544848914773775552537743010766854),(32,116560379936812),(33,8782464117575845374360839639957508),(34,139104932593728),(35,41376684031296905056040104063425347592),(36,138555108630573),(37,1121515617112612928),(38,119860458881089),(40,136904566841446),(42,995412628522663964),(43,9335119975916029411356),(44,1026937276159164516),(45,9187509997279993208876),(46,16979329052),(47,69288544831580892699687180014222254086),(48,589328677599179778157496287328),(49,972888033383817312),(50,69218862436262611849871404),(51,8338892208197959377074),(52,900803498022609028),(53,900812294652502148),(54,16711581748),(55,14228652116),(56,79724055724060),(57,77524495597596),(58,112709404557340),(59,918813498284212269),(60,8117526747673720447072),(61,1135023664531472449),(62,16711630906),(63,8338887690852557283460),(64,2150158270166174264545839937847324),(65,71333486316264248367480876),(66,1121522214451314790),(67,1612349146651205673),(68,119860458881048),(69,16711131195),(70,37782732347140043436269593),(71,12147957804),(72,959382731254562860),(73,11678236816),(75,5679312392854520861130242727788564),(76,9187455935383907721238),(77,75263639022664972455190550),(78,15385147562958698946601),(79,968391031363125350),(80,8117540287061851013164),(82,102816284008492),(83,15973490875),(85,136901345607720),(86,959382731657486380),(87,842272646120177692),(89,125908175724707),(90,1031434827734229094),(95,8449568162992670687328),(97,1581243),(99,12483272827),(101,1031441424804110380),(102,1117023015085490220),(103,119859318120492),(107,8707894644215712358444),(109,1031441426817654949),(111,14227767361),(113,238),(114,99515802738716),(115,117107988783132),(118,1031440325292490898),(119,117108257234972),(120,815249399357677612),(123,117107988668444),(124,117110136283164),(126,1067479020399124524),(127,7822104116319625445405),(128,16980336736),(131,14020088513050138386517),(133,12483272733),(135,9187509989582404632672),(136,106113677393948),(137,136904768675936),(138,1117009266021408789),(139,1135023667216056444),(140,729666712316706881),(142,119861063262405),(146,1139532216055464069),(149,115460868956262),(151,63),(154,8117526766917120065580),(155,36875853451942888619786265),(158,111225787599524400567001129),(159,94906986324346615494041650),(160,138551351525421),(161,102815008776220),(162,120407194820636),(163,102814740275228),(164,120406926319644),(165,120409073868828),(166,986391133604241540),(168,32039855012065095822385156),(171,1135012671293653037),(172,12986944724889504309279),(173,1062977070777532518),(174,118761215754336),(175,12080128045),(176,14631403719),(177,1338770269389334223521617679613958),(179,13614260135730873016340),(180,990879889287708700),(181,990879889287643164),(183,959369535906693164),(185,106398385283835412284178462),(186,136901345738792),(187,121510329843740),(189,1031440325292630162),(190,139093858492461),(192,16040452198),(193,3800308529852076859428),(194,10920927381589718278152),(195,15385147566807594008612),(196,102815276302364),(197,1783494180170465346),(199,136901680930869),(202,12148080680),(203,1121514518809747558),(205,138555108532269),(208,121510733455388),(210,12080619565),(211,735401673262820837513794830374),(212,88521357598748),(213,106113677910044),(214,1765436344710070278),(215,1949886),(216,7084364973703758512172),(217,106113677860892),(218,864790645532983340),(219,106113677795356),(220,770027721865293579423104311316),(221,190),(222,1121501872478748696),(224,837753101963763736),(225,990909026748538976),(226,56826565841011985202972376031983476742),(229,12953575611),(232,911200038620237977906646982697),(233,8560307172579944472678),(234,9187437920987948580928),(235,886454532808438869036070412324),(236,105556404969513),(237,11476992167),(238,12953575599),(239,12953575583),(240,121504357154844),(243,125905424130092),(244,27808503967440403542736902),(245,125905155678252),(248,10920688689159931633669),(255,121510330736668),(256,2028404384168011847711556643110916),(257,10330613578275664142361),(259,139103053766684),(260,12483272749),(262,99517145063468),(263,121510732496924),(265,121509792972828),(267,103),(269,125906229436460),(270,125905155432492),(272,8707894651364685422636),(280,8707894651365021622436),(281,15532708003099890565179),(282,8707894637618642337836),(284,990879888884989980),(286,959369537114906668),(287,92919941062758),(288,96218610196582),(291,138555108630587),(293,1769972933713297474),(300,117112149655684),(305,484580867889603058776549132739694320287750),(307,102815814148140),(310,102266259726381),(311,13423403111),(312,138554371711021),(318,6287839150930852826277568493780996),(322,1062946280492531756),(324,1062942981554798636),(325,1062946280089681964),(328,1657386792527724591),(333,1783460091014545414),(336,125357748953229),(338,16040419431),(342,10920927384338228887560),(345,8458074323888448950130793806766086),(347,16644743292),(354,14228562004),(355,158471136067117589551607054342),(356,1121523864859893862),(357,97318121750572),(358,12482682925),(360,106114751733804),(364,9187509989581532217440),(376,139102852169908),(378,136902687375456),(379,75264192578191492407140454),(387,1117018613817434277),(412,990910129816895584),(442,1474612),(450,136904768659609),(451,139103590645804),(457,1711436585059000412),(466,69219341984063878125723757),(467,93694813458895715388489732),(469,108312768168068),(470,109412279795844),(471,116009349562500),(472,120407396073604),(477,139098422247448),(482,99517815881786),(493,106114751643692),(494,9335083936124767092780),(495,1121514519011049568),(498,13577312605488040747049),(499,179227241021511),(500,179227241136199),(502,14362935495),(504,15369789542),(507,4612122915425703141401),(508,97867407704196),(511,1396172512890789910),(513,1139536613565079654),(518,16980418604),(519,19345137664821423367127046),(520,125906229420180),(523,1523770),(525,124259512238235),(527,19948788832312304915841028),(531,12147621973),(532,14227767348),(537,1031427131152957484),(548,118211795402848),(549,614084758264841224042658824289),(551,1062975420436652134),(556,36876037982434019693109270),(563,12101501001654193037329),(564,119311307448416),(565,114912724066400),(566,114912723607648),(567,114912455172192),(568,1261054626585796616),(574,16980287516),(585,107599010140682712871411717),(587,12544200348022356516869),(589,56498477608022116198854736579508961284),(606,125359560679527),(607,136903762026592),(608,14228562032),(609,12953493616),(610,959366237372227628),(616,119311441764448),(620,119311441666144),(624,10330613570575056158737),(626,139104127590444),(628,139104127393836),(632,136903761928288),(635,130307497500716),(636,8006850814871858249825),(638,138554371571757),(642,99516742271020),(649,8458014897930269614547881758629894),(650,1711436585126076507),(659,30527332484802529967898632),(661,1031441426414854188),(662,121510733455456),(668,121510330736736),(669,104466155331628),(670,107600891965304851556745260),(672,121510599204960),(673,990910679237263456),(682,1139541012483694636),(683,1031423832416747564),(684,8560320691627646812204),(685,138551350435885),(686,15790975939177983213604),(688,11400524734550818103316),(689,138550545227821),(695,120960775880800),(697,120960239009888),(700,170427859386390),(705,136903627808966),(706,1139547061073166380),(709,15235047526),(718,1031432078149599276),(727,16980574236),(731,279803768724151307705702940697),(734,1044959371652808806),(737,842272647463206956),(742,128108474212454),(745,136904835899494),(747,128108473950310),(749,136904567357542),(756,1031442525658071142),(759,106390084321065884673318929),(760,9335174023512558084198),(764,1031441426146426982),(767,29319661241958690749358100),(782,16980336853),(783,125908175700070),(786,16980410413),(788,37783433354953238615048212),(836,136903627710566),(840,14647012050793696116740),(845,138554371768539),(848,3481897),(849,3514709),(850,3547417),(852,1121526064956604518),(854,8560320693827207323829),(855,3726481016212118749192),(857,14631403698),(862,8707894643664815759462),(867,34155733455309677091069977),(869,3514649),(870,3449113),(884,16020112000496532172603412),(886,3547433),(887,1062975419631042662),(894,35665156524189462820978696),(899,3383611),(904,118757994004561),(905,900808995714924616),(910,1062975419899781222),(911,3547457),(912,8560307172579944448102),(913,9187550514281664790630),(914,136903493492838),(917,3252551),(921,3449161),(923,3514697),(927,1261061224058265608),(929,10920981455023158665252),(934,3449173),(938,1139531116543770772),(942,3514711),(946,7084364974254185283648),(951,968389382095683686),(955,3514721),(959,3416421),(960,3449189),(966,3481959),(968,3481969),(971,2072781),(982,810737003167514676),(983,864780198695960640),(984,136350314676356),(990,3416445),(1002,75264081834669510554353766),(1004,75264081843683307013079142),(1006,1031432078150107238),(1007,1139547061073256666),(1015,968391031967522918),(1017,119860996178004),(1021,1139538264443166822),(1059,104466155479194),(1082,125358956970084),(1091,990909029164671124),(1110,119860459110452),(1122,837758600931737658),(1124,138551350435869),(1125,954846687443263509),(1139,119860459208768),(1150,7859155233203050152083),(1179,138553096503420),(1186,16644784332),(1230,12618104419007622332441),(1237,3416373),(1241,3416405),(1245,3481957),(1249,16980574304),(1250,3383607),(1252,3383655),(1262,1391662868097171476),(1269,10403119255),(1270,124259109585043),(1272,1661896990164615260),(1280,8560320693827207323812),(1292,12147957800),(1293,7859114700806403817619),(1295,136342931832856),(1302,16980287584),(1303,1531271707766587412),(1305,990912329042010260),(1318,169328347742228),(1319,3763523139640452431888),(1320,125908712857797),(1322,3023145),(1335,18777313047144870041012963846696148998),(1347,138551351525429),(1348,15385071002865149321257),(1367,1117018613817319570),(1368,8560320698775009304709),(1379,139104865722581),(1381,1396180759630700585),(1398,12987016787981905764384),(1402,84628386424220445135052825),(1414,1396163717401821209),(1416,1387164214124421140),(1417,279807093454622676578401026073),(1419,990910679572709445),(1421,279803768724151291762180300820),(1432,102816485245076),(1440,68916741670855888258367620),(1442,1135023666812846133),(1443,124259512311955),(1463,1396172513494868009),(1464,119861130395734),(1474,124258908168355),(1475,864793391425650741),(1500,99136086609449551411879961),(1501,9298280537558256238664),(1509,2695449),(1517,1481701871268823048),(1519,11806353092076257017881),(1520,30528955996465789566951449),(1525,10920801280799883427865),(1526,10330613552982870097937),(1542,12544222866021097381913),(1559,13135027634266732011556),(1561,1531277205727518740),(1562,1603343596932341796),(1567,1396180759630569497),(1571,954875284611965077),(1603,14020088513050473832525),(1609,15385039467768126316549),(1611,27808430166968156451012616),(1620,37783433354953238614933524),(1621,124259512262803),(1624,136351590015108),(1631,104466155479210),(1642,136353602519124),(1644,508963389520060457),(1658,463918595274252313),(1659,7859258841836089974932),(1662,990910679572963476),(1664,119860459159610),(1668,279807093454676733519435530269),(1671,10330613578271906013204),(1677,15975209156996300570649),(1680,32644723813301223768604740),(1684,3726625148993387438105),(1689,30528956005479586696863769),(1694,107598567409817745459912740),(1700,16980484301),(1703,84628386370166254490329113),(1725,114861087508179586625798212),(1732,8449599694786998206597),(1740,623990696393527666154492207129),(1744,12483272757),(1761,139104865722396),(1763,1396163717401845785),(1765,16980574421),(1767,106389641527145023242764319),(1777,121510330073116),(1780,195720318328899),(1795,136354810798145),(1805,68916741670850387210559620),(1811,1117009817724272789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7640f98d1b0f49 0x26c1ba801d03a2 0x13bc40c84eb11c6 0x23bc013806f097e) (w 0x103a04dc045001e 0x1a943bb84e102b2 0x186c31b87a50f46 0x15e46e3822d0e46)) (q (w 0x6446e740a988be 0x1ddc32084e1058e 0x1c0438187910d96 0x228c1b5808b0152) (w 0x17f404d88610156 0x1f8c04c800f11de 0x206426a88eb07da 0x117c02288f709de))) (q (q (w 0x1bc25f84eb11c6 0x43402588f3004e 0x135427788eb1032 0x2c5a007c02700de) (w 0xdbc2cc851101f2 0x7cc372877f013a 0x176c477404b830a 0x3c013806f0096)) (q (w 0x11447b88f30c0a 0x752025c01d03b2 0x9c037804b00a6 0xf7c475404b837a) (w 0x6f4013806f19ea 0x74204cc26f11c6 0x8dc04c825314aa 0x14c00e81d9008a)))) (q (q (q (w 0x6f4025803511c6 0xd466c88ee806b 0xd600e88f30096 0xd601a83210155) (w 0x1ebc12c80e71681 0x12e007802700de 0x99c067814b068d 0x26e51988e68133)) (q (w 0x176a054c1a11465 0x2e1a05bc217001e 0x33f405d87af05da 0x228c007802700de) (w 0x2e602288f7006a 0x2a1c2ad80990095 0xd445180451192 0x26a025c0b70172))) (q (q (w 0x1bc025802f07a6 0x682017c00f004e 0xbc21d88e71192 0x228c022802700de) (w 0x85c392402f806a 0xbe013806f005e 0x156c0b780f704b1 0x12ba025c8c9150e)) (q (w 0x9c037804b00aa 0x23240178217001e 0x12e02280351146 0x12dc05481ff11cd) (w 0x9c03788c90096 0xd4451800f008a 0x9e47a800f805e 0x5aa017c0710471))))) (q (q (q (q (w 0x162c5c2403580e2 0x12e104898e808b 0x24a02ac04d11cd 0x348204cc1df03ba) (w 0x191c01b84290772 0x406f409b8c8a 0x2e62568c46816f 0x8e205dc0051c35)) (q (w 0x14ec00640bd8542 0x3e40bb80a08183 0xba4102830281bb 0x30606085c281bf) (w 0x22f2070c42d02a1 0x6040d740e9802a 0x3d627e815a81d7 0xdd2082c5450249))) (q (q (w 0xb9c0a04109802a 0x19ec090c109072a 0x42417384168247 0x48c00e898f069e) (w 0x1ba091c1090cf6 0x4641ca8001020a 0x48c08d82e905d6 0x9c42d341058212)) (q (w 0x48608281208247 0x414090801d048d 0x41608482e7082e 0x21d2090c1430685) (w 0x49633d8797040e 0x482094c01d12f5 0x4745a041218006 0x23f409980a90966)))) (q (q (q (w 0x25ea002c005028e 0xd94094411d8642 0x4c423e897c8263 0xd8c1ca811d00b2) (w 0xc6c47740598252 0x1d411c405980b2 0x3ac049407583fe 0x24c0db839e81d7)) (q (w 0xb9c052812107b6 0x4d423480bc814b 0x2f607c80dd02ee 0x105a02cc05912f5) (w 0x49406ec3530186 0x6ea08ec059116a 0x3640f441218132 0x16400a88b4824b))) (q (q (w 0x47608e88ef0253 0x4a609480c311dd 0x25f402c83551169 0x5dc2b74059823a) (w 0x164469411d897e 0x11c40b140598252 0xae029802b14de 0x482094c1cb0681)) (q (w 0x54007406380c6 0x48400a88f48243 0xc841b288f48243 0x4c60908375011e) (w 0xefc336866f0101 0x1dfc6bd86750726 0x23c08440818f7a 0x50e0f0856e8283)))))) (q (q (q (q (q (w 0xdd4190805d131d 0x4c60138131002a 0x4220a3ca2d1179 0x52e000882f003a) (w 0x4c401381b50211 0x5561dd8830829f 0x5660138365029d 0x1bb45f587431775)) (q (w 0x12dc1d985990f0e 0x262c1ba860101f2 0x5dc25f8669002a 0x56403d898f02aa) (w 0x4c401382b900ba 0x17602c814f03e6 0x5442e81750661 0x17602e88610262))) (q (q (w 0x9a03dc00f0661 0xd8c04741098212 0x4c6084802700ba 0x4c4000836702a9) (w 0x53e013805d00de 0x51e1b38015028d 0xe61bb803907c9 0x26220acc3650369)) (q (w 0xd8c0da415b803a 0x1740a78131028e 0x28b44c7405d804e 0x540364131803a) (w 0x53e0a08026828f 0x9c0a5c14b00dd 0xd740ab4163829e 0x58c013805d063a)))) (q (q (q (w 0x41b2815482cb 0x9c0b2806f02c6 0xeec19489c282c7 0x9c03781630002) (w 0xd940a0416380ba 0x9c02e8329131e 0x59607c81b08283 0x20bc082816d86ce)) (q (w 0x4841ba801d0262 0x4860a08163004e 0x12612480ab0091 0x4840a0801506ea) (w 0x58c516805d004e 0x1a6c165828480bb 0x30413380cf0006 0xd340d888db001a))) (q (q (w 0x3682001c165041a 0x2ae02e800d8186 0xdd402e8327131e 0x30c04584168183) (w 0x1740608831105e 0x74047882e8117 0x18a045c08b0183 0x2ac1ba406389b2)) (q (w 0x30fc56580968157 0x259c4e286cb021a 0x2c4434486f30df2 0xf46cc80d91262) (w 0x2ac43d898f12b6 0xdd401b80c3082e 0x22c02e839500b2 0x1cc43888404812f))))) (q (q (q (q (w 0x13ec02983b90566 0x2594401811b125e 0x2960e580a48157 0x6e42c0875d0389) (w 0x116458681370e06 0xfcc0978479021a 0x2622067c803122e 0x1644b280cf0156)) (q (w 0x2ae43c805d0222 0x15bc22b8511003d 0x5c13e401f82ba 0x17c05886ff00d6) (w 0x46c28885410136 0xa2a02fc0950bfa 0x39418081530d36 0x1c402f8239006a))) (q (q (w 0xddc0ef809907b6 0x294162811100b2 0x24bc00f81bb00ba 0xb8440189170222) (w 0x17416280a5082e 0x21e402c898f0116 0x18c4c48097003a 0x105c170866f0156)) (q (w 0x74162898f014a 0x7e045805d012e 0x47201ac00d06e9 0x70a02fc05d0222) (w 0xcbc0bb805d0222 0x17408880bd00be 0xc9c0aa401f803e 0x17e00f805d034a)))) (q (q (q (w 0x18e1ba836b003d 0x366449884f10285 0x44402f806310f6 0xdd40cd837500ba) (w 0x30c025405f803e 0x7c02e805f0636 0x18e1b5895a80bf 0x174088811d00bd)) (q (w 0x1ae00f83750336 0x221c32c81d30605 0x17ac1f682a1096a 0xc0c01880768117) (w 0x33f425b846f08d6 0x22a018c4690a86 0x20bc018892f011a 0x8e418d8879131e))) (q (q (w 0x1ac07c83190672 0x44400f805f02ee 0x42a00fc05d00b2 0x17e02e80318186) (w 0x1ae22480790add 0xc6c03bc0dd06e9 0x1aa03cc05d003e 0x14b44a2408b89a2)) (q (w 0x1ae268806b0a72 0x40c086844912c9 0x263c02f801e811b 0xd541ba401f80f2) (w 0x1740e58417062e 0x263a02fc1bb003e 0x17c00f8079864a 0x404178401f80ba))))))) (q (q (q (q (q (q (w 0x161433c405f8396 0x189402f8101003a 0x7e0dd805d003e 0x45a02ec147001d) (w 0x17e00e83650642 0x17c4c783650181 0x130202fc109004e 0xfe204bc61b07ca)) (q (w 0x26e262823d05ce 0x2b404d83670009 0x524008400581e6 0x4e409980751436) (w 0x4204dc3f30176 0x13b467b80a9078e 0x3c4462809b118e 0x26e26280f30122))) (q (q (w 0x4ec11c84a90065 0x7fc68040338272 0x1cc01980a90142 0xd3c04d82fb078a) (w 0x141b380f306ca 0x424013805f06ca 0x16084802702b2 0x9c0748321131d)) (q (w 0x1ea002c0051062 0x6d2019c0050236 0x541ba805f8236 0x3846bd407386ca) (w 0x1ee28a856b0726 0xce00280730065 0x46c08b810502c9 0x1ce47b8015117a)))) (q (q (q (w 0x1c7c3ce803917bd 0xe615c87870f02 0x13ac1d98de3096d 0x262c3008b131262) (w 0xe42cc409b83e6 0x5445e80f90136 0x7cc4c586010572 0x45c02c80730662)) (q (w 0x1447b801f0236 0x17c45e40398066 0xcc00288f7002a 0xcc47b803906c6) (w 0x540ca885c800b 0x1ba002c00510c2 0x304084403388fa 0x17e00286250073))) (q (q (w 0x1894039c01d1b95 0x4037801506ea 0x1602f8005004e 0x15e33c80570cf5) (w 0x17e06f87650605 0xdd204dc1a11289 0x41400a811b02da 0x9c01c800100de)) (q (w 0x41400180048143 0x5445e800100de 0xe408d80270142 0x6a40a281688007) (w 0x286244876e8073 0x52c00a807306e9 0xe0138003029e 0x563aa88870d65))))) (q (q (q (q (w 0x2a601385630005 0x2a400282491431 0x9c00180050092 0xd9408b40498152) (w 0x9c0af80028153 0x92418f8a1e8157 0x401940b185e6 0x1401380ab0162)) (q (w 0xd8c00140018092 0x130c000c0270002 0xdd406182cc8007 0xc5c0ca40058002) (w 0xce18d898e804f 0x65400083170009 0xc0024049800a 0x431280328007))) (q (q (w 0x29c1044033800a 0x147404e879b012e 0x1240028001058a 0x25e00f803300b2) (w 0x166428a852102a1 0x1ef404e81f1186a 0x1e943cd86ed0efe 0x27615d860103e6)) (q (w 0xf9430d80a70095 0x19c418d882f013a 0x24ba04ec49107e6 0x27418d882f1626) (w 0x1400080970632 0x12415d860103e6 0xc019801f00b2 0x19ec1928dc28007)))) (q (q (q (w 0x1e443d400580ae 0x1600080050067 0x60c37f86311511 0x186c0d7837716de) (w 0x1e2a024c2dd03ee 0x12404380190a26 0x245c40189591312 0x7c02c811b064e)) (q (w 0xf43f940198002 0x1e5c33d82070112 0x16ba00cc0590032 0x98a024c001064e) (w 0x2b2c61f8bed1866 0x1b2c35189bb082e 0x1be437b80c3138a 0x7dc01b8b110de6))) (q (q (w 0x20bc1ba8803122e 0xdd44ac81151312 0x1c4c0cb8b7080f3 0x246998d29075e) (w 0x2243f985550022 0x19e4274867b040e 0x16400c804900f2 0xdd40018001003e)) (q (w 0x24c434489668013 0x20c4694803d1a66 0x244c7895b064e 0x7c02c8375000a) (w 0x1600080770002 0x8c45680dd08f9 0x2600180010c3a 0x27244dd8d3d010d)))))) (q (q (q (q (q (w 0x2c4437486f30dee 0x8dc2be82dd03ee 0x1e340eb85948033 0x1bfc380877f0d42) (w 0x13540d340238afa 0x47c01d82ad0906 0x8dc00c802307fe 0x8e16e81f70afa)) (q (w 0x259c5dc83e10b05 0x149c37c810d0e6e 0x24c402980591622 0x378c023403b9062) (w 0x14c22f82dd03ee 0x20c401187251262 0x419380590066 0x2445e898f1316))) (q (q (w 0xa6a01ec01f000a 0x371c5f583730586 0x1b0c36489c50d42 0x8bc3488709005a) (w 0xf44b3810d0d5e 0x14c01d80c901aa 0xe5401187251262 0x262c0fb891b100e)) (q (w 0x16400f80030066 0x44c783271062 0x8e0028009117a 0x293200cc01900b1) (w 0x24c46a786c51356 0x8c06880190e4a 0xc9c418803303ee 0x400f898f1316)))) (q (q (q (w 0x1640028009117a 0x260138000800b 0x49c4b281030141 0x6606981990406) (w 0x27144d98c930935 0x25400c86c30d8a 0x85c0dd83770132 0x16bc0208be1125e)) (q (w 0x16403989450182 0xc3cb801d003e 0x263a004c0090002 0xc0028009003a) (w 0x140068000800b 0x3dc3d8400986ea 0x1dfc6f480808033 0xc06080088047))) (q (q (w 0x40138008805b 0x2641ce802e804f 0xc0ad8008805f 0x14f409f80068067) (w 0x9f43148645018a 0x1c1c3c08493074e 0x8c3dd87c10dfe 0x19bc2fe851d020e)) (q (w 0x1d404d400785c2 0x1c4ac80f9005e 0xe6c1ce809500e2 0xbcc1ca83770132) (w 0x740528417122e 0xb401380330376 0xc00280090002 0x3032003c059003e))))) (q (q (q (q (w 0x93423b855d0d46 0x186c15286390ede 0x105c0e58cbf035e 0x49c096810306b6) (w 0x24bc4b286c50f36 0x34c00583f7007e 0x17f400e8803122e 0x197a005c1990a46)) (q (w 0x72c65f82e7097a 0x25641ad8417015a 0x9c01980070016 0x7c0008005005a) (w 0x24001801d00b2 0x259466a87ee8047 0x7e403d402f92b2 0x1dfc3de81870ee6))) (q (q (w 0xbc68786c50d9a 0x17f40628b1b125e 0x30ba017c1990a46 0x267201dc1e505f6) (w 0x27c395896507ce 0x24bc321864d0316 0x1ddc3e08aed0cea 0x15743c0842b0eba)) (q (w 0x27ac0f2803b128a 0x211c11e8b31029a 0x14141ad84170396 0x2564011802f0122) (w 0x9c08d80010016 0xc004801d122e 0x148c01980590bfa 0xb40038199000a)))) (q (q (q (w 0xf4c09a4001803e 0x21e2001c0f903fe 0x2f6c2334005862e 0x62003c04f033e) (w 0x15c43d400981ce 0x662c780008017 0x8542d283d101e9 0x7e00083f10bae)) (q (w 0x5ca011c00506e9 0x293c395819f0ece 0x36c32f402787d2 0xb600082e70606) (w 0x1ec46c480030135 0x3e420880cb0aae 0xb402540038002 0x41f880f90006))) (q (q (w 0x4219810a8007 0x362429680cc805f 0x32c2ab87b101ae 0xba019c0010822) (w 0x17e44978b1b018a 0x429181990436 0x194095402f86de 0x86c0198e2701f6)) (q (w 0x48c6c440338002 0xfc41818cb107ae 0x27b201dc0010066 0xfc401d8aaf060e) (w 0x604136403b8002 0xba4116806103c6 0x31471386fd0416 0xb8433280330076)))))))) (q (q (q (q (q (q (q (w 0x1ac20b805312ca 0x23405f80c3125e 0x262408d83f1005e 0x8c1ba80030002) (w 0x1eb429580548007 0x197c24384850052 0xfc44518157020a 0xc0a011c0010236)) (q (w 0x2ac410a805f020a 0xcc400083f10bae 0xeaa014c0f90236 0x1542428cab0166) (w 0x175c558859d0ab2 0xcc4000821b07e2 0x8c014836f0236 0x8c2001c98f0006))) (q (q (w 0x197a011c00107e2 0x20ba014c2e7015a 0xbe1ba80030632 0x20641f880290381) (w 0xa640c83650002 0xce1ba80030181 0xfc41ac802d1181 0xcc07983650002)) (q (w 0xc1ba802f0052 0xf2c0004003931e 0xb610a80008053 0x2017c5a10001) (w 0xf4400040338b3e 0xf627b80008077 0x201fc3cf0001 0x16940004041843e)))) (q (q (q (w 0x1265588000808f 0x2027c7df0001 0x294400040558866 0x166500800080af) (w 0x202fce070001 0x5ec000406181fa 0x1ae38e800080cb 0x2039c0850001)) (q (w 0x174c00040758fba 0x1e63ec800080ef 0x203dc6a90001 0x17e400040818bd2) (w 0x21e2e68000810b 0x2044c6ef0001 0xfc4000408d8ff6 0x2562eb80008123))) (q (q (w 0x204bc7d50001 0x17c4000409b8806 0x27e3568000813b 0x2050c2350001) (w 0x1af400040a5881a 0x2ae2278000814f 0x2056c61f0001 0x14400040b181da)) (q (w 0x2d605a800080a3 0x205dc10f0001 0x167400040bd85b2 0x6600c8200817f) (w 0x2064c3870001 0x7ac00040cb874a 0x3461108000819f 0x2066c0cd0001))))) (q (q (q (q (w 0x139400040d58436 0x36e1ee800081af 0x206ec1e70001 0x9400040df843a) (w 0x2ce0598000804b 0x202dc05b0001 0x17c47a40019b12 0x39605983aa81c3)) (q (w 0x1cc03d803b09f9 0x7400f82f7003a 0xc03680770122 0x24c120825c8007) (w 0x5a40d581b700d2 0x24402481a10292 0x2fc04a805705a2 0x1243d8801f81ce))) (q (q (w 0xee0428091012a 0xf40e981a102c1 0xa40558087096a 0x33c12c80dd0122) (w 0x524287402981be 0x1a612c81a10762 0xeb40308057005d 0x33c06e809103a6)) (q (w 0x374197406181be 0x62401d832e8127 0xbcc1b68355082e 0x251201dc00306d6) (w 0x184019844b03fe 0x37c067802900d2 0x22014c36b06da 0xa41b580cf06da)))) (q (q (q (w 0xbcc19680030076 0x8fc1d540098006 0x12405f801f0b7a 0x22c19783ed012a) (w 0xdb4042809102ee 0xbcc004832d05e6 0x26001836b0006 0x2400182f30125)) (q (w 0x7e00e805c8013 0x19c4001836b0011 0xa61b580028013 0x15c2428cab01c9) (w 0x254024802d00ea 0x2415b402d8122 0x16f402c80448013 0x19a416481d30e42))) (q (q (w 0x2403b8091064a 0x27c05987208067 0x17401686690592 0x24400480770066) (w 0xb604887208013 0x8e4038809901d5 0x6cc07781a10072 0xf449b40338012)) (q (w 0xce1b680328073 0x334068807f0f61 0x2440e5853b0066 0x36844c7800301c2) (w 0x263a001c98f0006 0x294001c0030052 0x2cc00083b08053 0x12142998cab015a)))))) (q (q (q (q (q (w 0x600480f30122 0x121c0328d490045 0x15c07984b5002a 0xa000c0090002) (w 0xdd4014849102fa 0xc5638000802b 0x1dc1c24001802a 0x11a000c0090002)) (q (w 0xf4035400381be 0x584009802c8013 0x26c043867b040e 0xda4052401386d2) (w 0x141402a8082802b 0x29c21d80b90512 0x35401280db0192 0x8e000809101ae))) (q (q (w 0x14012c035131d 0x2bc02a40058492 0x4f430289f08053 0x32a40c480c6805b) (w 0x32ac06287b101fe 0x17cc06683b30606 0x2d405080471962 0x44ac8091010e)) (q (w 0x6b2019c0d5011e 0x1dcc1258acb0bde 0x191c23d8171138a 0x325c1ed872f0e66) (w 0x29c1d9828b080a 0x321c2f985f70196 0x14740008091020e 0x19bc22f805301aa)))) (q (q (q (w 0x73423c8232806b 0x9441488019004e 0x17bc1d9841f0196 0x11c45dc8405092e) (w 0x1d343c887770e7e 0x1f1435286ed0e66 0xd43e387c10f86 0x117c01484170cde)) (q (w 0xcc49780530d8e 0x200c04880c11312 0x44ac851d122e 0x20200cc2f310f2) (w 0x72c094806703b6 0x32c402580010122 0x944c78019016a 0x3140b34027800a))) (q (q (w 0x2624058813d0c0a 0x72c32f80670916 0x256428e809105ce 0xb433784170002) (w 0x64013892f1312 0x14740028879004a 0x3840008959131e 0x370c33f4005931e)) (q (w 0x81c33d4019800a 0x1400c804f004f 0x141ba80150033 0x287c05b88f4802b) (w 0xbcc0008249062e 0x1e9431d4029802a 0x2d4497845f0086 0x38c3d8861b002e))))) (q (q (q (q (w 0x14240698cab0166 0x19ec41785f3009e 0xc644c482bb0cf2 0x256448b8091014a) (w 0xd8c01140178002 0xa443c801711ea 0x1600280150032 0x251200ac2131289)) (q (w 0x140dd809908da 0x106a00bc0050ae6 0x28c0b5823905fa 0x83c0dd85730132) (w 0x44400b40198222 0x5404880050032 0x1401280910032 0x54018898e802b))) (q (q (w 0x23d402f898e802b 0x1600289c3002a 0xbe2001c03f0005 0xbc0f283b313ba) (w 0x5604880870112 0x1c8200bc18907f1 0x2d1c008401980b6 0x62008c091002e)) (q (w 0xbbc17683ab075a 0x1403b80910022 0x45a2806c8023 0x24403b80030022) (w 0x1ca00bc0050012 0x28bc17c83b303ca 0x259c06c801b0ac2 0x5c1aa88071062)))) (q (q (q (w 0xc008807d05ba 0x1dc03680910012 0x1b2001c0050d12 0x26002800100c6) (w 0x46002836b00d9 0x259c06c81ef0bfd 0x24008883110f6 0xc9403686890006)) (q (w 0x256a001c00500ba 0x1402e806d001a 0x30c0c740098002 0x2b2c015400d800a) (w 0x1cbc39c89c50d4a 0x2c06c8bb9000e 0x246c4c588311262 0xdc004800d100e))) (q (q (w 0x1f41f084b900da 0x13e419280970186 0x1dc33480010006 0x12001c00500ba) (w 0xc9405e400780a2 0x402e80070006 0xc6c0024003800a 0x24054800e8013)) (q (w 0x140008003003a 0x256a001c00500a2 0x26001800106da 0x259c01c8489032d) (w 0x20c416e8125002a 0x2428f836d100e 0xc00080071196 0xc1b4800505ea))))))) (q (q (q (w 0x16da004c00500da 0x255c43685230332 0x44ad89251046 0x34036400b8006) (w 0x2f2c57a400d800a 0x20c4498887b1772 0x44c005800d1316 0xc9404b807907c2)) (q (w 0x4002800300ee 0x1418d8009000e 0x17400080ba800f 0xd8c00f4009800a) (w 0x140018007001e 0x29419280128007 0x14001831b00da 0x25c0138160800f))) (q (q (w 0x2340008007064a 0xda4001800500ee 0xc18d80a500da 0x142433d4007800a) (w 0x3c02e804d0166 0x1c0468001013a 0x2e001800500ee 0x842f98d09004d)) (q (w 0x46402080b500f6 0xaf40268cab0016 0x1bc0048427011a 0x1c007805d003e) (w 0x1403b8003013a 0x10b80910002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h27 h28 h30 h44 h52 h58 h63 h64 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3932 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z889,(R (R Z1842 u44 44) u52 52),Z2766⟩,⟨⟨(R u7 Z316 7),Z4001,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1121,(R u57 Z2080 57),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,(R u92 Z1328 92),Z2276,Z3577⟩,⟨⟨(R u71 Z736 71),(R Z4158 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u27 Z1565 27),(R u57 Z2497 57),Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z911,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u71 Z363 71),Z4018,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨⟨Z551,(R Z4102 u63 63),Z551,Z551⟩,(R u92 Z1436 92),Z2343,Z3620⟩,⟨Z777,Z1659,(R Z2588 u122 122),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,(R u101 Z1939 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4050,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1200,(R Z2193 u44 44),Z3417⟩,⟨⟨(R Z623 u5 5),(R Z4125 u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1495 u94 94) u125 125),Z2370,Z3670⟩,⟨Z805,Z1732,Z2626,Z3876⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R Z1044 u5 5),Z2029,(R u57 Z3013 57)⟩,⟨⟨Z467,Z4066,Z467,Z467⟩,(R u57 (R u27 Z1248 27) 57),Z2258,Z3505⟩,⟨⟨Z685,Z4141,Z685,Z685⟩,(R u30 Z1513 30),Z2439,Z3746⟩,⟨(R u65 Z856 65),Z1765,Z2688,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1847,Z2771⟩,⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),(R u121 Z2102 121),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u27 Z499 27),Z4089,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 Z1359 27),(R u101 Z2307 101),Z3601⟩,⟨⟨(R u71 Z748 71),(R (R Z4162 u60 60) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,(R u121 Z2523 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,Z915,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z367 71),Z4022,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2154,Z3353⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4107,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u92 Z1440 92),Z2348,Z3644⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3835⟩⟩,⟨⟨⟨Z155,Z3971,Z155,Z155⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z443,Z4054,Z443,Z443⟩,Z1205,(R (R Z2219 u111 111) u123 123),Z3436⟩,⟨⟨Z632,Z4129,Z632,Z632⟩,(R u30 Z1501 30),Z2374,Z3707⟩,⟨Z811,Z1750,(R Z2641 u123 123),Z3881⟩⟩,⟨⟨⟨Z189,Z3988,Z189,Z189⟩,Z1060,Z2034,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,(R u121 Z1270 121),Z2262,Z3512⟩,⟨⟨(R Z701 u94 94),(R Z4146 u63 63),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1517 30),(R (R Z2460 u44 44) u64 64),Z3754⟩,⟨Z866,Z1791,(R Z2698 u120 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1866,Z2799⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),Z2117,Z3322⟩,⟨⟨Z523,Z4094,Z523,Z523⟩,(R (R u27 Z1364 27) u28 28),Z2329,Z3610⟩,⟨⟨Z765,(R (R Z4166 u60 60) u63 63),Z765,Z765⟩,Z1595,Z2560,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R u37 Z1910 37),Z2863⟩,⟨⟨Z386,Z4026,Z386,Z386⟩,Z1183,(R Z2166 u122 122),Z3385⟩,⟨⟨(R u92 Z578 92),Z4112,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 (R Z1445 u91 91) 92),Z2359,Z3653⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z2613,Z3841⟩⟩,⟨⟨⟨Z160,Z3975,Z160,Z160⟩,(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z452,Z4058,Z452,Z452⟩,Z1219,Z2250,Z3469⟩,⟨⟨(R Z647 u69 69),Z4133,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1505 30),Z2379,Z3713⟩,⟨Z833,Z1755,(R Z2646 u123 123),Z3898⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,Z1076,(R Z2058 u120 120),Z3158⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,(R Z1282 u91 91),Z2266,Z3545⟩,⟨⟨Z705,(R Z4150 u60 60),Z705,Z705⟩,(R u30 Z1521 30),(R Z2483 u111 111),Z3759⟩,⟨Z876,Z1817,Z2722,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,Z1870,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u7 Z340 7),(R Z4013 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨(R Z545 u91 91),(R Z4098 u60 60),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u92 Z1432 92),Z2336,Z3616⟩,⟨Z771,(R (R Z1631 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z932 27),(R u101 Z1934 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4030 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1193,Z2170,Z3401⟩,⟨⟨(R u92 Z591 92),Z4116,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1484,Z2366,Z3660⟩,⟨Z799,Z1726,(R Z2618 u52 52),Z3868⟩⟩,⟨⟨⟨Z164,(R Z3979 u63 63),Z164,Z164⟩,(R u92 Z1011 92),Z2022,(R u121 Z2942 121)⟩,⟨⟨Z456,(R Z4062 u60 60),Z456,Z456⟩,(R Z1233 u120 120),Z2254,Z3488⟩,⟨⟨Z679,(R Z4137 u60 60),Z679,Z679⟩,(R u30 Z1509 30),(R Z2406 u63 63),Z3719⟩,⟨(R u65 Z847 65),Z1760,Z2681,Z3902⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3996 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1108,(R u57 Z2067 57),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z485,(R Z4078 u63 63),Z485,Z485⟩,(R (R Z1312 u28 28) u58 58),Z2271,Z3569⟩,⟨⟨(R u7 Z722 7),(R Z4154 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u27 Z1554 27),(R Z2487 u128 128),Z3763⟩,⟨Z880,Z1825,Z2758,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3933 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,(R (R Z1843 u44 44) u52 52),Z2767⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4002,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),(R u121 Z2093 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2278 37),Z3578⟩,⟨⟨(R u71 Z739 71),(R Z4159 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1577 u63 63),(R u57 Z2499 57),Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z912,(R u101 Z1890 101),(R Z2830 u63 63)⟩,⟨⟨(R u71 Z364 71),Z4019,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),Z2145,Z3337⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,(R u92 Z1437 92),Z2345,Z3632⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z956,(R u101 Z1940 101),(R u57 Z2919 57)⟩,⟨⟨Z436,Z4051,Z436,Z436⟩,Z1201,(R Z2194 u44 44),Z3432⟩,⟨⟨Z628,(R Z4126 u60 60),Z628,Z628⟩,(R (R Z1496 u94 94) u125 125),Z2371,Z3690⟩,⟨Z807,Z1734,Z2632,Z3877⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z1050,Z2030,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z469,Z4067,Z469,Z469⟩,(R u57 (R u27 Z1250 27) 57),Z2259,Z3508⟩,⟨⟨Z689,(R Z4143 u120 120),Z689,Z689⟩,(R u30 Z1514 30),Z2444,Z3750⟩,⟨Z859,Z1773,Z2689,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1852,Z2796⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),(R u121 Z2106 121),Z3317⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,(R u27 Z1360 27),(R u101 Z2311 101),Z3603⟩,⟨⟨(R Z754 u111 111),(R Z4163 u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1588,(R u121 Z2529 121),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,Z1905,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z368 71),Z4023,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2156,Z3359⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4108,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u92 (R Z1441 u91 91) 92),Z2351,Z3645⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2594,Z3837⟩⟩,⟨⟨⟨Z156,Z3972,Z156,Z156⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z444,Z4055,Z444,Z444⟩,Z1209,(R Z2220 u123 123),Z3437⟩,⟨⟨Z635,(R Z4130 u63 63),Z635,Z635⟩,(R u30 Z1502 30),Z2375,Z3708⟩,⟨(R u1 Z814 1),Z1752,(R Z2642 u123 123),Z3895⟩⟩,⟨⟨⟨Z191,Z3989,Z191,Z191⟩,(R (R Z1072 u69 69) u117 117),Z2048,(R u57 Z3110 57)⟩,⟨⟨Z477,Z4071,Z477,Z477⟩,(R u121 Z1271 121),Z2263,Z3514⟩,⟨⟨(R Z702 u94 94),Z4147,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1518 30),(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨Z868,Z1799,(R Z2699 u120 120),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3941,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z1867,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4010,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2122,Z3323⟩,⟨⟨(R Z540 u91 91),(R Z4095 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R u27 Z1365 27) u28 28),Z2330,Z3613⟩,⟨⟨Z768,(R Z4167 u63 63),Z768,Z768⟩,(R Z1604 u91 91),(R (R Z2562 u52 52) u58 58),Z3820⟩⟩,⟨⟨⟨Z87,(R Z3959 u63 63),Z87,Z87⟩,(R u27 Z922 27),(R u37 Z1911 37),Z2869⟩,⟨⟨Z387,Z4027,Z387,Z387⟩,Z1187,(R Z2167 u122 122),Z3386⟩,⟨⟨(R u92 Z582 92),(R Z4113 u63 63),(R u92 Z582 92),(R u92 Z582 92)⟩,(R u92 Z1446 92),Z2361,Z3654⟩,⟨Z796,Z1712,Z2614,Z3854⟩⟩,⟨⟨⟨Z161,(R Z3976 u120 120),Z161,Z161⟩,(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z453,Z4059,Z453,Z453⟩,Z1220,Z2251,Z3471⟩,⟨⟨(R Z651 u69 69),Z4134,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1506 30),Z2383,Z3715⟩,⟨(R u65 Z840 65),Z1756,Z2675,Z3899⟩⟩,⟨⟨⟨Z290,Z3993,Z290,Z290⟩,Z1103,(R Z2060 u120 120),(R u30 Z3168 30)⟩,⟨⟨Z482,(R Z4075 u120 120),Z482,Z482⟩,Z1288,Z2267,Z3563⟩,⟨⟨(R u7 Z710 7),Z4151,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1524 30),(R (R Z2484 u111 111) u128 128),Z3760⟩,⟨Z877,Z1818,Z2753,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u7 Z341 7),(R Z4014 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u92 Z1433 92),Z2340,Z3617⟩,⟨Z774,(R u92 Z1637 92),Z2568,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z935 27),(R u101 Z1936 101),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z421 65),(R Z4031 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1195,Z2188,Z3405⟩,⟨⟨(R u92 Z592 92),Z4118,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1485,Z2367,Z3663⟩,⟨Z800,Z1727,(R Z2619 u52 52),Z3873⟩⟩,⟨⟨⟨Z178,Z3980,Z178,Z178⟩,(R u92 Z1014 92),Z2023,(R u121 Z2943 121)⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1235,Z2255,Z3495⟩,⟨⟨Z680,Z4138,Z680,Z680⟩,(R u30 Z1510 30),(R Z2408 u63 63),Z3721⟩,⟨(R u65 Z849 65),Z1761,Z2682,Z3903⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3997,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1109,(R u57 Z2070 57),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,(R u92 Z1316 92),Z2273,Z3570⟩,⟨⟨(R u7 Z723 7),(R Z4155 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u27 Z1558 27),Z2488,Z3764⟩,⟨Z882,(R (R Z1839 u44 44) u52 52),Z2760,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3934 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,(R (R Z1844 u44 44) u52 52),Z2768⟩,⟨⟨(R u71 Z319 71),Z4003,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u27 Z496 27),Z4087,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1352 27),(R u37 Z2285 37),Z3579⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1581,(R u57 Z2503 57),Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z913,(R u101 Z1891 101),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z365 71),Z4020,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2148,Z3339⟩,⟨⟨(R Z567 u28 28),Z4105,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1438 92),Z2346,Z3633⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z964 u91 91),(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,Z1202,(R Z2195 u44 44),Z3433⟩,⟨⟨Z629,(R Z4127 u60 60),Z629,Z629⟩,(R (R Z1497 u94 94) u125 125),Z2372,Z3691⟩,⟨Z809,Z1735,Z2633,Z3878⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z1051,Z2031,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,(R u57 (R u27 Z1251 27) 57),Z2260,Z3509⟩,⟨⟨Z696,(R Z4144 u60 60),Z696,Z696⟩,(R u30 Z1515 30),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z864,Z1787,Z2693,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1861,Z2797⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u121 Z2109 121),Z3319⟩,⟨⟨(R u27 Z503 27),Z4092,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R u27 Z1362 27) u28 28),(R u101 Z2320 101),Z3604⟩,⟨⟨Z758,(R (R Z4164 u63 63) u120 120),Z758,Z758⟩,Z1589,(R Z2537 u117 117),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3956 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u37 Z1906 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z369 71),Z4024,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1177,Z2161,Z3382⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4110 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u92 (R Z1443 u91 91) 92),Z2356,Z3651⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),Z2611,Z3839⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,Z1210,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨⟨Z644,(R Z4131 u63 63),Z644,Z644⟩,(R u30 Z1503 30),Z2376,Z3710⟩,⟨(R u1 Z821 1),Z1753,(R Z2644 u123 123),Z3896⟩⟩,⟨⟨⟨Z284,Z3990,Z284,Z284⟩,(R (R Z1073 u69 69) u117 117),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,(R u121 Z1279 121),Z2264,Z3515⟩,⟨⟨(R Z703 u94 94),Z4148,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1519 30),Z2472,Z3757⟩,⟨Z873,Z1813,(R u37 Z2703 37),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,Z1868,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,(R u7 Z1148 7),Z2126,Z3324⟩,⟨⟨(R Z543 u91 91),(R Z4096 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,(R (R u27 Z1366 27) u28 28),Z2332,Z3614⟩,⟨Z769,Z1606,(R (R Z2563 u52 52) u58 58),Z3823⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z924,(R u101 Z1932 101),Z2875⟩,⟨⟨Z410,Z4028,Z410,Z410⟩,Z1189,(R Z2168 u122 122),Z3388⟩,⟨⟨(R u92 Z586 92),Z4114,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1447,Z2362,Z3656⟩,⟨Z797,Z1723,(R Z2615 u52 52),Z3861⟩⟩,⟨⟨⟨Z162,(R Z3977 u60 60),Z162,Z162⟩,(R (R Z996 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z454,Z4060,Z454,Z454⟩,Z1222,Z2252,Z3475⟩,⟨⟨Z652,Z4135,Z652,Z652⟩,(R u30 Z1507 30),Z2389,Z3716⟩,⟨(R u65 Z843 65),Z1757,Z2676,Z3900⟩⟩,⟨⟨⟨Z293,Z3994,Z293,Z293⟩,Z1105,(R Z2061 u120 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z483,(R Z4076 u60 60),Z483,Z483⟩,(R u30 Z1293 30),Z2268,Z3564⟩,⟨⟨(R u7 Z713 7),(R Z4152 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1525 30),(R (R Z2485 u111 111) u128 128),Z3761⟩,⟨Z878,Z1819,Z2754,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,(R u37 Z1879 37),Z2807⟩,⟨⟨(R u7 Z343 7),Z4015,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨Z547,Z4100,Z547,Z547⟩,(R u92 Z1434 92),Z2341,Z3618⟩,⟨Z775,(R u92 Z1638 92),Z2579,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,(R u101 Z1937 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z422 65),Z4032,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1197,Z2190,Z3408⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,Z1487,Z2368,Z3665⟩,⟨Z802,Z1728,Z2621,Z3874⟩⟩,⟨⟨⟨Z179,Z3981,Z179,Z179⟩,Z1019,Z2025,(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4064 u63 63),Z460,Z460⟩,(R u57 (R u27 Z1239 27) 57),Z2256,Z3496⟩,⟨⟨Z682,(R Z4139 u63 63),Z682,Z682⟩,(R u30 Z1511 30),Z2435,Z3722⟩,⟨(R u65 Z851 65),Z1762,Z2683,Z3904⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3998 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1112,(R u57 Z2074 57),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z487,Z4080,Z487,Z487⟩,(R u92 Z1317 92),Z2274,Z3572⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1559 27),(R u57 Z2490 57),Z3775⟩,⟨Z884,(R Z1840 u44 44),Z2764,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z1846,Z2770⟩,⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R u121 Z2100 121),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R u27 Z1358 27),(R u37 Z2287 37),Z3589⟩,⟨⟨(R u71 Z745 71),(R Z4161 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1582,(R u121 Z2516 121),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,Z914,(R u101 Z1898 101),Z2850⟩,⟨⟨(R u71 Z366 71),Z4021,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2152,Z3351⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4106,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 Z1439 92),Z2347,Z3635⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3833⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R Z968 u91 91),Z1957,(R u57 Z2921 57)⟩,⟨⟨Z441,Z4053,Z441,Z441⟩,Z1203,(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,(R (R Z1498 u94 94) u125 125),Z2373,Z3696⟩,⟨Z810,Z1749,Z2639,Z3879⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,Z1054,Z2033,(R u92 Z3098 92)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R u121 Z1268 121),Z2261,Z3510⟩,⟨⟨(R Z699 u94 94),Z4145,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1516 30),(R (R Z2458 u44 44) u64 64),Z3753⟩,⟨Z865,Z1788,(R Z2696 u120 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1865,Z2798⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),Z2112,Z3321⟩,⟨⟨(R u27 Z512 27),Z4093,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R u27 Z1363 27) u28 28),(R (R Z2325 u111 111) u125 125),Z3608⟩,⟨⟨Z764,(R Z4165 u60 60),Z764,Z764⟩,Z1594,Z2541,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3957 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z919 27),(R u37 Z1908 37),Z2862⟩,⟨⟨(R u71 Z370 71),Z4025,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R Z2164 u122 122),Z3384⟩,⟨⟨Z573,(R Z4111 u60 60),Z573,Z573⟩,(R u92 (R Z1444 u91 91) 92),Z2358,Z3652⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),Z2612,Z3840⟩⟩,⟨⟨⟨Z159,Z3974,Z159,Z159⟩,(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z451,Z4057,Z451,Z451⟩,Z1213,(R (R Z2222 u111 111) u123 123),Z3443⟩,⟨⟨(R Z646 u69 69),Z4132,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u30 Z1504 30),Z2377,Z3712⟩,⟨(R u1 Z823 1),Z1754,(R Z2645 u123 123),Z3897⟩⟩,⟨⟨⟨Z285,Z3991,Z285,Z285⟩,(R (R Z1075 u69 69) u117 117),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z479,Z4073,Z479,Z479⟩,(R u121 Z1280 121),Z2265,Z3524⟩,⟨⟨(R Z704 u94 94),(R Z4149 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1520 30),(R (R Z2482 u111 111) u128 128),Z3758⟩,⟨Z875,Z1814,(R u37 Z2712 37),Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z906,Z1869,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),Z2135,Z3325⟩,⟨⟨(R Z544 u91 91),(R Z4097 u60 60),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u92 Z1431 92),Z2335,Z3615⟩,⟨Z770,(R u30 Z1609 30),(R (R Z2565 u52 52) u58 58),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z926 27),(R u101 Z1933 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4029,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,(R Z2169 u122 122),Z3390⟩,⟨⟨(R u92 Z588 92),Z4115,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1473,Z2365,Z3658⟩,⟨Z798,Z1724,(R Z2616 u52 52),Z3866⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,(R u92 Z1001 92),Z2011,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z455,(R Z4061 u120 120),Z455,Z455⟩,Z1225,Z2253,Z3483⟩,⟨⟨(R u30 Z664 30),(R Z4136 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1508 30),Z2395,Z3718⟩,⟨(R u65 Z845 65),Z1758,Z2677,Z3901⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3995 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1106,Z2064,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z484,Z4077,Z484,Z484⟩,(R u30 Z1305 30),Z2269,Z3568⟩,⟨⟨(R u7 Z714 7),Z4153,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,(R (R Z2486 u111 111) u128 128),Z3762⟩,⟨Z879,Z1822,Z2755,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u37 Z1880 37),Z2810⟩,⟨⟨(R u71 Z362 71),(R Z4016 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z3333⟩,⟨⟨Z548,(R Z4101 u63 63),Z548,Z548⟩,(R u92 Z1435 92),Z2342,Z3619⟩,⟨Z776,(R (R Z1656 u94 94) u128 128),Z2583,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u101 Z1938 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4033 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1199,(R Z2191 u44 44),Z3415⟩,⟨⟨Z599,(R Z4124 u120 120),Z599,Z599⟩,Z1490,Z2369,Z3666⟩,⟨Z804,Z1729,Z2623,Z3875⟩⟩,⟨⟨⟨Z183,Z3983,Z183,Z183⟩,Z1023,Z2028,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z461,Z4065,Z461,Z461⟩,(R u57 Z1245 57),Z2257,Z3501⟩,⟨⟨Z683,Z4140,Z683,Z683⟩,(R u30 Z1512 30),Z2437,Z3724⟩,⟨(R u65 Z854 65),Z1763,Z2687,Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1115,(R u57 Z2076 57),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,Z1322,Z2275,Z3574⟩,⟨⟨(R u71 Z733 71),(R Z4157 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1564 27),(R u57 Z2493 57),Z3776⟩,⟨Z885,(R Z1841 u52 52),Z2765,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
