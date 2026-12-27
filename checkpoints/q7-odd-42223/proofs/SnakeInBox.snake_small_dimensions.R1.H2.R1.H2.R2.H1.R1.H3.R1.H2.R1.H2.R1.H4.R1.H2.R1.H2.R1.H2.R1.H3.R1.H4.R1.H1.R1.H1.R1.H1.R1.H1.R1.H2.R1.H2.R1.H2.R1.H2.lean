import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 286725) (lf 286725)) (lf 29140078370853) (lf 1613893) (lf 1007699)) (node (node (lf 86321394720901) (lf 13892943916) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957412) (lf 6241689621) (lf 141304358985919)) (node (lf 99516339658901) (lf 3288702993) (lf 1859683) (lf 3309863)) (node (lf 4228128799) (lf 105015911211163) (lf 109412288176133265261609002) (lf 3375457))) (node (node (node (lf 1409359877) (lf 16912539772) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 180326886850628) (lf 17181769944)) (node (node (lf 1302663) (lf 12482797626) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 1777817) (lf 3195139)) (node (lf 1302679) (lf 1466419) (lf 55531981545509) (lf 3424565)) (node (lf 14966841503) (lf 69823216705567) (lf 8389501029) (lf 3457383))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 10846892702916925472774) (lf 1794243) (lf 16980599003)) (node (node (lf 11879587985) (lf 1695811) (lf 11879587985) (lf 11879587985)) (lf 1062944631225090188) (lf 6241869853) (lf 3244301)) (node (lf 972865490711134344) (lf 31339638464533) (lf 61029808136231) (lf 3440961)) (node (lf 88521357631641) (lf 140200551866527) (lf 130307497500845) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 102265856147496) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 15906480269) (lf 141304224653533)) (node (node (lf 29138736029715) (lf 16913129596) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 1135028616763637916) (lf 3473689)) (node (lf 10478164982626875818004) (lf 12752142502) (lf 57731273498665) (lf 3195211)) (node (lf 3422871587) (lf 141300197744801) (lf 1076488969238724782) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 565253) (lf 679987)) (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 1531274456344330260) (lf 1153061709118554334)) (node (lf 810733705035423890) (lf 4362477585) (lf 7181492323) (lf 3457321)) (node (lf 4228112407) (lf 1126004372998078634) (lf 16040943843) (lf 3490145))) (node (node (node (lf 4630618117) (lf 92369177608216) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 180326886834184) (lf 17181769944)) (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (lf 11068532859376786292772) (lf 6376087579) (lf 3293443)) (node (lf 31337759285257) (lf 3959840803) (lf 13134550210374361710628) (lf 3211577)) (node (lf 2214846489) (lf 106115691405487) (lf 8389500973) (lf 3457387))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (lf 11745435815) (lf 1679437) (lf 17114816699)) (node (node (lf 3422724115) (lf 15302418532) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1024093) (lf 3244303)) (node (lf 32437539397651) (lf 1387137825643986964) (lf 108203214782563297027211302) (lf 3547567)) (node (lf 106113677893785) (lf 1581121) (lf 1957999) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 11274936360) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678582308) (lf 778319) (lf 139105000063196)) (node (node (lf 29139004497941) (lf 138553766936676) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 8523603999) (lf 3293467)) (node (lf 121506840682651) (lf 104465551376534) (lf 860261) (lf 3375445)) (node (lf 12013838499) (lf 140750441922720) (lf 7449944113) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 1695751) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 125907840311429) (lf 2056371)) (node (node (lf 385055) (lf 13087703092) (lf 385055) (lf 385055)) (lf 58827831861283) (lf 14564352151) (lf 1148555359906676926)) (node (lf 17044108140563) (lf 106114751783081) (lf 15369789603) (lf 3244331)) (node (lf 10805829783) (lf 9224227823600260169882) (lf 9224444023324234498218) (lf 3391845))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 876623) (lf 8389615707)) (node (node (lf 2214731789) (lf 12885450816) (lf 2214731789) (lf 2214731789)) (lf 97318390292621) (lf 16846135515) (lf 3449251)) (node (lf 10330428896601853558792) (lf 12148170915) (lf 125909316706469) (lf 3522875)) (node (lf 35736342732817) (lf 12953575583) (lf 59930162339885) (lf 3375473))) (node (node (node (lf 1237127) (lf 10469629980) (lf 1237127) (lf 1237127)) (lf 15503515811) (lf 7315496973) (lf 2072701)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 8389369933) (lf 3490067)) (node (lf 10404369013426501148690) (lf 99517749035156) (lf 1071984270166999238) (lf 3342663)) (node (lf 864779649745649816) (lf 35737953509409) (lf 8523735143) (lf 3219847))) (node (node (node (lf 684626317392527492) (lf 138549740404776) (lf 684626317392527492) (lf 684626317392527492)) (lf 89464347826477860678565896) (lf 1958095) (lf 69826975227999)) (node (node (lf 3556974613) (lf 139654889193596) (lf 3556974613) (lf 3556974613)) (lf 3288719405) (lf 1144036915530023070) (lf 3211553)) (node (lf 720662262378037388) (lf 35737953443865) (lf 15638257893) (lf 3490133)) (node (lf 15235113123) (lf 565315) (lf 202317522370608) (lf 10201653272)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 1630279) (lf 137454121795762)) (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 122060287918230) (lf 17249050817)) (node (lf 10671562903) (lf 106114751733905) (lf 8634112179769926238370) (lf 3522861)) (node (lf 12819095707) (lf 69823350956091) (lf 7315742765) (lf 3539301))) (node (node (node (lf 11074117765) (lf 13892780056) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 1794253) (lf 8523833403)) (node (node (lf 9731940489) (lf 125357211287616) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 9224371956933029675162) (lf 3547567)) (node (lf 88520954929289) (lf 1466515) (lf 1044961022799544484) (lf 3309887)) (node (lf 2214797329) (lf 12819325103) (lf 130307900350637) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663461) (lf 15906480325) (lf 1711436586065690716)) (node (node (lf 14161207443) (lf 15302516836) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 139103053652125) (lf 3326231)) (node (lf 120409073868947) (lf 12819259543) (lf 1071983720075411622) (lf 3457353)) (node (lf 1335331) (lf 1441187619047604256) (lf 69826438291503) (lf 3441021))) (node (node (node (lf 24740957888517) (lf 105564659515436) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 1794259) (lf 14093884496544902529086)) (node (lf 86321931657363) (lf 35737416605737) (lf 193520355475488) (lf 3227941)) (node (lf 990879889489035404) (lf 11585104751532957909018) (lf 128108541542568) (lf 3244383)) (node (lf 55528088969251) (lf 1614019) (lf 974947) (lf 11275395112))))) (node (node (node (node (node (lf 548869) (lf 12482723847) (lf 548869) (lf 548869)) (lf 24741763391493) (lf 630853) (lf 1007667)) (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 186923151409220) (lf 141304358887615)) (node (lf 99516071190661) (lf 35737416572945) (lf 6913040483) (lf 3375401)) (node (lf 6375612447) (lf 102816351084699) (lf 16040960235) (lf 3408225))) (node (node (node (lf 2483101701) (lf 17046683655) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 180324605132808) (lf 2097384)) (node (node (lf 1433735) (lf 13087752250) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 1794139) (lf 3227907)) (node (lf 1253401) (lf 3959857203) (lf 59930162274341) (lf 3473717)) (node (lf 1318945) (lf 11732417495893935505438) (lf 7315693645) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794593103878) (lf 1925315) (lf 16980598971)) (node (node (lf 14027202705) (lf 1597519) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 8389369947) (lf 3326221)) (node (lf 972865490711117960) (lf 1387139475112869924) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 106113677910173) (lf 17114325167) (lf 139104127393965) (lf 3473779))) (node (node (node (lf 1677860873) (lf 105564391079976) (lf 1677860873) (lf 1677860873)) (lf 31338833158153) (lf 8707854109071898083468) (lf 1153060609606910172)) (node (node (lf 1677893651) (lf 17046683727) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 138553297830044) (lf 3490073)) (node (lf 10478164982626875768844) (lf 12752142486) (lf 860263) (lf 3244363)) (node (lf 87650737709102135901454371) (lf 141300197630113) (lf 1144045712696787118) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1597447) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 6778560517) (lf 13651140118577370775602)) (node (node (lf 95118293049477) (lf 102266661453876) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 186923151294484) (lf 1153061709118554302)) (node (lf 810731505810817156) (lf 91880723694654925561987088) (lf 6913024035) (lf 3506473)) (node (lf 6375596055) (lf 1126004372998078618) (lf 16846282987) (lf 3514795))) (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 647245) (lf 2056315)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532857727317475340) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 31338296188937) (lf 3959840787) (lf 13134568226422339960868) (lf 3359035)) (node (lf 4362346527) (lf 106115691405471) (lf 7315497005) (lf 3178861))) (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 7315497029) (lf 16846250171)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 761885) (lf 3260687)) (node (lf 50031738724379) (lf 1387139475112755220) (lf 131407277777063) (lf 3211591)) (node (lf 106113677893777) (lf 35738356228145) (lf 7449960551) (lf 3277175))) (node (node (node (lf 92918464454789) (lf 13892911144) (lf 92918464454789) (lf 92918464454789)) (lf 89464347790445215167578120) (lf 909391) (lf 140754468831452)) (node (node (lf 1946361877) (lf 139653278580836) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 12913288357382577569822) (lf 3391773)) (node (lf 121506572230805) (lf 35737953542185) (lf 7047258153) (lf 3391829)) (node (lf 15235063971) (lf 1153027620231053472) (lf 202317522370664) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1105999) (lf 1335431) (lf 1335431)) (lf 88253503491431971867082756) (lf 125358017388738) (lf 1859795)) (node (node (lf 647199) (lf 12080242740) (lf 647199) (lf 647199)) (lf 10994520702001000833058) (lf 14967054487) (lf 17249067261)) (node (lf 1252017190627065862) (lf 106114751766697) (lf 15772475619) (lf 3391789)) (node (lf 12819112095) (lf 1564735) (lf 1941613) (lf 3424613))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 12175328519692063703106) (lf 8389615675)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 14832853147) (lf 3482023)) (node (lf 10330428900450345598984) (lf 12148170899) (lf 130307766132901) (lf 3211583)) (node (lf 2214830097) (lf 17114341567) (lf 68726792233005) (lf 3408241))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 15503581351) (lf 14832771277) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 8389369885) (lf 3211543)) (node (lf 102815008792731) (lf 99517749035156) (lf 1071984270166999206) (lf 3375433)) (node (lf 864779649745649808) (lf 11806208975238511067168) (lf 7449927727) (lf 3375485))) (node (node (node (lf 756683911430455428) (lf 139649252048936) (lf 756683911430455428) (lf 756683911430455428)) (lf 92919941079177) (lf 1728595) (lf 69826975227967)) (node (lf 29139004465157) (lf 35737416622121) (lf 6376103969) (lf 3277089)) (node (lf 990879889489084564) (lf 1405158271937314856) (lf 128108608659625) (lf 3539285)) (node (lf 8338730055520019054755) (lf 581699) (lf 202317522337840) (lf 10469212167)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 12027736546106338197510) (lf 8523800679)) (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 118761350283414) (lf 141304291885248)) (node (lf 1253527) (lf 797232803100295312) (lf 1876069) (lf 3178801)) (node (lf 14966579355) (lf 69823350956079) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 1925325) (lf 8255135803)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 1810525) (lf 3383707)) (node (lf 720660063086346376) (lf 12550824099) (lf 1062975421309026468) (lf 3350935)) (node (lf 4362346521) (lf 12819325087) (lf 139104127639725) (lf 3506545))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 13758931085) (lf 208915598770268)) (node (node (lf 12013756563) (lf 15435874383) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 138553297944780) (lf 3375385)) (node (lf 981871590655615122) (lf 12013854871) (lf 1908841) (lf 3490121)) (node (lf 2617548835) (lf 11806208975238511067168) (lf 140203773485287) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 11543273516) (lf 42334217805837) (lf 42334217805837)) (lf 128104447385737) (lf 1728659) (lf 14093884496544902398014)) (node (lf 99516071190675) (lf 26941055115281) (lf 193520355475488) (lf 3309861)) (node (lf 1302559) (lf 11585104751532957843482) (lf 1925227) (lf 3277151)) (node (lf 29140078338083) (lf 1630403) (lf 974931) (lf 11543085063))))) (node (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (lf 55528357437477) (lf 6778626117) (lf 811091)) (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 186923151409172) (lf 141304358756543)) (node (lf 99516339626117) (lf 4362477609) (lf 7181475939) (lf 3408169)) (node (lf 4228112411) (lf 138001260044443) (lf 15906726115) (lf 3440993))) (node (node (node (lf 4630585349) (lf 17046757502) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 1477237857080344584) (lf 2097368)) (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 6376104027) (lf 3252619)) (node (lf 18143619751945) (lf 3557187619) (lf 13134568226422340206660) (lf 3506485)) (node (lf 35736342749213) (lf 11732696719070832476190) (lf 7315693613) (lf 3359083))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (lf 11342766243) (lf 1925339) (lf 17114816747)) (node (node (lf 7674638256168252833928) (lf 1695939) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 68725718605853) (lf 3162383)) (node (lf 1269787) (lf 1387139475112869908) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 106113677910169) (lf 17114325151) (lf 1135037413930598604) (lf 3211639))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 31339370061833) (lf 1695823) (lf 140754468946156)) (node (node (lf 29139004465171) (lf 17047347326) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 1826911) (lf 3522841)) (node (lf 88521223397525) (lf 11946737814) (lf 7047274537) (lf 3260747)) (node (lf 11208532131) (lf 106115624206496) (lf 1144045712428351662) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 1105987) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 6778626117) (lf 2056419)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 14967054547) (lf 1153061709118423230)) (node (lf 810733705035423876) (lf 97318524526761) (lf 15504023779) (lf 3522857)) (node (lf 6375858207) (lf 1126004372998013082) (lf 16040943787) (lf 3539297))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 630851) (lf 8523849851)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 14967087323) (lf 3350935)) (node (lf 10330320810210796666888) (lf 1482931) (lf 130307766132963) (lf 3473723)) (node (lf 35736342732825) (lf 140200686117051) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 581639) (lf 10469531676) (lf 581639) (lf 581639)) (lf 15503532199) (lf 5167947789) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 15436636262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 8389369933) (lf 3293455)) (node (lf 50031738740763) (lf 12148162724) (lf 128108608413863) (lf 3227975)) (node (lf 106113677861009) (lf 35738356228129) (lf 8523735147) (lf 3449251))) (node (node (node (lf 92919001325701) (lf 125355600674856) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826474012186542088) (lf 1695943) (lf 2089087)) (node (node (lf 29138736029701) (lf 138553901154406) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 17114587355) (lf 3522845)) (node (lf 121506572230797) (lf 35737953542169) (lf 7047258153) (lf 3424597)) (node (lf 11476983971) (lf 140750441808032) (lf 1657385143260479536) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 1695879) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 112163408068740) (lf 1859763)) (node (node (lf 647215) (lf 13893009460) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 14564253847) (lf 141304359002305)) (node (lf 10268893331) (lf 97318390276241) (lf 15504007331) (lf 3440941)) (node (lf 14966595743) (lf 35738356244527) (lf 7315742821) (lf 3457381))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 1695949) (lf 8523833451)) (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 16846151899) (lf 3490053)) (node (lf 10330428900450345582600) (lf 1532083) (lf 1062977070778040516) (lf 3244351)) (node (lf 4362346525) (lf 140200686117039) (lf 110016824868412175078228012) (lf 3441009))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 15906513101) (lf 208915598884972)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 68725718491165) (lf 3227927)) (node (lf 102814874558611) (lf 12148048020) (lf 1044962122311188646) (lf 3408201)) (node (lf 864779649745617040) (lf 1441187619047669808) (lf 8523735087) (lf 3391869))) (node (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 745555) (lf 69826438225983)) (node (lf 3557007381) (lf 3288719401) (lf 23623090268) (lf 3359011)) (node (lf 990879889489084556) (lf 1531963) (lf 15638257833) (lf 3359067)) (node (lf 1351717) (lf 680003) (lf 202317388120112) (lf 10470088732)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 1035941177349128326) (lf 205617131085926)) (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 122060287819926) (lf 3162371)) (node (lf 10671546515) (lf 864788446912544912) (lf 59930162520133) (lf 3375413)) (node (lf 12819095703) (lf 69823350956063) (lf 59930565189677) (lf 3408231))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1794255) (lf 17114833147)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 761947) (lf 3178765)) (node (lf 972865490711134356) (lf 12550824083) (lf 1062977070777794724) (lf 3375425)) (node (lf 4362346513) (lf 17114325179) (lf 139104127590605) (lf 3539313))) (node (node (node (lf 1677795333) (lf 94569274638376) (lf 1677795333) (lf 1677795333)) (lf 57727649128487) (lf 15906611405) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 15436734566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 121510666272924) (lf 3408153)) (node (lf 981886983952621714) (lf 12819161239) (lf 7047274597) (lf 3539273)) (node (lf 2885984291) (lf 1441187618644951072) (lf 140203773452463) (lf 3506557))) (node (node (node (lf 9887797112474236461060) (lf 13087637548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289417) (lf 6241804309) (lf 14093884496544365527102)) (node (lf 99516339626131) (lf 3288703017) (lf 23623090208) (lf 3211559)) (node (lf 2214846491) (lf 11585104749883086422042) (lf 7449976939) (lf 3318163)) (node (lf 55528357404707) (lf 1728707) (lf 974899) (lf 11543830572))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 827461) (lf 811059)) (node (node (lf 112710479126669) (lf 138550008840236) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 186922480205844) (lf 140204578824383)) (node (lf 702645114753925252) (lf 3288670225) (lf 6778806307) (lf 3424553)) (node (lf 6375596059) (lf 855786745484361882) (lf 15906726059) (lf 3473761))) (node (node (node (lf 2483134469) (lf 85772107743256) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 180326886850568) (lf 1900760)) (node (node (lf 1695903) (lf 13893058618) (lf 1695903) (lf 1695903)) (lf 11068262641749675245580) (lf 6241869851) (lf 3285391)) (node (lf 31338296188949) (lf 3557187603) (lf 13134568226422340206628) (lf 3522869)) (node (lf 2214846493) (lf 12953575611) (lf 8389501005) (lf 3391851))) (node (node (node (lf 73735) (lf 98966515908636) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 1053962173398220994) (lf 17114816731)) (node (node (lf 1812111379) (lf 15301640259) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 761933) (lf 3211535)) (node (lf 32437673631771) (lf 11363446580124630417428) (lf 108203214782563847118569510) (lf 3522881)) (node (lf 88521223381137) (lf 9371810785588751483038) (lf 1067481769849749676) (lf 3228023))) (node (node (node (lf 2751668233) (lf 13087604776) (lf 2751668233) (lf 2751668233)) (lf 89462576903014139050622984) (lf 647239) (lf 140754468946140)) (node (node (lf 3556941843) (lf 126459138850916) (lf 3556941843) (lf 3556941843)) (lf 12819226791) (lf 8523604059) (lf 3195163)) (node (lf 88521223397517) (lf 12752044182) (lf 7047274537) (lf 3342667)) (node (lf 11476967587) (lf 140750441922736) (lf 7449976881) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 1597575) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 6778560517) (lf 2056403)) (node (node (lf 647185) (lf 12080144436) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 14564352199) (lf 1153061708313116862)) (node (lf 1237015) (lf 106114751783085) (lf 15772459235) (lf 3195179)) (node (lf 10805829787) (lf 1126002723126591642) (lf 15772442795) (lf 3375461))) (node (node (node (lf 78582687194285503361908741) (lf 102264782405656) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 745551) (lf 8389615723)) (node (node (lf 1140957193) (lf 139650460008506) (lf 1140957193) (lf 1140957193)) (lf 97318390292645) (lf 14832853203) (lf 3416479)) (node (lf 10330428900450345598996) (lf 12550840499) (lf 128108474425509) (lf 3506491)) (node (lf 2214830105) (lf 12953575599) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 1122439) (lf 13087506460) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 7315628109) (lf 9372081034554964132026)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 8389369885) (lf 3326223)) (node (lf 10404368998033204142098) (lf 12148162708) (lf 127008828350631) (lf 3260743)) (node (lf 725166411895472272) (lf 35738356162593) (lf 7449960495) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582280) (lf 1827023) (lf 69827243532351)) (node (node (lf 1677893637) (lf 139653412798566) (lf 1677893637) (lf 1677893637)) (lf 1450033) (lf 17114587295) (lf 3178785)) (node (lf 121506840682645) (lf 31339638497305) (lf 860201) (lf 3473749)) (node (lf 12013887651) (lf 1597507) (lf 1657385143260479536) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 88255274414894044227608580) (lf 125357547602052) (lf 1728691)) (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 122060287918278) (lf 17249067201)) (node (lf 10268893331) (lf 106114751766673) (lf 15772442787) (lf 3457325)) (node (lf 10671579287) (lf 35738356244511) (lf 8389501035) (lf 3506533))) (node (node (node (lf 13221568645) (lf 10201194520) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 1679555) (lf 8523833435)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 130304007577765) (lf 14967070875) (lf 3514795)) (node (lf 119307280507029) (lf 1466531) (lf 1062977070778040484) (lf 3277119)) (node (lf 35736342700049) (lf 140200686117023) (lf 139104127639781) (lf 3457393))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 14832738501) (lf 208915598884956)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 139103053766813) (lf 3277079)) (node (lf 120409073885339) (lf 12819259559) (lf 1071984270166769830) (lf 3424585)) (node (lf 864779649611399312) (lf 1441187619047669792) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 102266124582956) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 679955) (lf 14093884496544902529118)) (node (lf 3556941829) (lf 4362477615) (lf 193520355475488) (lf 3178789)) (node (lf 990878240020267148) (lf 11585104751532957909034) (lf 15638241449) (lf 3211615)) (node (lf 29139809902627) (lf 811075) (lf 1007735) (lf 11274616839)))) (node (node (node (node (lf 872488965) (lf 16912449543) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 4765294601) (lf 17248887001)) (node (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 122059885166742) (lf 3187075)) (node (lf 1237139) (lf 864788446912512144) (lf 59930162520101) (lf 3391797)) (node (lf 14966579351) (lf 69823216705583) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 1925327) (lf 16980599019)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 8389369947) (lf 3195149)) (node (lf 972861642219094152) (lf 1482805) (lf 1892455) (lf 3408193)) (node (lf 87045020344130017658339344) (lf 140200551866543) (lf 139104127590573) (lf 3359091))) (node (node (node (lf 2751537157) (lf 98967321215016) (lf 2751537157) (lf 2751537157)) (lf 31339370061861) (lf 14832738445) (lf 141304224768221)) (node (node (lf 1220629) (lf 16912449615) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 138553297944732) (lf 3424537)) (node (lf 1286173) (lf 104465551376534) (lf 7047274597) (lf 3162443)) (node (lf 6644080675) (lf 141300197744817) (lf 1144045712696983758) (lf 3539325))) (node (node (node (lf 9887797121270329483268) (lf 11543371820) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 792726454291169416) (lf 5570600981) (lf 14093884494345342271550)) (node (lf 86321931657349) (lf 4362477613) (lf 23623073824) (lf 3227943)) (node (lf 2214846487) (lf 94905178124557991190806554) (lf 7315742763) (lf 3342687)) (node (lf 55528894275619) (lf 1859779) (lf 1007715) (lf 12080021511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a479c2ff07a9 0x6a47ac4d709b2 0xd3c11588f781f6 0x110c00d48f9869a) (w 0x23ee20384828887 0x8ac00d48fd9152 0xe0415f48ff8436 0x1b143e7871a9203)) (q (w 0x24163eb871e9207 0x1952483c157071d 0x1ac439049098c66 0x1a8c3e487629217) (w 0x1daa486c0070866 0x244639f890f8fae 0x1e523a3c6b90e8d 0x245639189138f72))) (q (q (w 0x1a9435149178a4e 0x1f4436346a3800e 0x1a9600380970d42 0x146248cc7cd0e81) (w 0x5411d491b83d6 0x1284312491d8016 0x248608f8364923f 0x954491c0cf06c9)) (q (w 0x1f8c3cd49258036 0x24a63eb87d4924f 0xf5c32b892b8e7e 0x24be3eb873e925b) (w 0x24b2498c92b07ad 0x79c151492d8376 0xd12499c2c3057e 0x1adc3b849358646)))) (q (q (q (w 0x24e648587d8926f 0x121a49dc4a10c51 0x83c1a1493d8802 0x25061008342927f) (w 0x1ab604b86ad0d9d 0x21416146cf8ea2 0x25160fa85369287 0x195a4a3c7bf0c15)) (q (w 0x24dc392494989a6 0x1efc3f187d29297 0x1b723dfc60b0cae 0x253e38f894d8fae) (w 0x1cf2393c6b90e4d 0x164c33249518fc6 0x2556174836092a7 0x178a488c9110915))) (q (q (w 0x15542ab851305d6 0x255e196824d06c2 0x256611182370035 0x17b24adc1ad07b9) (w 0x15cc2a9495d8ba2 0x1e6c2a2495f8a1a 0x258e321861892c3 0x1f824b2c32d06c5)) (q (w 0x6d427c49678fc6 0x15dc29b49698996 0x25b608d849a92d7 0xd8a3cfc7cd0f3d) (w 0x25c619a896f8236 0x19e43f0c9510fc1 0x25ce30a834c92a3 0x1eca4bac9670f61))))) (q (q (q (q (w 0x1f5c3c149779252 0x13e44bdc7d512f3 0x1e263c5878892fb 0x260627c897f8e8a) (w 0x188a4c1c92b07b9 0x18f433249858ae2 0x26263a383dc930f 0x1d824c5c44509c1)) (q (w 0x25c21986c70fa2 0x263e3f187b0931b 0xd324c8c5330699 0x259c3c04993865a) (w 0x18824cbc677132b 0x25441ea46218ae2 0x223434c889a9333 0x267630886649337))) (q (q (w 0x228e45188050035 0x21d23c9c7cd0f25 0x24bc375499f8452 0x1c3e3e8870e925f) (w 0x19924d0c9050e7d 0x25e43b549a38b7e 0x3ec1a7497989fe 0x1c4a4d3c333134b)) (q (w 0x1f4437347138fae 0x22ea4d4c6d30dcf 0x3ec4ac49ab8a06 0xd324d6c34d069e) (w 0x86c1a649af8662 0x1e4247cc8f91363 0x26d63d989b38fae 0x2aa4dbc5f50a56)))) (q (q (q (w 0x1ee438b49b98622 0x1bb635c86ec8e2f 0xa124ddc6b30e45 0x2aa4dec3110492) (w 0x270616e89bf8326 0xd9a4e1c78b0fb9 0x271e12489c5875e 0x27263ca87b90edd)) (q (w 0x13fa1d5c3ab0155 0xecc34549cb8f06 0x273e3938346939b 0x2746122833706c9) (w 0x195a4e9c7b90fb5 0x195a4eac4890c02 0x16bc32a49d78c66 0x1ebc3a749d98c5a))) (q (q (w 0x276e31e86628e9f 0xd2a4eec4bb0cc5 0x1baa4efc3dd1342 0x87c1a646eb8fae) (w 0x278e2df853693c3 0xf724f2c50d0a69 0xb8c05549e79342 0x27ae4a5848693d3)) (q (w 0xd8a4f6c2490155 0x263c3cd49ef874e 0x263e26484fe8f37 0x27c614281e5050d) (w 0x27ce1da83b70155 0x111a4fac9670fa5 0x23fa4fbc63f0c82 0x27e61a7834d01fa)))))) (q (q (q (q (q (w 0xa9c156857f0529 0x27f61de836293f7 0x27a24ffc30d0155 0x27a61c5838f0326) (w 0x17ca1d5c3a90755 0xa641c74a018ba2 0x143c47a86689407 0x28162df85370c1a)) (q (w 0x281e1df83c10155 0xe22504c6930ccd 0x1d842194a0b8772 0x28364da85f48ec3) (w 0x28124c3c695130d 0x17442f54a058452 0x282e14b8a0a941f 0x28460a983bb0715))) (q (q (w 0x195a509ca0b0156 0x1dc44ea4a158c06 0x1c9435886b70fb2 0x1f343b649d58e42) (w 0x122450bc7d90edb 0xd2430186090cae 0xb7c14249d593aa 0x24541a14a1985d2)) (q (w 0x180c33d4a1b8a52 0x18e41bb4a1d8bfa 0x19fc2fb867c943f 0x140c30d85448cfb) (w 0xd1430484868cff 0x7040554a2181e2 0x66c25b84f09447 0x74404d81d6896f)))) (q (q (q (w 0x75e3e687d883a3 0x1a82512c62d0ca9 0x140c2934a278fa2 0x28ae19183429453) (w 0x1a7e34f875f0865 0x1d7e06082df0155 0x1862516c24d0aa5 0x87429b4a2f8b16)) (q (w 0x28ce0fa83429463 0x2aa51ac1a307ad 0x3040554a378232 0xa0a51dc1951473) (w 0x1cda51ec577045e 0xe9451fc6cb0f5e 0xcbc1a64a41812e 0x73418c83ea9487))) (q (q (w 0x291e259815a948b 0xe9c1c54a4981a2 0x3c41a54a4b866a 0x19340cb815a949b) (w 0x2662527c389070e 0x19524ccc6030bfa 0x1f54528c5270bfe 0x15d442e47d58f22)) (q (w 0x140c1078209110a 0x294e2ad85250a56 0x109a52ac11b06c9 0xdc20a4a578ade) (w 0xa0c29b853908b2 0x296e196836494b3 0x28c252cc22f14b1 0x2502518c50d0ae6))))) (q (q (q (q (w 0xa6c1604a5d8646 0x172420c855894bf 0x1882530c5f30842 0x17fc29346218942) (w 0x1acc3ec87950cb2 0x1ac639087230d62 0xf4c531c9190dbd 0x1e2c37143d3825e)) (q (w 0x299e0cb815c94cb 0x1d92534c08d0585 0x9c2353c4330d4e 0x9141b042038406) (w 0x29ae2de85368ecb 0x9fa536c53511d5 0x11840bc41398272 0x121a537c1c90cd6))) (q (q (w 0x101c5364a7181e2 0x178a536c60d0802 0x29ce2aa855105d2 0x183453684210832) (w 0x29b631e88e50c7e 0x170c475893f1111 0x68c0ba4a758b7a 0xbbc1be83dd028a)) (q (w 0x23416082c30512 0x239453a89f694ef 0x18f4457832311aa 0x1a643354a758c86) (w 0xb640e3831e94f3 0x210416082c302f2 0x37c07a80f110b6 0x29f60da83dc94f7)))) (q (q (q (w 0x216a53fc0670269 0x1cac39f8a7714fa 0x1c7438f86bb0d5e 0x22fc1828a7b068a) (w 0x21cc100888914f2 0x14ec2bb845b08ae 0x18ac30681f50a6e 0xc8c46a88e513ee)) (q (w 0x18f444e8643115e 0x21cc18289de94f7 0x10042454a818aee 0x14da542c5351507) (w 0x21cc4448a810452 0x29f418282ff036a 0x1c7c357873f0c1a 0x22bc1918a7b0686))) (q (q (w 0x18f444e80f50c86 0x2a163068a849503 0x2102543c1af14fd 0x15dc4398a87123e) (w 0x1abc36e84cb150a 0x1c9435b87710e3e 0x3d454088bf0d32 0x22bc1918a7b0686)) (q (w 0x2a0631e889d0c86 0xf54542c39306c1 0x156c544c269047a 0x15dc3114a8b8c22) (w 0x2a3e47a866a951b 0x23945408a9190b6 0x2a4e31e88d50c7e 0xe4c0dd896f1081))))))) (q (q (q (q (q (q (w 0x222417f83d513be 0x23943088577140a 0x1c7c357873f11aa 0x22bc1918a7b0686) (w 0x2a0442d889d0c86 0x18f45498699117e 0x3445338362940b 0x68c22d817902ea)) (q (w 0xf544ef85350726 0x281443983051516 0x18345498699117e 0x1c144fb86410c22) (w 0xd0c38f86af0e7e 0x190c457832314f6 0x2a0442d88f5113a 0x18f446a863f11ca))) (q (q (w 0x239447a8178940b 0x2a2e31e88d50c7e 0x68c549c30507b9 0x183429a845b1516) (w 0x18f446a88e513ee 0x2a5e11e8360952b 0x2a542ad83051511 0xbfc1ee4a898c22)) (q (w 0x222454581a3152b 0x14dc29a822908b6 0x183454488730aee 0x18f446a88e513ee) (w 0x29be34c8a6e88b7 0x2104537845b117d 0x23d450280df01e2 0x1c1439f8a8110b6)))) (q (q (q (w 0x18fc1a1871f0d5e 0xc8c46a88e513ee 0x18f444e8643115e 0x101c245445b94f6) (w 0x1dc4502c4cb11eb 0xc8c1a287250f16 0x1a64547885b01ea 0x239444e845b11d6)) (q (w 0x18fc32188af11aa 0x28144754a6f8c7a 0x1c9435b877108b6 0x22bc44e8323068a) (w 0x121a53dc63d0c86 0x101c540c5290c0a 0x239453d8a909513 0x29ee31e863f11aa))) (q (q (w 0x294e44485a514a5 0x227453d80f51521 0x18f431f88d511ca 0x14a428188ee94f7) (w 0x1acc3aa879514da 0xd0c38f87230d5e 0x23ac2b484070646 0x190c457889d08b6)) (q (w 0x3d45024a8b8c7a 0x1dc453b885b151f 0x1c9435d86b70e56 0x22240fa83230e3a) (w 0x128431346bb841e 0x1c8448c86ba94ef 0xb6418a8a228d77 0x23416082c302f2))))) (q (q (q (q (w 0x3d4078885b1082 0x21cc35d834501be 0x7d410782091112 0x1aee19188e5104a) (w 0x5dc511c0d714cd 0x216c420808d027e 0x15c06f80f501e2 0x1dc42148a531502)) (q (w 0x1acc35b87550f2a 0x1c8c392861f0d5e 0x1aec1a18a8b0e3e 0x190431584070ad2) (w 0x227422d88eb0646 0x22bc46a88e513ee 0x197c53788bf0c86 0x4ba22dc63d14f6))) (q (q (w 0x15a429546b78376 0x1acc3ca86bb880e 0x2224391820f0e3f 0x16f42e18a7511d6) (w 0x23944fb845b0b26 0x116e31e889d11aa 0x15d420e860f12d9 0xdac1b688731082)) (q (w 0x18943138699117e 0x116c472882511aa 0x29ca533c63d113a 0x29be31f863d0c1a) (w 0xb0a533c4a114cd 0xc4c0fa8a7908be 0x156c52985290b86 0x23bc2bb88eb0a06)))) (q (q (q (w 0x170c53c4a538aea 0x23d410784bb1112 0x1acc391876f0692 0x23ac2038a530f2a) (w 0x22fc34c86230aee 0xdbc1b680f110e6 0xc8c22d8a671082 0x27dc32188af113a)) (q (w 0x116e31e88d511ca 0x21044fc806710e5 0x132c250842910b6 0x1acc3aa876f0916) (w 0x14ac3c887950d5e 0x101c41288d50b26 0x278447b884093ef 0x1694214888900ce))) (q (q (w 0x140c477857510e6 0x1d543ca85290a56 0x1dac3b786af0d66 0x27dc33584bb11ea) (w 0xd3406f81f5007a 0x184434c8625069e 0x116c31e88d5104a 0x149247bc55b080e)) (q (w 0x7d41a649f78a06 0x299e250884094a7 0x1c12539c0df069d 0x1daa53ac52b1366) (w 0x1ee4370494d929a 0x9c409a8a7b8e12 0x2a2e182837100ce 0x184447f82751245)))))) (q (q (q (q (q (w 0x2a2a47fc82511aa 0x25e447a4a8b8376 0x6d454cc4cb1523 0x2a2c420810110b6) (w 0x37c0fa88ff10e6 0x23dc45f834f069a 0x156c22d863d0c22 0x1dac3c88a8091ef)) (q (w 0x1d8e3b184328ed7 0x21cc26589f910b5 0x21043b783710916 0x14a43ca84a10d66) (w 0x1d5453688ef0a06 0x22fc0fa876b0d5e 0x189c32e8699069a 0x209446a86110c46))) (q (q (w 0x18f447b840708b6 0x23fe26584fe8f23 0x210445f8a9b835a 0x27e447c869910b6) (w 0x209446a86110c46 0x23ba47cc45b0c7a 0x17cc53684210a82 0x1a6445f830504d2)) (q (w 0x18f447b84070cba 0x23dc47c88730c46 0x1d5438287910c7a 0x1dac35787b30f06) (w 0x24643ab46af880e 0x1dae0dd842907b6 0x116c3088a530d5d 0x1e46308834e8d5f)))) (q (q (q (w 0x15a4357845b01be 0x7d406f8a8a8d5f 0x156c308834d069e 0x116c311857710e6) (w 0x23de31e86af11d6 0xf7447cc97f09fd 0x23dc4d688409233 0x235422d88250c22)) (q (w 0x23de31e86af11d6 0xf9a4d6c6111359 0x26c05281a10636 0x8cc067849f09e2) (w 0x22fc1a6834f12b2 0x15dc2b8841d11ee 0x1904308860f0c46 0x116c46a88e5104a))) (q (q (w 0x23de31e86af11d6 0x21024acc22d0699 0xd3c4d680df1516 0x15bc41288d50c22) (w 0x1c1e3e68706935b 0xd324d6c1f51359 0x26b443949f98c22 0x1a6445f89f9045a)) (q (w 0x18f435788eb08b6 0xb9c1b1445b91ee 0x54067892506ca 0x1a6431146af8c22) (w 0x2496126836091ef 0x1dcc4d6c74707b1 0x1ace359870894db 0xb02542c6111509))))) (q (q (q (q (w 0x24541a44a9d811a 0x2a862818542953f 0x25a551c10f06c5 0xdb445f46c78d8e) (w 0x1ae635c86e4954b 0x195236fc7cd0dbd 0x270c37146e58b42 0x1e564e987948dc7)) (q (w 0x6bc27f49d38ca6 0xc2c4818096954f 0xc5c18780aa9207 0x2aae2d088ea9553) (w 0x1954556c9770be9 0x2aae2bb8aaa955f 0x1212558c23d04dd 0x2ad632c8ab3942e))) (q (q (w 0x2934384c9bb0e11 0x2ade30484849377 0x19c2144ab9868e 0x27de20389f69577) (w 0xd9255ec36d0695 0x18042424abf847a 0x2b0e26484849583 0x2b16284850b1219)) (q (w 0x149a563c9c90a49 0x181c32c8ac98f2a 0x7d413f4acb8c06 0xdc0384acd80ae) (w 0x2b463c284fe959f 0x26fa569c64b1495 0x26fe1b2836305ce 0xd1256ac5930cd1)))) (q (q (q (w 0x1f5256bc135129e 0x15ac13847d58fae 0xcbc1a94ad98412 0x2b760788ad695b7) (w 0x2522219c7670865 0x252c24247678c66 0x1c0a570c34515bf 0xc4c1f34703924e)) (q (w 0x127423c84f095c7 0x1a0c1b04ae58936 0x5e2573c24d0aa6 0x19ea574c085038e) (w 0xc8c1a44aeb8c5a 0x2bbe14c81f295db 0x2bc610c82990571 0xa82579c22f0a6d))) (q (q (w 0x75c32b4af58b1a 0x201405541d78e42 0x2bde0eb83448e43 0x2be62fe85fb15c1) (w 0x137e271843909bd 0x154a271c50d0aa1 0x120a125c24b0bba 0x196a57dc6570c02)) (q (w 0xe2a3b8c7711386 0xf1405549c3866a 0x9342f04afd8786 0x11c4308858b06c2) (w 0x26e22c5c68f0d1a 0x8044364aff8632 0xebc0554b01841e 0x43c1b34b038762)))))))) (q (q (q (q (q (q (q (w 0x12bc2568496960b 0xe4c2e48678960f 0x2c2e0e484de9613 0xd820ebc62d03ad) (w 0x46c09e4b0d8492 0xd8408c89ec961f 0x11b42ab4b1186c6 0x11fc2944b1388e2)) (q (w 0x89c1604b158c0a 0x100429e4b178116 0xd1c38482689633 0x25863f189609637) (w 0x220a58ec08502e1 0x18441c34b1f8412 0x1ebc3654387871a 0x1b2e51f8096871b))) (q (q (w 0x2bda3d7c62d0cad 0x8a429e4a3f81ea 0x1b143e786ee95ef 0x120a377c097037e) (w 0x160c3454b21962a 0x20a4104883a9647 0x192c14d8388964b 0x1c82594c335164f)) (q (w 0x14c1af4721914e 0x2ac19a835f80a2 0x46c24e4b2b8e42 0x2ace5598656965b) (w 0x1a34124861106c1 0x117c15f4b2f8b16 0x2adc1a24b3188ba 0x12c4256868c956f)))) (q (q (q (w 0x2cce308868c8963 0xae259ac12106c5 0x192c1c443818702 0x2ce614c8388966f) (w 0xdf259dc0e70d49 0x1f8c4a34b3d829e 0x1a743e786f6928f 0xd8a10ac007042a)) (q (w 0x181c293469d823e 0x5d406881788def 0x270606089c0967f 0x1cc2395c7e30e55) (w 0x139434847318e92 0x2d0e2e485449683 0x17d42e683071319 0x1ac13f4b458bd6))) (q (q (w 0x1a863508006968f 0xc1c365c6cb0745 0xbd433b85ed031a 0x1a8a5a4c6790bda) (w 0x2d2e1938325040e 0x28fa5a6c6490d21 0x289c3694a3f89a6 0xe3404b46d3800e)) (q (w 0x289e5608656871b 0x15125a7c2291151 0x12da5a8c5d10a06 0x5ac52444b788de) (w 0x2bd61728af49493 0x146220ec3fb0839 0xffc48d451987fe 0x179623885e49237))))) (q (q (q (q (w 0x177a2f1c4710bc5 0xfe420b45df88e2 0x104e1fc8412882f 0x1782278c46f09e1) (w 0x14c12a45e188e2 0x1c6027807084ab 0x1052039c04f00e5 0xcc44f0441587f2)) (q (w 0x28ee2378a3a93c3 0x2b3a3afc4710ebd 0xef45a64acf809e 0x44e0248112969b) (w 0x13aa20dc04d0835 0x12c12044eb88d2 0x90e02582428483 0x297a505c3351415))) (q (q (w 0xcd41b14a5f8b76 0x2b161fb8ac496a7 0x2962509c3351425 0x5c3574a59801e) (w 0x2a2e2b78a8a8d5f 0x1a355c6ab000d 0x1ad401740078d52 0x1aa63648096805f)) (q (w 0x25a35ac6c5012d 0x1b4406640978d9a 0x78e37a81e2819b 0x1602255c7750955) (w 0x1ea42c046c58f4e 0x16063d285808d93 0x182a366c7c10c15 0x1f1430e460b8f86)))) (q (q (q (w 0x1bd63e5861c8da3 0x78a30ec7c70c39 0x1f8c25541e38fc6 0x16063f185808957) (w 0x1e823acc7b90eb1 0x1ee43db47758f72 0x1b263dc86c88f43 0xba3adc78b0eb5)) (q (w 0x1e2c066402f8f16 0x1b163eb86c4819b 0x1d5a366c7d70d99 0x1d2438c47578f9a) (w 0x1c363a4870c8e33 0x1afa35ac7cf0d69 0x1f4435046bf8fa2 0x1d263e887608d43))) (q (q (w 0x1b523a6c7c90e99 0x1f2437c46d58f92 0x1bfe3e486fe8df3 0x1ba230ec7c90c39) (w 0x1df400346e98efa 0x25e3be8096800f 0x1b62361c73b0d85 0x1cec35546d98e76)) (q (w 0xffe1ff801a8d57 0x6a1fcc3f90035 0xff400d4437886e 0xfbe1f7801a87fb) (w 0x6a1fdc3fb0035 0x202c00d44418882 0x1d86461801a8e77 0x6a3bec8c50035)))))) (q (q (q (q (q (w 0x219c00d478b90fa 0x1e9e46a801a8f4b 0x6a3d4c8c90035 0x233400d47b7909e) (w 0x1f06448801a8f73 0x6a3e1c8b30035 0x234400d47c5906a 0x5e00b84468037)) (q (w 0x111a007c00f088d 0x203c22340198032 0x119c1f9841a888f 0x1df640a877c8837) (w 0xfba20ec46d0839 0x1541fd43ef901a 0x116022873a87f7 0x111a39dc8130ec1))) (q (q (w 0x1ff43c54447902a 0x1e2e3fc87a48ec3 0x1ea23d2c8250f4d 0x1fd43db47a79032) (w 0x1ede40e87b88f53 0x1f0a3dcc8010f81 0x1fc43e247c19012 0x6e410801a8f87)) (q (w 0x1f02357c0110d5d 0x1df405547c5802e 0x11023e3c2970532 0xcf41c747c982b2) (w 0x193422087c90f97 0x1f3e19d838e8f9b 0x1f36259864d0f9a 0xeac0558153070d)))) (q (q (q (w 0x1f5e2d0886c8fa3 0x1f8e18783170fa1 0xe223fac06b0189 0xcd41de87fd8c92) (w 0x54c1dd83869017 0x19343e4838a8777 0xc9419386a28f93 0x55c3268a4a901b)) (q (w 0xad41598042901f 0xcf419d8440906b 0x219e32684b8909f 0x21f619e8b27002d) (w 0x224614c8b370031 0x2d4a459c31307c9 0xe9c1f28aa90232 0xc541868b2a9187))) (q (q (w 0x2316356877e861b 0x232617b85971319 0x1a92466c0850571 0xc6a468c86910ca) (w 0x298c09a48d58136 0x14dc22c8414964f 0x2cae28684598a72 0x106a5aac2ff0be9)) (q (w 0x1ed2367c4670d9e 0x2b425abc5f50e0e 0x6bc5438ad18dbe 0x122a5acc0eb0996) (w 0xa2c3524b5b8812 0xe4c272868c96bb 0x2d860338a5696bf 0x2d8e00c80170f51))))) (q (q (q (q (w 0x2d9600c80171145 0x19ac31f86410b86 0x5c3e14b678cce 0x19042e18b698032) (w 0x2dae333866b0c7e 0x13fa5b6c2f907a9 0x2dc62148b6f8902 0x2dce033856f14fe)) (q (w 0x2dd600b80190ec1 0x2dca5bbc1bb16e5 0x3a5b9c7570f12 0x19ac31f86410b86) (w 0x3f41a74b798cce 0x2de45b54b7b8666 0x2d9e5bc8b6696d7 0x6a5bec7590dc1))) (q (q (w 0x5cc1a780db0662 0x2e062d286ba96ff 0x25025c1c0f10689 0x2db45c2c73f120a) (w 0x229c5b34b879056 0x2dae41c8b6a96cf 0x22dc5bc80190f89 0x190433585c30b76)) (q (w 0xadc1a647c58cce 0x199c30887c507da 0x5c3dc4b898cd6 0x16ec2e186410032) (w 0x225453c866716f2 0x1d725c5c88d1336 0x3c3e04b8d8e1a 0x1ee25c7c019002e)))) (q (q (q (w 0x2e4600c8017001e 0x2e4e34c8693117d 0x9c25cac4770909 0x5c3d34b9785fa) (w 0x190446c8b790032 0x3c5ba4b998cce 0xbec03b82ac96eb 0x19c2b7827080ef)) (q (w 0x1840dc81349737 0x139c274898c973b 0x2d960078b64973f 0xd525d0c4c7173d) (w 0x21645bf81790072 0x2a225bfc0df01d6 0x1d5c3da4ba38ada 0x186c2e88678974b))) (q (q (w 0x100420c8420974f 0x164c2e485350aa2 0x1d643d085f50be6 0x197429a4ba98a1a) (w 0x123c21086190802 0x8dc29b4bab8832 0x178c23d83fd0b06 0x154430c825104a6)) (q (w 0x1a4c1968a6f0aaa 0x209a5d6c5710a1a 0x1f0c24580fd0996 0xd3429a803d0802) (w 0x1864128865d0f22 0x2eb424a848f06ca 0x15c43138ba90ede 0xcb441c87f10a1a))))))) (q (q (q (q (q (q (w 0x19e42e68748975f 0x1e3c2fd874b12ce 0x121c20d84bd098e 0x24dc21088f51502) (w 0x2e7a5d8c4070eb6 0x1d6433d842900ca 0x168c2ea876f0bf2 0x17cc54085290afa)) (q (w 0x1eec3cb87eb0bea 0x2ebc41d84071762 0x210441b87ef1066 0x20f42b78831060a) (w 0xf622bec6990d26 0x29cc2be4baf91f2 0x1e842f9457d865a 0x2e9c5dac7e91767))) (q (q (w 0xc1442085d10aca 0x294c2be4bb79062 0x1a64349832d176e 0x2ede2ea86a88afb) (w 0x210431c83990af9 0x20bc34c86931062 0x2ee62c9866a8afb 0xbf41828b891055)) (q (w 0x17d44da86ba9777 0x13fa529cbb914a6 0x2ef63dd8bb98f12 0x19aa5dfc45b0ccd) (w 0x2eec529883b1322 0x20b4311855b065a 0x278a2bec82d0afa 0x7d4592850d0ae2)))) (q (q (q (w 0x24145d38a2b107a 0x2e1c39e873f12ce 0x18e41cc830507aa 0x1a4c418884106d6) (w 0x2cea4c8c3230d32 0xe5c0de81f7040e 0xf745158935072a 0x2ea43a1872307aa)) (q (w 0x1fbc41985710ade 0x278e182836b106e 0xe641ea87e1174d 0x17242f647e18c72) (w 0x1c9c34587bd14a7 0x20ac5c38a5d0726 0x116c33185930b7e 0x20f42b287e11082))) (q (q (w 0xc141b5832313c6 0x1a2c2c98a5293c7 0xe64420845b0cc6 0x1e8439f83d50726) (w 0x15ac5158723120a 0xc144f1883b164a 0x10ca4f1c36b1322 0x14a2529c4bd098e)) (q (w 0xe4c1f44b3b880e 0x1ec44b38b87974e 0x18e42e885f31777 0x16dc16f85e09783) (w 0xecc331868b07d6 0x2f044208bc388b6 0x20ac4c2883d05fa 0x2f06311855b16d6))))) (q (q (q (q (w 0x26de17e85a5136d 0x2f0441d8bc5880e 0x20ac31182010ab6 0x26444f1883116d6) (w 0x39c07b890c9323 0x20bc4c8857c93c7 0x155417485e28afb 0x8cc1a649918aa2)) (q (w 0x2f1e1b883d49783 0x1d5c36f837116ed 0x2dde3a287890e82 0x6ec5bb837107b9) (w 0x18e45d34bc9860a 0xc145bb8bc69797 0x54006810696ef 0x14342b88536979b))) (q (q (w 0x2f461738254979f 0x15f25e9c36306ca 0xbf443c4bd59792 0x1c344c9826b0466) (w 0x2eac1b2875d047a 0x15c45d68627092a 0xcb440488b70a1a 0x2a025d5c6990ade)) (q (w 0x243c4d9834f01be 0x22e420384290eaa 0x1a642b7832d1756 0x2f5e0fa89929757) (w 0x2eae5eb80671755 0x2f6607584cb0909 0x2f4a5edc0fd0f81 0x88c11b87c1023e)))) (q (q (q (w 0x1e243dd4bd3865a 0x132c5de85f297bb 0x2f4c4c94bdf835e 0x13c424b4be18d32) (w 0x26cc5444be38242 0x1f025f2c7e5121e 0x25941b0811f03ca 0xf45f28bcb0726)) (q (w 0x264c1a781f501be 0x2f965c9832d0d32 0x22e25f3c9b50bd9 0x22ec2b28be117ca) (w 0x2f544cd8bab0d32 0x2f2444f4bab8afa 0x1eec35c8b7297c3 0x2dce2f987bd0f6a))) (q (q (w 0xd9417381e504a9 0x2eac34c8be097cb 0x6ec1ee4bab8afa 0x2fa62c185e097c3) (w 0xd9406f810f0261 0x9bc0fa823d06a2 0x149a5f5c32d04e2 0x22545c84bed840a)) (q (w 0x2fbe2de85b71723 0x41c1b28a2302e9 0x8ec230801503ca 0x1904299803d0b8e) (w 0x199c4c9834f0c7e 0x2e24311832d0cd6 0x2f125c4cbd508c3 0x2fbc44b8bc5840a)))))) (q (q (q (q (q (w 0x21d433586670c82 0x2e245c586230ab6 0x1d525c4cbab17aa 0x15842934b8b9366) (w 0x1cfc5f04bab8a06 0x2a2a5eac935120a 0x19a4306853703ea 0x8245454bf18b7e)) (q (w 0x1aa25f9c0f11517 0x277a5fac39b073a 0x2fe643b8bf78402 0x2fe45f98bf11151) (w 0xdbc07883050376 0x22ac2e88b7297e3 0x22a25f9c55b0ae2 0xdbc5f88bf31516))) (q (q (w 0x22bc0dd830501e2 0x3c41b7830517aa 0x23459f4a8b8d26 0x10411087c1002e) (w 0x18fc32085350a6e 0x22dc2df86690c1a 0x1e842b28a00967f 0x15bc5d44a018e46)) (q (w 0x1c8c50088bb17e3 0x2e4c34c836f068a 0x2d644254bf38646 0x2cfe1b78699167e) (w 0x2b625f9c0f117e5 0xd1c39186b300ce 0x2fcc5fdc8b90412 0xc8c34c80f106de)))) (q (q (q (w 0x2c1611e8b0497e7 0x2e9c13781310726 0x1ef44b3870d0d72 0x19c2e885f30f62) (w 0x2fec2ad85711176 0x1a64078836f17e6 0x2fce1918b930c72 0x1c8c49b89131511)) (q (w 0x15ac544c3470e4a 0xdbc59f88b90412 0xbf443c832301e2 0x126a59fc69917e6) (w 0x183c3208be397c6 0x15c42df841d0cd2 0x187c34c88090d26 0x22e41048a8897f7))) (q (q (w 0x21e459f855b17f6 0x227c1918bf305fa 0x1a64078836f1516 0x2a2e4d083d69513) (w 0x2cfe1cc89350376 0x25125f9c9e71269 0x16fc33189df0c1a 0x2e6a5fccbf317f2)) (q (w 0x113403e4bfb8402 0x9c2014ca710052 0x21dc1008a4d0e12 0xdbc0dd8bf88e13) (w 0x2fe61828a8901e2 0x2fcc454820913bd 0x1c7e38f872297fb 0xdbc5fc81bb17f9))))) (q (q (q (q (w 0x2f525fcc30501e2 0x2ff618280f106de 0x2ff40338b670e11 0x1c262ad830506de) (w 0x2ff602480470261 0x1c26544870917f1 0x2d8a58fc201163d 0x26841ea4b63801e)) (q (w 0x24d41cc8a8a97f3 0x29344a78a7e9517 0x2ffe5d18882929f 0x1f12600c5bf0cd5) (w 0x156446e4c0391ee 0x2c0c5d3823d08da 0xe4c4b38b1b0bc6 0x1c74177830f062e))) (q (q (w 0x8241a383ed07d2 0x116c1918b99088e 0x1834315863d0c82 0x199c5b385bb0b86) (w 0x2e8a3e2c66b0f8a 0x1c9439189371226 0x1f125ccc2091706 0xdbc601855b1802)) (q (w 0x2e3a3e2ca8901e2 0x4440664b8f916e 0x1a8c35684770292 0xa2c14787630866) (w 0x4460788323051a 0x2e6a600c10f06d1 0xd2a601c7230d66 0x30165cd8705120a)))) (q (q (q (w 0x2222603c0f106de 0xe4c1d98c099796 0x9bc087823d06ce 0x259c53286b30262) (w 0x2e0c38e87250e46 0x21dc442832300ce 0xdbc603820110f2 0x188c2b8855b01e2)) (q (w 0xecc4b38c08980f 0x2e0c1f5871d0726 0x21e443b88850646 0x15c460382ef05fa) (w 0x2a243e2862306de 0x301e24a83649513 0x1f145448b1f1809 0x15f41b780f10e12))) (q (q (w 0x301417e8bfe980b 0x1c9439189371226 0x1f145448b1f0696 0x15f438480f106de) (w 0xfa41d88aa88afb 0x1a7c35e470987da 0xab4154807d051e 0x2a260d4812e8f8b)) (q (w 0xaa403d80790221 0x1c5c3928077055a 0x8041b78a4d0e46 0xd1c3048a7080ef) (w 0x1e643cb8727126e 0x15f45c440798a52 0xe4c2e4868a8223 0x2c7e4d083428afb))))))))) (q (q (q (q (q (q (q (q (w 0x2e2631f85b70cd1 0x12e25ffc9750bd9 0x24ca602c14509ca 0x1e243854c098112) (w 0x30361d0867a9817 0x6a435685d50be5 0x11d425e8484981f 0x165428285269823)) (q (w 0x174430d86769827 0x305e3d08722982b 0x17d260cc6ff0485 0x1d4420d4c1b8ade) (w 0x29fc52b8a01181e 0x1e845ce80670ade 0x1c943918a650eb6 0x3c41b788df103e))) (q (q (w 0x3c41b783450ea3 0x22b444d8323107e 0x3c41b78b98981f 0xe4c1f24b998646) (w 0x295c0d486cf174e 0x29943ad806714fe 0x207c38e872512ce 0x2e0c31c80f106de)) (q (w 0x303c17782f5060e 0x226c191883f06de 0xe645fc4c0f915a 0x303c45e8305126a) (w 0x226c078836f115a 0xc145ea4bf9907e 0x23c434b8bd5917a 0x3c41b788ad17f2)))) (q (q (q (w 0x23a25fcc83f1136 0xdbc5c14b999732 0x1d463a88c0f8646 0x2f2c47689851731) (w 0x1d4417783eb0726 0x1d46607871d12ce 0x19c1378b050261 0xfac17786230ab6)) (q (w 0x1acc3a888f10766 0x303c392872314ca 0x2f5441f80f106de 0x226c1b780f117f2) (w 0x6a3a8c8ad107e 0x8dc1118b0581fa 0x2e661968993069e 0xd3c0f2803d1609))) (q (q (w 0x243c4d98ba2960b 0x19c20384290eaa 0x20fc2b58bd717ab 0x23b42b88ba897f3) (w 0x1e1c3d085f30ba2 0x6bc265856f09fe 0x2fe44748b9910b2 0x2faa5fcc83f16fe)) (q (w 0x1b7c38380670ade 0x2a625f5c3d50e82 0x3f442c8a99835e 0x8c410f88e90036) (w 0x2dfc4c9834f0466 0x20fc5fc82fd110e 0x2f2445e4bf9865a 0x2fe44788697183b))))) (q (q (q (q (w 0x156c5ea4bf9907e 0x2f742f94bd597ae 0x30862e88bde983f 0x26145cc88ed10b2) (w 0x188c2ad8bd511d2 0xbbc1f64b7f96fe 0x23c41d983e89733 0x2fe441f8b9916fe)) (q (w 0x44441f8751183a 0x26142e8886e8223 0x1694331886d08b6 0x1d462fa85f30b26) (w 0x21ca5bfc639170d 0x26144378b7f1786 0x259c39383491602 0x3c43a887b10f7a))) (q (q (w 0x21ac384885d0ab6 0xc8c34c86230ff2 0x21ca3a8c6991732 0x2dfe1b68693167e) (w 0x13f4439845b16bd 0x1e240dd8a8b07ae 0x24d4482873f0e4a 0x2f2a5c3c36d01e2)) (q (w 0x2dfc5c34b998732 0x1d46078875110c6 0x3c00c80170f15 0x2e1e1cc867a96ff) (w 0x1d8a3a8c7511051 0x13a43674bc38b46 0x13f418482f717ab 0x1e0c5cc83d90842)))) (q (q (q (w 0x243c4b387470eb2 0x121c3b487730ede 0x2fe61cc84070ad2 0x217424382ff14d9) (w 0x27e429a82330802 0x143424786190cba 0xcb443587f9175a 0x29b630f869910c6)) (q (w 0x164c42e82330a79 0x121c2f582ff0802 0x1d1c48787a107b2 0x17443f687e50fd2) (w 0x29b443785631732 0xe643fb8bf910da 0x1a64431869310e6 0x2ec43cb4a6d8c3e))) (q (q (w 0x21a41a681f50a52 0x18141cc863910ca 0x2e825d8c569080e 0x15fe18482f70afe) (w 0x287c47a852509fa 0x243c4d9878907b2 0x1f943f587470e62 0x15a45d88b990fda)) (q (w 0x21943fb8869080e 0x181430483990376 0xf6426589109743 0x217407e82ff1086) (w 0x8dc119840107f2 0x27e43c882510a6a 0x125430c83650cba 0x21ac3fc8bad0a1a)))))) (q (q (q (q (q (w 0x187c34c8863065a 0x13fc2bf85ea8f23 0x1e841ec8a1f09fa 0x1fa43a387310f12) (w 0x2e642e887ed0fd6 0x21b43c8886f0ac6 0x29b423986091742 0xcb443287f710d2)) (q (w 0x1a4c43981bb0732 0x21722bfc69910c6 0x1d1c1ec82ff1782 0x15c44378b990fda) (w 0x2e845fc47918732 0x189c3c8c79110da 0xcb453987f70afe 0x218c34988730376))) (q (q (w 0x1e422bfc8610d32 0x2efc0dd8a730fee 0x217c311832d1052 0x20a42bf84610ea2) (w 0x1186430875110be 0xd522bfc0f11515 0x1e4608287518462 0x2dfa488c5c90aa5)) (q (w 0x118443849f990d6 0x10343a441118222 0x19e2230cc130a56 0x29b631c839f0baa) (w 0x7e42838b15128d 0x18e42748c0c94e7 0xfd41fb89469517 0x11ac234867696ff)))) (q (q (q (w 0x6040c1867a9743 0x1b4e3698112975b 0x139c2554bb188ee 0x19a2255c475097a) (w 0xe541ea4bbf8b7e 0xfc42434bf985e6 0xe4c5d34c0d87ea 0x308e26384f4983b)) (q (w 0x17b2612c46909f9 0xb4c16b82690a46 0xffc30c4c2785ea 0x11ac2f94c2987fa) (w 0x30b6196834e9857 0x30be02480470265 0x2db2618c4bd09f1 0x173c3b14c338732))) (q (q (w 0x173e35086a30d8e 0x30d607e81050f85 0x13fa61bc1b507ad 0x19045b441b38366) (w 0x4d25b4c8390c7e 0x228a61cc061036e 0x149a61dc0fd020a 0x20343b141f983f2)) (q (w 0xbf41828878987b 0x31062dd8b90987f 0x2e42621c3231705 0x1512622c63f0c82) (w 0x43c55f4c47847a 0xbec1384abf84da 0x18fc3208b8e85f7 0x20e40078b689893))))) (q (q (q (q (w 0xf525b4c6410c7e 0x31361cc8c4b860a 0x19ea627c1bb07ad 0x5c00d4c5189ca) (w 0x314e4708019001e 0x31562f685c90b21 0x1aac23b80e3090d 0x168c2ca85230866)) (q (w 0x11842d1874898af 0x16c10144619826 0x80e031813480b7 0x27e262cc1e506c1) (w 0x316e5c486410b7a 0x235c46388171319 0x1fec43d898c98bb 0x30344c6487f90fe))) (q (q (w 0x141c0fc4c5f97fa 0x318623585ea83f3 0x318e1fa83f10905 0x2112632c46909e9) (w 0x8cc111876101fa 0xcb4616834d046e 0x13442d3865298cf 0x31ae033842698d3)) (q (w 0x2aa2636c3b306c5 0x19e2637c3e5166a 0x6dc1ee4c718b9a 0x7dc35041b78606) (w 0x1f0a63ac6c718e7 0x82c5404c778666 0x31e64d9890f081e 0x31ee179839b07a9)))) (q (q (q (w 0x2cf630484771679 0x31f63b185070d45 0x4c263fc5050a49 0x5f41bc4c8182fe) (w 0xcac23b86cc82fb 0xca428386cc9907 0xe5c0be83d68d9b 0x5fc0c584f882fb)) (q (w 0x321e2828bec990b 0x250a644c477090d 0x3f43db4943862e 0x1db42414c8b90ae) (w 0x1db42454c8d8fb2 0x52c2554c8f8fb2 0x24b6264892c8297 0xfa2648cb0307d1))) (q (q (w 0x2b0a649c3b30d2e 0x7d406f85270c0a 0x32561968993069e 0xd3c01e821f17b5) (w 0x1f625edc32d1326 0x132432984290eae 0x1db43c98c94992f 0x325626486530fb2)) (q (w 0x2f5264cc6970c45 0x13d417a83070ba2 0x1e2452b85f50bd6 0x1f6c3ee87570f42) (w 0x2f562b786530fb2 0x15ac0338407192d 0x6bc4c74c9b8b42 0x327e0dc898e993b))))))) (q (q (q (q (q (q (w 0x32863b3897b1939 0x1dba4adc30512b5 0xcb41a84ca38eb2 0x13246478652994b) (w 0x215c0828c8a991f 0x21145bd87609917 0x41c3578618994f 0x264c61682370a5e)) (q (w 0x1d82297c32d0ae2 0xccc1988233046e 0x329a357c34f06aa 0x32a611982370446) (w 0x29b24cbc99709e9 0x195a5dac2f5176a 0x323623a84c3191a 0x32ae29286050905))) (q (q (w 0x4c2656c4070ada 0x16bc5f64caf929a 0x32c649c89d697db 0x82c3554c0f981e) (w 0x11dc58a843314e6 0x16b42cd86090bf6 0x23d46568c8d0906 0x1db43e984070ada)) (q (w 0x132432b87d90f26 0x3044201898c8417 0x7d413345ad8916 0x37c1b28ca5047a) (w 0xcb40998135021e 0x195449c834294e7 0x32362d08209162b 0x1954659c9770bd5)))) (q (q (q (w 0x244c3ed8654996b 0xd3c10f8c3a996f 0x1e1265cc32d1326 0x25dc2f64cbb8dbe) (w 0x32bc5614cbd944a 0x2f04445836f01e2 0x185c23985a910ee 0x127424b8bd5021e)) (q (w 0x174430d899709ca 0x22a42b888ab083a 0x18b426480671936 0x201430f8697115e) (w 0x25d42f54cbf9006 0x2e2c2144cc18cee 0x101c2ff85251987 0x331603385a11936))) (q (q (w 0x331e31684c917a9 0xcc429d803f1145 0x8cc1aa86150666 0x260c32d4cc99782) (w 0xcdc19c83f89307 0x16762ce8c869997 0xd841b18253146d 0x1ae453f4a379606)) (q (w 0x2f2c4564c878f1a 0xecc1d388ed11e2 0x23a41b185710726 0x243c09688f5021e) (w 0x1e343c189670d72 0xcb403384ff0f02 0xdbc1b8889b117a 0x333626581af01d6))))) (q (q (q (q (w 0x333e2bb8a9111d1 0x13fa5f2cbe512c9 0x21c46668c87990e 0x132c0d780eb199e) (w 0x15143028bd8999b 0x6bc0758a90999f 0x82403c4cd18996 0x1fc35f86c680f3)) (q (w 0x1fe0b08163030a 0xd1a35fc53f0af1 0x1e4303860513d6 0x31d203cc36f0412) (w 0xcd44f749eb840e 0x334e4c9889a98eb 0x41a66ac32d06c1 0x243c5104cd7807a))) (q (q (w 0x8944c94a21920a 0x336e1128a4299b3 0xe2a66ec1ed0541 0x2ce266fc33d02aa) (w 0x337c00d8b398676 0x338e108834699c3 0x2c9a66ec2e119b9 0x3b44ef83dd0046)) (q (w 0x23d44e4852a81db 0x1a2a593c4070ada 0x21e2672c2e705d2 0x26846214bdb97b6) (w 0x1952673c36d07ae 0xbfc2d483d91256 0x33ae3d0874299d3 0x33be1ec8ced8bea)))) (q (q (q (w 0x33c60dd836d15b9 0xf5a679c94b0689 0x8dc4514cf58356 0x33e6286855499ef) (w 0x229c2db85bd16c9 0x88411a844299f7 0x33fe34c862499fb 0x2e6a680cceb07b9)) (q (w 0x1e1a681c371060a 0x1a4c3124d058eb2 0x13fc5ee85f49a0f 0x8ac10d88a297bb) (w 0xcc467b83549a13 0x1a2a67bc34f0666 0x22bc22d8d0b8d26 0x2dcc1c985c90ba2))) (q (q (w 0xc141b881bb16ee 0x6bc0974d0d8aca 0xa0c05f80709a1f 0x19d427e4d118502) (w 0x1d043c285f307b6 0x4d437086df0f42 0x6ec18280670ade 0x132c0da8bdc9a27)) (q (w 0x344e1b88d1297bb 0x4ba68ac63f16c9 0x25360d68485129a 0x2e0a68bc0f100f1) (w 0xbf45cd4d19920a 0x179e2f385269a37 0x21dc3cc870d172d 0x228c2c982310a56)))))) (q (q (q (q (q (w 0xcc40fa84070cca 0xd5445486110666 0x1a6406f8cf7069e 0x2e5e03388f70ab6) (w 0x264c67b82231875 0x347631f866499ef 0x135c26c8cfb16ca 0x190467d4d1f914e)) (q (w 0x347e68f86670cd6 0x32e40fa89b710ed 0x101c03c888b1326 0x2d644248d1f1152) (w 0x1e634c88f70ab6 0x1e40788b971115 0x3c4616888a80f3 0x248c6844b9781be))) (q (q (w 0xfb2491cc2d04ea 0xf9a690c1cb0632 0x324458181c31372 0x2c08649b99a42) (w 0x2a6442441098212 0x1a6445388051372 0x2e5c47b85771152 0x135c26c8d14821b)) (q (w 0x2a66453866b0cca 0x1e603c810d10c1 0x34845b289f31645 0x199c2bc84d709b2) (w 0x2c8e45388051a3e 0x1a3434483b517d1 0x6bc26584f709ca 0x22bc22d8b231092)))) (q (q (q (w 0x23dc2ad853f141e 0x2c8e3da87850d32 0xdbc30c832d1115 0x14b4430864108f2) (w 0x14aa648c57719f6 0x222c4c981f51986 0x156c430836f00ce 0x27da661c40711ee)) (q (w 0x15d44558b230f26 0x156c64888a91986 0x330a591c07911ee 0x183c3324c91821a) (w 0xdbc4458cf70a5e 0x22a4297c57710c2 0x48c47b8b231922 0x14ba591c69900f2))) (q (q (w 0x14be09188f70d32 0x32463b787590851 0x19ac25d8cc391ea 0x1a644308067172e) (w 0x22a420388f70ab6 0x2c8c2c9810d0a5e 0x247c417407980f2 0x1e634c8079021b)) (q (w 0x150a297c3b50bc1 0x34042fa479b8f36 0x227c1b881bb060a 0x2122591c10d00f2) (w 0x2c8c2c98a9916b2 0x2c8e03c889f06e2 0x17cc137854114ad 0x2e5e2b888ab00ce))))) (q (q (q (q (w 0x9bc52b85411155 0x150603385f31752 0x43267bc90f0909 0xd12086c56f1646) (w 0x15bc2f94b239342 0x345627286889a03 0x188a68fc79b0be5 0x15d43114d238ab6)) (q (w 0x13f44d6878c9a4b 0x1a2434584e50726 0x17242e888af08b6 0x4344308d251156) (w 0x227c48f882f0376 0x164c54c49ad80f2 0x26cc5ef89f71092 0x20bc4d685f30f66))) (q (q (w 0x188c2bb88a9123e 0x218469288ab0ac6 0x12ec5b349ad821a 0x101c510878309fe) (w 0x22a44d682ff10ee 0x43443086230aee 0x1e444f836d0376 0x288466c888a9443)) (q (w 0x227c4d682ff10ee 0x436086886100f2 0x4344d6c4a1105d 0x10420a410d8c4a) (w 0x12f426389e29443 0x2a661048baa93c7 0x253a5b3c0e9150d 0xbbc2f9494f81e2)))) (q (q (q (w 0x349e31b86769757 0x7d402b82ef04fd 0x1e8429484290be6 0x1fac3f489b30eb6) (w 0x106c52b4d298fca 0x34ae3b180650e9a 0x34b63f6874707a9 0x15c2134d2f860a)) (q (w 0x46c24e81410832 0x2f1c1ed882f0346 0x1ef43da87470eae 0x22bc33e84e51a02) (w 0x1082698c3050ab6 0x34ce5cf86cf080a 0x106c69ac4070841 0x263269cc7571a6f))) (q (q (w 0x34e43a04d3b8c6e 0x6f4354874d07aa 0x156c40188a50356 0x34c42e885d5060a) (w 0x227c31388af1a5e 0x34f6086869300f2 0x12942748d2b1a65 0x17d427f84fd0b46)) (q (w 0x1d143ab87a10f12 0x34f41ed87410e86 0x34c42e885d50b9a 0x200c45088a51a5e) (w 0x1a4c313855b115e 0x1e444f810d060a 0x1394596882e9a57 0x259c3a3867d178e)))))))) (q (q (q (q (q (q (q (w 0x174468087b10f7a 0x22a42b888ab083a 0x22bc40283051a56 0x1a4c03c889f0c4e) (w 0x13cc47e4bc7821a 0x2e9c33e83db0c02 0x1ecc4b38747121e 0x17442f987b10f7a)) (q (w 0x283c4da85249a57 0x101628185a3080a 0x2e9c33e8635173d 0x101c6944d2f8ba2) (w 0x1fa43ba8545047a 0xc2417b84051a5e 0x174430d85031a56 0x15d42bb88ab1152))) (q (q (w 0x22844528bc710c2 0x189c2ad88af1006 0x4343498079113e 0x13f41e785f2978f) (w 0x1fac3f487890f42 0xc2460f84fc9a57 0x1e246114c1f837a 0x21841828d010f76)) (q (w 0x263420288a90aee 0x19dc31a8637183e 0x200c45088a51a56 0x17441cd839d0ab6) (w 0x26cc63f4d2b8c36 0x2e7c2a285950f3a 0x10142818407015a 0x15dc12488a90156)))) (q (q (q (w 0xd84686823d10c2 0x46c0908617105e 0x34ac272849d092e 0x14fc2e8861b083a) (w 0x201440188a1114a 0xe4c313855b114e 0x1e444f8bc70736 0x31fe0868693115e)) (q (w 0x16542c081f90525 0x34cc38785050b3a 0x6f41ee42938d8e 0x26cc3ab82930b03) (w 0x1ef43d987b50e8e 0x19bc33a8d010f62 0xe7440188a1114a 0x34da149c3050736))) (q (q (w 0x1ed45fa87570e9a 0x200c4528d01183e 0x34e43da459d860a 0x31fc45585711152) (w 0x2fd43a686270ab6 0x22bc4018bc7114a 0x1e444f810d0d26 0x1d6c20d84208cdf)) (q (w 0x147c12182690e16 0x1bfc3a685070a3a 0xd0c205880c8a3b 0x32e444582090a52) (w 0x200c45081b51092 0x21842b888a90ab6 0x189c63f88ab0aea 0x1e32205c079113e))))) (q (q (q (q (w 0x147420584fd1312 0x19bc2fa85a510ee 0xc141cd89051366 0x22a42ba88610526) (w 0x156c63f88ab0ae2 0x2f1c4528bf50c4e 0x43434988af1006 0x2632205c079113e)) (q (w 0x13d42fa85a3097a 0x229420587830f66 0xe6c1ce88031142 0xa4c2ce85cd060a) (w 0x15c4454857510c2 0x156c5e38c7f1156 0x22bc03c889f0c4e 0x17d2205c10d0d26))) (q (q (w 0x1e8413884290a46 0x1e143c3870d0eae 0x6f403284fd0f1a 0x218418282930816) (w 0x22ac2b885751152 0x189c2ad88af18fe 0x4343498079113e 0x16545e14293978e)) (q (w 0x2dc409a440b8e9a 0x1eec35c87570f12 0x22a228ec7bd0f6a 0x1dac3a184071752) (w 0x174433a88ab07b6 0xc24031851d0be6 0x3414210451f8376 0x2e7c263840309fe)))) (q (q (q (w 0x17442ea85cd0d9e 0xbdc367459d89d2 0x1d643d084210be6 0xe6c17b83da8cdf) (w 0x26261148bce8ed7 0x165443088771152 0x17ac18282ff0b26 0x10843ab87b50be6)) (q (w 0x131c3b586cf173e 0x19bc3a1878709fe 0x200c2ce84e91156 0x1d4a337c8a51142) (w 0x2dc62108543124e 0xa045a7cb4f10ed 0x8f417782ff0b2a 0x1ed42a285f30bd6))) (q (q (w 0x14243a98757124e 0x182c23e812e9787 0x9041b381e1021e 0xa1a0f0c6e1047a) (w 0xbbc17f8595169e 0x249c3d885f30bd6 0x10a402b81e10a8a 0x18d428483931786)) (q (w 0x131c37f87491a5e 0x1dac27f86a90d8e 0x22943a187870fd2 0x186c0dd88031142) (w 0x118445441e190c2 0x21dc36381f50452 0xbbc17f82f7050e 0x1e8421485f300ae)))))) (q (q (q (q (q (w 0x21840f087591226 0x139c274866f1a1a 0x6ec30f851f0b3a 0x1e444f84a1105e) (w 0x43434988af0526 0x78645288a11006 0xbfc2c98af710ed 0x2e7a120c5f30bd6)) (q (w 0x107c3b585430a12 0x1ef428e89270e8e 0x343443082410f62 0x6ec28f859d0c36) (w 0x1a4c4578079113e 0x22944508803021a 0x101c45484030802 0x218411788a288c3))) (q (q (w 0x186403380db03d2 0x17ac23c84b90a3a 0x164c67d86610cba 0x22ac28685350a72) (w 0x100420388a908c2 0x6ec28f859d03c2 0x229427284a1105e 0x1a4c45788031142)) (q (w 0xa4c30f8079113e 0x90445440db821a 0xc144308401080e 0x19fc45441e18be6) (w 0x8f412682291156 0x10a2120c285050e 0x21dc120805703c2 0xbbc18282ff10c2)))) (q (q (q (w 0x1d5c3c089270be6 0x13f43c387a10f0a 0x106469a88a883c3 0x9062a985570a1a) (w 0x9041268a9310c1 0x7842e485d11156 0x1e343c287470eae 0x18d469d41e189fa)) (q (w 0x7840dd89ac8483 0x227c34988af01b6 0x434149861f00f2 0x786116888a81b7) (w 0x175417b8d2d0cf9 0x12541b344618736 0x9341ed85550726 0xc2427e878d0e8e))) (q (q (w 0x229423086c7037a 0x1186454850d1006 0xd9c28ec4950aa9 0x16761c9824d0a3f) (w 0x1e2409a8b6f0845 0x1d043a286df0eae 0x6ec184806307b6 0x222c0788abc8c17)) (q (w 0x164c5e781f5045a 0x1d0c48287a10be2 0x175417b876b0e7e 0x6ec2ce860b173e) (w 0x1184250841b105e 0x22943b187490e9a 0x143445788031142 0x21da230c8ab1152))))) (q (q (q (q (w 0x164c2cc8bcf0452 0xf6c67585f08c17 0x19fe2df89888cdf 0x167441781bb0cdd) (w 0x19fc43b82ff0942 0x143423085cd0c16 0x15bc45488ab10c2 0x1a4c45785690ac6)) (q (w 0xa4c30f8079113e 0x13d2230c0db021a 0x100429a460b897a 0x22ac241850d19f6) (w 0x158c25e84751152 0x182c3c1890f0ad2 0x1a4c45784a309ce 0x36c08682930c3e))) (q (q (w 0x1d1c17f83da8c17 0x19fc3c6859d10ee 0x22ac43084ff0a1a 0x158c2b784c71152) (w 0x128441781bb0ad2 0xa4c30f8079113e 0xf6a149c0db021a 0x259c3a3867d0bd2)) (q (w 0x13f42cec7810f1a 0x11841ce84e90356 0x227c06d860b0526 0x43434988af00f2) (w 0x27844d288a281b7 0x1f2149c34d0462 0x21da230c6b50d7a 0x222c1968293178a)))) (q (q (q (w 0x21841b8836b105e 0x156c2b885751152 0x36c03c889f0c4e 0x182e51085348527) (w 0x93452d46bd979e 0xdc41b688611116 0x1bfe24a84a1105e 0x229c1b8895710c1)) (q (w 0x1bfc4d6836d1116 0x1e444f82930c3e 0xa4e06d810d0d26 0xd3237fcc3b069d) (w 0xbfc43b874d844a 0x2124250882f17be 0x1e444f82450dfe 0x158c34988af0ba2))) (q (q (w 0x26b24c4c32d021a 0x227c4c4886106e2 0xa024c4c0db00f2 0x20bc1b888611a12) (w 0xf1c250811f05ba 0x26241b08365033a 0x189c06d889f065a 0x22ac086869300f2)) (q (w 0xdb44d649898526 0x227c31389891116 0x2cd24c4c0db00f2 0x126c57286170342) (w 0x139427e49a5893a 0x222c6848992935b 0x20bc1b8836d10c2 0x229c4d2811b023e))))))) (q (q (q (q (q (w 0x2624402841d0c3e 0x43434980db0526 0x313a03cc079113e 0x16f420a40db9646) (w 0x43628885390a6e 0xa4e334860d0a6d 0x262620a85bd08ae 0x70c510caa907cd)) (q (w 0x2a4e64983b30d2e 0x189434b841d1349 0x2af625088a7100a 0x222a572cb3306c5) (w 0x7d41048b239326 0xdc45cb4b338a4e 0x15dc43083050ab6 0x1e843a087570e0e))) (q (q (w 0x1e5432d4b4f8e86 0x1c3454b826e96df 0x2e5e3428498952f 0x2f0e19c83371145) (w 0x2a825a8c55d16a1 0x2a862ae861b0ba2 0x133c4458cb91091 0x2fb432d820910ee)) (q (w 0x1ecc4d989290a4e 0x1a5c44f83050bea 0x16842ff862d115e 0x13d25e2c079115a) (w 0x5025e3c65312f6 0xf8458188a300d2 0xd941b38339066e 0x1a5c4d28abd0a9a)))) (q (q (q (w 0x228e08d88a7100a 0x16841828bc5155d 0x15c42ba88a910c2 0x2af62ad8079115a) (w 0x127430b868506c5 0x10745e2c11b12da 0x2af403c88050d36 0x128431388a3113e)) (q (w 0x263c3c48796900b 0x22a4451c5a113ee 0x156c03c88ad0aee 0x140c5994bed9156) (w 0x2d3c4d988a90b42 0xdc418283dd0e7e 0x2af44558bed10c2 0x2014417855b0376))) (q (q (w 0x196a55ec079115a 0x1324599c98f12f6 0x201441785a10376 0x2c625a7c079115a) (w 0x180443b84830452 0x196c32b85930b52 0x21843c1890f1252 0x22b42648bc9131e)) (q (w 0x150258cc1bb00f2 0x20ba2a0c7a10ade 0x22a455e88051632 0x26ec6814abd969e) (w 0x150417a8b9e9633 0x2f5445484030b2e 0x19c64d84f50852 0x22844528cbf0ade))))) (q (q (q (q (w 0x1a5c457862d1006 0x1f7c38687db0992 0x1e2464f87d90eae 0x150603c88ad0fba) (w 0x8a45d38bcf1155 0x16a45cf88770596 0x22942c985a70b2e 0x22b431688031142)) (q (w 0x3c457c4b4f80f2 0xb2c63386791116 0xa025eac5d505e2 0x17f41268b8303c2) (w 0x17ac2b186791156 0x2fb6201842083c3 0x17342f486cf131a 0x1cdc1d181e1174e))) (q (q (w 0x139c5a78bd5071a 0x327427f84f50352 0x200c45088a50aee 0x1f7c39387d312ce) (w 0x1f6c3d087d90eae 0x21843ee8789193e 0x22bc31686570a82 0x1e445684c90d2e)) (q (w 0x20144178abd113e 0x7d435d41e185de 0x16842ba824d0502 0x27da2f4c079115a) (w 0x17a445587378aba 0xbbc0f088a90b42 0x150443087d90f26 0x1a5c457862d0cae)))) (q (q (q (w 0x227c03c88ad0992 0x786402882f157a 0x17a62d08569155d 0x1724455850d1459) (w 0x22a455785f10ac6 0x158c4554a2d8bd2 0x175411485f3179e 0x165c2d4898d10ee)) (q (w 0x15dc51685930b4e 0x17a40d484e71152 0x21840f084ff09ea 0x1e843c48c9f0a82) (w 0x229432b87db0fba 0x201441788031142 0x132434b88af0c5a 0x1e44568abd113e))) (w 0x3c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1134996176338190460),(20,841880227769477501349567528973),(23,129659803073003585993244677),(34,89070240825351),(45,732891937394506636878170759173),(56,83572548509828),(57,92368641532036),(59,1204362755334056931519491046516668190142177286),(60,16980066362),(63,25942680003083386629978382538154258800297690316804),(75,14942214005766452543494),(102,129660319644891343849947155),(109,19647332217233583619907604),(118,19647110842791150236147717),(132,98966516727957),(134,9335097462315671642244),(136,8117405154332609020028),(137,152834129715218),(156,53198971810228306418278551),(165,15237582629113082372125),(190,792376530320781444725915140127),(217,193520220741649),(219,11806208971938969362449),(232,105563922071704),(235,169883070341212),(240,141299726893112),(241,124825206662251983023669283),(252,13134568226422339739683),(257,10330428900450345582609),(261,37783433323417594587586566),(266,2028404381750012634529708617285636),(288,2576170576490284032236265043787782),(289,1324114368627269666),(293,9408884439714182324393),(298,1035923583082487970),(329,9335115478367811109028),(381,732891937394493123879929782280),(390,62266690270133665270054970),(431,12752142471),(448,57733107761610763644657804),(451,104466155389082),(454,14794640053176776130566),(469,7600927858112328761478),(477,102815747006621),(489,160950945523554989120541605908),(503,89070240825411),(508,887298196832829572),(509,109412279795844),(510,950348591616016516),(511,1022406185653944452),(514,572014334193737805),(517,12064661572096807780418),(521,15302492357),(522,13691822212),(523,15302434948),(525,21878325319),(526,15436669062),(537,15053020595190753755202),(539,923326993851793540),(544,986377388634980484),(545,1058434982672908420),(547,128657491853447),(556,1044961022799282308),(557,16980598910),(560,1582216129874555527191914881269764),(597,1860056473280405530),(600,1153061707172241598),(603,17047478427),(623,16913244316),(625,1071984270167023814),(629,1576329145188302878),(632,139652943790238),(652,1053968771944571042),(654,8560329705974532456599),(655,8560329705974532653222),(663,9408915966561109942463),(702,1153061709117513791),(703,38385793115237226436100121),(704,1441187618644951057),(709,9445881505702812696745),(718,874024055004490868137346400288),(726,56494339984081455392646594127433170950),(743,151100326310065394000640701755082638671876),(751,139654017663206),(752,131407344877742),(753,139654017663150),(754,139654017630382),(755,107598493591316253230112804),(756,68727664844848),(773,8707908163813707972773),(782,218261514805350),(784,140752992379033),(823,33249444828890287965601824),(830,1720444884026638398),(831,1139537714687090857),(846,12752142483),(847,14352044320389790793794),(848,14499438098204019703812),(849,14647012050793696116740),(850,1582191371073917402547305542893572),(851,14794766178158820032578),(852,14610172612439680614406),(853,15089733908562725355524),(854,15089787958356128956422),(855,125906229297196),(856,93394131737694472273362980),(857,3481897),(858,14351918195407746891782),(859,10330469446041131466772),(860,3547417),(861,195720318328868),(862,8707908164913421107404),(863,128108406833255),(865,3350797),(866,126035018195834416413818922),(867,14462598659850004201478),(868,128452869835063674763231274),(869,193137991266184144307630505990),(870,126035018231859363464044579),(871,3763455571901072670726),(872,215512735735910),(873,19948530537359028045004804),(874,3252503),(876,3350807),(879,3449113),(881,3121433),(882,208915598884965),(883,3219739),(884,3318043),(885,3416349),(886,3547421),(887,1582186419313723367543556622385158),(890,219910782247014),(891,13134568226422339821604),(892,3252517),(895,6863004044819915055162),(897,2941225),(899,3449129),(900,9445660813377011974278),(902,3547433),(903,3219755),(905,3416365),(907,3481901),(908,3547437),(911,169881795076132),(912,837765198806908986),(915,3547445),(917,3383611),(920,3547451),(923,195720318345317),(925,89070240825423),(931,3547457),(932,14499618272979467206722),(934,99517749108905),(935,3285319),(936,99517413359749),(939,3449161),(940,3481929),(941,3514697),(943,1076457628526428294),(944,774708206148550700),(945,14610298737421724516418),(946,104465551401123),(947,208915598368797),(949,11806488200064675471392),(950,3449173),(952,187475122028636),(954,3481959),(958,113810326306948),(964,3514721),(965,756693807639068712),(968,99517413433477),(969,3449189),(970,3121509),(973,111527760786504077349240902),(975,3449191),(976,3481969),(978,1144003375592931454),(979,1026909785281298532),(980,729668911339962396),(983,208915733127260),(987,1035916984536039526),(988,810737003167514676),(991,37783433399989785114329138),(992,864780198695960640),(993,729666712316706840),(994,27404360062709763976092039114932252269254893764612),(995,463041867043928677747883294852),(996,66195699228919954670665860),(997,1126002722589589651),(998,8154447271713762754692),(999,1126002722589663386),(1000,510089633756239082487679156358),(1002,15385147566807795408932),(1003,1026913082406707240),(1008,4685936901221933056048),(1009,510089633756252594936701231238),(1018,62870636635070970534658181),(1022,1148522371134931114),(1026,141299727671354),(1029,17114292394),(1030,14647012061241271173124),(1031,120409476784285),(1050,71636086715060426458071173),(1063,986391134744920196),(1075,8191345281055680061594),(1086,65894058146394448495747219),(1087,425883413369146834369548369936),(1096,539804124335263322077496975523),(1105,563007134938996768),(1113,869299193298362528),(1121,62266800995634103197048966),(1122,12949965645805820968966),(1124,170159296017521807157260311221817112133638),(1126,6494033130150792765585),(1128,3407558715987607596069618431606788),(1130,797232803100295327),(1145,1441187619047669805),(1146,186923755470868),(1147,16980443329),(1148,21542699040),(1149,186923755470930),(1150,12544812893098291642426),(1151,23622582301),(1152,71333670855769177309012108),(1153,1582186420220897410657437207363590),(1154,3416373),(1155,9224358427989453914269),(1156,208915598770235),(1157,3449141),(1158,2150158270771006118228631549427716),(1159,3416405),(1160,1044962122310926447),(1161,3481957),(1162,2924853),(1163,11400574283493642354724),(1164,414366903604477984),(1165,1053968771944571045),(1166,1026915284316102803),(1167,2097305),(1168,11946737811),(1169,70426791996596969811517498),(1170,127006345150633),(1171,3383655),(1172,3416445),(1173,3121473),(1174,4612235493320216215577),(1175,2629917),(1176,1715907196317270048),(1177,71335257271255916770336908),(1178,1387141124581662740),(1179,3514709),(1180,3121461),(1181,17181769881),(1182,186930197839892),(1183,11363649243757330972717),(1184,11363446580124630491177),(1185,8707732492637753811089),(1186,1062977070778040357),(1187,15237560108916392214578),(1188,208915598884893),(1189,2793781),(1190,227805752606141017585491296276),(1191,2066274049578124967961),(1192,11843381719552337231934),(1193,140754468946029),(1194,131404391661743),(1195,76775349875223930735075497),(1196,125906229543081),(1197,11806208971938969395225),(1198,13577375654783514107952),(1199,1071983720276500646),(1200,124825944802264998271008806),(1201,1139534964633067698),(1202,12752167062),(1203,3383679),(1204,193520355254301),(1205,1062975421308805284),(1206,118761350283417),(1207,12752142489),(1208,12752216217),(1209,15235195044),(1210,3137905),(1211,3121521),(1212,22884876320),(1213,3121505),(1214,209463274078240),(1215,2892097),(1216,176477925244960),(1217,37782916774043986577195040),(1218,17181761765),(1219,140204713017537),(1220,9335097462317886242948),(1221,1135036313546358940),(1222,2150158270771006118235229424582662),(1223,23623344160),(1224,9371999959316109738182),(1225,1482916),(1226,3137889),(1227,4686022498755334094940),(1228,38387453349228756796334128),(1229,1157524068602740788),(1230,140754468831411),(1231,8449419526611707265068),(1232,2629941),(1233,1153060609606852781),(1234,1144033066433953942),(1235,12147957907),(1236,2318615),(1237,1035933474190286912),(1238,23624146976),(1239,12148048035),(1240,99517749076131),(1241,3416421),(1242,3023205),(1243,3837377668280366735396),(1244,9445660813376743514246),(1245,1337599879211679769),(1246,1044941228167471240),(1247,7600860287622760759430),(1248,927846538478362758),(1249,137451705688218),(1250,106114617491606),(1251,106114617516182),(1252,2924885),(1253,27918041120),(1254,1153061709118554305),(1255,15975132598552018321428),(1256,11342733462),(1257,1607853794636169308),(1258,4612100386980058398740),(1259,208915598639163),(1260,1711437685778587693),(1261,1153061709319864540),(1262,1153060609606910045),(1263,19647110842791150504640532),(1264,12148121763),(1265,262471398731796000620362768390),(1266,1062977070912282820),(1267,1391648022743875616),(1268,619032286222284303674125713542),(1269,12961311729172319095035640455412973574),(1270,7600819758525186179206),(1271,106115422896278),(1272,1044931881915932808),(1273,9408767325230800699526),(1274,3137917),(1275,1603340847951962213),(1276,1053962173263708200),(1277,6085460710890110692861538700902412),(1278,140200283357334),(1279,62266210636771150550663302),(1280,1391682110758453289),(1281,9224214307853240131738),(1282,186923754954772),(1283,9408767324131020636294),(1284,140204713132252),(1285,137451504263341),(1286,196270074167344),(1287,1657394489109315687),(1288,1126002723126501533),(1289,75565464626740940365758598),(1290,208915598639155),(1291,3121493),(1292,1076487866035806344),(1293,257522057164172480577295237156),(1294,1720444882952634419),(1295,11585127269531094761514),(1296,77378853383193828814733446),(1297,119859250946199),(1298,208915733127276),(1299,1711554783766872084),(1300,13134568226422474448932),(1301,1387141124581662756),(1303,1076489518726135986),(1304,1062976521021759651),(1305,1387199398697934898),(1306,1441240395807178808),(1307,69823067010595798060761222),(1308,7600855791170697281670),(1309,1004400035360940166),(1310,1031417234541576325),(1311,4612235488371809861661),(1312,311984466277949301900057903110),(1313,12550840484),(1314,9445602264932320223377),(1315,995382389537726610),(1316,121506639339669),(1317,137451907014810),(1318,1387139475112755225),(1319,57430876315712655801376914),(1320,114861087508179586827198500),(1321,1837526928325197890),(1322,11946737817),(1323,180324604911624),(1324,8560320698772056490117),(1325,12148064406),(1326,11363460092572981370921),(1327,9335110950025413558412),(1328,911223009354661948754124898352),(1329,2629913),(1330,3514649),(1331,139652540383256),(1332,8707786537483153735837),(1333,9335097462319832735908),(1334,1720444884563222575),(1335,9335183032362355769542),(1336,1531268957846544409),(1337,6004286543808853847535879765303304),(1338,10957852425724612870180),(1339,1900697),(1340,139104060408001),(1341,2433305),(1342,1441187618644951069),(1343,10330428905398617710612),(1344,107606942200102010191380500),(1345,186930197921812),(1346,16845684799),(1347,10330428905398416384020),(1348,10330428899900589785108),(1349,1720444884563222559),(1350,17181745321),(1351,186923755151389),(1352,55531511480340),(1353,9408767325229592846470),(1354,1441187618644926496),(1355,1072113504565080308339834167304),(1356,13134568225872584024105),(1357,193518408802329),(1358,8707786535833684967581),(1359,1607814207385141268),(1360,1612358492500041798),(1361,12752142359),(1362,9371810749845965545497),(1363,193520220741657),(1364,7600927850414807957638),(1365,9371995421074818834541),(1366,209464213700656),(1367,563017030879215664),(1368,89466672332408328712167432),(1369,563017029805293588),(1370,4612235516961729691668),(1371,12545173129389018619924),(1372,102770058275954840534548500),(1373,1477237856945905689),(1374,141299726950458),(1375,732914304293092965191679926280),(1376,186925231865876),(1377,186925366001684),(1378,255045572327589054522597621764),(1379,12581165904211053658180),(1380,14056905430107817787428),(1381,37782916828106975730884644),(1382,792726454290128905),(1383,108312097063049),(1384,18858344480),(1385,129205569806490),(1386,139104999932013),(1387,16926917054674196890812424),(1388,89464237146016167670128648),(1389,102816485245076),(1390,2066274054525658800136),(1391,169880721178644),(1392,3394570235521884635156),(1393,1153027620231028905),(1394,1153061707239112854),(1395,77682892794679638657220777),(1396,8117346601489669456017),(1397,14093884498194169839678),(1398,1387141124380196884),(1399,68311208692245968312369315),(1400,6899875012220888047756),(1401,8707908163813707686021),(1402,131403183644834),(1403,8707908163811694452905),(1404,535978936950497300),(1405,1711554783766872132),(1406,1148531167496110214),(1407,7600927850414539522182),(1408,1026913077574344741),(1409,927847638929375366),(1410,76169005158808874831290492),(1411,121510733480134),(1412,14094388937636923261046),(1413,1135028615085564057),(1414,104465551450281),(1415,118757994471572),(1416,62266690274635064800313478),(1417,127558852665510),(1418,37783433354930696478933028),(1419,8707642418996274503813),(1420,2398328960301184352281),(1421,2109509264084285687177835008262164),(1422,6383294111765882896529),(1423,1445686270268686372),(1424,881516070503235680684076204053),(1425,102265587712052),(1426,8412471985915394564120),(1427,3984951634063914205204),(1428,129205368479917),(1429,1044962122512236676),(1430,122060287819929),(1431,1153061707239112873),(1432,995408229403304106),(1433,68726725247008),(1434,12752142495),(1435,1058450378587521194),(1436,1126004372998037667),(1437,1603338648727339044),(1438,6369374850604339753605145041289244),(1439,38385793115237226436042772),(1440,1148555359906414687),(1441,108207678930658481849253926),(1442,4103509997918718031329939543446656504796790790),(1443,6494015113553259929733),(1444,34897455101275552323140190044093805390341979054086),(1445,119988322805688495799312390),(1446,140203706269883),(1448,13208440778806814089254),(1449,12752216214),(1450,1657384043480096813),(1451,163284725334064),(1452,30789077278745),(1453,186923150901253),(1454,106179065807071620372715647736749119029252),(1455,1153061709117382719),(1456,180324604911641),(1457,8634058124478226071580),(1458,8634058124478226317370),(1459,10330428911996291489817),(1460,1139548708125474840),(1461,9445872497402905296920),(1462,11806208975238511042601),(1463,196271215050844),(1464,35667370430758769427791940),(1465,33249297214397604054695961),(1466,8634058124478226202668),(1467,35738288988185),(1468,9445872497405120061573),(1469,12147990675),(1470,2695449),(1471,1860053724232704050),(1472,195719848108068),(1473,1387139475112869913),(1474,11843061926041078833193),(1475,115457101795695840444555323),(1476,139103993372892),(1477,2924873),(1478,2695465),(1479,1053962173263904832),(1480,1053962173263806516),(1481,141304223744064),(1482,186923150901267),(1483,9482774990553039233174),(1484,1720444883556638779),(1485,10920724719606218129433),(1486,10330428905398147907601),(1487,2576128491666956894692379767996422),(1488,1720444884832141391),(1489,13135613059882595680276),(1490,3023177),(1491,1720444884832018494),(1492,15680777424775630618672),(1493,202322018680936),(1494,14093884496544901898271),(1495,414366904007131168),(1496,25087645880360166584532996),(1497,233653603729456),(1498,38387748699819009326309417),(1499,119688342114785452127027206),(1500,28790456352),(1501,111532852461697978193625191),(1502,24763924512),(1503,1139548160047939757),(1504,125906229543085),(1505,102266594951226),(1506,1157565306463895705),(1507,563017030879133788),(1508,4362412057),(1509,1720444883556614203),(1510,89620667891861),(1511,129757876101284),(1512,1035932928931324066),(1513,69521684101417582053335104),(1515,1482789),(1516,186922479886361),(1517,864790644794064940),(1518,486445938723127325),(1519,495453136836861977),(1520,1441187618644951065),(1521,1144034166616768710),(1522,8486317523306758316182),(1523,1607845547359404080),(1524,131407546204334),(1525,54706291693545518841274393),(1526,180326886907974),(1527,9335119980317432512564),(1528,15680777424775630159913),(1529,19647221536769141228437524),(1530,119688341966159519812812806),(1531,160949132024145109882421641236),(1532,11806208973589243617321),(1533,89462576925535985947975705),(1534,1261038683667202055),(1535,1724939137671036976),(1536,104465551376407),(1537,11400340065522666471449),(1538,9224362949183414198299),(1539,119310367735974),(1540,584378428267149782079415623825),(1541,2892073),(1542,22817562644),(1543,4612100382032256114713),(1544,22817759252),(1545,1603340298196131876),(1546,1720444884832018526),(1547,3023157),(1548,1787985130246430754),(1549,202317387661353),(1550,1720480069539807335),(1552,4685941425711542935577),(1553,23623090253),(1554,23622967328),(1555,7464659626082869524201589289902121),(1556,9224173766658688598148),(1557,202317119479856),(1558,1482900),(1559,1261038684137005063),(1560,193520355467296),(1561,96718751334931471333171241),(1562,6678451024144356253720),(1563,1441187619047669789),(1564,84627205701977745270145041),(1566,2150158270771006118239079124484100),(1567,105564659392553),(1568,76473302829213114661445684),(1569,1387141124581662745),(1570,1139548708125704244),(1571,108205022599515166275854434),(1572,1139548708125802560),(1573,1441187619047669801),(1574,11806488200064876871721),(1575,1441187619047669785),(1576,14094316844858177667134),(1577,1135035763589218428),(1578,7464545775498751751034784354992176),(1579,462802131792665102541336481101433465257988),(1580,104465551368355),(1581,76473819423629318028591144),(1582,564532698138107373520033136656),(1583,3791507817615253939296232837558663009007730704),(1584,202317388120143),(1585,22817767491),(1586,23623073871),(1587,125906228445212),(1588,208915598884941),(1589,1477237857080123417),(1590,140200686010518),(1591,62266801009147651730702470),(1592,14093884496544902504510),(1593,973040820109872077192202076164),(1594,12953542806),(1595,6678527588086800482328),(1596,15385052987363101409285),(1597,11806488200064675471401),(1598,17614319712659435622169271163013873668),(1600,84626873556996129510555656),(1601,15385134061506068439059),(1602,193520220758039),(1603,3394453133683826302996),(1604,186921540288531),(1605,8486317514509389709340),(1606,37783433323405499087339561),(1607,563017030878920724),(1608,187473712414728),(1609,17114341536),(1610,6678284371713736900709),(1611,4612235516962534883336),(1612,17114661057),(1614,193522435334169),(1615,193522435301393),(1616,68723436396569),(1617,2793801),(1618,12148048020),(1619,6678496062888065990684),(1620,1031423831543480348),(1621,107606942218118060183355460),(1622,13135613063734913368105),(1623,12580931673594418855944),(1624,169882935853115),(1625,209464347951208),(1626,563017031013466216),(1627,196271215165548),(1629,2892057),(1630,4686036005156035559472),(1632,38387896309803697845370974),(1633,3837377681476049600520),(1634,563007134804287513),(1635,4686036004052026851334),(1636,8707894629372305711162),(1637,108313908920452),(1638,1135035207523737625),(1639,7261944473001382501118812765790233),(1640,6778232857),(1641,138549471969332),(1642,12752167078),(1643,743179710624866450),(1644,12148121769),(1645,102816485318825),(1646,128654404575399),(1647,1126004372997906579),(1648,623997344674162589130818617468),(1649,93091014604860055328292869),(1650,1153061709118038183),(1651,2398355985198288732185),(1652,4612235493320216125472),(1654,176478864867376),(1655,3984965130020798726176),(1656,292763116192866312),(1657,1535758262816096276),(1658,1441187619047669791),(1659,229254349078548),(1660,1044962122512515238),(1662,8671001134076987064454),(1663,16980312257),(1664,202317521879081),(1665,1333101226581327897),(1666,2892105),(1667,17114833112),(1669,1148557009979556030),(1671,10330428898801078157332),(1672,8560050449808729768068),(1673,571992889555623956),(1674,1153061709118554207),(1675,3837377668280903606297),(1676,1878031834496253977),(1677,10920724717956950687769),(1678,140754468831467),(1679,35667370430758769427791920),(1680,1153027618821611665),(1681,2097257),(1682,17181761705),(1683,14093884494345342271579),(1684,948313153333294494267325825092),(1687,63473212919788621643773821194632036358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c4a18acf0a79 0x15062bb83130452 0x32d2516ccf70f05 0x22a445585a10ba2) (w 0x18b42ad85770aea 0x325a567c079115a 0x101c2b48c8f0252 0x6a42d64b4f8b42)) (q (w 0x13fc2ea85cd024e 0x1e843c485eb193e 0x1f643ed87dd0eda 0x2f56264862d0ca6) (w 0x100402b8c910915 0x222c29e828701e2 0x21dc66483130452 0x22945ea85930b52))) (q (q (w 0x22a426488031142 0x1e4456862d169e 0x12545e18364983f 0x14341268a590aaa) (w 0x189c60f85631156 0x18b45a788a9159e 0x2af444f8697115e 0x1e44568805105e)) (q (w 0x16a46648876959f 0xdbc5ea888b0b26 0x22a456788610ade 0x200c45088a5169e) (w 0x22bc3168805105e 0x22b455e889f0d2e 0x44a0f0c1e100f2 0x200e09a813301c6)))) (q (q (q (w 0x201634182eb078d 0x22a22abc5750aad 0x16a42d088771992 0x228603c88ad0b26) (w 0xa0255ec563141d 0xa0a567c5770452 0xa0a5e1c0370082 0x195a60fc033007a)) (q (w 0x25f432b497b92f6 0xd2c5a5834492fb 0x17542e6898c9697 0x31fe31786549877) (w 0x232617b88c9131a 0x17ca63fc59718fd 0x9a264bc5650ba6 0x189264dc56b0412))) (q (q (w 0x124c1b14cb983c2 0x33262038d16997f 0x22b4675c4c90915 0x72c5814cf780f2) (w 0x180456f4cfb87ce 0x3c450a86571706 0x1c9c3b68ab695bf 0x3c456f87df0fb2)) (q (w 0x14942ff865295bf 0x1dbc3b689130fb2 0x168428d84c911fa 0x323a47ec4070ad2) (w 0x20bc07888fd0c02 0x168465c84070942 0x196a47ec079115a 0x132456f4aad955a))))) (q (q (q (q (w 0x20bc686c36f1a13 0x22a454688610942 0x1e44568cb911fa 0x2c0c51048fd83c2) (w 0x2b92510c1cb0386 0x28a2572c191032a 0xd0a514c5a10412 0x3841a246f78dee)) (q (w 0x1b1c35486a1101a 0x37c4918ca481c3 0x24dc203832d19ee 0x16842ad89f70f2e) (w 0x2a344548079115a 0x78469288ab0c46 0x2ab2491c8fd1116 0x78448f4cb985fa))) (q (q (w 0x23f4450888a99ef 0x22b42678aac9143 0x784311855b00f2 0x23f459148a19142) (w 0x218417e88a09647 0x1bfc42448a19246 0x23f4445832d1142 0x2c8c111823310ee)) (q (w 0x22b237fc8fd1116 0x188c2ad8079198a 0x20bc491886103c2 0x1e637f88a919ee) (w 0x18920f0c10f06c9 0xc0c2c046ff8d2e 0x21de2b886268b03 0x18b43298977141d)))) (q (q (q (w 0x23f648784829143 0x1d8a12cc2590685 0x195c32a844f097e 0x248e3188656889f) (w 0x1082591c5770c4d 0x33de2928b8b9716 0x2ffa695c967174d 0x10a25ffcba70ba2)) (q (w 0x1a82696c5f5174a 0x13e2698c0e301de 0x13e24cac67b132a 0x34d60dd8d338992) (w 0x1b8269bc1f50a71 0xc1c09985f50f42 0x13343a44d398372 0x132451344cd897e))) (q (q (w 0x289269dc929121e 0xd403847958f2a 0x34fe2ae8bfe9a7b 0x34f61428d3d0501) (w 0x162a6a0c597173d 0x1a5c4f983e91476 0x13aa6a1c3190622 0x167c32a4d458ef6)) (q (w 0x14bc344459f8c5e 0x1d7a297c4ad0962 0xecc1f483e715ca 0x351e0e483ec95cb) (w 0x35260e581c30155 0xd126a5c2090a55 0xb242a240e581ca 0x4640a04d4d859a)))))) (q (q (q (q (q (w 0x354627384f49a9f 0x131449144c18982 0x2ac08c8366898b 0x248e18c83111606) (w 0x31f26a9c5d10a89 0x12ec27f4c7d8a0a 0x315c23a84869aab 0x181429245238a46)) (q (w 0x166c32a4d57890e 0xecc1f3459b8c5e 0x356e56086529ab3 0x261a4d7c223135d) (w 0x19346294d5d8b7e 0x314425c4d5f8c86 0x28e26b0c4730c02 0xdac1ea418f831e))) (q (q (w 0x15d43134a39860a 0x19a430f8a6e9ac7 0x214c5b14a6f8cd6 0xd0c301865896c7) (w 0x255a6b2c9051252 0xd8424a85570d06 0x934589832d06ca 0x359e2ba86271a4a)) (q (w 0x674175806b0155 0x14541b283611852 0x155c2aa860d0c2a 0x13c12685751626) (w 0x20c42b48bde9ad3 0x2a3c41d4d6b9172 0x19e42fd8bd9105a 0x1cf439f8967121e)))) (q (q (q (w 0x35b66b581b507b2 0x35be4758a8f1139 0x243c6b786391ad9 0x35ac0da83d90e7e) (w 0x212c67888469ad7 0x2c0c1778d6b104e 0x296401a806b0502 0xfec03c85c90d06)) (q (w 0xcdc19a83930aa6 0xd941b386150642 0x15c0278d69092a 0x359c692824d1626) (w 0x359e2ba86270942 0x1ecc48789b31501 0x35ae20385690be6 0x8746b6c3fb0aa9))) (q (q (w 0xd926b8c50d045e 0x155c2a984950c2a 0x178a2abc24d0aea 0x185428983610d06) (w 0x89c04d831c9ae7 0xcd41ef83fb100a 0x12541b28367066e 0x28641268d730aaa)) (q (w 0x9346b38283050a 0x15d431385571a4a 0x248619c89209acf 0x178a6b3c24d1ace) (w 0xd9406c8d73145e 0xce41b082eb0d06 0x28be1b683d681b3 0x35ca6bac62d1291))))) (q (q (q (q (w 0xa0a6bbcd25049a 0x332205fc281017e 0xcdc1fd4cc98ada 0x24dc3ec8a269af3) (w 0x20c26bdc7251216 0x20a26bec36b06de 0x35fe6be886306da 0x10726c0c4c90cad)) (q (w 0xcc0a04d838a9a 0x1cc0a04d85827a 0xcdc128836480e7 0x77416386a49b0f) (w 0xf3e0de83cf06ee 0x1a961fa83f10911 0x151208ec11d06c5 0x249c6c4c5030aba))) (q (q (w 0xfaa6c5c5d10fa6 0x68c0964d8d839e 0x11bc3444d8f821e 0x4740554d9188e2) (w 0x1ee41b687c0823b 0x22541b688b69b27 0x476581811c9b2b 0x362e329861b1b15)) (q (w 0x6c08ec3390239 0x14c47082450492 0x36661b688bc9b2f 0x2d42552caa51139) (w 0x18b46c54b518c36 0x28b427c4d8b8b42 0x140c2ae8526945b 0x3676274867a9b37)))) (q (q (q (w 0x2dba6cfc5a11b35 0x168441d4b6f8992 0x368e34986229b43 0x13e02780530509) (w 0x35226d2c2e30541 0x4b26d3c3e505da 0x35ec1a44da983c2 0x36b66bd8aec9b57)) (q (w 0xf926d7c6091b55 0x1ba439c4db19a92 0x139c19381510746 0xd240b082cb031a) (w 0x1c9c3768ba70cee 0x195c3e987df12ce 0x186c31681af099e 0x1e546cf41518ba2))) (q (q (w 0x1f646ad46e98b42 0xbfc4414739926e 0xbfc4424db39172 0x1a4c4444db59176) (w 0x2e4c45e4db7910e 0xa1a6dccdb705fe 0x8ac1aa4dbb80ae 0x190c197838a9b7b)) (q (w 0x1e9c07e88549b7f 0x1dc63b884849b83 0x36f26e1c5a11979 0xcc44d84dc5820a) (w 0x86c11587a49363 0x22fc6d188bc9b8f 0x372e31980789b93 0xd3c10d822b18ed))))))) (q (q (q (q (q (q (w 0x168469f4c7786aa 0x132c5164d3f8c5a 0xd043b84a2d836a 0x2bdc41d47718992) (w 0x164c2d485a11056 0x36063168d809b9b 0x19e26e7c5bf0541 0x176630d839b0bb2)) (q (w 0xe4c1b08b3513d9 0x27b605681bd07b2 0x17b44bbc9770ca5 0x22e26e8c5a10992) (w 0x36226e9c89706da 0xd844938dd5847a 0x17b41c987b11baf 0x17442d0855d1a7e))) (q (q (w 0x2b4c1504dd98c36 0xc6405587d1032e 0x9241228db10626 0xcd41d3836306c2) (w 0xd940ce880495a7 0x2016126855306c2 0x36c644c836d1175 0x376e07884c91b55)) (q (w 0xa126eec5a91449 0x376a6efc35707be 0x6ec1ec4de18646 0x36bc5594de38732) (w 0x379612683649b5f 0x1d92483c2a1120d 0x89c1434765866e 0x2d0a6f3c31500d6)))) (q (q (q (w 0x124c44c8b4d0ac6 0xd841b1823d049a 0x18cc03c83bd066a 0x24a432b85f70bfe) (w 0x263c3c08783124e 0xdb40dd889b0992 0x21e25a1c6270d26 0x164c2d4853d0452)) (q (w 0x122c6ad8de98802 0x1e0c45c890f1252 0x158c264898f1146 0x356c6f488b89147) (w 0x243c49488f50916 0x162430c4de98992 0xd8c12484910bc2 0xef419a8b4d06c2))) (q (q (w 0xb341c645898c92 0x164c3bd8aaf196a 0x7d423a853d09d6 0x1e43198de11566) (w 0x100420388b90b12 0x6a409581b90852 0x201c29f85631146 0x13d42728755116a)) (q (w 0x13240788de90f06 0x189c34b866d1b92 0xd9c6b9851c9147 0x9342ab86830bba) (w 0x223431388a31176 0xd414248a38d2e 0x32dc6cf4dc98502 0x2d0c4514de98b42))))) (q (q (q (q (w 0x2d0e5b789f69147 0xd825b7c5a10aba 0xc726f5c2490786 0x17a218ec281017e) (w 0x1e9c3b0862b05fe 0x37b63e08c290036 0x37a42b48db5155d 0x158c5574de98b42)) (q (w 0x220c4738db30b52 0x1a1424f4de99bd2 0x37b408f847b12ca 0x1a4c029824d083a) (w 0x8ac10d832d0d2e 0x33b2342c225045a 0x6ec1ec85630b4a 0x22f447688e91b6e))) (q (q (w 0x47c6f64ced9b72 0x894342836500a2 0x264c10d822b045a 0x1a1634b8693065a) (w 0x36e60d784cf1665 0x6ec4c78d3b0f05 0x263c093848a9bdb 0x1a1634288a29bdf)) (q (w 0x1e467686331bd1 0x8941b08393077a 0x1a4c33681f504ea 0xcb42ba85770d2e) (w 0x33a66e58ce89147 0x264a676c3930ec9 0x14c1b248a39146 0x228c3424dcb80a2)))) (q (q (q (w 0x36666cc889a9147 0x374c2ba8b6f1b61 0x1a142bb86931b32 0x2aba342c8a30d2e) (w 0x8a46e6882b05fe 0x186405f86330a62 0xef43408afd00f2 0x20fc41c87f106c2)) (q (w 0x15dc34b88310d26 0x1f743c4898e8a63 0x1324556865b07a2 0x243c4948afa8d03) (w 0x1a441ae849e9147 0x228c3c184f509ca 0x143c2988deb0bc2 0x14dc30686130c2a))) (q (q (w 0x20ac41d84010452 0x164c2d485a11b9a 0x20f420e85630d02 0x132434b88310fe2) (w 0x14c63428693107e 0x105c665850d15cd 0x17c2573c24d1786 0x15a441d850d1222)) (q (w 0x196c3ed87a1155a 0x1e241e8898e9223 0x373432d87dd1222 0x1fc4298824d15ce) (w 0x20fc26486971062 0x1a02298c6850d26 0x14c42ad85771b42 0x1a5c4188693107e)))))) (q (q (q (q (q (w 0x6d459945318d0a 0x156c5a14681899e 0x1684692883d0c46 0x1a162988a8d1076) (w 0x20e43f88d431ab1 0x172468a84fc9223 0x1ed42fa85eb07a2 0x2b9e3cb87930f12)) (q (w 0x27da3cdc79b0bd5 0x19942c9863d15ce 0x20fc31e89111062 0x156c546883b0d0a) (w 0x14c4692883d0c46 0x355c1a086ba8d0b 0x15a4203876d0f26 0x1db43c98caa9223))) (q (q (w 0xd9a32cc6590fb2 0xc6413c80ab033e 0x188c2c58d5915cf 0xc446c64afb8766) (w 0x2bea599c09d014a 0xecc599858b08de 0x1844249868c95f7 0x2cce1d989c71bd6)) (q (w 0x2bec6a48ae707d5 0x2ccc2c5846f0c46 0xd9a2c5c3b30c4a 0x2bee0288ae780a6) (w 0x366a2c5c3b30b16 0x2a7e2d2820f153e 0x33ba599c5310b15 0x47c00d4b438376)))) (q (q (q (w 0x9d410d822b06ca 0x1a146cc8993065a 0x2f0e59985310c46 0x12ec47a812709fd) (w 0x1e1429285930cc6 0x1d543ab890f1366 0x12ec5484cab880e 0x199a665c63d0cc6)) (q (w 0x345647a8cef8976 0x164c4fb8797126e 0x10a4094812b1996 0x36c428184071956) (w 0x32ae31e86230ab6 0x124c1b282751325 0x332e312832d0c46 0x35662f085830cc9))) (q (q (w 0xcb46f58ccb0d12 0x14c469286851956 0xbac6ac4cab8c7a 0x356631e868d0d12) (w 0x2f0a6c6c4071985 0x35625e1cb331956 0x34943428dd31996 0x14c45468bc311d2)) (q (w 0x35222c5c5310b16 0x2f0e1f683e7076a 0x32fa655cdc50ef9 0x16262c483bd066a) (w 0x162403c8633169d 0x14c43128d250d0a 0x18cc4bd4cbf8b16 0x1e42648ccb931e))))) (q (q (q (q (w 0x37022c4c1bb0b12 0x22e26d0c855020a 0x162c5998cbf0b12 0x14c454686251a4a) (w 0x1c44f845318d0a 0x162e31686768b13 0x101c09581271985 0x27c66ca88388d0b)) (q (w 0x6761b2819d06c1 0x13fa227c59b089d 0x155c313459b837a 0x11ec08f849e997f) (w 0x9346b482829987 0x212c1b688468507 0x174427289969b2b 0x27d64fa8bca9bd3))) (q (q (w 0x106c6ab8c110815 0x108409483f308ce 0x1d5c3b687930852 0x2812094c4070ad2) (w 0x18b45a743f381d6 0xfa41888d488817 0x1dd46ea4b4f87ce 0x34a628187e91a52)) (q (w 0x24a46c04dd59796 0x36063168ba70fca 0x164c2d4899f179d 0xc640358286933f) (w 0x2b3e1898ace9bd7 0x12546f8c3df06cd 0xa0e0fa82830502 0x366a6f9c6991371)))) (q (q (q (w 0x125a6fac20f0b4a 0x37e61b08df78c2e 0x37ee2b789530bd5 0x2fba6fec2ef07cd) (w 0x211c333866509ae 0x2e9c1c98dfd17be 0x15bc6fd87b112ce 0x13643354dff8ba2)) (q (w 0x1e041c98d2a9c03 0x132c5ef84ff1bfa 0x2fbc7008847035e 0x15bc6ff8641188a) (w 0x311c1b04dff8ba2 0x1ec41d38335124e 0x17fc31c8dfb00f2 0x17442bc8dff0c56))) (q (q (w 0x15bc12b853f0c36 0x1d5c2038428988f 0x101c6964dfb8f6a 0x380e66888469bff) (w 0xbf443a87091442 0x15bc03389531bfe 0x261444b88951002 0x223444d8c471132)) (q (w 0x38161b783711336 0xebc58185c31811 0xbbc17e8dfd10ea 0x3022703c8951002) (w 0x164c2d288751552 0xebc1d88b031bfe 0x380a704c8951002 0x30418d4e0b9c02)))))))) (q (q (q (q (q (q (q (w 0x382c2e183e707d2 0x381c704836104a6 0x184431f8c450c86 0x22644c288971c0a) (w 0x95c4cd889b188e 0xdc4446856f00ce 0x3504663431b86de 0x162c2148403193e)) (q (w 0x1eec4b387570f12 0x34045da87b10f6a 0x15bc033861b0ba2 0x2ed63ff888f1126) (w 0x261444b85a11bfd 0x15bc0338bb51132 0x311e2058896976b 0x49c5614d4186de))) (q (q (w 0x1e242a2898f0c0a 0x1ecc3dd8927121e 0x186c2e88d010f62 0x8f46a085711132) (w 0x2ed403c83a706c2 0xdbc1b8888d0ade 0x169c5cf41278636 0x132466389970b2e)) (q (w 0x223c449861b0ba2 0x311a6ffc62d0ffe 0x13244cb4e0590ee 0x18b4703c49709ca) (w 0x324664884829c13 0x14ec11082350f71 0x16a443a8c910802 0x11cc2648cc70b26)))) (q (q (q (w 0x331e3ff856f1c12 0x47c66386131c0d 0x107430d85d1134a 0x95c33685791132) (w 0x381431688951002 0xc6c1b780670c3e 0xc1c17a8dfe998f 0x49c19a80789bff)) (q (w 0x15c444c8dff176a 0x331c18d836f00ce 0x226a093c31b1a82 0xdc444688f7188e) (w 0x2f5218dc12706de 0x1ffc44788930ade 0x223409388f71136 0x37a25dac36f06e2))) (q (q (w 0xffc44c8cc30c36 0x14d40f582350a1a 0x37ba623c8010a7a 0x1d543ab890f0f0a) (w 0x1072663c4c90852 0x100429a8c470a1a 0x15bc03384c9198e 0x164c18d862d1002)) (q (w 0x23dc44d85a910ea 0xdbc1b8888d024e 0x139c4cb4127976a 0x1ca430d85d10e92) (w 0x169c4cf83731132 0x1a6c5ea83c90b2e 0x224c33686510992 0x217c54687ff111e))))) (q (q (q (q (w 0xf2c2f9431b824e 0x1e1c4b387a1174e 0xa4a1b9c5d10f02 0xcd44f647298452) (w 0x2e642ec8079173e 0x1ec43de89670e8e 0x21d417f85990be6 0x13fc25d84c70e52)) (q (w 0x224c2e8837309fa 0x225440087ff111e 0xc6c4cd81bb1136 0x49c42f8a8d0aee) (w 0x3646b647298b26 0x155c2868a3114b2 0x1ca46d88557849a 0x266c1e48b230b26))) (q (q (w 0x217c54685770636 0x15dc2ab4729824e 0x19a22abcb23151a 0x2e6403c899f8c86) (w 0x1ec427f89670976 0x155c6d88a0f06e6 0x1e21b9c1bb0792 0x139425c81571bc6)) (q (w 0x1eec3a3878909fa 0x2f742fa8d950f7a 0x16fc23c887505fe 0xdcc330865d17de) (w 0x226c1e481bb0e52 0x217c546831b1336 0x26b425c431b824e 0x36543dd81570f12)))) (q (q (q (w 0x21d417f8bdd0bea 0x19845f785bf08f2 0xdce0dd83c90b26 0x1e2427f84bb0cd1) (w 0xa1a394c7bb0973 0x14f44c48037806e 0xbbc17f88750452 0x36c42e887290be6)) (q (w 0xf240dd83730aae 0x18e44cd889b00f2 0x15dc18d862b0c5a 0xc6e093885f151a) (w 0x16542d18b9f09f9 0x266c17b830907a2 0x1ed431185f30bd6 0x172420581290f0a))) (q (q (w 0x224c44c8575197e 0x49c42f87ff111e 0xd821b9c31b112e 0xcd412483b98772) (w 0x223417b8b9e8aaf 0x18c0958df309fa 0x101c6688429108e 0x16842ca85a31136)) (q (w 0x1e243d88a0f0be6 0x224c3d189270eb6 0x225440087ff111e 0xc6c44b812710be) (w 0x27da4d6c3730ba2 0x1ecc39489b30b26 0x18d45cf82f70be6 0x2ac5d3867d015a)))))) (q (q (q (q (q (w 0x155c1b0819d0726 0x2e6403c83350c86 0x211c6f9888d0376 0x3344202889b1a52) (w 0x223c449840b080e 0x217c44a88010ffe 0x26b42a2823d024e 0xdcc281861b0ba2)) (q (w 0x2caa18dc31b112e 0x2a3452c80d91ae2 0x9341b9c50d197e 0x158c2b48899112e) (w 0x49c42f831b0ab6 0xce41d383608637 0x8746d687b700f2 0x23dc4768d1103ea))) (q (q (w 0x18541ef83608e53 0x1ca41178a590502 0x23dc07888ed0992 0x188c09183731b62) (w 0x2c0c59a80aa86e7 0x12b40ba81088e53 0x330c25b84f101ba 0xffc05e80b9023e)) (q (w 0x18543098deb050e 0x27ba05cc3190136 0xffc03c89ad823e 0x2e40fa822f1b5a) (w 0x26b205cc6150e52 0x1edc03c89ad8672 0x27b60fa822f1b5a 0x14dc2008593191d)))) (q (q (q (w 0x132405c89ed0a72 0x23dc07888ed0c5a 0x9146d8841d11ba 0xdcc029824d0492) (w 0x26f21b9c66d0246 0xc6a4f6c09d00e2 0x27be2b1855b06e6 0x264421d85830d79)) (q (w 0x2a0a35ec50d0aa2 0x7d43ec85390eda 0x31d403c8dad13ae 0x3c426486bd092a) (w 0x21bc47b850d10e2 0x19b409189ef1afe 0x189c2b1831b024e 0xa0c6f049ef8ab6))) (q (q (w 0x188c3138cbf01b2 0x359c5698079049a 0x23dc47488d91032 0x27bc4368dd311ce) (w 0x49c2ad85630ad2 0x168465a42838636 0x283a4f7c5d10c5a 0x16946fa8a31936a)) (q (w 0x1ed45d58d3c9507 0x374c1e381290136 0x1ac5814b2b8246 0xbac1fd8b2b1bbe) (w 0xd941b38337066a 0x2cae2e48055092a 0x15546b48a191ae5 0xdcc31380d91656))))) (q (q (q (q (w 0x9346928b13197e 0xc6c336853f0aea 0x37cc42b40d98506 0x20742058cd111da) (w 0x15dc1b94a1991ba 0xc6c6d88a1911ce 0xd414040d981b2 0x26f4124831113da)) (q (w 0x1ac30a872886e7 0xf7c14049bd94b2 0x28f24f6c765043a 0x24844f6801b137a) (w 0x26f62bb88f7151a 0x127c2c984e51981 0x185430b835b0a6e 0x28661178deb0e52))) (q (q (w 0x18643ba85010a89 0x13c433b84b50fd2 0xce4661847b09ca 0x28646cb801b0136) (w 0x174430d82830cda 0x91411e88f701b2 0x48c2bb8373137a 0x243c5ec8858896b)) (q (w 0x151403c879d15a6 0x12d42ff86010c72 0x186c14189bd047a 0xdcc47b80d90ba2) (w 0x54225ac1230aee 0x3a45ef853903ea 0x47c3d483f907fe 0x91403c8ad318ea)))) (q (q (q (w 0x1a6c124862d1432 0x15dc3368651151a 0x17441268053083a 0x2e44a241518c36) (w 0x48c07884c91bb6 0xc8c65a85930aee 0x1074122824902a2 0x1a6c316824d00a6)) (q (w 0x17443368651151a 0x14f418980368173 0x164c2d4822f1102 0x23046618bd50efa) (w 0x2e423784651022 0x2a3414180d90d36 0x9141b6866d0aee 0x19441268053083a))) (q (q (w 0xd6c24f40b98636 0x20c16141518c2e 0x1e9c11381510e52 0x13944418cc30626) (w 0x2f544cb85930b52 0x231c40b88d70992 0x186c2e889ef11b2 0x914124828301b2)) (q (w 0x18b41268053083a 0x158c4f749458172 0x25146d88dd3137b 0x148a05cc24d0172) (w 0x119c02e894583fe 0x2dc42148a81009a 0x15a40788407181a 0x1ec4507805d8a06))))))) (q (q (q (q (q (q (w 0x249c48789b30eb6 0x17446c4879d0f46 0x8f418d85690c36 0x243c6674a1981b2) (w 0x13fc3c08783124e 0x37cc42a81af0996 0x286446c88b911d2 0x14c11e831b06da)) (q (w 0x158c2e8861b0172 0x238425a4a1981b2 0x15dc126841d11ee 0x12d605c8a1900a6) (w 0x13fc30289610f01 0x14d2595c4cb17b2 0x14043028593127a 0x249c3d08545141e))) (q (q (w 0x174430d87810f0e 0x181449e85389757 0xdc29e493d8a02 0x283c2f9859305de) (w 0x24f42a289270f62 0xde2e8861b045e 0xe3c0ba80850541 0x190425681a30212)) (q (w 0x37405583c7088a 0x12dc0d084f109fa 0x330c23d836309ca 0xdc6c98339023e) (w 0x914124823d1756 0x3642b1824d083a 0x19b402980f10aee 0x22f409189f11432)))) (q (q (q (w 0xc6c1b680b9096a 0x13946618d928173 0x17fc2c9867715e6 0x1e842a28a0f0a02) (w 0x1da43b7892712ce 0x28642bb84b50172 0x36430d85d10ac6 0x14c1268245083a)) (q (w 0xfe429a40b9847a 0x23a225ac57714b2 0x68c4c784ff13ba 0x1e9c6e4861f07d6) (w 0x14424b84b51172 0xd9c30886170672 0x13941c9876506c2 0x164c17786770cf2))) (q (q (w 0x17cc20c85010bfe 0x36242a38545141e 0x249c4b387a10f0a 0xdb43b4876f0eda) (w 0x174430d80b90636 0x37cc42a493d8ac6 0x2f6450cc8e913bb 0x28625d5c8d91586)) (q (w 0xfac0d1898f1656 0x13941c984970c3e 0x1e243f386770cf2 0x18142a287a30f3e) (w 0x3c45d584730c02 0x22e446c85d10c36 0x27da50cc53f083a 0x1e8c4d9875b00ba))))) (q (q (q (q (w 0x174430d8d890f3a 0x4841b349f78ac6 0xc641888b030156 0x27dc46c88b91432) (w 0x2f2a50cc56306da 0xe4c03c879f0fce 0x20641b38c751b12 0x174430d80511012)) (q (w 0x1e9c1898dc88f3f 0xe4c2d487651106 0x24844748d8117aa 0x205c46b88b911ee) (w 0x1e7c4fb8a19118e 0x2f523cfc56306da 0x1cec022801b0b26 0x15dc52c84b507de))) (q (q (w 0x27de1ef8dc8896b 0x12d430a83ff06c2 0x2a342bb88f713da 0x364c10e810c896b) (w 0x19b434d80f1006e 0x24842bb8a8d0ac6 0x2e418d893d0f3e 0x13e6f8804e806f)) (q (w 0x248401b84b500a2 0x24f43cf8577151a 0xde2b180b90636 0x13e028804f1011) (w 0xcd420f84f31b51 0x1e42a18485090e 0x19f45e585ff0c02 0x259c35c890f0cf2)))) (q (q (q (w 0x1ec43de87b3124e 0x1e7e2b185d10c36 0xa046e4821d1b25 0x364c30a8a58927b) (w 0x1e7c1c9876506c2 0x3c449e82ef0be6 0x2a34490804f096a 0x2e418d836d0aee)) (q (w 0x244225ac5630ba2 0x8440ff890f0a46 0x17cc6b587b30f6a 0x174488452381e2) (w 0x1ed448789b30eae 0x2a145d3405d8f66 0x121c25d86010cd2 0x14a23cfc40711ea))) (q (q (w 0x244c49ec429159a 0x164c3cf876f0eb2 0x148c177805d141e 0x22f407884071a52) (w 0x22d46e989ef0a06 0x2e418d836d1162 0x12c2b185d10c36 0x24f2291c4b5006e)) (q (w 0x27723cfc503080e 0x263c27f88e90996 0x23a249ec8d91032 0x1c6c6f9830b0b52) (w 0x6bc0dc86b510aa 0x236446b893d0352 0xbbc164879f1032 0x1e843c28a0f0be6)))))) (q (q (q (q (q (w 0x1dbc3b687591226 0xc2e02585630ba2 0x1aac1d181db1b59 0x10cc20484e90e66) (w 0x122c4cb82d30e92 0x36045ea85970b4e 0x174430d836d0992 0x3034608804b0ac6)) (q (w 0x107c09641db81e2 0x1ae424f8543021e 0x1e043c684e5124e 0x132c27f848b132e) (w 0x23a46f98855035e 0x1804302847703b6 0x235c5d5841d08e6 0x186c29f881911b2))) (q (q (w 0x76e07885630ba2 0x44c2148b7d0259 0x13a427986d900c6 0xb2433b8a53173e) (w 0x180423b84670b2a 0x121c5b88a0f0be6 0x101c02e88f51a52 0x30340ed8503080a)) (q (w 0x186c1b680f10616 0x148c02585630ba2 0xc6c0938037096a 0x345201bc0d90172) (w 0xd943aa8611121e 0x10646c184950842 0x1a1427f405d880e 0x4441778cfa8173)))) (q (q (q (w 0x199c2c986430bea 0x17405c84bb14de 0x189409487850f6a 0x21c442188f70d32) (w 0x1fe4078840b19a2 0x15a40918d7f10d6 0x164c53c405d90de 0x17602e886c8173)) (q (w 0x27bc2bc88f710e1 0x21b42b4805d0a7e 0x127a02ec1231afe 0x139420f83eb1b1e) (w 0x2e9c4cb85430726 0x11cc300860505de 0x1e8424584850be6 0x249c4b386b9121e))) (q (q (w 0x1e043c687830f0e 0x199206cc5d10c36 0x27e4094c63f0b6e 0x6bc42184d909ae) (w 0x36625d80d909fe 0x194408883a707d1 0x19ac62d866683b7 0x21bc20e80f101b2)) (q (w 0x1fe447b86990ae2 0xcd41cf807881b3 0x68c0dc8c6f173e 0x35341d142c98726) (w 0x12144eb85f30c0a 0x249c48789290f42 0xc2e3c087830f0e 0x1ccc18582c909fd))))) (q (q (q (q (w 0x139c274885d0e92 0x265c2cb85a90b4e 0xdb42648d8117aa 0x21943fb87f910d2) (w 0x364438862d10d6 0x186c0918d7f00ba 0x36b2164c0f10ba2 0x31d45e7807903ea)) (q (w 0x13245ea84950b26 0x15c443b86bd01e2 0x36443882c910de 0x21946bf805d0506) (w 0xc6c01b88690fee 0xde3368123024e 0x2d1a02ec57319f1 0xcd41b040d9844e))) (q (q (w 0x101c2434127874e 0x1f246d2838e8507 0xcf400a800b088a 0x5a40ad415982b2) (w 0xacc1c580c508c6 0x2c0208035055e 0xdc44ad42c98106 0x26c46e287a48617)) (q (w 0x5c3d2431b96f6 0x36ea1d1c8e50032 0x16ec332440585de 0x12d65c986668817) (w 0x1d52291c29b071d 0x8ac1a8468591fa 0x134c4a646b58206 0x4cc53d82668e37)))) (q (q (q (w 0x1e7e0f682548e67 0xe8e472800f0745 0x5cc04581550f49 0x15420e47c982f2) (w 0x1fe63258d5e883b 0x2d9240cc0531b05 0x22045ba493d914e 0x256e0808c34929b)) (q (w 0x12aa367c04d0d9d 0xc5406c44ab8c6e 0x566326815881b3 0x30e20a5c63b0295) (w 0xdc40db463b86e2 0x277617a8c96836f 0x26fa4f6c5731ae1 0xcec44849bf9b96))) (q (q (w 0x23463fb88d09123 0x15fa4f7c2570221 0x1245d8457f86da 0x436006810c9433) (w 0x28a24a7c36f129d 0x4408e4a298aca 0x29be2348b9e823b 0x30ea076c36d01d9)) (q (w 0xdb458c4a8588d6 0x14be222852e959b 0x36324c4c989082d 0x17ec6b04b198ad2) (w 0x26de2b789b69657 0x2cf25a3c56b184d 0xdb406d4b3d8c02 0x173e23585ce81b7))))))))) (q (q (q (q (q (q (q (q (w 0x16b25b2c56f16e5 0x31845a245ad8d4a 0x232618488c88d4b 0x5625a2cba11691) (w 0xdb462141598022 0x2dce2ba8cbe9693 0x28625bac36b1899 0x15a46624a1987ea)) (q (w 0x14be323852e973f 0x2cf24dbc205136d 0x8b45e94b3d88ea 0x1c6e075871a9757) (w 0x4ea5d8c0611a71 0x55c4334bb580de 0x2f4e0ab817690cf 0x2bba5eaccc911d1))) (q (q (w 0x2bbe19d85150432 0x303610f82310035 0x2dec4d88dc50035 0x30d60f2801a984f) (w 0x30e610381f70d45 0x30a422184410c9d 0x12fe25f898c8c9f 0x30ee1c686d70225)) (q (w 0xe2a2c3c587166d 0x311e3268b3782ae 0x1f3a626c2970571 0x243c55c47cf8c96) (w 0x243c4948d5a98b7 0x19ec16b867698c3 0x325e04582c2991f 0x303a65fc29f0f9d)))) (q (q (q (w 0x101c4db4c0f8992 0x331e2e88be6998b 0x1ff2667c3a9070d 0x1bf412147fd875a) (w 0x13d40dc8a6e8dfb 0x29ba67cc5d509fe 0x2e5267dc30705ea 0x3bc63c4d1581c6)) (q (w 0x34e6078848498f3 0x3c46718945068d 0x19344278a02928b 0x19043344a0382ae) (w 0x3cc4064ce38b7e 0x262e21d898a81e7 0xd126a0c32f069d 0x35364828929142a))) (q (q (w 0x199a6adc065084d 0x18f46afc66508ba 0x6b44ef4d618d26 0x23343e84d6981d2) (w 0x93e0f281ed049e 0x15b42d08a751735 0x22f445c88631afe 0x14aa3e8c831111a)) (q (w 0x157443748cd8b42 0x15944734a7590da 0x6253aca750ad6 0x16ec00c4d6d8b82) (w 0x192c5094d718b86 0x280c04680850032 0x35b26c0c013001a 0x15a44364d6d8b72))))) (q (q (q (q (w 0x2e6c42f4d838ade 0x359439f4d8d905a 0xc1442f4d8f87aa 0x23ac3168ba69b27) (w 0x1cfc4b389b31452 0xb02514ca390e7a 0x21ba6b6c2211ada 0x365643688731a7e)) (q (w 0x21c443986e910dd 0x367c45c46e990da 0x2ffc3f283051366 0x22726cbc62d174e) (w 0x365e6cb88bf1452 0xae42c981f50a4d 0xc544ff4da5857e 0x2bba4ffc01315e2))) (q (q (w 0x1f5439f4aef848e 0x7ca3eac56b1472 0x9a4293823d0a02 0x36ee5d987429b53) (w 0x340420388fd0f65 0x217c0788d6a91fb 0x21b247ec8fd1052 0x21026b5c83b16ee)) (q (w 0x23f46b54ddb9992 0x172430c847314aa 0x12ec26c80190b22 0x7d40068a031ada) (w 0xbbc10f81eb03ca 0x86419d83890726 0x360415f86430582 0x190c33482990026)))) (q (q (q (w 0x35ae664883091fb 0x223443188b914aa 0x280c6b6833b11fa 0x86410f81e5001a) (w 0x360415f87e30582 0x295247ec2990026 0x332441f81e50676 0x345018d6d11d2)) (q (w 0x21c410f889b0026 0x360414c82c10432 0xb7c2f148fd91fa 0x192c32485e285bf) (w 0x378e40585e49bbf 0x23b4280825103e5 0x1c144d98a990a4e 0x25744784de98412))) (q (q (w 0x1ed428a88ed1016 0x36a411e879303e6 0x8241b58de904d2 0x334c2b582990676) (w 0x257645e82ef11d2 0x27043fc845d02e9 0x27fc0a98387071e 0x1f8c15b895d10e2)) (q (w 0x23f46b885930676 0x280c14c8d811ada 0x2a624aec00d0026 0x20fa669c56b198e) (w 0x23a419d8cc914aa 0x79457888711ada 0x257415c821f1136 0x23f46b882991b02)))))) (q (q (q (q (q (w 0x23f6009800d1406 0x118c35d84bb13a5 0x1f4220bc5a1082e 0x1e4c2934463880e) (w 0x195464687d90c0e 0x1f541c98b390c56 0xcec52a8d7d08c6 0x168417782190ca2)) (q (w 0x87c6b682bf0ad6 0xd82231c29903ea 0x1ed462a47d18676 0x1aec00c87930c96) (w 0x30c2d0800d082e 0x18b43e882dd063e 0x202c2b58463113a 0x23f415f82ef0fc6))) (q (q (w 0x87c10c81eb03ea 0x280c14c8d811ada 0x20b2061c013001a 0x1e643868d0314aa) (w 0x369220bc88d0d76 0x32343ec86070f26 0xe4c59c862b0caa 0x35ac2b582990faa)) (q (w 0x49c20b8a551afa 0xadc20bc5930676 0x23f40fa821f0186 0x1db455c44639b02) (w 0x194c3ef87d90e4e 0xdbc3e8c0f10992 0x25745cf889692bb 0x33ec2fc867692bb)))) (q (q (q (w 0x259c3c98c131b4a 0x374432987d30fb2 0x2104419856b0992 0x164c4ae87ef1076) (w 0x257615c81f5057e 0x21cc41480370fa1 0xafc2c9895d10be 0x18ac22482b903ea)) (q (w 0xbb459c88910b92 0x23f40e48d490752 0x35b4127833b0ffa 0x2bbc6c082b9043e) (w 0x3450182990fc6 0x2cc40bc424f8026 0xe9c46188910216 0x1f8c15c821f049e))) (q (q (w 0x4c0068a03002a 0x42a127cd810532 0x360400a817914aa 0x145412881f3043e) (w 0xbb600682990676 0xea6436840713a9 0x118c45c83051b1d 0x345018d811ada)) (q (w 0x7d412788fd0026 0xa6428a825103e6 0x35fc1d4895d8676 0x12ec2c981f5049e) (w 0x23f452a88910726 0xcec28a825103e6 0x35b415f82ed1662 0x3450182991b02))))) (q (q (q (q (w 0x217a1d4caef0026 0x7d45778897082e 0x145412881f3043e 0x275614c82bf0676) (w 0xafc25d859312b9 0x275459888910726 0x280c14c8d6d11fa 0x25766c08013001a)) (q (w 0xea44ae80f11051 0x295412789d51afe 0x2bbc12888fd05da 0x280c14c8d811ada) (w 0xbb619d8013001a 0x21b443987950d75 0x105c4a7883a8753 0xafc2c989d50752))) (q (q (w 0x9440f981f5043e 0xa64405833b0a2a 0xcec1288a5515de 0x36046b682ed0346) (w 0x23f4009800d1406 0x1f5c1d442ed8532 0x18b44a88a388753 0x2b3452a883a882f)) (q (w 0x23f41d480c31172 0x7d4405824f15de 0x345018d811ada 0x145412881f3056e) (w 0xa6400982ed0676 0x225c231885e8187 0x280c6c08d6d0186 0x7cc10f8aef001a)))) (q (q (q (w 0x4c19d851504a2 0x1f6452840c38532 0xade391890b1226 0x19c1378a7b0261) (w 0x7cc16d831e85db 0x1f5444c43a98572 0x202c6cb446391ce 0x7d410f84630fab)) (q (w 0xf242c988910726 0x35b40618a7511fa 0x643e7815313fe 0xa64009800d1406) (w 0x365c23149519b02 0x82444c44638792 0x34fc44e495d91ce 0x25764ae8a29112e))) (q (q (w 0x2544405899308c6 0x35b418280c314ea 0x54c4ff88910726 0x164c6c082990f9e) (w 0x4c0068a030032 0x202c6ca495191fa 0xe4c14c82b905de 0x7d440586e893ab)) (q (w 0x30c328829913aa 0x22446b688fd12a2 0xa643e7815313fe 0x3450180191b02) (w 0x34ac3c749518026 0x280c1d3889093ab 0x22ea528c013001a 0x35b452880c30faa))))))) (q (q (q (q (q (q (w 0xe4c47e82991b02 0x4c0068a031122 0x22323eac9510b26 0xae43f188b90412) (w 0x93c45c4a5183ea 0x36046b68a750ad6 0x4c0068a030532 0x35b452887d494f7)) (q (w 0x54c4ff895114f6 0x3450180190f9e 0x1f566c082990026 0x94445f8dd91175) (w 0x23f445c833b1016 0xae417789511ada 0x1f5410f81f31b02 0x3450180190a2e))) (q (q (w 0x1f8c19d82990026 0x4c3ea821f0572 0x367a3eacd810532 0x21bc0fa862d13aa) (w 0x1ff412782b910e6 0x1f5443688630fc6 0x23f46b6833b12a2 0x54c4ff88910726)) (q (w 0x3450180190f9e 0x93e6c082990026 0x164416e80c31bc5 0x145c325824f057e) (w 0xa646c080191122 0x93e009800d1406 0x28a423185a111cd 0x334a16ec25714ea)))) (q (q (q (w 0xbbc6ca47cf8b42 0xae40f28da68fab 0xa646c080130fc6 0x25466cb88ba9123) (w 0x2542448c3a71121 0x29d432886e908c6 0x1f544ae8a5088c7 0x1f560fa82b905de)) (q (w 0xb762d082dd112d 0x22e445d8d3f117d 0x164c15f82ef05ba 0x19443ea86e908c6) (w 0x35b42ef889113c2 0x23f4009800d1406 0x27fc405824f0876 0xb766c082990776))) (q (q (w 0xe4c19d8c590571 0x118e14c8d8105ba 0x22ec45f87cf1119 0x3c441d47cf9172) (w 0x25466638d9a8fab 0x257644c889d0b42 0x27560c782db06c1 0x31724aec95d112d)) (q (w 0x2cc16985a10986 0x9a432a865718fe 0x242c35987d904e2 0x277c1a581810e46) (w 0x4c4ea817901be 0xbbc3e7895d0726 0x1ba43e7895d06d6 0xb4e1778a750ca2))))) (q (q (q (q (w 0x3040bc89710215 0x7d416083a908ba 0x2ce4306833b002a 0x177c44882dd0726) (w 0x27fc12784630876 0x346c0880b0776 0x316416043a98532 0xcec1d482d308ba)) (q (w 0x280c6b689ff0892 0x2ce43158387001a 0x224423182dd0726 0x93c1dd843b0bbe) (w 0xa6440580131b02 0x624097424f91fa 0x93e4f0824e85a7 0x24ac4ec40c38186))) (q (q (w 0x13244c142dd87aa 0xb7c04e8d3c8753 0x123c30c864b1bbe 0xcec64c86270942) (w 0x91c2ba85550aa6 0x1ed42f543bb8a2a 0x1aec2b484638f26 0x23a4374c5a50bbf)) (q (w 0x172405f81f5043a 0x91c28a85750aa6 0x54c0f38390817f 0x92c50380ab063a) (w 0x145419d80130c92 0x92e1238b1315de 0x92c1c8c69b1a49 0x2bbc4438575017e)))) (q (q (q (w 0x123c30c40bf8776 0xcec05f86430c4e 0x145412385750aaa 0x91e10e896a817f) (w 0x92e2c985a511d2 0xeee69083ab169d 0x123e470801315a5 0x154e10e85770639)) (q (w 0x1f3e6fa855d17cd 0x23a4448c69b1519 0x92c47885d10f9e 0xd841de88bd05fe) (w 0x221c19d83c9048a 0x26c444d88e10186 0x22f2125c0bf11da 0x1f3a125c24b091e))) (q (q (w 0xbfc1de88f10ba2 0xe9c45e448f8b4a 0x7c44748389091e 0xcec125860d0a22) (w 0x30c44380bf11da 0x92e4d8889b11c2 0x2102247c5a50f9d 0xf241ea8aa50236)) (q (w 0xbfc6fa87990e8e 0xe4c1de889d1112 0x26c419d836506c2 0xa7c40547cf848a) (w 0x1a4c6b086650b8e 0x190c05f87cf11de 0x1a223e7c51b0496 0x11c423788e50d26)))))) (q (q (q (q (q (w 0x1a2424686249017 0x6428b85830c32 0x3584332866709ae 0x190c405833b0d26) (w 0x8742bb810c92bb 0x30c3e7895d11d6 0x43612586431016 0xa743e7c5530b8d)) (q (w 0x135c1c7866903da 0x190c19d801902ae 0x15a450649838186 0x36d410786bb13ab) (w 0x1cda4ecc8851132 0x280e2ae89ff9462 0x29524ecc3c913b2 0x17fc41d8545047a))) (q (q (w 0x249c6768bff1686 0x186c2b185ed0f62 0x27646d988e70ba2 0x16f44d8833b0792) (w 0x190c26c86690b26 0x2d0c41d45ed8186 0x2764313855b1b66 0x9141b28a550922)) (q (w 0x26c42c985b70792 0xe4c28b86190186 0x17b44c1829f0712 0x17b619d86430792) (w 0x171a2f2c2eb0bc9 0x1f3a4ecc21d0432 0x187c68847cf848a 0x7cc309849714aa)))) (q (q (q (w 0x3412287cf0532 0x11b4054846f0676 0x199c21a843f13b2 0x27fa0f9c6430792) (w 0x2a3431188d90ab6 0x17b446e81f30cc2 0x3c454841f38b26 0x17b652a88390376)) (q (w 0x17b2123c511048d 0xcec44a88d9048a 0x16442f283888a23 0x14444c18517053e) (w 0x19a425d84d9048e 0x190c4d8833b03e6 0x2fc086866d0792 0x1a641dd410d8496))) (q (q (w 0xeee2ae8a8283e7 0x9142ab85531172 0x223406188791176 0x14464d8801303e6) (w 0x7cc288895d117d 0x5a41f641f38026 0x171c14c8313071e 0x1a643328667151a)) (q (w 0x7cc21a843f116e 0x2fc1258643021a 0x18c21440bf8676 0x136426b8018821b) (w 0x92e48a8a2a83e7 0x144617c82010551 0x138e236847109c5 0x23922a9c3b30d1d))))) (q (q (q (q (w 0x18cc316893d169a 0x10fc237843508e2 0x274c39b4591887a 0x128441c45e58992) (w 0x184e1b785ed8c4a 0x1f3e19a86430711 0x154a49ec03d0ef9 0x23942a9c46f08e2)) (q (w 0x264c66b8c2c92bb 0x87c118877c9307 0x1f1c10c82ba93a7 0x2054053809f0efa) (w 0x27fe1138c9693b3 0xd2a503c1bd0d59 0x15c42714a0d8402 0x1a842ea86fc89c7))) (q (q (w 0xc9419389990042 0xd0c1a58ad91936 0x1cfc3a089050e0e 0xc14460881107aa) (w 0x138c46c820906d6 0x104c41a46fd91ba 0xc1421a8ad900ae 0x2d5c27188d906d6)) (q (w 0x29242c985c70f8e 0xe2c1c486650cce 0x27c21f843519be 0x15ac1828815014e) (w 0x104e19a84e311b2 0x104c5b18d690bd9 0xe4c1cc80790ff2 0x10fc21a88e10dfa)))) (q (q (q (w 0x8241b58305087a 0x104e46e84e311b2 0x104c31685a1155d 0x237427188d90ad6) (w 0x36ec1ee4413860a 0x129432b46fd8166 0x1ecc4b389290cee 0x26342f9862d0f62)) (q (w 0x230440884650dfa 0x169c1ce839b0c36 0x12962e88cbd0b2e 0x12942f98a970f79) (w 0x17442b2836b060a 0x1e419a83930826 0x16ac28844a58732 0x16fc54c88d88dfb))) (q (q (w 0xd823e3c6650b26 0x129447087cf0f3e 0xe4c1cc8079066a 0x104c29f82570152) (w 0x26645c283d4894b 0x26cc3e347cf86d6 0xf5403c873f0ff2 0x23841b584350fc2)) (q (w 0x1f3c440861b082e 0x104c25283050ba2 0x169c253890c8827 0x31fc0ee8207018e) (w 0x28ac1a286550cae 0x2414494837906ee 0x28e439e873f0e56 0x18ac31e832311c2)))))))) (q (q (q (q (q (q (w 0x2d346c88393114e 0xdac20988e50d1e 0x2044232846f08e2 0x257445b40c79182) (w 0x100c67d4413818e 0x2e9c2148d010c6a 0x259c3ac87a10cfa 0x230440886db0dc2)) (q (w 0x340220bc5d10ade 0x1dbc20187a119f6 0x13cc31a84851922 0x2304408867d174e) (w 0x76a232c5d10ade 0x2b0c24288e10976 0x11cc23287e5121e 0x4d408781a3093e))) (q (q (w 0x138c46e84170262 0x95c0338cc911b2 0x247c41c80f10826 0x11b423780c7116e) (w 0x1e842c98a0e882f 0x4c447086e10cca 0x127c453810f181e 0x11bc3088617066a)) (q (w 0xbb2232c0f108da 0xd84087823d1bfa 0x138c46e846506c6 0x156c0338cc911b2) (w 0x31c45b862301e2 0x17b420b83930826 0x26bc49e40c78c26 0x264a209cc2d1326)))) (q (q (q (w 0x2364662888113a6 0x11b42378cc30826 0x31e06388950827 0x194a20bc10106a9) (w 0x101c2d08483142e 0x1296081835488cb 0x2aba253c1e5024d 0x11c45a644e38c66)) (q (w 0x30e43b145ed88de 0x1f1e11e81268c27 0x11bc3e7c4a11659 0x205641c881188da) (w 0x23063498d0911c1 0x230447280f11a25 0x31c209889506de 0x20e24aec8111072))) (q (q (w 0x1a6447088111a1a 0x2254063895d116e 0x39c1a240c78826 0xd2a209cc39101a) (w 0x16a432a40f381e6 0x169c26a865a92bb 0x274e2d3865a89ab 0x21ac12685751625)) (q (w 0x224446c4a17818e 0x1f9449486550b42 0xf2432880c710d6 0x2372514c8e50c5a) (w 0x28a45d38a31942e 0x29262f688e50c5a 0x1944063889110d5 0x375c3e94a518792))))) (q (q (q (q (w 0x294446c85a1144a 0x285c46e861b0ba2 0x29241c9833511ca 0x28a45cc45ed8bda) (w 0x28a62f688a711ca 0x29261e4881113e1 0x229c31985a10bc9 0xe4c51a45e58bda)) (q (w 0x204446088388bdb 0x2364063886b151a 0x22545248a290bca 0x1cdc46e45e59462) (w 0x19543ec8793142e 0x21aa2c8c5910b42 0x230619680c712b2 0x2362038c07104fd))) (q (q (w 0x17942c8c5911182 0xbfc2d48cbc8bcb 0x31e063886a9183 0x84e00386fb0425) (w 0x2c8c2648d8b11b1 0x20e237dc0c70942 0x285c46e86fb006e 0x11c434b868e8df7)) (q (w 0xdc40a486b88de 0x22dc1c9886b11ca 0x2b3c44048158bca 0x19542d085a911b2) (w 0x1bec3f2823d1252 0x179445b862d174e 0x205450b88dd018e 0x205634b891e8df7)))) (q (q (q (w 0x22dc37d88e51666 0x236237dc0c70bca 0x239434b8a8d16de 0x237406385e5116e) (w 0xe4c66a486b942e 0x259c6c48ba7047a 0x168451287d3124e 0x174430d862d0df6)) (q (w 0x21ae50b88dd10d6 0x23644acc22d1325 0x1bee37d80c710d6 0x26f447286970aa5) (w 0x34222a9c5e5116e 0x16462c888950df6 0x20e42f2c4a11645 0x31c2a988d90b22))) (q (q (w 0x132445045539462 0x18542ac45918ac6 0x11b4238824d06c2 0x72445946fb818e) (w 0x30b449e899290d7 0x26c4236846f1986 0xc241ee48a1818e 0x173436448b3837a)) (q (w 0x23941cc88a68d93 0x154c470863d0c86 0xf1c37d88dc927b 0x2a4053866d1732) (w 0x171a053c8a7116e 0x10d466d834d045a 0x1bee19780c7087e 0x2384472863d1015)))))) (q (q (q (q (w 0x9e41f3480b8aa6 0x1a6409383a711ee 0x154c47080c704f3 0x26f634c866491cb) (w 0x23742e884071ba9 0x238434c80c71a4a 0x2394453880b0aa6 0x2284541889491cb)) (q (w 0x23941c98ae31102 0x2a3447b88d90ab6 0x31c34c8d2511ba 0x2286405855311c2) (w 0x2e6445387f90cc9 0x2a3446c84071a52 0x154c47080c7086a 0x202c2e888a1116e))) (q (q (w 0x349446e48e58ac6 0xf6a472c0c711ca 0x27fc26e4a179b76 0x15fc453866913b2) (w 0x185c307874d112a 0x2384063843d086a 0xb0a21ac1bb0aa6 0x31c11382870062)) (q (w 0x22542c4877c912b 0x27c21a8be30c3e 0x20e4405866d087a 0x11bc2368cc3018e) (w 0x10d619a8388813f 0xe643b288a70542 0xbfc50b8393127a 0x31c054843f1102)))) (w 0xa98376 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1134996176338190460),(20,841880227769477501349567528973),(23,129659803073003585993244677),(27,98964569792537),(34,89070240825351),(39,9482671381920133210176),(45,732891937394506636878170759173),(46,1040457421292904614),(56,53198971810228305814225028),(57,65288193085858804929790084),(59,1204362755334056931519491046516668190142177286),(60,1523770),(63,25942680003083386629978382538154258800297690316804),(75,14942214005766452543494),(79,77682191705784606883250241),(83,1720488869995430015),(84,512559164760359310722953838617),(92,139102986444909),(95,842266049990860924),(97,927844339186688157),(99,1695912),(102,129660319644891343849947155),(108,779215655408902277),(109,2398355981899552464916),(112,3434420939639462207996009697555111797843869700),(114,11363446580124630360083),(118,2398315446752919101445),(121,8052879203663255250252853686804486),(132,98966516727957),(134,1477237856945774609),(136,8117405154332609020028),(137,152834129715218),(142,927847637788549264),(147,12953542822),(148,140754468823269),(156,53198971810228306418278551),(165,1860056471199768605),(168,122059079704743),(172,120409074008211),(190,792376530320781444725915140127),(199,7600855791170697257094),(206,11946737823),(217,193520220741649),(219,1441187617638129681),(232,105563922071704),(235,169883070341212),(237,77380587498735596383502488),(240,11946737687),(241,124825206662251983023669283),(249,9335106465119698444445),(252,13134568226422339739683),(257,10330428900450345582609),(261,37783433323417594587586566),(265,1338767792904755849467804898082820),(266,2028404381750012634529708617285636),(288,2576170576490284032236265043787782),(289,1324114368627269666),(291,129757741392035),(293,1607817506322817060),(295,8486430118245580431517),(298,1035923583082487970),(300,93089354384380973252157479),(316,139101174456489),(321,186923755388948),(329,9335115478367811109028),(347,11400650846886532259876),(356,22838394147670992534588661047346903572227323732101),(361,84627131914996503032307732),(366,314474552636884617939814580269),(367,139654017663153),(374,257508454903905801540701700116),(381,732891937394493123879929782280),(389,1441187617638162457),(390,62266690270133665270054970),(397,1144013822497103998),(398,70124781871093701105991844),(431,12752142471),(441,1044941228167471256),(448,57733107761610763644657804),(451,104466155389082),(454,14794640053176776130566),(456,1144052859320926377),(465,1144042962843959422),(468,4612172442925030309920),(469,7600927858112328761478),(476,102816284008614),(477,572013784303312941),(487,234973840050218156577256988285099744626166611094585348),(489,160950945523554989120541605908),(503,89070240825411),(505,186923754954777),(508,887298196832829572),(509,109412279795844),(510,950348591616016516),(511,1022406185653944452),(514,1044928033288757257),(517,1153060609606901933),(521,8052879203663255250247356195586052),(522,13691822212),(523,99516809453721),(525,21878325319),(526,1884359),(537,15053020595190753755202),(538,137451705688234),(539,923326993851793540),(544,986377388634980484),(545,1058434982672908420),(547,128657491853447),(551,119697676230361337964380226),(556,1044961022799282308),(557,16980598910),(560,1582216129874555527191914881269764),(561,196270208417896),(562,563017030409355346),(583,4058747622506614882349),(594,99516809420933),(595,106115422789795),(597,227057674706970),(600,1153061707172241598),(602,1139548159443189824),(603,17047478427),(604,1932183345142005792),(607,20771337599837721755952502195699712006),(608,193522570059805),(610,208915598630941),(614,14499703850169486917698),(618,208915598516253),(623,16913244316),(625,563009334029017136),(629,1576329145188302878),(632,139652943790238),(648,90673421260580225223573545),(652,1053968771944571042),(654,8560329705974532456599),(655,8560329705974532653222),(657,9224430485583491866778),(663,9445881510102939951297),(664,140199075184697),(672,71335072835338727463297176),(681,1695869),(683,12550791337),(702,1153061709117513791),(703,4685765761137155244057),(704,1441187618644893713),(707,1067482317055287474),(709,14093884498194169970782),(712,69827377856615),(717,193520221036561),(718,874024055004490868137346400288),(719,208915598762029),(726,6896281736338068195154390635642886),(743,18444864046566870888793636277804122116),(748,14093884496543895527471),(751,60480388112420),(752,131407344877742),(753,139654017663150),(754,15369314457),(755,107598493591316253230112804),(756,68727664844848),(758,1441256894924070968),(773,8707908163813707972773),(777,17614096554156082120614530692296097798),(782,218261514805350),(784,140752992379033),(797,10330469437794794242065),(807,628949709146599426510627586180),(812,37783433354957087979569220),(823,33249444828890287965601824),(830,1720444884026638398),(831,1139537714687090857),(832,68726725025821),(834,180875837456452),(846,12752142483),(847,14352044320389790793794),(848,14499438098204019703812),(849,14647012050793696116740),(850,500916747792812259683756678651354122797062),(851,14794766178158820032578),(852,14610172612439680614406),(853,15089733908562725355524),(854,15089787958356128956422),(855,125906229297196),(856,93394131737694472273362980),(857,3481897),(858,815249400431583365),(859,10330469446041131466772),(860,3547417),(861,195720318328868),(862,1144041864204951750),(863,128108406833255),(865,3350797),(866,126035018195834416413818922),(867,14462598659850004201478),(868,128453054356547607387193386),(869,193137991266184144307630505990),(870,126035018231859363464044579),(871,459406197741830160),(872,215512735735910),(873,19948530537359028045004804),(874,3252503),(876,3350807),(879,3449113),(881,3121433),(882,208915598884965),(883,3219739),(884,60479917891620),(885,3416349),(886,3547421),(887,1582186419313723367543556622385158),(890,219910782247014),(891,881506399244266231986234236964),(892,3252517),(893,130306020958389),(894,90672277562447655231373353),(895,17114529985),(897,2941225),(899,3449129),(900,9445660813377011974278),(902,3547433),(903,3219755),(905,3416365),(907,3481901),(908,3547437),(909,37781957421750014127054870),(911,169881795076132),(912,837765198806908986),(915,3547445),(916,7600927850964630765702),(917,3383611),(920,3547451),(921,1135933792441156705994167803887624),(923,195720318345317),(924,15829197995813016141844),(925,89070240825423),(931,3547457),(932,14499618272979467206722),(934,99517749108905),(935,3285319),(936,99517413359749),(939,3449161),(940,3481929),(941,3514697),(943,1076457628526428294),(944,774708206148550700),(945,14610298737421724516418),(946,12752068771),(947,208915598368797),(949,11806488200064675471392),(950,3449173),(952,4612172452270946295845),(954,3481959),(964,3514721),(965,756693807639068712),(968,99517413433477),(969,3449189),(970,196271349407852),(973,35667370448773718028861510),(975,1035923583283822759),(976,3481969),(978,1144003375592931454),(979,1026909785281298532),(980,729668911339962396),(983,208915733127260),(987,1035916984536039526),(988,810737003167514676),(991,37783433399989785114329138),(992,864780198695960640),(993,729666712316706840),(994,27404360062709763976092039114932252269254893764612),(995,12953542695),(996,5152276789468475225108085965226110),(997,1126002722589589651),(998,8154447271713762754692),(999,14899789977),(1000,37783433354930696478818329),(1002,1026904284635504661),(1003,1026913082406707240),(1008,4685936901221933056048),(1009,510089633756252594936701231238),(1018,62870636635070970534658181),(1020,138002401026172),(1022,1148524020402372778),(1025,84635064014948198072393736),(1026,636371306413636790925481361577),(1029,1695870),(1030,14647012061241271173124),(1031,120409476784285),(1032,1695897),(1034,17114341529),(1036,15637995687),(1050,71636086715060426458071173),(1063,986391134744920196),(1075,8191345281055680061597),(1077,7121298991500185804953),(1083,15504023768),(1086,65894058146394448495747219),(1087,425883413369146834369548369936),(1096,1144052859186708649),(1104,13893116022),(1105,229256563753028),(1113,175926222979089),(1120,4686036005155766804525),(1121,62266800995634103197048966),(1122,12949965645805820968966),(1124,63140865323836744350787136037151031302),(1126,13134644787616005259300),(1128,415961757322706005379592093700),(1130,797232803100295327),(1138,140753327743094),(1145,1441187619047669805),(1146,186923755470868),(1147,16980443329),(1148,21542699040),(1149,186923755470930),(1150,7600900826617349382268),(1151,23622582301),(1152,71333670855769177309012108),(1153,1582186420220897410657437207363590),(1154,3416373),(1155,5071181823046891671876383026725021),(1156,208915598770235),(1157,3449141),(1158,2150158270771006118228631549427716),(1159,3416405),(1160,1896074823529340981),(1161,3481957),(1162,2924853),(1163,11400574283493642354724),(1164,414366903604477984),(1165,1053968771944571045),(1166,1026915284316102803),(1167,2097305),(1168,1360019),(1169,62266800950595908302741638),(1170,127006345150633),(1171,3383655),(1172,3416445),(1173,3121473),(1174,4612235493320216215577),(1175,2629917),(1176,1715907196317270048),(1177,71335257271255916770336908),(1178,1387141124581662740),(1179,3514709),(1180,3121461),(1181,17181769881),(1182,138002601353279),(1183,11363649243757330972717),(1184,11363446580124630491177),(1185,8707732492637753811089),(1186,462835196501346763833752690638523688230918),(1187,15237560108916392214578),(1188,208915598884893),(1189,2793781),(1190,1053962173263740972),(1191,238713322655186969),(1192,38387379737915390433820708),(1193,140754468946029),(1194,131404391661743),(1195,76775349875223930735075497),(1196,15369412777),(1197,815240603533221912),(1198,208915598884909),(1199,1071983720276500646),(1200,124825944802264998271008806),(1201,1139534964633067698),(1202,12752167062),(1203,3383679),(1204,193520355254301),(1205,1062975421308805284),(1206,118761350283417),(1207,12752142489),(1208,12752216217),(1209,15235195044),(1210,3137905),(1211,1661896990164615260),(1212,22884876320),(1213,194072191909980),(1214,563017029939593248),(1215,2892097),(1216,176477925244960),(1217,99516272541842),(1218,17181761765),(1219,140204713017537),(1220,1139538262295347332),(1221,138554237493404),(1222,2150158270771006118235229424582662),(1223,23623344160),(1224,9371999959316109738182),(1225,1482916),(1226,38387896309794900678262816),(1227,4686022498755334094940),(1228,38387453349228756796334128),(1229,1157524068602740788),(1230,140754468831411),(1231,139104060407995),(1232,2629941),(1233,1153060609606852781),(1234,1144033066433953942),(1235,12147957907),(1236,2318615),(1237,1035933474190286912),(1238,12953542803),(1239,15369412771),(1240,12148088995),(1241,3416421),(1242,3023205),(1243,55529900974121),(1244,9445660813376743514246),(1245,1337599879211679769),(1246,139105000063169),(1247,927839390578950288),(1248,927846538478362758),(1249,137451705688218),(1250,106114617491606),(1251,106114617516182),(1252,2924885),(1253,27918041120),(1254,1153061709118554305),(1255,15975132598552018321428),(1256,11342733462),(1257,208915598639181),(1258,196270074142768),(1259,208915598639163),(1261,1153061709319864540),(1262,202317052108841),(1263,19647110842791150504640532),(1264,12148121763),(1265,262471398731796000620362768390),(1266,1062977070912282820),(1267,1391648022743875616),(1268,619032286222284303674125713542),(1269,12961311729172319095035640455412973574),(1270,8523427179288354660498),(1271,8117405149934025408553),(1272,932350688062799929),(1273,9408767325230800699526),(1274,1715941283929243707),(1275,77682044068789868492537989),(1276,1053962173263708200),(1277,6085460710890110692861538700902412),(1278,140200283357334),(1279,8707655931444424056965),(1280,1391682110758453289),(1281,69826236964965),(1282,186923754954772),(1283,123615543040430598565117958),(1284,140204713132252),(1285,137451504263341),(1286,11363446580124294914068),(1287,1657394489109315687),(1288,1126002723126501533),(1289,75565464626740940365758598),(1290,208915598639155),(1291,33249297254937698289188896),(1292,373817462782877700),(1293,257522057164172480577295237156),(1294,1720444882952634419),(1295,11585127269531094761514),(1296,77378853383184482160582790),(1297,119859250946199),(1298,208915733127276),(1299,1711554783766872084),(1301,1387141124581662756),(1302,423383449311879188),(1303,11806208975238309609497),(1304,1695846),(1305,1387199398697934898),(1307,69823067010595798060761222),(1308,1441187619047645225),(1309,1004400035360940166),(1310,1031417234541576325),(1311,4612235488371809861661),(1312,311984466277949301900057903110),(1313,12550840484),(1314,9445602264932320223377),(1315,995382389537726610),(1317,137451907014810),(1318,1387139475112755225),(1319,57430876315712655801376914),(1321,1837526928325197890),(1322,11946737817),(1323,180324604911624),(1324,8560320698772056490117),(1325,12148064406),(1326,11363460092572981370921),(1327,9335110950025413558412),(1328,911223009354661948754124898352),(1329,2629913),(1330,3514649),(1331,139652540383256),(1332,8707786537483153735837),(1333,9335097462319832735908),(1334,1720444884563222575),(1335,314468810017930061360973086726),(1336,1531268957846544409),(1337,6004286543808853847535879765303304),(1338,126459139391593),(1339,1900697),(1340,139104060408001),(1342,1441187618644951069),(1343,10330428905398617710612),(1344,107606942200102010191380500),(1346,314470320990737138909272211462),(1347,10330428905398416384020),(1348,10330428899900589785108),(1349,1720444884563222559),(1350,17181745321),(1351,186923755151389),(1353,9408767325229592846470),(1354,1441187618644926496),(1357,193518408802329),(1358,8707786535833684967581),(1359,3800484171886946000916),(1360,1612358492500041798),(1361,12752142359),(1362,9371810779537410039833),(1363,193520220741657),(1364,7600927850414807957638),(1365,9371995421074818834541),(1366,563009334029287472),(1367,563017030879215664),(1368,89466672332408328712167432),(1369,563017029805293588),(1370,4612235516961729691668),(1371,12545173129389018619924),(1373,1477237856945905689),(1374,202318663221351),(1375,732914304293092965191679926280),(1376,186925231865876),(1377,186925366001684),(1378,255045572327589054522597621764),(1379,12581165904211053658180),(1380,14056905430107817787428),(1381,37782916828106975730884644),(1384,18858344480),(1385,7600927855912097652870),(1386,139104999932013),(1387,16926917054674196890812424),(1389,102816485245076),(1390,2066274054525658800136),(1391,563000534714720281),(1392,3394570235521884635156),(1393,1153027620231028905),(1394,1153061708379988102),(1395,12751913095),(1396,8117346601489669456017),(1397,14093884498194169839678),(1398,1387141124380196884),(1401,8707908163813707686021),(1402,131403183644834),(1403,8707908163811694452905),(1404,535978936950497300),(1405,1556615),(1406,1148531167496110214),(1407,7600927850414539522182),(1408,1026913077574344741),(1409,927847638929375366),(1410,76169005158808874831290492),(1411,121510733480134),(1412,14094388937636923261046),(1413,1135028615085564057),(1414,104465551450281),(1415,118757994471572),(1416,62266690274635064800313478),(1418,37783433354930696478933028),(1419,8707642418996274503813),(1420,55531511382024),(1421,2109509264084285687177835008262164),(1422,6383294111765882896529),(1423,1445686270268686372),(1424,881516070503235680684076204053),(1425,15369699497),(1426,8412471985915394564120),(1427,3984951634063914205204),(1428,129205368479917),(1429,945861755995310209767865737278),(1430,122060287819929),(1431,1153061707239112873),(1432,995408229403304106),(1434,12752142495),(1435,9224358429639325401245),(1436,1126004372998037667),(1437,1603338648727339044),(1438,94911081177237169885134876),(1439,38385793115237226436042772),(1440,1148555359906414687),(1442,4259943249667425820695823979991911906329042950),(1443,911213333151244450786676432937),(1444,1387144423317872665),(1445,983017480915924713164960333830),(1446,140203706269883),(1447,77378853383193828546289798),(1448,1612358492500041766),(1449,12752216214),(1450,1657384043480096813),(1451,163284725334064),(1452,30789077278745),(1453,186923150901253),(1454,106179065807071620372715647736749119029252),(1455,1153061709117382719),(1456,180324604911641),(1457,1053962173263609884),(1458,4058535924186264895513),(1459,10330428911996291489817),(1460,1139548708125474840),(1461,9445872497402905296920),(1462,11806208975238511042601),(1464,35667370430758769427791940),(1465,15973802153),(1466,11806488200064876847145),(1467,35738288988185),(1468,9445872497405120061573),(1469,12147990675),(1470,2695449),(1471,1860053724232704050),(1472,195719848108068),(1473,1387139475112869913),(1475,115457101795695840444555323),(1476,139103993372892),(1477,196269805453380),(1478,2695465),(1479,1053962173263904832),(1480,1053962173263806516),(1481,141304223744064),(1482,186923150901267),(1483,9482774990553039233174),(1484,1720444883556638779),(1485,10920724719606218129433),(1486,10330428905398147907601),(1488,1720444884832141391),(1489,13135613059882595680276),(1490,3023177),(1491,1720444884832018494),(1492,15680777424775630618672),(1493,8486533703786325909568),(1494,14093884496544901898271),(1495,414366904007131168),(1496,32644834304586440102821905),(1497,233653603729456),(1498,6235720156976914792593),(1499,119688342114785452127027206),(1500,28790456352),(1501,111532852461697978193625191),(1502,24763924512),(1503,1139548160047939757),(1504,125906229543085),(1505,77380661222661496975368326),(1506,1157565306463895705),(1507,563017030879133788),(1508,4362412057),(1509,1720444883556614203),(1510,89620667891861),(1511,129757876101284),(1512,1035932928931324066),(1513,8117553783565471350924),(1514,9298185902037932515353),(1515,1482789),(1516,186922479886361),(1517,864790644794064940),(1518,486445938723127325),(1519,495453136836861977),(1520,1441187618644951065),(1522,8486317523306758316182),(1524,131407546204334),(1525,54706291693545518841274393),(1526,180326886907974),(1527,9335119980317432512564),(1528,15680777424775630159913),(1529,19647221536769141228437524),(1530,119688341966159519812812806),(1531,160949132024145109882421641236),(1532,11806208973589243617321),(1533,89462576925535985947975705),(1534,1261038683667202055),(1535,38387896264764402700894256),(1536,104465551376407),(1537,11400340065522666471449),(1538,9224362949183414198299),(1539,119310367735974),(1540,584378428267149782079415623825),(1541,2892073),(1542,9297974259800998035580),(1543,562982392571437081),(1544,22817759252),(1545,1603340298196131876),(1546,1720444884832018526),(1547,3023157),(1548,1787985130246430754),(1549,202317387661353),(1550,1720480069539807335),(1551,1044928033423794309),(1552,4685941425711542935577),(1553,23623090253),(1554,23622967328),(1555,1135006623242363004),(1556,9224173766658688598148),(1557,202317119479856),(1558,1482900),(1559,1261038684137005063),(1560,193520355467296),(1561,96718751334931471333171241),(1562,9297911205006893154428),(1563,1441187619047669789),(1564,119988322805682997972582406),(1565,23575750718060684598444038),(1566,2150158270771006118239079124484100),(1567,105564659392553),(1568,76473302829213114661445684),(1569,1387141124581662745),(1570,1139548708125704244),(1571,986392784549593245),(1572,1139548708125802560),(1573,1441187619047669801),(1574,6899875013320668119180),(1575,1441187619047669785),(1576,14094316844858177667134),(1577,1135035763589218428),(1579,462802131792665102541336481101433465257988),(1581,126041880303536452147642388),(1582,564532698138107373520033136656),(1583,3791507817615253939296232837558663009007730704),(1584,1878069771338743828),(1585,22817767491),(1586,23623073871),(1587,125906228445212),(1588,208915598884941),(1589,1477237857080123417),(1590,140200686010518),(1591,62266801009147651730702470),(1592,14093884496544902504510),(1593,973040820109872077192202076164),(1594,12953542806),(1595,815244451488366616),(1596,15385052987363101450245),(1597,11806488200064675471401),(1598,2048768509300306193827614299308036),(1599,25502392427),(1600,84626873556996129510555656),(1601,15385134061506068439059),(1602,193520220758039),(1603,3394453133683826302996),(1604,186921540288531),(1605,8486317514509389709340),(1606,37783433323405499087339561),(1607,14093884496544902397999),(1608,468424944284893192),(1609,17114341536),(1610,6678284371713736900709),(1611,8707655931444088512645),(1612,17114661057),(1613,89464237146016167670128678),(1614,193522435334169),(1615,193522435301393),(1616,68723436396569),(1617,2793801),(1618,12148048020),(1619,6678496062888065990684),(1620,1031423831543480348),(1621,7637767290967913898130),(1622,13135613063734913368105),(1623,12580931673594418855944),(1624,169882935853115),(1625,209464347951208),(1626,563017031013466216),(1627,196271215165548),(1628,4612172464367922946089),(1629,2892057),(1631,129205166956698),(1632,38387896309803697845370974),(1633,14899789971),(1634,6778363945),(1636,55528894308377),(1637,68725651234848),(1638,1135035207523737625),(1639,869297544165146778),(1640,6778232857),(1642,12752167078),(1644,12148121769),(1645,102816485318825),(1646,128654404575399),(1647,1126004372997906579),(1648,623997344674162589130818617468),(1649,1139536614571860141),(1650,1153061709118038183),(1651,2398355985198288732185),(1652,6862751781111663534112),(1653,186925365886996),(1655,140754468946013),(1656,292763116192866312),(1657,1535758262816096276),(1658,1441187619047669791),(1659,3984965149814424125508),(1660,7139722650806969094241794442600454),(1661,314468810017930061361174618118),(1662,8671001134076987064454),(1663,16980312257),(1664,202317521879081),(1666,2892105),(1667,17114833112),(1668,68723235266585),(1669,1148557009979556030),(1670,68723033841689),(1671,10330428898801078157332),(1672,8560050449808729768068),(1673,571992889555623956),(1674,186923150942227),(1675,3837377668280903606297),(1676,1878031834496253977),(1677,10920724717956950687769),(1678,140754468831467),(1679,35667370430758769427791920),(1680,1153027618821611665),(1681,2097257),(1682,17181761705),(1683,14093884494345342271579),(1686,486445938924453896),(1687,63473212919788621643773821194632036358),(1688,14499438098204489588742),(1689,193522435866656),(1690,1585335794619916313),(1691,1044961022799544357),(1692,1531274456344207385),(1693,27985420308),(1696,12550840468),(1697,9408767325229861380230),(1698,1801509126556827678),(1699,1153027619291373721),(1700,7600927848764735201414),(1701,107598382910851808959569961),(1702,15385147558008480768020),(1703,972865491113812104),(1704,193522570068059),(1705,108203546859985970909691942),(1706,23624130592),(1707,107606942218118060183158804),(1708,1153061709319815390),(1709,1477237857080123409),(1710,1148557008569901229),(1711,140754468946125),(1712,17114833101),(1713,15503917225),(1714,126035128867282859900444708),(1715,15503532188),(1719,12544930009784253399069),(1720,9335119974269313196195),(1721,9482702941206479224998),(1722,208915733127197),(1723,1076487319769694377),(1724,109413420646532),(1725,169882935853076),(1727,864783497632882741),(1729,15302197353),(1730,972865490711134341),(1731,15503483030),(1732,13208400242012121243686),(1733,4686036001307275001894),(1734,732914911117618367752728608804),(1737,810740296265924657),(1740,9298023803242437615641),(1741,1603340847884836900),(1742,14093884496544902135839),(1744,8412530538214551486492),(1745,17114833128),(1749,4612100378733519863828),(1750,4612100382032256073748),(1751,4612235508163019046932),(1752,8486367063997740949529),(1754,1035933478955040817),(1755,1157519670690938924),(1756,68726724730905),(1758,99517144924293),(1759,1139515171880214682),(1760,68915450169053607925415964),(1761,4686036005155767099440),(1762,99517144998021),(1763,9371761233896812986494),(1764,1044931881915957381),(1765,1458311),(1766,70124929422517294576017432),(1767,76473302901284452192051362),(1769,8412580087702768525337),(1773,9371630605863823515689),(1774,208915733127213),(1775,138004749836462),(1776,562982392571396121),(1778,127005539770518),(1779,1044930232648343685),(1782,68723839016980),(1785,9334980348934486204550),(1786,1603338098971156525),(1787,122060287819955),(1788,999917877821161638),(1789,202866875473928),(1792,1153060608667132061),(1793,810733701612077081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285c3dd893d0971 0x2a404f82ef0be6 0x238441c81bb1016 0x26c4655409f8aa6) (w 0x220417f8bdf10a6 0x27c01b832d0e9a 0x28c42e885631986 0x202c45088b7018e)) (q (w 0x239441c846d08de 0x27c42df80a8813f 0x29c39b86fb11b2 0x1ec43d989671366) (w 0x22dc2a988e10bd6 0x158c2e885931072 0x11c404f8b7311ba 0x27e450880b018e))) (q (q (w 0x27a053c4630e6d 0x186c518409f9022 0x29c204fc09f1016 0x2a3447380a9880e) (w 0xd1c2008d36818f 0xcd41b2443d94e2 0x1e4231c10f087f 0x1ae43938935025e)) (q (w 0x11be1cc83d688db 0x11c62fb85fd1919 0xc142fe8b1f07b9 0xf7225cc1bb06de) (w 0x1cfa2a9c1bb06de 0xdbc2fe85531a32 0x154c1308cf08aa7 0x34e225cc4b90bfa)))) (q (q (q (w 0x154e2fd80f1195e 0x16263b987271705 0x26a408946fb94e2 0x149a065c0cb029e) (w 0x252c1a3477d8ad6 0x1acc55f81309017 0xd1c392872314ca 0xd92408c36f0bfa)) (q (w 0x43c63a451d8a3a 0x214e2a980791073 0x220607884c915f1 0x10f237dc4010df5) (w 0x1d743aa8727121e 0x19c20c8a57087b 0xdbc2fd85fd0d7a 0x22562b8850d01e2))) (q (q (w 0x22e2433c47910cd 0x19b445d88951992 0x76a25cc4b90c36 0x1a6453f81db8346) (w 0xdbc12b812317aa 0x2b0c69c84bb01e2 0x17ec3928a65126e 0x214a44ac0f10972)) (q (w 0x19c1b784c9181e 0x19c417a85f290a7 0x295c27a8c850d9e 0x1d643d08785173a) (w 0x1dcc3b7876d0d72 0x186c2fd8d390aa6 0x154e03380f106de 0xdbc2fe88950689))))) (q (q (q (q (w 0x17f421e467181e2 0x2d8221ec0f10bf6 0x10f433686bd0832 0xdbc338850d0ae2) (w 0x20441008884887b 0x199c33586110b7e 0x214c25d88ed0d32 0x239c033856f0aa6)) (q (w 0x12e421e80f11992 0x1acc136443d8c36 0x154e1f083628973 0x75e2fe81d70685) (w 0x19c64378b2311cd 0x20462ba857110d9 0x1dbc4898ad50a49 0x21b46c180a9080e))) (q (q (w 0x214e32185fb0bf2 0x214c4318b3f10c1 0x164c3eb887114f2 0x101c3b789130a4a) (w 0x156c2b888110152 0x3c42fd85f90c4e 0xcfc21e8d63006e 0x22860dd84fe912b)) (q (w 0x17ec69c876d0f0a 0x21c4232886c914f 0x218c312869910ee 0x358c44a84bb114e) (w 0x225621e85fb0bee 0x1f5c0548407158d 0x17e4438886d1b06 0x1a6447648b78bf6)))) (q (q (q (w 0x1adc29288bb0b42 0x1dbc08786b91226 0x101c05489a50ee6 0x189c312855b083a) (w 0x19c433685fb0bf2 0xcfc01b80f1087a 0x225604f861b112a 0x5da46ccd0911d9)) (q (w 0x2e0a01fc03f0076 0x238617f88dd93ce 0x21744298643177d 0x15fc47084bb10c2) (w 0x10f42fe81bb114e 0x27e2429c33f006e 0x380433284d70c7e 0x244c29285930172))) (q (q (w 0x101c668876f1086 0x23dc2ad88110152 0x17e442988630d32 0x344205cc43d0bf6) (w 0x214e28689ed14b2 0xcd42ab8d770a39 0x21861268b730aea 0x3c42fe839901b5)) (q (w 0x17cc0fa840491cb 0x1d643d083470852 0x2a43b9876f0e4e 0x22e401b8569080e) (w 0x214c430807911ca 0x3c45b989210b92 0x23dc19f85fb0bfa 0x225405c8575049a)))))) (q (q (q (q (q (w 0x132455940b98246 0x21c449ec0f1080b 0x2e421e85fb0bee 0xd9c4fb84429353) (w 0x155428e8495066e 0x1a6c1b98d730bc6 0x2394027824d1242 0x34945b9886100f2)) (q (w 0x2e444a866d0246 0x13e4d4824d0aea 0x379c30c847b1851 0x16ec1278a130a32) (w 0x267c42b8dcb177e 0x12ec26583350c86 0x23844538079110a 0x22ec6d881bb0afe))) (q (q (w 0x21bc19f85fd11ee 0x27c30d804f087a 0x31c01b85888173 0x17ec2fe80b90c3e) (w 0x225421e886f067e 0x101205cc61b009e 0x23b2063c5fb0bee 0x13c07880c70172)) (q (w 0x164c563404f8c36 0x31e2b988528173 0x1ada127c4e50cf9 0x30a2202c0f106da) (w 0x27c594887d001e 0x8d4208853c887b 0xf40bc44118b82 0x155604682b91662)))) (q (q (q (w 0x178e10485a10a4d 0x5c40bc84b302b9 0x17dc264846482bb 0x245c1a1487d8bf6) (w 0x6ec18288dc912b 0x27c05548a78bfa 0x237604f89568157 0x284a1d5c09f0755)) (q (w 0x27c4f448e5813e 0x255e04f89be922f 0x27ca4d4c09f1621 0x27c57e49bf813e) (w 0x270604f89c093b3 0x230a4f3c09f1605 0x27c00c48c3813e 0x1f8e04f87e28033))) (q (q (w 0x2aa2186c09f0619 0x27c5bc49e9813e 0x5e04f801693db 0x1c22007c09f001d) (w 0x27c6374709813e 0x27ce04f8a3693e3 0x2a4a4fbc09f1a91 0x27c4d24a13813e)) (q (w 0x28a604f8d42934b 0x26e2510c09f1441 0x27c39449b9813e 0x47604f811c8e53) (w 0x37ca518c09f15a5 0x27c5a74a35813e 0x248e04f8922946f 0x23f20c7c09f031d))))) (q (q (q (q (w 0x27c5e148fd813e 0x294604f8d709493 0x30a53dc09f15fd 0x27c0f940c3813e) (w 0x229c6848870813f 0x2a0e3bf84ea83e7 0x13ea092c1250845 0x15f41ea44238976)) (q (w 0x242c3d087410be6 0x306436044fb8e46 0x1b0661f8b9a8afb 0x276a548c2ff17c1) (w 0x229c5c94a938b26 0x13c43988f106de 0x22f46cc81f2914f 0xcfc45386930d2e))) (q (q (w 0x13c686887283e7 0x35fc68448a783e6 0x7cc09188a70d2e 0x23ac3b980a883e7) (w 0x17ec126867f08da 0x14f2236c0f1009e 0x17f42df82290df6 0x12ec4cf467f8bf6)) (q (w 0x1cdc27f80790b26 0x1c9c48987851692 0x2a43b9876f0eda 0x15dc33f46fb8376) (w 0x11b447786fb11d6 0x2a940dd88e11b6e 0x17f447886991726 0x11b6027833f0bf6)))) (q (q (q (w 0x62c27582f71189 0x1d0420284fd17c2 0x242c25e8a650f12 0xd1457080630e4a) (w 0x13c2fd85fd19e2 0x237c0c5c1bb01e2 0x1a4c34b881f117a 0x7cc091846d0a62)) (q (w 0x17ec2fb893c83e7 0x332447541f383e6 0x16ec4fc446d90e6 0x238c0c5467f89ae) (w 0x1bee1b6804f1046 0x28ba453c4bb1525 0x1e243a084fd16be 0x23160dd87251216))) (q (q (w 0x2314470c5fd1705 0x7cc37d836d0c7a 0x237c40f818a8df7 0x1bec1b68d0906da) (w 0x1bee4a580a88317 0x2d8420d874f0de9 0x2a440846f5809e 0x1c943ad89370dea)) (q (w 0x188c29f85fb11c2 0x124c1b346f583e6 0xecc4e6868d0a96 0x48c22d86f51afe) (w 0x15d44c2846d0c4a 0x11b602781f30c46 0x3c457084c917a9 0x261423688b706de))))))) (q (q (q (q (q (q (w 0x188c2fd85fd0aea 0x2724054446d83e6 0x2a3447788eb0e6e 0x7cc02785fb10e6) (w 0x1bd651087088a97 0x1a34572849315cd 0x1ca23a7c3b3139a 0x18446e5836105b6)) (q (w 0x324c1f380c10e9e 0x12ec0ed48b78766 0xdbc0338af915ba 0x3c409185fd10e6) (w 0x254c2a541db809e 0x62c45f81db04ae 0x7cc027845b08da 0x3c46778af883b7))) (q (q (w 0x13c22d81231afe 0x339412a48c583e6 0x124c1b18367066e 0x189449ec3b30d1a) (w 0x7cc027845b08da 0x2382462c8c503b6 0x62c2fd88b90df6 0x231429881f3151a)) (q (w 0x1d3a37dc1db0246 0x76c37d804f08b6 0x23c20edc1f30c4a 0x22f237dc04f1102) (w 0xba42f0474f9102 0xd8c1b084930d1e 0xecc49e86110c8a 0x1bec45b874e9103)))) (q (q (q (w 0x76c0c581f30c4a 0x21cc555854a8df7 0xdbc31181db11e2 0x7cc027846d0df6) (w 0x14c44408862809f 0x11b437d836f009e 0x62c0f986250246 0x62e57289cc809f)) (q (w 0xd0a0edc7010485 0xcd44fe41f3856e 0xade2fc85e28487 0x5c00c800f0f6d) (w 0x152e007823888db 0x35e22f1c40113c9 0x11ec30c46fb8672 0x1d3e26b86668e03))) (q (q (w 0x5dc0c880bb03a9 0x25ec27f488182e6 0x2aa470c5f7118b 0x1bec02e494b8492) (w 0xcd41b4405d849a 0x16dc29d49e5877a 0x28c4029812693fb 0x1a5431e818a9443)) (q (w 0x93449080c68317 0x2fd40738c389463 0x28e445983450686 0x2a4e2fe87430e46) (w 0x2a5e418830517e1 0x2a66420861b1079 0x2aa608d841d1349 0x2ae654c8aab8942))))) (q (q (q (q (w 0x20c46bf8a971525 0x20dc41987ef1082 0x12842b8804f1052 0x2a4e0278ab910ee) (w 0x28e254bcae911c9 0x1e843a08d010ce6 0xc141a187231216 0x21044188d7f164a)) (q (w 0x2afe02785fd1052 0x3fc09f803102ed 0x2742568d8503a6 0x12dc0d083c709e2) (w 0x10fc30b86fb0932 0x26942a68a5506ce 0x2afc250811b0c4e 0x15e431340319526))) (q (q (w 0x2a4c0188a990942 0x11c441d4031809e 0x11c62a689a483a7 0x2cea549c9110fb1) (w 0xe6403c4abf8ada 0x2afe2fc8abe9587 0x2b1e0278d631531 0x17cc16380b514dd)) (q (w 0x1ed41bb867d0852 0x1e4c39589670eb6 0x168c2ca878f0f2e 0x17dc2fe85df0a52) (w 0xb1e2b484070bf2 0x22c2dd858d0581 0xa04688882b05be 0x1a6c16381f5041e)))) (q (q (q (w 0x359c42087ef1066 0x214c41d8b730b92 0x218403c824d1242 0x2a6456385751a4a) (w 0x218403c8399009e 0x13c4208a99158e 0xb1e2ba841c8583 0x46c4d282df8c4e)) (q (w 0x358a160c2c10942 0x186c45d88538942 0x13c1608831117e 0x270401e827e8583) (w 0x27060368d85027e 0xc2563c57314b1 0x17ec47d40318582 0x35fc0e9883e8583))) (q (q (w 0x34020e9c04f1052 0x164c2f148fb860a 0x6ac1e745e38906 0xd0c18284fa879f) (w 0x17f44148d7f164a 0x286a566c63d009e 0x12fa50dc5f90bfa 0xf7432b82d70302)) (q (w 0x1f6447d8a391166 0x1c8c48587a10e82 0x12fe182836b0bee 0xd0c01580e718e5) (w 0x13ea015c5fd068a 0xac27dc3050ade 0x20a441987ef1afe 0x13c349863d0c42)))))) (q (q (q (q (q (w 0x2f3c25f8a328c43 0x2abc2c985970b4e 0x17dc2fe83050ade 0x13c3f78833106e) (w 0x13c4148d7f107e 0x14fc368862114ee 0x113a310c0310cda 0x20ec59283431272)) (q (w 0x20dc4198d7f107e 0x29dc02785f70bfa 0x14fc30e86211b46 0x2b32227c0310cda) (w 0x2e5a30ec693123e 0x153452a83670c2e 0x189408d84a1178a 0x15c430e81d30942))) (q (q (w 0x74e018844f0ab6 0x22f443b887d1171 0x74c41884a11a0e 0x20aa0e9c031009e) (w 0x17f427d89411346 0x20a46bf863d009e 0x341a227c693009e 0x113e22784fb8942)) (q (w 0x2c942b084071435 0x35fc41e844f1076 0x113e02784fb1052 0x6f43d089dd0d8d) (w 0x195c47087db0356 0x165c25f84c90056 0x20dc2fb8aaf0b4e 0x159418287ef1066)))) (q (q (q (w 0x35fc41f804f107a 0xae227804f1052 0x1284312841d1789 0x1892015c02b089f) (w 0x158625084bf978a 0x74c015844f1061 0x26a2015c031009e 0x14920e9cdcb13b2)) (q (w 0x24dc4898483114e 0x17ec2fc87250e46 0x35cc28f8d62889f 0x177412685750d06) (w 0x20ba28fcd2516e6 0x2ab42e483cf169a 0x10042728dcd0bd6 0x158c470848309ea))) (q (q (w 0x20cc41b85fb0bfa 0x1db43e9872b0fde 0x1e243ed87a10fb2 0x17dc26486570fba) (w 0x188643e883a8c3b 0xd0c07b80e70c39 0x195c3ef8727068a 0x14c42fb85fd0992)) (q (w 0x147e027851f107a 0x20fc28f85770c41 0x147e349804f1062 0x147c25082df0ac1) (w 0x368c43e883e8a3f 0x3c3e1461d809e 0x1a0e2dd8a51002e 0x199c6b0866509ae))))) (q (q (q (q (w 0x83c07a882b104e 0x18f42278a1b068a 0x156c203887d107e 0x17f4298883b0c3a) (w 0x113e28f8a8d009e 0x12842b082c70c51 0xc4015851f089e 0xc63248a968057)) (q (w 0x2172227c63d1a15 0x1e9a28fc8430cfe 0x17f600780170032 0x1f6c3b785e30ca5) (w 0x2aa2f1c5fb0bee 0x5c3e1461d838e 0x191c27686888c53 0x99413081d68c8f))) (q (q (w 0x178c3ac8a571752 0x28c4414856f0992 0x210441f86bd0832 0x1a642b888770942) (w 0x1e520ebc04f0d2e 0x2e2a132c2b70b42 0x269455f84070832 0x20fc47482090236)) (q (w 0x15d42ad804f10e2 0x46c63a42b78c4e 0x20ec13288288bc7 0x3612132c04f1082) (w 0x29541b386fb07c2 0x1a5c08d89a51032 0x156c2ba82b704ca 0x75c34b86990c4e)))) (q (q (q (w 0x188441f42658056 0x1a640eb82650942 0x23b20ebc04f0056 0x2ae2132c8f10c36) (w 0xac027869703ae 0x120c25d8b6a83af 0x26dc3cb882b126e 0x34944148b25157e)) (q (w 0x128441d84070bf6 0xade02789850c4a 0x34944148b25157d 0x1324160876f1226) (w 0x128441d82b7107e 0xade02789850c4a 0x1892160c91f1531 0xadc1608621916e))) (q (q (w 0xae01581d7009e 0x13e0e681c50155 0x19520ebc64919bd 0x1ec15642b79592) (w 0x16a4556407b8b56 0x19fe06f8ab28583 0x2712368c24d06cd 0x10f2129c04f04a6)) (q (w 0x64314443d888e 0x21c0bc4629801e 0x934563805c810f 0x55406e405d8c2a) (w 0x2ddc3398b648f2b 0xac42f83711b26 0x11c4490487d8376 0x33144154471823e)))))))) (q (q (q (q (q (q (q (w 0x229e4d789e11076 0x47c06e84b71985 0x268461948e188f6 0x2baa4d4c36b1456) (w 0x1a8c3638bf509d2 0x32419280f70d42 0x1f4c4b383430696 0x132432b87df0e4e)) (q (w 0x8044d440c98c5a 0x28fc3048ab29353 0x2fda4dbc0f50c5a 0x1af46c149c585f2) (w 0x17345294a1b8ab6 0x1af62b886bc9463 0xdac5ba89a11455 0x28ce32186649343))) (q (q (w 0x23d251fc1ab09f1 0x101c4d9890f1642 0x141428389e294a3 0x278e2948a511746) (w 0x278a52bc3cf07a9 0x101c4d9890f0412 0x3ce079834293c7 0x3ca54bc39d19e9)) (q (w 0x6c435440f39872 0xbe41ee4aaf834a 0x5740cc81709573 0x2b1e26b8172957f) (w 0x440aa8b1d0155 0x2b3626c83a29593 0xd84170c2e10f3d 0x2ada3cfc3350712)))) (q (q (q (w 0x173a55bc905121e 0x134c4db45cf8806 0x296e5e88a5a936f 0x29ba567c639170d) (w 0x176633c85d90bae 0xd9a569cc51093d 0x18724a5cafb1296 0x37c1a8461d8382)) (q (w 0x86c11587c095ab 0x132c4bc8a8e95b3 0x15142ff8ba695cb 0x17cc3d8892712ce) (w 0x132c42d4ae78ba2 0x185c37d896c95d3 0x2bbe2738c308df7 0x126444584e5159d))) (q (q (w 0x1aa2567c617066a 0x2f44ab4af18606 0x255e08d813f027a 0x39257cc4cf1a99) (w 0xfea072c0f3064e 0x3ce08d89a51b0e 0x361c07d810307f5 0xcb408d8957134a)) (q (w 0x2bfe6e58c2895fb 0x2c0e19a86430186 0x1f82588c11b1349 0x1d1c2f64b13860a) (w 0x18e4272867b0fda 0xe4c30b80790932 0x36141b38365087e 0x11c458880f31032))))) (q (q (q (q (w 0x2aa431384a10236 0x259c56744718942 0x206421083650ea6 0x156c08d8b110832) (w 0x11c41b58897080e 0x12843138aa910ee 0x126431c8c5088e3 0xe4c30b807912ce)) (q (w 0xd9c1b2843f0ea6 0x2c4420c88190842 0x17b6203855b0236 0x189c2388aa91022) (w 0x1a6c48f44718942 0x21dc2f688b8959f 0x11c425086271552 0x11c457e8aa888e3))) (q (q (w 0x1c0c2a344718942 0x180c2ff88948bdb 0x225600784148e07 0x2c7608a80f9027d) (w 0x28c57d843f078d 0x2c7e02880530142 0xfea20ac4150a69 0x248436889d11382)) (q (w 0x2c86126811b1622 0x2c82572c1b515c9 0x27aa554caa9163e 0x11d427549eb97f2) (w 0x29043bf832315c2 0xc0c179818d0d5a 0x1e0c1ee83d712d2 0x6d41b58ab70e7e)))) (q (q (q (w 0x4fa179c4cb01ea 0x2c7408d80f301fe 0x216a079caab0942 0x208c44e80f305e6) (w 0x11c443988bf11c6 0x3ce2508aab15fa 0x278c20387550849 0x208c58884190ada)) (q (w 0x21dc47588e311a6 0x3cc02b8873113a 0x2bf425084711556 0x128455484a11556) (w 0x4fe26686c681e7 0x1e2a179c47b0f29 0x220a181c2370446 0xcbc4b14471880e))) (q (q (w 0x1e562998664899b 0x32b24b1c157158d 0xcf417949698976 0x2aa617c82dc85e7) (w 0x281a498c9310f5d 0x37c6a04a078356 0x28b631c8a2d00f2 0xd4a555c21f0f81)) (q (w 0x11dc5704ac78462 0x2c860808d40963b 0x1c9c35484130191 0x195c3ef874718f6) (w 0x3a209c62d0992 0x1364045823514be 0x297e3218bbf09ae 0xcf40aa8523002d)))))) (q (q (q (q (q (w 0x22642b88bf08a47 0x2cfe080834e9667 0x34023a8c1030ea1 0x56a5a1c305177a) (w 0x39c5ca41998332 0x2a141208678969b 0x101c3428420969f 0x180451646858ad2)) (q (w 0x28b626581b5132a 0x2aaa5afc6cf17d9 0x133c4984aab8206 0x30dc4234931836a) (w 0xe240cc838e96d7 0x189c163849a8333 0x2e0208bc47b022e 0x11ee2d282ff13aa))) (q (q (w 0x19f24eac4bd18f9 0x32225b7c46b08d2 0xbfc5d74b7581ce 0x2c760738b1c96f3) (w 0x18e42378a571455 0x28fe2748a3e88df 0x295e28785b70a6d 0x36f24c4c9890a79)) (q (w 0x16945aa4b858206 0x1cc42374b558ad2 0x1ee2237c7470e4e 0x16dc5794b878186) (w 0x143c4fe4b8b8a1e 0x16fc114898893fb 0x3ec1a849898aee 0x18541a84b958666)))) (q (q (q (w 0xf740728af0972f 0x1e92578c7470e4e 0x1e925cfc0fb0206 0x26c44d38dc7094a) (w 0x2ebe11b8354894b 0x10143f74bbd8206 0x29c44194bc38092 0x19ea1fac3f507e2)) (q (w 0x2c5a5e2c63709ce 0x18a43e185bb0536 0x190c26c84d70a46 0x1f0a58bc65111fa) (w 0x2b2656481790116 0x1b6652986d90225 0x2c725e8c80d0685 0x2145e94b1d864e))) (q (q (w 0x170c2dd81d50c52 0x194447e86691592 0x190c50583351422 0x2f4e4828c5a9593) (w 0xad40ea8193070d 0x55c4b18177010a 0x135c29187c297ab 0x23f45df8a5f09b2)) (q (w 0x1f0a5f1c6430ca2 0x5d404582b50f96 0x170c2dd862902ae 0x190c32888fd0cd2) (w 0x13642e18668856b 0x75405e82868f97 0x20f42ba8b4f02f6 0x1fbc41988371a5e))))) (q (q (q (q (w 0x2f617b830905de 0x263454285050d89 0xa5415441d58482 0x164c17f85cd0baa) (w 0x19e43888d550cd2 0xd0c3018325101a 0x259c38989050f12 0xf5c39e873f0e8a)) (q (w 0x190c1ba87ef1066 0x20345db89988483 0x23cc39f89050686 0x9040d581bd05fe) (w 0x3dc3f78833106e 0x14e430a89168483 0x1f0c01d80810012 0x55c0ac896302ee))) (q (q (w 0x19a45c485bd0c52 0x143c29b403b8c86 0x135c52b86288103 0x2fc01dc03b09b2) (w 0x83c414883b0aee 0x37c12081f50402 0x28c2120c82b0ca2 0xc9c4cc820d0d56)) (q (w 0x2adc1a2834b064a 0x1fbc41988370482 0x23cc39f890505fe 0x2adc39f42419056) (w 0x3d42658c37052b 0x2382120c241104e 0x21843e18711883a 0x15dc01d8b23045e)))) (q (q (q (w 0x37c1a0847b1076 0x194405f83351056 0x2e9c30183488077 0x1ec43de89670e4e) (w 0x20f42b185d10be6 0x11ec41d8b2310c2 0x158c57348e185fe 0xc74430823d107a)) (q (w 0x83c41d85771646 0xc762ab882b03ea 0x238407a803b104d 0x9046bf82ff063a) (w 0x2de201dc0f31056 0xc760da82418996 0x19e4470c5c916e5 0x1f8439e883d12ce))) (q (q (w 0x20a431c82ff11e6 0x11e460248f39352 0x16f431483790cf6 0x19a45c4872b12ce) (w 0x2de41ec84bb0e7a 0x105248bc2ff0c72 0x1984314850f1716 0x1cb220ac4d909ae)) (q (w 0x1d41bc82ad0e2e 0x5cc0bc8593028a 0x18e448b81a30cd2 0x1c4421b407585fe) (w 0x19745798805048e 0x1d4306861116d2 0x20ec2bb8a8d082a 0x209c06f834108f6))))))) (q (q (q (q (q (q (w 0xc744798b1f0646 0x3cc41789a91052 0x13cc0de85ac80eb 0x19ec53683d9051e) (w 0x24dc3a083771516 0x1c94485872b12ce 0x91e17f86390e3a 0x2e9c33c88e11079)) (q (w 0x16b45038a528e23 0x243c1bb828f0516 0x1c443f687e50e62 0x197448b81ab037a) (w 0x15dc54684150526 0xd240fa820f1076 0x26a44148075048e 0xec41786390646))) (q (q (w 0x209c3f78833106e 0xee079882b063a 0xb540038ba703b5 0x39c30183251332) (w 0xd2c1a18c9b01ee 0x1d044b389050e0e 0x28e4182873d0e7e 0x1fbc4198829164a)) (q (w 0x180c38840079076 0x1cfc4b38905068a 0x37c0d183d70e7a 0x1c58b8ac9056a) (w 0x1e079803b17c6 0x139c2e6844d0865 0x287433c84890d56 0x180c3048325064e)))) (q (q (q (w 0x58c1a58345004e 0x259c3758905121e 0x132c61b873d0e7e 0x1c41380f5036a) (w 0x3cc3f78833106e 0x20a44b38710800f 0x18e451589a10e3a 0x16fc5e7883c804f)) (q (w 0x7d44148b251626 0x136426b862880eb 0x14dc149850f03b7 0x1c42123c5bf0aee) (w 0xc8c23742d58c72 0xc743f682d4863b 0x20cc41b80f701ce 0x259c16a431d8fde))) (q (q (w 0x1d418e89350e3a 0x3cc003882f004e 0x131c05e40078076 0x128c15983d909fe) (w 0xe3c3a087850fce 0x68c0b289110c52 0x2b2415a85930b76 0x2c5c3e5883b133e)) (q (w 0xcd43218d7f17c6 0x2b045d3402781e6 0x1e043c18967121e 0x6d4265883d09fe) (w 0x1d64138d6701ea 0x294205ec229048d 0x3dc073852913aa 0x91e20389b30692))))) (q (q (q (q (w 0xd040ff8c111219 0x91c5ba85950046 0x15a448884290b46 0x1d6c05e883b080e) (w 0x1fac3f38727121e 0xc8c16a87ed0fca 0x20cc41b8027105e 0x1d40798d7f0fde)) (q (w 0x3cc01d80071afe 0xa9c37e8460800f 0x20344a087230e2e 0xbfc1cd839d17ea) (w 0x166461e40278402 0x241415486fd0686 0x1cf439f84ab0e26 0x80417f80271166))) (q (q (w 0x18a404380aa804f 0xa7c14e81a3013e 0x42c3e189c50026 0xcfc013801d01ee) (w 0xa243f78833106e 0x28440af81450712 0xe4c1c5815719be 0x20ea013c643066a)) (q (w 0x1744248848f1646 0x9342c7883d0c32 0x2fc1b083630542 0xbfc01388290aae) (w 0xcd432183890ca2 0x20ac1c9839900f2 0x1bac39f8a94804f 0x3d40da84cb02c2)))) (q (q (q (w 0x5144158027104e 0x190c19a83930716 0x18a2013c39900f2 0xee32187cb02ae) (w 0x132c0b086eb1395 0xec41380f5036a 0xe2c0a280271652 0x1e419a86430726)) (q (w 0x2adc3c140278732 0x294a03ac4ff0077 0x151427f86ad0a12 0x2ac4938789015a) (w 0x17cc59a87b10f76 0x93441e85d10ac6 0x2bec1b08557047a 0x9c6bf83cb079a))) (q (q (w 0xe741cd8079066a 0x1fbc00383930732 0x1e07988371066 0x13f2013c4e91509) (w 0x1dac5a7808789d2 0x2f617b866e813f 0x2d3a123c5d11a5e 0x13fa05eca85017a)) (q (w 0x1034245429d898e 0x13a401686d2853f 0x29341fa8bc30d6e 0x243c36f867b14e2) (w 0xc941938967120a 0x1cfc3a086030c12 0xdb451780db0e7a 0x3cc06dc1bb01e2)))))) (q (q (q (q (q (w 0x55c21e42a7800e 0x30c19a8b290716 0x300215ac6430f96 0x1ae42c786b719ba) (w 0x13fc239878d0c32 0xd8216ac1bb090a 0x12ec334858719ba 0xdb419a838905aa)) (q (w 0xb56487864301e2 0xb5217bc5cd0d89 0x1e41538393056a 0xb5600381bb0afe) (w 0x1b7435b810f16a5 0x3c41b682d5063b 0x1c0dd857f00f2 0x1d8a16ac2a70726))) (q (q (w 0xa24016880d05ee 0x21441c48a710b26 0x181c30486690fe6 0x132c26383210c06) (w 0x29341fa8c110976 0x24144878ab71706 0xb5418e864301e2 0x1e4078836d01e6)) (q (w 0xe4c00381bb0afe 0x297c2214007854e 0xa9e551812e805b 0xb5623a8477029d) (w 0x172441e8b731051 0x1d1c33c8ba71472 0x1ebc3e987df12ce 0x36c41f862d0992)))) (q (q (q (w 0xbde00380f301b7 0x362a18ec2070825 0x20ec1b0883d047a 0x3221a0ca8d1a4a) (w 0x20a46bf88b3063a 0x1ebc3ef87470682 0x1fbc41f84c9066a 0x1a6c07988371066)) (q (w 0x36243ba86e08193 0x43c11e85d1080a 0x3865ce80e0863b 0x1d040fb89050dbe) (w 0x2f844ef80ed0e7e 0xd060dd836d060a 0xd8c1b0831d11d9 0x21c45468d2511d2))) (q (q (w 0x207c46f83350682 0xdb434d8d09119e 0xe741cd80c901e2 0x32600382f70726) (w 0x32403c839901b5 0x19ea003c00701e6 0x22ea013c679004e 0x19e45d385c916e6)) (q (w 0x16f44838b8e8193 0x16b206dc6431712 0x17542e684ff0372 0x180433d867909d2) (w 0xbde40388b5090a 0xc7606d80a91171 0x16fc43c8c3f0559 0x164c014877d1172))))) (q (q (q (q (w 0x227c529899f0d86 0x17fc30086390c6a 0x22c445a8b9d004e 0x244c38b8a65100e) (w 0x131c25d8c110e46 0x259c49b82f70996 0x293439287890e3a 0xa6079883101e2)) (q (w 0x2efc2c986bb1171 0x1c8c4898643133e 0x259c49b82f70976 0x293439287890e3a) (w 0xd06079883101e2 0xc721e5c6390191 0x32419a85570c02 0xd0432880bf12ce))) (q (q (w 0x12ec1e5889f133e 0x24dc17b84cb1096 0x1c943c4871d12ce 0x3cc41880f1149a) (w 0x2a1a014c02910c6 0x190c333431d94ca 0xa600380288683 0x104e418833f006d)) (q (w 0x105626c84d7171d 0xe2a219caa71095 0x2efc1c780db05c6 0x16f45c781570c86) (w 0xfc29c40db8b6e 0x5643e080db0c2a 0x2efc2de8b8f02ae 0xfe32185770b6e)))) (q (q (q (w 0xc7a06dc8f51171 0x2a7453482d90182 0x338c3218b8f13de 0x21e45df85bf1712) (w 0x95c10482011172 0xa4a18fc1f50ca2 0x5da149c5770b7e 0x340858179031e)) (q (w 0x29a416c82a3002a 0x18fc5c7808d153a 0x42e40486690c82 0x1754431820701c1) (w 0x287433c84e90192 0x1c9c5c18603064a 0x1e0c3f282f70ee6 0x22c445a8ab70dba))) (q (q (w 0x2a2070c0f1100e 0xa24364418f8c02 0x181c406838f0ec6 0x1fa43938b830642) (w 0x22c445a80c90fda 0x32625e84c7100e 0x3243018cf3031d 0x1f2c2dd8b8f02ae)) (q (w 0x22e4108820f10f2 0x2fc3348593007e 0x7d432880f10c86 0x384265884b0976) (w 0x259c1e540c990c6 0x32444f8c430e3a 0x132c425831f10c6 0xa441880e10976))))))))) (q (q (q (q (q (q (q (q (w 0xa607980070826 0x20244fe8cfd0d81 0x10545df86c08193 0x20c424584010192) (w 0x19a2064c64319be 0x19c09840e18b7a 0xfc33441138226 0x1f045c5822f082a)) (q (w 0x19443218cdf017e 0x37d445d403f8aee 0x1b54089418f849a 0x227c53683a10d52) (w 0xc7445c884b0192 0x201c45a8b9d1992 0x1f9438286dd0726 0x1c9449b8d1517a6))) (q (q (w 0x20c40788413149a 0xa4459e40c981e6 0x1b1c2d686e70d42 0xe8420484ff0372) (w 0x201c45888b514da 0x44e68a848b090a 0x44c44f803f01b5 0x218c219839302be)) (q (w 0x1c9439589370192 0x1e0c3f28a4d0e3a 0x104c41880f117a6 0x326003802901e6) (w 0x16f45c781571385 0x2e241c98643133e 0xad42ab82a081b7 0xd1c19083890b0e)))) (q (q (q (w 0x267c2c9871f0c86 0x194441880f1017e 0x288c06788808523 0x190411383630f82) (w 0x1d94334810b0c22 0x6140c480cc8217 0x2d1c62f87630d46 0x7e43038605081e)) (q (w 0x15ac3be8d171826 0x267c06d85931172 0x24dc40388b1116a 0x3c42098a65173a) (w 0x253a066c0f31062 0x194406689ef0346 0x12f426384bb0052 0x1c9406484cb1096))) (q (q (w 0x1c8c3d089130d66 0x1c4188413149a 0xa4445c40cd81e6 0x17440240db807e) (w 0x5441b141858a1a 0x15c08787c1147a 0x13cc56b812f1986 0x22ec20e8c1509ca)) (q (w 0x18e42bb8a8d030a 0x5463b2889f0646 0x184443c818f06c1 0x164c19f86690216) (w 0x36c0a888b90d76 0x299448980cd10c6 0x1c74392872312ce 0x12ec265884b149a))))) (q (q (q (q (w 0x104c41880f10192 0xa41c980f3000e 0x3362e18b8e8193 0x21e420a80c30059) (w 0x824100831f1172 0xad443c402d9012 0x218c01f88b9041e 0x190c1c98cdf005a)) (q (w 0x6bc2658074805b 0x3c4016803f9096 0x2aea016c4131062 0x1004245876f0eb2) (w 0xc7c25d841513fa 0x22ec2b2883101e2 0x80443c85bf179e 0x36e10488b903ea))) (q (q (w 0x212c0d7806715ad 0xc8c41880f101b6 0x54408940db913e 0x259c53289370f12) (w 0x310c38e87250e56 0x57c44f839301e2 0x3c42c488f48217 0x286405441138646)) (q (w 0x8440ff80f1025e 0x2a1433b40a98dba 0x26aa0a8c1b909e6 0x1da41b38947049a) (w 0x4bc054810f1432 0x22c436e87e502a2 0x7fc43180f1100e 0x346425e84c70422)))) (q (q (q (w 0x20c408588b90226 0x218c19186390726 0x227c20983a101b6 0x20c4078802d007e) (w 0xa407980070826 0x345430940298192 0x22f2016c0f11822 0x20c420980291a12)) (q (w 0x256a003c0f3000e 0xf43e140299362 0xd3c1a680cf03ca 0xe4c196896506c2) (w 0x2a60148c76807f 0x32610d822b0f85 0x27ba06dc8a712b5 0x133430c86230cbe))) (q (q (w 0x127c12a854f0a9a 0x13944b2836505ce 0x28b400a80cf01aa 0x36c0e88827020e) (w 0xfc328834d007a 0x20b41968257185a 0x23fa085c0f3000e 0x44e1ec87450f12)) (q (w 0x8b42bb89730a71 0x122c50284011076 0x132c27f8783121e 0x20a40548827036a) (w 0x20b461680df0216 0x13fa085c00701e6 0x5466c98d8d1816 0xdc412b81bb01e6)))))) (q (q (q (q (q (w 0x1eca0c4c0070216 0x15ac5d885f503aa 0x2fbc1b48897021e 0xe240ab828919ba) (w 0xcd42c985870716 0x1e432182b5133e 0xe4c1cc839d0736 0x12ec26384bd16ee)) (q (w 0x223c3ff8d930312 0xdc412b80071126 0x132c0a841898216 0x6ec0798189108e) (w 0x42c1b88257000e 0x62626b886682a3 0x27e1ed8309013d 0x2e2c3dc833d0e01))) (q (q (w 0x19a426c8b910a1e 0x29420c7c64317de 0x325a0e8c8970ad2 0x7444c485bf0452) (w 0xf6c17782ff10ea 0x22843c687830e8e 0x63a0e8c0370376 0x15dc32880bf0312)) (q (w 0x63e1148292817f 0x1f8444c81851a49 0x1e40c7887505fe 0xdc42f8577017e) (w 0x1f2c62041d589ca 0x626321899f0312 0x26343f289b31825 0xf6c3b5809f0612)))) (q (q (q (w 0x1d5c08680268423 0x84439e874112ce 0x21d40c480790c72 0x225c2b4840708f6) (w 0x13f427284e903aa 0x6ec449888f0ffe 0x12f426384bb006e 0x42c0a8885f03a2)) (q (w 0x179c44b410d800e 0x63c2ff859d0cfa 0x2d3c43a802709d2 0xf6c3b582ff0612) (w 0x1e0c4b387471366 0x12f408687810f1a 0x1ffc0e884bb098e 0xdc0dd8893111e))) (q (q (w 0x1c085815110be 0x1e343a38b6a821b 0xdc08688471536 0x225a086c0070216) (w 0xad405f887508f6 0x267c6e78896817f 0x56c5238cd1088a 0x35c25b80bf108e)) (q (w 0x155c3b2838b032e 0xcd4321838906c6 0x4341c9839900f2 0x1c0a8885f0216) (w 0x4364bf83d6817f 0x5820a8c56d14a1 0x11820adc3dd125e 0x37c6164161803e))))) (q (q (q (q (w 0x74647c83da8313 0x8463c68747189d 0x243c56042899142 0x28fc4ca87830523) (w 0x318c013429389d2 0x18e44ca84e7053a 0x894199876085b3 0x26c41aa834f0456)) (q (w 0x336401e8ca685ef 0xbde17b89b11326 0xc761f884031509 0x742022c1050089) (w 0x62405f41d18612 0x217407e8b02863f 0x15ac6e043cb9086 0xd9411e81e504d2))) (q (q (w 0x1b7c383812f021e 0xf2c18283db0e82 0x264c17b803d1952 0x1e2a1e5c32f185a) (w 0x104e07e83f1820a 0x10ce421885d0186 0x1e426581bb0795 0x3f408283ee8797)) (q (w 0x173462f43ef909a 0x2dbc545867914da 0x1d044b3890f0dbe 0x18e4627873d0e7e) (w 0x12f4263831f0796 0xc7e08580bf0512 0x1d0436f81890405 0xc7c0dd830907b6)))) (q (q (q (w 0x30a218fc10b017e 0x264c58f803d03ce 0xe246df8c2d01a2 0x1e41e5c32f0c86) (w 0xc7c21ec3930732 0x1e24450431f817e 0x56400b446f8e8a 0x8ec61485b70b7a)) (q (w 0xd9458f803d03ca 0x122619786431326 0x190c25d8669021e 0xd941268c8a891f) (w 0x123c4d883ef048e 0x11bc25d86690b26 0x259c5b7832f0c86 0x1e2414e8c2f0e7a))) (q (q (w 0x1b7c097810f0e8a 0x91e0dd80df0e82 0x26c4645824d087d 0x164c33785d10912) (w 0x91c0e884bb0cd2 0x1d0436f812f021e 0xa940dd82ff07b6 0x91e61680df0c86)) (q (w 0xa3c1f786d90909 0xdec0f286090656 0x43c065836506f2 0x30b44c980df025e) (w 0x2dbc5458aef065a 0x259c48786df0f12 0x1cfc3a087450e56 0x1e431c83d70e7a))))))) (q (q (q (q (q (q (w 0x30da065c1bb048e 0xcae265824788de 0x2fc18f843d0196 0x104c61640cb8216) (w 0xbdc42e884313c2 0xdee23d886c863f 0xfbe42180fd0606 0x11ec6e044139a82)) (q (w 0xf420989b1045a 0x104e6a0832f069a 0x322a1f7c37107dd 0x17241f789b116e6) (w 0x1cf44b38b990cf2 0x30b40dd82ff07b2 0x1e41cc86391326 0xfbe1b8831f0826))) (q (q (w 0x21741198cd110d9 0x359c20e8cc28827 0x902209c15f0826 0x28b427284130376) (w 0x41c06789650726 0x264c01e83ef02be 0x3cc0658371185a 0x91a05fc10b017e)) (q (w 0x382065c4cb0732 0x18b449640e189b2 0x906082801a8217 0x20b2123c0670265) (w 0x226c31680f3125a 0x1f7c35c824687df 0x226c26481bb0f5e 0xe4c1b1810f10be)))) (q (q (q (w 0x20b41cc8079066a 0x9346c58898848f 0x2a341b08897047a 0x1e419a869b048e) (w 0x3cc1f783930732 0x20b401b889b0992 0x2aa441d424781e6 0x256c10f82231056)) (q (w 0x209c196834d185a 0x20fc00382471262 0x256a1f7c0f3017e 0x104e616899303ca) (w 0x3cc414803f07dd 0xfe00380bf048e 0x175c0648ad50b59 0x2dcc20e883d1986))) (q (q (w 0x13942e482cd065a 0x19e42cd83d5152e 0x1d1c3b6878915d6 0x1f7c3ec87dd12ce) (w 0xfc41b86570fa6 0x91c079810b0fde 0x19b41e48007017e 0x1eba01fc4c90c5a)) (q (w 0x32626487831252 0x87c1b1811f0f15 0x336c1a6834f007a 0x6ec4c743ef865e) (w 0x6d45dc40c98192 0x195c413843f8fba 0xcbc06483610826 0xfc1c9839900f2))))) (q (q (q (q (w 0x1c05f824701e6 0x1324316866d0792 0x11be0248c3a807f 0x1f743c483cd09fd) (w 0x122631684c90cae 0x209c1a789af12b5 0x20ac17c83d9036a 0x20ec19684891782)) (q (w 0x20dc41987ef0416 0x18b432b87df0e8e 0x17a441d420b8992 0x1a6c27f8a8d07a2) (w 0x1f743c4820b1052 0x132401f80c90cae 0x2fc12380f30c5a 0xfe33683c9000e))) (q (q (w 0x23a423d874d110d 0xcb4438869b151a 0x82e41f83c906e2 0x5444438bc111d1) (w 0x4cc39986dd05f2 0xd8c08781bb00ce 0xcbc1c98361047a 0x30d21e8c399115a)) (q (w 0x2c141a64489807a 0x132c1e8448f865e 0xcbc1b0848f10b2 0xf461c98399115a) (w 0xfc07988a1107d 0x84433683c9017e 0x3cc41f820b07a2 0x1c05f8247007e)))) (q (q (q (w 0xf4a108c66d0792 0x23f444382f908c6 0xd3c01e80df0036 0x21642478b7b069a) (w 0x6ec19782110996 0x3cc41f820b07a2 0x2fc0038247007e 0x193a108c66d0792)) (q (w 0xd3c5bd803d043e 0x1c1c53943d3869a 0x2db417c87410dbe 0x1e4400d44638376) (w 0x221c1e98b7b0662 0xf44410806708c6 0x84403c80cb10b2 0x20fc00382470416))) (q (q (w 0xf2405f803f01e6 0x87c00d40cb8cda 0xd341a78b7b007a 0x3ac56886b68423) (w 0xd84087848f10b2 0x20fc0dd839306c6 0x1c12380f30416 0xfc33683c9017e)) (q (w 0x309c42c832b0996 0x1c123820b107e 0xfc065887101e6 0xcae33683c9017e) (w 0x200a1e8c3990511 0x176435380630dae 0x207c5b988ed0bae 0x19ec0dd88df119e)))))) (q (q (q (q (q (w 0xf4426386790b92 0x1b7c3c48a8b15de 0x1cf43a0874512ce 0x1e431c8399189e) (w 0x82c41f81bb0656 0x21c40798007048e 0xf2405f803f0196 0x1c123832d0cda)) (q (w 0xfe33683c9017e 0x9a05fc1f51485 0x1f643b6848b0806 0x139c3ee87890b36) (w 0x1f4c4b3862d0732 0xe6457584c90f5e 0x329406f80bf00f2 0x20cc3d787d312ce))) (q (q (w 0x19b41e480f30fde 0x324264803f03ea 0x9842378132817f 0x1db40db8be11a2a) (w 0x1f7c3ec87470d72 0x3260dd84c90f5e 0x322065c0371059 0x3261ce839b1126)) (q (w 0x194433683c91121 0x19d42af89608267 0x18b43d7897d0fa6 0x4cc44b85030992) (w 0x93444c823d0376 0x20b406580c910be 0xe4c1b0803f01e6 0x2fc1cc888b066a)))) (q (q (q (w 0x32633683c9000e 0x20b406480cb0215 0x19b41e4800701e6 0x174459940bf817e) (w 0x32627f8b430f0e 0xfa085c1b50225 0x90442c411397ae 0x19e418e848a8267)) (q (w 0x1e043c18967121e 0x7444ca84e71142 0x3ac689420b8376 0x222c43a82b5108e) (w 0x56a120c3930732 0x56e0dd80eb0996 0x2fbc4cf84bb0191 0x225c0ad884702ae))) (q (q (w 0x51412082f9040a 0x190c1c981bb0716 0x3261cc888b066a 0x21d410b82b51c05) (w 0xe2c06b87b9003a 0x1d9419a83630c86 0x294c5dc401d90be 0xa842f9857b0f76)) (q (w 0x1be400e82a505fe 0x2b45fa86ad0ac6 0xe2c1c481970156 0x224c44788010ffe) (w 0xe741cd882d0376 0xd8c3b285570c86 0xd8412688990ba2 0xe6444583350726))))) (q (q (q (q (w 0x32c41680c910be 0x20b401f8b77003b 0x1c05f889b01e6 0x326089866d0792) (w 0xa4c3c182910415 0x1ffc07584cb1536 0x313c41640d78376 0x740dd88f90196)) (q (w 0x226c01f80f3105a 0x19b41e480070226 0x2f545c84145817e 0x51425d899f0b76) (w 0x35c42386430f96 0x32c05f889b003a 0x1c01f80f3105a 0x516089866d0792))) (q (q (w 0x7741bf8bb90e5d 0x1b9c698814f0652 0x744071876b0d8e 0x6ec4ca84e709d2) (w 0x1e2416c415b8c72 0x1cfc3a28967121e 0x6ec0e8815b0e7a 0x1e0c3f2809e82b7)) (q (w 0x225c10986cd0e7e 0x12f4263847d031e 0x1e431c815b0976 0x37c07180ef028a) (w 0x6ec449888f0ffe 0x74064885f01ae 0x20b406580bf1136 0x1c43a803f01e6)))) (q (q (q (w 0x27e089866d0792 0x259c4878b2b0505 0x55c627873d0e7e 0x63c2dd88971722) (w 0x1f2c14484bb133e 0x217c06b88470c86 0x2fc44d801d0192 0xfc079882d0196)) (q (w 0x19b41e4800710ea 0x82a0a2c09f0226 0x17aa0adc1bb0526 0x263454285690b2a) (w 0x1fa43c487a1010e 0x1dac18480270fd6 0x224c44787ff07b6 0x9a0e8c6390376))) (q (q (w 0x1d044b386df0406 0x63c44b81d10e7a 0x56c25d84bd098e 0x27c0a280790c72) (w 0x6ec44787ff10ea 0x217c01f801d0196 0x2fc44d882d0192 0x19b41e4800701e6)) (q (w 0x21c05e40278226 0x225c0fe86aa810f 0x13f42e681d514a6 0x224c44787ff0be2) (w 0x1e8417f80d7108e 0x1e2427f84bb0e86 0x3240138c4f0e8a 0x2fc01f889b003a)))))))) (q (q (q (q (q (q (w 0x3bc07181bb0196 0x3cc0038113105a 0x25aa04fc3c90cda 0x169433488970c1a) (w 0x18c04340bd8b26 0x12ec05e809f026a 0x1e24577829d09fe 0x1d043a289670dbe)) (q (w 0x217c0138c4f0e7a 0xfc0fa801d0192 0x223c3ff80bf1136 0x32c41681bb1126) (w 0x19b407980070226 0x87c3c5401d8792 0x1d82013c85d0462 0x9c112821b0456))) (q (q (w 0xf42098106804f 0x25946168361019e 0x8b4181403f865e 0x35401e83fc810f) (w 0x27e2668a431a82 0x15e205ec4c30cad 0x2cb205fc53f0a36 0x86c00d40c989ca)) (q (w 0x168465b88cc8197 0x360c64a40d7880e 0x355a089c86d0fae 0x19543ec876d0f26) (w 0x35a0a2c5a1080e 0x307c68840d78ad2 0xd4406f814482b7 0xe4c4b7418f8ad2)))) (q (q (q (w 0xc2c495894883a3 0xd841c982dc83ab 0x87c0f288e7110a 0x264c6168c8b0446) (w 0x4ba0fec305065a 0xcc41f842038dc6 0x2dec013834d06aa 0x148c32580168417)) (q (w 0x12c2f6826e8427 0x30aa10bc04d008e 0x314a112cba112ea 0x337a120c7f9166e) (w 0xfc1a642478c9a 0x370201fc335105a 0x264c6168231043e 0xa262198ada84c3))) (q (q (w 0x4ca148c30517d5 0x2522099c85901fa 0x80e0d680eb0406 0x2532149c1e50f4d) (w 0x7d406b42a18b7a 0x161428c418f831e 0x56c5cb8a5885b3 0x56e2bb822d1a22)) (q (w 0x11642e085b9001d 0x16e45c842dd8a6e 0x6c41ee43038b82 0x39c19383448363) (w 0xc2e32189bc8613 0x342218ec1cd1769 0x128408b432b86da 0xdfe22e851e822f))))) (q (q (q (q (w 0x25021cdc36b1571 0x30c3e4439d86d6 0xf4e00489c087a3 0x5821edc3f718f9) (w 0x2bec4f84161815e 0x29e2b180a687e3 0x25420c2c5730309 0x15b44f144138aba)) (q (w 0xb2604d82c88867 0x2d3a22cc5cd19f1 0xcbc5e0446396de 0x12ae1b589c4891f) (w 0xb220b0c04702c1 0xdac57842c98872 0x25c401f8078899b 0xe6403c83930056))) (q (q (w 0xf24567403f803a 0x143e2ad8a7689e7 0x226228fc69b1309 0x148e015885f10a6) (w 0x42c41380db1859 0xac416803f060a 0x2a46b3403f803a 0x2a64416803f1052)) (q (w 0xfe00e802b0cda 0x12844d28afd0839 0x12dc0bb40db8236 0x211c24c80ff0116) (w 0x132c30b86fb10ea 0x1a1452a8cc50976 0x21dc20c854d112e 0x46c25089a50c4e)))) (q (q (q (w 0xac2fd80db1132 0x5dc06d852282ef 0x7430d866d007e 0x9940ea81fc807f) (w 0x7430d85f70cda 0xbb206dc03f06e2 0xdc418280eb0ade 0x370c247826082ef)) (q (w 0x21642b788c1108a 0x8f40bb8673060a 0xe4c1b1810f06c2 0x5de01f801d065a) (w 0x4141fd8a1b05d9 0x9440bb8c2d01be 0xd84087811f047a 0x95c196839306c6))) (q (q (w 0x19b401f8371060a 0xdc414840db81b6 0x36e01f80db02ef 0x1e41cc8177007d) (w 0x239a06dc0db02ef 0x994437818f1122 0x186c2fb866d0792 0x63e06d832d003a)) (q (w 0xe44438851f0225 0x19b41e480db031e 0xbca06dc01d0bee 0x95c43e4113823e) (w 0x63e00e80db007e 0x22640c7839110bd 0x74015861b01b6 0x2dda06dc66d0792)))))) (q (q (w 0x5dc1e483cb0726 0x5de06d866d007e 0x63e00780191851 0x75633683c90879) (w 0x33642658b791109 0x7f60dd886f10ae 0x210c5ec84cb12f1 0x7f60dd81fd1ace)) (w 0x98643789b11915 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1144019866992164917),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1134996176338190460),(14,8523792449),(19,815242252061605928),(20,815244451823919128),(21,974901),(22,462801633149595285599613421485791566307334),(23,129659803073003585993244677),(24,631415917855484237428001243270),(27,98964569792537),(29,1589821249755193364),(31,8523358232),(34,6678451024144154902535),(39,869290396399902854),(45,732891937394506636878170759173),(46,127008962404521),(56,53198971810228305814225028),(57,65288193085858804929790084),(58,414361955600695316),(59,1204362755334056931519491046516668190142177286),(60,1523770),(61,11068393247788337758237),(63,25942680003083386629978382538154258800297690316804),(64,1062978720246833316),(67,1031423831544315944),(75,14942214005766452543494),(79,9335070417629304078470),(83,60480388128869),(84,815244451823943704),(85,95668115996806),(92,12581746868562984452164),(94,208915598884955),(95,128104379768933),(97,102815948365981),(99,8523427179288354554002),(100,118760544608351),(101,76169005118275377398055036),(102,76473302901278406086074432),(107,68727664844836),(108,779215655408902277),(109,16912474177),(112,1139548160047816861),(114,983017480915924713164960407558),(118,2398315446752919101445),(121,139650862882934),(132,98966516727957),(133,35738289045533),(134,1589806406750896160),(136,8117405154332609020028),(137,102814874501267),(139,11342651539),(142,106114550227088),(146,12101379401712991936533),(147,12953542822),(148,140754468823269),(153,9297974253752610160668),(156,53198971810228306418278551),(159,2535563671855190598990178214346758),(162,563017030610755604),(165,1860056471199768605),(168,1878056576125050916),(172,120409074008211),(173,1031423831812915352),(174,56220954281838906400981132),(176,23576857594766550171230217),(187,99514325671977),(190,792376530320781444725915140127),(194,9482666911307599921321),(196,1482773),(197,140204712665222),(199,75566497784037700388667526),(204,75565907348601459046580370),(206,11946737823),(216,11806208971939439157265),(217,193520220741649),(219,1441187617638129681),(232,11946631231),(233,1148515772857000080),(234,1139510220050407487),(235,1148522371134759059),(237,9335106465116410019864),(240,11946737687),(241,124825206662251983023669283),(249,309517654655852325396332036132),(252,13134568226422339739683),(254,448181446091777751995778400281),(257,37783433161275910891184150),(261,815243902067245096),(264,9297974262550314066044),(265,8043699253277296402579),(266,2028404381750012634529708617285636),(267,292187098568775816061250772999),(274,4686022498754931318832),(288,623992509487406483174860234876),(289,17114292374),(291,986392784549421203),(293,1607817506322817060),(295,1720497661725753406),(297,8523265045302850273414),(298,1035923583082487970),(300,93089354384380973252157479),(304,8486317507359409504284),(316,139101174456489),(321,186923755388948),(324,56523960545033497080037404),(329,8412467489468834676836),(330,1445706061679337492),(334,23622950944),(335,1531279404817817620),(336,76473302901284455144849452),(339,84631817937443574004260884),(346,1139515171880149149),(347,37783433354957087979618340),(352,563007134200365101),(355,15637995689),(356,340316931007193313763440874919893052563589),(361,84627131914996503032307732),(362,1270060726664527899),(364,1067479570826682530),(366,8560320698775344881828),(367,14497145001),(368,126455314186407),(379,99517144072220),(381,732891937394493123879929782280),(385,8744788135111843749940),(388,169328549208083),(389,139104060186811),(390,7010559980262772686906),(397,1144013822497103998),(398,7121204404911619604625),(399,99508755431452),(405,68723839246361),(416,140754468700347),(431,12752142471),(441,1044941228167471256),(445,8412471938086101909540),(447,76473302842704113206362140),(448,57733107761610763644657804),(451,104466155389082),(454,14794640053176776130566),(461,11806208970289970487328),(462,11363487112521276825641),(465,1144042962843959422),(468,4612172442925030309920),(469,869299743993495686),(476,102816284008614),(477,572013784303312941),(487,28683330084255146066559690952770964920185548488708),(488,628940037776913478527738871934),(489,65289041676625739242455173),(493,250093812170447533423001124868),(503,855786745685712936),(504,869299193633939616),(505,186923754954777),(506,186927177818165),(508,887298196832829572),(509,109412279795844),(510,950348591616016516),(511,1022406185653944452),(514,1261043633348616214),(517,1153060609606901933),(520,1044961021390069893),(521,4685959440113609343012),(522,9335106465118758871104),(523,99516809453721),(525,21878325319),(526,1884359),(529,193528878317600),(537,126034243288445039168266246),(538,137451705688234),(539,923326993851793540),(543,209463139639325),(544,986377388634980484),(545,1058434982672908420),(547,128657491853447),(551,140204713033918),(556,871548175147272035320390164486),(557,16980598910),(560,1582216129874555527191914881269764),(561,519972560543174243121513048712232929722374),(562,563017030409355346),(566,1053968771273293926),(567,2877899257575767162896),(568,125355868856364),(573,55529699647524),(580,9297911205007094595708),(583,125906632220845),(594,1144013822497071230),(595,106115422789795),(597,2398315445104255696916),(600,1153061707172241598),(602,1139548159443189824),(604,128452205509045803070816264),(607,140202229678233),(608,193522570059805),(610,208915598630941),(614,589382020818824303714407374620712511971334),(618,208915598516253),(623,16913244316),(625,563009334029017136),(629,1576329145188302878),(632,139652943790238),(633,139654889414721),(637,17114833049),(647,1253481),(648,90673421260580225223573545),(652,1053968771944571042),(654,8560329705974532554918),(663,9445881510102939951297),(664,140199075184697),(672,71335072835338727463297176),(677,579421832369809290518511001762),(681,1157531219052994710),(682,61963942288379895728021637),(683,12550791337),(688,17114382489),(702,1211524377943007266),(704,1441187618644893713),(707,1067482317055287474),(709,14093884498194169970782),(712,69827377856615),(717,193520221036561),(719,208915598762029),(726,6896281736338068195154390635642886),(743,18444864029235710338798312429216382980),(751,60480388112420),(752,131407344877742),(753,12953542809),(754,15369314457),(766,1053967671761666148),(773,8707908163813707972773),(782,783714856385847430),(784,17181958337),(788,1053962173263577112),(797,10330469437794794242065),(803,140754603065563),(812,37783433354957087979569220),(824,1035946668396937256),(831,671105072142975058),(832,68726725025821),(833,76473302829213114191511576),(834,55531511889990),(846,12752142483),(847,14352044320389790793794),(849,14647012050793696116740),(850,500916747792812259683756678651354122797062),(851,14794766178158820032578),(852,14610172612439680614406),(854,15089787958356128956422),(855,125906229297196),(856,93394131737694472273362980),(857,3481897),(858,815249400431583365),(860,3547417),(861,195720318328868),(862,139653480751302),(863,128108406833255),(867,14462598659850004201478),(868,128453054356547607387193386),(869,193137991266184144307630505990),(871,459406197741830160),(872,127006345076886),(873,19948530537359028045004804),(879,3449113),(882,208915598884965),(883,3219739),(884,60479917891620),(886,3547421),(887,1582186419313723367543556622385158),(890,1153027619090047110),(891,881506399244266231986234236964),(893,118759269539972),(895,17114529985),(897,37178453918299658727628836),(899,3449129),(900,1153027619090071686),(902,3547433),(903,3219755),(907,3481901),(908,3547437),(909,37781957421750014127054870),(912,837765198806908986),(915,3547445),(916,869292596295499910),(917,3383611),(923,195720318345317),(924,15829197995813016141844),(925,89070240825423),(931,3547457),(932,14499618272979467206722),(934,99517749108905),(935,1153060609606770845),(936,99517413400709),(939,3449161),(941,3514697),(943,1076457628526428294),(944,774708206148550700),(945,14610298737421724516418),(946,12752068771),(947,208915598368797),(950,3449173),(952,4612172452270946295845),(954,3481959),(958,13134568224772870971428),(964,3514721),(965,756693807639068712),(968,99517413433477),(969,3449189),(970,9445872513899606876325),(973,35667370448773718028861510),(975,1126026363432034472),(976,3481969),(978,1144003375592931454),(979,1026909785281298532),(980,729668911339962396),(983,208915733127260),(987,1035916984536039526),(988,810737003167514676),(991,37783433399989785114329138),(992,864780198695960640),(993,729666712316706840),(994,27404360062709763976092039114932252269254893764612),(995,12953542695),(997,1139548158436941981),(998,8154447271713762754692),(999,14899789977),(1000,37783433354930696478818329),(1002,1026904284635504661),(1009,58337570675921678262050950),(1018,62870636635070970534658181),(1020,138002401026172),(1022,1148524020402372778),(1029,12580931688989460824084),(1030,14647012061241271173124),(1031,120409476784285),(1032,128108607602728),(1034,17114341529),(1036,15637995687),(1050,71636086715060426458071173),(1052,12953542679),(1063,986391134744920196),(1072,127008157163689),(1077,7121298991500185804953),(1083,15504023768),(1086,6641584541099811676185),(1087,425883413369146834369548369936),(1098,128657491853509),(1105,229256563753028),(1113,175926222979089),(1115,140754602893505),(1121,7121285480700699680902),(1122,68727664771104),(1124,63140865323836744350787136037151031302),(1128,415961757322706005379592093700),(1130,797232803100295327),(1132,9298194897142760775705),(1134,9371990951564884222121),(1138,9224214305103387164806),(1146,186923755470868),(1147,16980443329),(1148,21542699040),(1149,202317522018345),(1151,23622582301),(1152,71333670855769177309012108),(1153,1582186420220897410657437207363590),(1154,3416373),(1156,208915598770235),(1157,3449141),(1158,2150158270771006118228631549427716),(1159,3416405),(1160,1896074823529340981),(1161,3481957),(1162,2924853),(1164,414366903604477984),(1165,1053968771944571045),(1166,1026915284316102803),(1167,2097305),(1168,1360019),(1169,7121240442505805373574),(1170,127006345150633),(1171,3383655),(1172,3416445),(1177,71335257271255916770336908),(1178,1387141124581662740),(1179,3514709),(1180,3121461),(1181,17181769881),(1182,77380661420840224296542376),(1183,11363649243757330972717),(1185,8707732492637753811089),(1186,462835196501346763833752690638523688230918),(1187,15237560108916392214578),(1188,208915598884893),(1189,855776848537370768),(1190,1053962173263740972),(1193,140754468946029),(1194,131404391661743),(1195,118759202431124),(1196,15369412777),(1198,208915598884909),(1199,1071983720276500646),(1202,12752167062),(1203,3383679),(1204,13135613125857790173225),(1206,118761350283417),(1207,12752142489),(1210,3137905),(1211,1661896990164615260),(1213,194072191909980),(1216,176477925244960),(1217,99516272541842),(1218,17181761765),(1219,140204713017537),(1221,138554237493404),(1222,2150158270771006118235229424582662),(1223,23623344160),(1224,9371999959316109738182),(1225,1482916),(1227,4686022498755334094940),(1229,1157524068602740788),(1230,140754468831411),(1233,1153060609606852781),(1234,139652473864342),(1235,12147957907),(1236,4685765761137155350569),(1238,12953542803),(1239,15369412771),(1240,12148088995),(1241,3416421),(1242,3023205),(1243,572025875911319581),(1244,1153027618821611654),(1245,1337599879211679769),(1247,1148524020670529670),(1251,106114617516182),(1252,2924885),(1253,27918041120),(1254,1153061709118554305),(1255,15975132598552018321428),(1256,11342733462),(1257,208915598639181),(1259,208915598639163),(1260,140200551514246),(1261,1153061709319864540),(1262,202317052108841),(1263,19647110842791150504640532),(1264,12148121763),(1266,140200283259030),(1267,106115691053190),(1268,869292046472691846),(1269,29230902565526147099770555262764960634806340812806),(1270,1153060607593128069),(1271,8117405149934025408553),(1273,8523265054648699060358),(1274,1715941283929243707),(1275,869290396399935622),(1276,1053962173263708200),(1277,6085460710890110692861538700902412),(1279,8707655931444424056965),(1280,1391682110758453289),(1281,69826236964965),(1282,186923754954772),(1284,140204713132252),(1285,137451504263341),(1286,11363446580124294914068),(1287,1657394489109315687),(1289,1148524019462676614),(1290,208915598639155),(1291,33249297254937698289188896),(1292,373817462782877700),(1294,1720444882952634419),(1295,11585127269531094761514),(1296,106115422822557),(1298,208915733127276),(1299,1711554783766872084),(1300,1148524019731210374),(1301,1387141124581662756),(1305,140754468831419),(1306,1139516819939500166),(1307,9445602264932320256134),(1308,1441187619047645225),(1309,1004400035360940166),(1312,311984466277949301900057903110),(1313,12550840484),(1314,9445602264932320223377),(1316,9445881489758954430598),(1317,137451907014810),(1318,1387139475112755225),(1319,57430876315712655801376914),(1320,1878058225996890148),(1322,11946737817),(1325,8486362560952299438230),(1326,11363460092572981370921),(1328,911223009354661948754124898352),(1329,2629913),(1330,3514649),(1331,139652540383256),(1332,8707786537483153735837),(1333,9335097462319832735908),(1334,1720444884563222575),(1335,314468810017930061360973086726),(1336,1531268957846544409),(1338,126459139391593),(1339,1900697),(1340,139104060408001),(1341,869292046204256390),(1342,1441187618644951069),(1343,10330428905398617710612),(1344,107606942200102010191380500),(1345,1837537923575791646),(1346,314470320990737138909272211462),(1348,10330428899900589785108),(1349,1720444884563222559),(1350,17181745321),(1351,186923755151389),(1352,1441187618644926489),(1353,1715930838434521141),(1359,3800484171886946000916),(1360,1612358492500041798),(1362,9371810779537410039833),(1363,193520220741657),(1365,475423685362240215096080089152),(1366,563009334029287472),(1367,119686534126683053747314694),(1368,89466672332408328712167432),(1369,563017029805293588),(1370,4612235516961729691668),(1371,1878051625906905108),(1374,202318663221351),(1375,57733070796056225020788876),(1376,186925231865876),(1377,102263104741439),(1378,255045572327589054522597621764),(1379,815249400699977861),(1381,37782916828106975730884644),(1382,76776124651994073097543806),(1385,945849665925146561014867607614),(1388,7084364968756828586048),(1390,2066274054525658800136),(1391,563000534714720281),(1392,3394570235521884635156),(1393,1153027620231028905),(1394,55529699713053),(1396,139648446742621),(1398,1387141124380196884),(1402,131403183644834),(1403,8707908163811694452905),(1404,15385147538217069944852),(1405,1556615),(1407,1125997774250328196),(1408,1026913077574344741),(1411,121510733480134),(1412,14094388937636923261046),(1413,1135028615085564057),(1414,104465551450281),(1415,118757994471572),(1416,139652473864345),(1418,37783433354930696478933028),(1420,55531511382024),(1421,2109509264084285687177835008262164),(1422,50581293408275),(1424,102816485187737),(1425,15369699497),(1426,8412471985915394564120),(1427,3984951634063914205204),(1428,129205368479917),(1430,122060287819929),(1431,1153061707239112873),(1432,995408229403304106),(1434,12752142495),(1436,1126004372998037667),(1437,1603338648727339044),(1439,99517748977817),(1440,1148555359906414687),(1442,4259943249667425820695823979991911906329042950),(1444,1387144423317872665),(1445,983017480915924713164960333830),(1446,186923151171603),(1448,1612358492500041766),(1449,12752216214),(1450,202316918038573),(1451,163284725334064),(1452,30789077278745),(1453,186923150901253),(1454,106179065807071620372715647736749119029252),(1455,99135754590576420189356048),(1456,180324604911641),(1457,1053962173263609884),(1458,4058535924186264895513),(1459,10330428911996291489817),(1460,1139548708125474840),(1464,35667370430758769427791940),(1465,15973802153),(1466,186921540558867),(1469,12147990675),(1470,2695449),(1471,1860053724232704050),(1472,195719848108068),(1473,1387139475112869913),(1474,99517144965253),(1475,56523923674059506352947252),(1478,2695465),(1479,1053962173263904832),(1480,1053962173263806516),(1481,141304223744064),(1482,99516809420947),(1485,10920724719606218129433),(1486,10330428905398147907601),(1487,9371761230047717007486),(1488,1720444884832141391),(1489,13135613059882595680276),(1490,3023177),(1491,1720444884832018494),(1492,15680777424775630618672),(1493,8486533703786325909568),(1494,14093884496544901898271),(1495,125906229297285),(1497,233653603729456),(1501,111532852461697978193625191),(1502,125906229338245),(1503,1139548160047939757),(1504,125906229543085),(1506,1720444884563484734),(1507,563017030879133788),(1508,4362412057),(1509,1720444883556614203),(1510,89620667891861),(1511,129757876101284),(1512,983017480915924713164624674820),(1513,15384998919429366775828),(1517,864790644794064940),(1518,486445938723127325),(1519,495453136836861977),(1520,1441187618644951065),(1522,8486317523306758316182),(1524,131407546204334),(1525,54706291693545518841274393),(1527,9335119980317432512564),(1529,19647221536769141228437524),(1532,11806208973589243617321),(1533,89462576925535985947975705),(1534,1261038683667202055),(1535,38387896264764402700894256),(1537,11400340065522666471449),(1539,119310367735974),(1540,584378428267149782079415623825),(1542,9297974259800998035580),(1544,22817759252),(1545,1603340298196131876),(1546,1720444884832018526),(1547,3023157),(1549,202317387661353),(1550,1720480069539807335),(1552,4685941425711542935577),(1553,23623090253),(1554,23622967328),(1556,9224173766658688598148),(1557,202317119479856),(1558,1482900),(1564,119988322805682997972582406),(1567,105564659392553),(1569,1387141124581662745),(1570,1139548708125704244),(1571,986392784549593245),(1572,1139548708125802560),(1573,1441187619047669801),(1574,6899875013320668119180),(1577,1135035763589218428),(1579,462802131792665102541336481101433465257988),(1582,564532698138107373520033136656),(1583,3791507817615253939296232837558663009007730704),(1584,1878069771338743828),(1585,22817767491),(1586,23623073871),(1587,125906228445212),(1588,208915598884941),(1589,1477237857080123417),(1590,140200686010518),(1592,14093884496544902504510),(1594,12953542806),(1596,15385052987363101450245),(1599,25502392427),(1600,84626873556996129510555656),(1601,15385134061506068439059),(1602,193520220758039),(1603,3394453133683826302996),(1605,8486317514509389709340),(1607,14093884496544902397999),(1608,468424944284893192),(1610,6678284371713736900709),(1612,17114661057),(1614,193522435334169),(1615,193522435301393),(1616,68723436396569),(1617,2793801),(1618,12148048020),(1619,6678496062888065990684),(1624,169882935853115),(1625,209464347951208),(1626,563017031013466216),(1628,4612172464367922946089),(1629,2892057),(1631,129205166956698),(1632,38387896309803697845370974),(1633,14899789971),(1634,6778363945),(1636,55528894308377),(1637,68725651234848),(1638,1135035207523737625),(1639,869297544165146778),(1640,6778232857),(1642,12752167078),(1644,12148121769),(1645,102816485318825),(1646,128654404575399),(1647,1126004372997906579),(1648,623997344674162589130818617468),(1651,2398355985198288732185),(1652,6862751781111663534112),(1653,186925365886996),(1655,140754468946013),(1659,3984965149814424125508),(1661,314468810017930061361174618118),(1663,16980312257),(1664,202317521879081),(1666,2892105),(1667,17114833112),(1668,68723235266585),(1670,68723033841689),(1671,10330428898801078157332),(1674,186923150942227),(1675,3837377668280903606297),(1676,1878031834496253977),(1677,10920724717956950687769),(1678,140754468831467),(1679,35667370430758769427791920),(1680,1153027618821611665),(1681,2097257),(1682,17181761705),(1683,14093884494345342271579),(1686,486445938924453896),(1687,63473212919788621643773821194632036358),(1689,193522435866656),(1690,1585335794619916313),(1693,27985420308),(1696,12550840468),(1698,1801509126556827678),(1699,1153027619291373721),(1701,107598382910851808959569961),(1702,15385147558008480768020),(1703,972865491113812104),(1704,193522570068059),(1705,108203546859985970909691942),(1706,23624130592),(1707,107606942218118060183158804),(1708,1153061709319815390),(1709,1477237857080123409),(1710,1148557008569901229),(1711,140754468946125),(1712,17114833101),(1713,15503917225),(1714,126035128867282859900444708),(1715,15503532188),(1719,12544930009784253399069),(1722,208915733127197),(1725,169882935853076),(1727,864783497632882741),(1729,15302197353),(1730,972865490711134341),(1737,810740296265924657),(1741,1603340847884836900),(1742,14093884496544902135839),(1744,8412530538214551486492),(1745,17114833128),(1749,4612100378733519863828),(1750,4612100382032256073748),(1751,4612235508163019046932),(1754,1035933478955040817),(1755,1157519670690938924),(1756,68726724730905),(1762,99517144998021),(1764,1044931881915957381),(1765,1458311),(1769,8412580087702768525337),(1773,9371630605863823515689),(1774,208915733127213),(1775,138004749836462),(1776,562982392571396121),(1778,127005539770518),(1782,68723839016980),(1786,1603338098971156525),(1787,122060287819955),(1788,999917877821161638),(1789,202866875473928),(1792,1153060608667132061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9346b18c0711b9 0x7d4130837b0aea 0xc7c4c98c2d010e 0x7540fe815f16f6) (w 0x19b400e85fb0c36 0xcb40bb80db007e 0x163c0f88518810f 0xdc41b6885e81b7)) (q (w 0x21c01b803e82ef 0x7c6015801c83ab 0xfc00e808710f9 0x7f44308d6283fb) (w 0x74015861b1132 0xa465618265810e 0x372443a82190f71 0x285c17782ff0502))) (q (q (w 0x17240dd88970ad2 0x15d45b981851242 0x22640fe8d25049a 0xf240ea801d0c36) (w 0xa441328087007e 0x46c41f403f83e2 0x32e11580ca810f 0xcd45948c470c51)) (q (w 0x10602083f8830b 0x109a0eacc0d110d 0x1c72026c04d008e 0x168451241f196fe) (w 0x1e015800683fb 0x9962b1856f10dd 0x2aca148c38102e1 0x28aa176c4c308ea)))) (q (q (q (w 0x21dc20e42f38412 0x13a450e8378863f 0x20aa1c0c639028e 0x243e14185830a) (w 0x7ec1a143918022 0xd2a1ccc6a3101a 0xe64106c0f7041a 0xfe606187b68797)) (q (w 0x29fa21ec60b0a6d 0x190400b44998346 0xf6e1ed8528896f 0x14665d0862d11bd) (w 0x274a05ec6310179 0x9c144451f89a2 0xa26421887303ae 0x318c317844b0d4d))) (q (q (w 0x243c32b865b1146 0x6da291c929017a 0x21120dbc63b14c6 0x336c4d88ca71b8a) (w 0x30c07e80448a6f 0x30b452087fb0fe6 0xa240c48375036e 0x11601f83930a6e)) (q (w 0x6de69d87831a65 0x1160c48045031a 0xa2461680df14fd 0xf743a086df0a6e) (w 0xe4c01f80450596 0xdc429b8288808b 0x1161c9803f008a 0x62610186010e35))))) (q (q (q (q (w 0x2d400f845100fd 0x1ae4376813502c6 0x252432d8ac10ee6 0x62402484d301d6) (w 0x7c226807e8407 0x4d40b1848b016a 0x1f6435c86ed0eda 0x134c07582030fbe)) (q (w 0x2522024c1890092 0x1cfc48789291582 0x134c075804907ba 0x3ac69d4049808a) (w 0x12416583dc80ff 0x116022807f0e7e 0xfbc444853110b9 0xfc091804506e2))) (q (q (w 0x16cc32d40458726 0x1fe17f80448093 0x11403f85a90751 0x1d94082843680ff) (w 0x209442d83a301fa 0x192c3268d4110e6 0xf44c941638c92 0x3440f68cdd0886)) (q (w 0xe2c1c48d4106c2 0x58e197835f02c6 0x3ac2698d3b1395 0xa9403f837102c6) (w 0x1161c9803f008a 0x1fe01e81e50f49 0x122022c1bb0089 0x414563404989a2)))) (q (q (q (w 0x6260838ca482c7 0x235c0f382371851 0x196c06f85af06a6 0x13244098469036e) (w 0x6ec61287831252 0x2ce40b18c2883db 0x337c1c481ed10fe 0x254049808f065e)) (q (w 0x204c218842f0856 0x58e01f88e30c92 0x58c42880eb036d 0xe4c02284690376) (w 0x1a342498624808b 0x1324462416392ca 0x1e431981ed8376 0x18ac0f64045808a))) (q (q (w 0x282c59485e083db 0xbfc6c98875124a 0x80e0228393066a 0xb4a0bbc53102ed) (w 0x27fc5c342898302 0xbbc6c988750b26 0x2f84548865b0226 0x3ac3a38929108e)) (q (w 0x6dc3c6878301be 0x44e26481bb1a6a 0x24a429180bd1a89 0x1a4410183dd0e7e) (w 0xfc08984e5031a 0x13240dd88930726 0x6ec6658079008a 0x11409181770992)))))) (q (q (q (q (q (w 0x27fc22a87f48227 0x44a044c089061a 0x48c0bb41138656 0x44e0f6811282ef) (w 0x11401f832b1139 0x192445640458226 0x13ac27e41138c7a 0x6de1c6877b1822)) (q (w 0x47c61684891325 0xe4c196836112ca 0xaf20f6c0451136 0x1a4c0b142038106) (w 0x9a20b1c03f08b6 0x63a15ec56b040a 0x11d4242418f802e 0x58e1c9816285a7))) (q (q (w 0x225c44c8953014d 0x217a186ca8d1a4a 0xfc22d830d1792 0x58c349844f0b92) (w 0x63a0b1c39303da 0xb942f0418f888e 0x160c0c741ed8b1a 0x12c4172cd5f0cca)) (q (w 0x2d02186c68b0cce 0x14c4438432b8b92 0x3c401f81b686a7 0x6ec3928789126e) (w 0xdb41c982a686bf 0x59404443a981e2 0xe241c58241106a 0x5ec200806b13fe)))) (q (q (q (w 0x21c46708b2911ca 0xc144438a4114e2 0x2a44459860905de 0x243c3a08b8307ba) (w 0xea436e86df120a 0xdb41c9803f06ea 0x11446f8821103e 0x2994153406b8376)) (q (w 0xdb41c98b490e4a 0xc94369408981e2 0x1b7c1848b83025e 0xf7439f8741120a) (w 0xdb404882cb01da 0x114467881f01e2 0x1b742658ab68123 0x24403583a910b2))) (q (q (w 0x3c41b68089115a 0x1ae02281bb02c6 0x6da048c80d1a31 0x237c40f803f1166) (w 0x242c3a08789126e 0x2e0c3928a650512 0x58c1b680f10642 0x11419a88ad072a)) (q (w 0x222035c1bb00d6 0x58c03581130c22 0x1cfa035c1bb008a 0x22cc02c87350122) (w 0xdb401f8a41074a 0x2fcc05a835e80b3 0x4d414480591692 0x90a02cc0f106da))))) (q (q (q (q (w 0xc32044c405021e 0x116c3498091866a 0x1ae01f839300d6 0xdb45fe8c2500b1) (w 0xe5409183f501e2 0x1c943c4893714ca 0x58c03580791692 0xb2c02c406b8376)) (q (w 0x208c39f86dd17c2 0xfc03588d311c6 0x1fc61640598376 0x25941b0811f1326) (w 0x1ac01f8393065a 0x12ec55b805880ff 0x114478845b0cd2 0x227407883c9154a))) (q (q (w 0x2d6035803f00fe 0xe8c10780e111d5 0x2ba415a8c471112 0x2e0c45783210b0e) (w 0x241455b8b49149a 0x2d422d839300b2 0x227407883c9154a 0x11403588f100fe)) (q (w 0xcb46e54045807e 0x1ae08684fe80b3 0x1fe02281bb0992 0x30b40f381051851) (w 0xef41c48cdf1326 0x2d61968dcb0c92 0x56c65282450265 0x1e845aa88e9045a)))) (q (q (q (w 0x48c4388a910e86 0x21641968211110e 0xbe45f540e180fe 0xcb4108888701c2) (w 0x386022807f10b2 0x1d0403c86df0111 0x226c0dd83d719ce 0x1fe02280e100fe)) (q (w 0x1d143c48d550ccd 0x6ec03f845b07ae 0x1fc349803f008a 0x226263829e80ff) (w 0x242070c20f0d75 0x6ec6744091877a 0x2d6421820b016a 0x114091853102ee))) (q (q (w 0x1862076c07f06e2 0x1614344810d891a 0x135c332818f05ca 0x210c196866709b2) (w 0x116c29881771a0e 0xfc09180ed06a6 0xd4a076c07f06e2 0x1a4c2988177016a)) (q (w 0x48c03f837101da 0x7940c4407f808a 0xf0c12a8015001a 0x36196896506ca) (w 0x1aa05ac98107ad 0x1ae26581ad008a 0x3b631284931ab1 0x37b2089c06b00fd))))))) (q (q (q (q (q (q (w 0x1a4c076415b81d6 0x57c006815b06a6 0x14c41b8807f02ee 0x368a006c1230226) (w 0x37b466883531022 0xdc403f80eb001a 0x1522006c1130246 0x93447785cb083e)) (q (w 0x29c44868365047a 0x18241928023021e 0x4d460883210c0e 0x2e0c5268309080a) (w 0xc6c44e802b01e2 0x238c411806b10b6 0x241439e892711a6 0x1d0436f873f121e))) (q (q (w 0xf5c3a28789053a 0xfc00681bb008a 0x1ac5e4887280d7 0x216a035c00d007e) (w 0x2f7203fc31b0216 0xbfc03f40ed8b4a 0x2a944398cd91112 0xf24006806b06e2)) (q (w 0x1e0a006c045007e 0x17fc3be404594a2 0x12041ed406b8ca6 0x329a03fc4c7097a) (w 0x135c5c84113820a 0x41407e87a482b7 0x5de2b185f482c7 0x5ee107824b1be9)))) (q (q (q (w 0x24d20c4c21d0501 0x36e20c7c9d71272 0x35343c141ad8b42 0x6ee1138202836f) (w 0x13fa101c3390d39 0x16e40404211899e 0x90610482708103 0x22f2125c04f01e5)) (q (w 0xef41d388f1007e 0x7940f483608503 0xa9e1968afe853f 0x6d4265804509fd) (w 0x1a6443c40458ad2 0x13946fc42e5807e 0x305411e84190726 0x259c5a88aa1174e))) (q (q (w 0xbf415e430d924e 0x10e422285c6857b 0xd7e22d84b486a7 0xe7c1bb82d10cf1) (w 0xdb634980f285a3 0x63633c818d0ced 0xfc1b8c00d1081 0x189c40c89a486eb)) (q (w 0x128452a811b1a0e 0x30fc5fd439f865a 0x15dc57b43a590f2 0x27dc14b8cce8753) (w 0xfbe191893e87b7 0xe841bc81870cf5 0x19241de879e830f 0xe240f6868a87eb))))) (q (q (q (q (w 0x12840a044058c92 0x243c4948a26883f 0x6bc3c182108873 0x3ac223c4d30872) (w 0x12063bb84ea88a3 0x2aaa244c5a90cb5 0xcbc1a7834d134e 0x227c590884a891b)) (q (w 0x195432d8633099e 0x13ec45f44b58b42 0x22ec1288a5489a3 0x134433680f30c36) (w 0x1db43ec84b5117a 0x212c3e08331140a 0x37c08080fb0206 0xcb44ab42519172))) (q (q (w 0x2632128c2510942 0xb0225ac30705ea 0xd42160c879187e 0x125c6fb84730cfe) (w 0x1f743c484f509ca 0x227c42586330ece 0xb042468233082e 0x189c431841d0ab6)) (q (w 0x132425085e510ee 0xe7c45e425184a2 0x3441c5425184a2 0xb06228884a81a3) (w 0x22fa1a8c1370485 0x247c4184007800e 0x312426c884a873f 0x3be0778b5a891b)))) (q (q (q (w 0x5445d180e300fd 0x15b463c89b3121e 0x3362dd80cc80ff 0x2f92071c5311afd) (w 0x1a4c00344d1865a 0x90e08d82428a47 0x128452a861712d9 0x1c0c30382b68a6f)) (q (w 0x113429541f383e6 0x21e215bc5b1055a 0x23240d840cd819a 0x31fc26284d5131a) (w 0x113631e8a088363 0x2d72039cd8500e5 0xde450f81470292 0x7341d541478c72))) (q (q (w 0x12220a4c3ed07ce 0xa3c3644489899e 0x2f43b145498c72 0x1492024c59f0092) (w 0x3ca292c5a10ad2 0x11b22a6c699089a 0x5d22a7c64d0c96 0x1a5c346456d87b6)) (q (w 0x8c410f87b68ae7 0x404006883c843f 0x1d1c0e883d88aff 0xf660da87670fbe) (w 0x13422c2c2431155 0xf409b87b71362 0xcb41a6834f134e 0x1ad410d87b68b0f)))))) (q (q (q (q (q (w 0xf661ec88aa8b13 0x17fc2c6c7930a49 0x168432d86590fb2 0x163e26484070ad2) (w 0xe022cec5a91b71 0x328445543818742 0x20f408380cf18ea 0xcb41a6834f007a)) (q (w 0xe860af869911da 0x269c2c4811b09a1 0xe86196834d0742 0x239c53a85a11929) (w 0x9846458257135e 0x1a64476862d0742 0x15e2130c32d069e 0x215c64589b9135e))) (q (q (w 0x188c196834f103a 0xd9413a84d08743 0xe840af8107019e 0xf431186250b0e) (w 0x9d6196834d069e 0x9d434b826111dd 0x23b417c83d884c3 0x341c442886f07ea)) (q (w 0x269c2c3821f0b12 0x344778857107a 0x98445d803f0afe 0x87e196834d069e) (w 0x5408a8a5b06c5 0xec453d4261865a 0x2a9a13ac3ed07d2 0x15e431143a18996)))) (q (q (q (w 0x190431f846c8763 0x134633585bd07b3 0x312197c32f0ff9 0xbf402d4579806a) (w 0x15fe2c089ea80b7 0xf6c14b8167057d 0x153c66f458793ee 0x22c04683ab0f6e)) (q (w 0x9140c44589810a 0x9160c88b528313 0x22ec01f869311dd 0x1a6433345af8d32) (w 0x14c443745b18c86 0x226401b836f11de 0x199a2d9c83d043e 0x1862268c69909a2))) (q (q (w 0x1a641b645cb866e 0x22ec34c88d886db 0x20f42d985d7801a 0x32e22ecc21f1132) (w 0x230c45d45e78b52 0x17d40d183050bd3 0x31843c187b309fe 0xdb447684c9103a)) (q (w 0x15bc10f88990056 0xbb631882ec8bdb 0x1d8c5a5836b0bd1 0x1e0c27f81a305da) (w 0x207440d84391af6 0x179c44288db1196 0x87c44c84c90ade 0x3e407f83f88bd3))))) (q (q (q (q (w 0x169c2cb85e887f3 0x179c44280df0bda 0xdb447684c90ade 0x17a610f88990056) (w 0x2acc23984a112d9 0x37c2f488ab0c66 0xac1b688ed0992 0x17a620e821f1132)) (q (w 0x2acc23984a1092d 0x1e0c27a84e5083a 0x2c8a24bc4c90872 0x1dc42d088e706a2) (w 0x36ac57088ab11de 0x180c30086330c5a 0x23b426480df092e 0x87c44c802b06da))) (q (q (w 0xd462ec85e910de 0xc5c1d54497923e 0xf6a2ecc3ed07d2 0x342444c416582ca) (w 0x17b62d985e9843e 0x317a305c497107a 0xab41558301051e 0x317c2828548851f)) (q (w 0xa3c0b08add0372 0xb440c38c11041e 0x299449b8717110a 0x11242e1872b12ce) (w 0x164c38e87250e46 0xc8c621863907b2 0x239c333866b06be 0x23b41a084d11156)))) (q (q (q (w 0x340af88bb0c16 0x125c41e81090b66 0x226401588db06a2 0x1eda147c21f01be) (w 0x13c08e813b00da 0x46c18e89d1138e 0x27643b2411d903a 0x2074036806f0f6e)) (q (w 0xc761828a7c8557 0xe5c1ca813f13ad 0x8460da8210827f 0x13241a8ca930cb5) (w 0x341c33888ed0b42 0x22ec1b5802b01e6 0x1126250821f1132 0x1bc155833903a5))) (q (q (w 0xd0c1cb857e83a7 0x1d1c3938a390612 0x13244eb42ab8646 0x23b41b689da892f) (w 0x1f7c2fa8593092e 0x232c40d82ab0f7a 0x226401580f311b6 0x22ec1828449043e)) (q (w 0xc444245498ade 0x21bc2a485848c17 0x226401580f303a6 0x16a430541d3843e) (w 0x207424b865b1156 0x132401580f3051e 0x50a2a4c21f1132 0xa3c48c81a30942)))))))) (q (q (q (q (q (q (q (w 0x22ec26481d30892 0x263c07b83ce83a7 0xc8c319818f1456 0x22ac39587270f12) (w 0xc43e987df0fba 0x232c40e881b0a92 0xac079828f11b6 0x22ec22484c9163a)) (q (w 0x74c6da821f1132 0x3d40db82108063 0x1324224803110ae 0xc610f88991176) (w 0x3cc018844d11d9 0xc610f88990056 0x293a08ec28f023a 0x230c17081150392))) (q (q (w 0x49c63a83a7066a 0x13d427287ce836f 0x125c3ee878903a7 0x179c44281b71156) (w 0x132440e841d04ca 0xc608e886f0062 0x23b408ec36d123d 0x87c44c802b0062)) (q (w 0x8c0ff8c568063 0x101c5408d570852 0x2a3447b88e70ab6 0x3c446d88cb1036) (w 0x3445d821f1132 0x332426888e68047 0x244c3ad802310de 0x1c9449b8c110e46)))) (q (q (q (w 0x22ec2d888ab1886 0x20f407885b3001a 0x16bc10f88990062 0x30c40e85888047) (w 0x8c2f688ec83ff 0x292a011c031107a 0x24dc47a40318966 0x239c107834b0e4a)) (q (w 0x19942dd85b7110a 0x13641ec846d01e2 0x12ec10f889909ae 0x8462f488ed0046) (w 0x3a401184bb00e9 0x215c0d7821f1132 0x24dc56040758422 0x1f743cb806a8423))) (q (q (w 0xa3e1d3843480d7 0x1d410f85d71131 0x476015811c80eb 0x1d441e821f1132) (w 0x1edc109898a87b3 0x89c10c85c50f9a 0x117440e82b30452 0x7fc14842138046)) (q (w 0xc4c0e4886b07f2 0x7fc01884e083ff 0x8c22e854f0426 0x84e03a883d0ca2) (w 0x117c270854f0061 0xc4c01182c303fe 0x16842b481f28063 0xc40fa822911ce))))) (q (q (q (q (w 0x194403a883d0426 0x3ca018c21f1132 0xac03a883d0486 0xc6018821f1132) (w 0x226407085e511cd 0x1e4c03a883d043e 0x22142d4865b0fb2 0xc601880230976)) (q (w 0xac3df847f0a49 0x87c44c80230976 0x7fc290865883ff 0x1e4c0c786330ad2) (w 0x1c9c19185a11456 0x275c3ec88e70fbe 0x8c25d80311156 0x20f2018c21f1132))) (q (q (w 0xc601880750bca 0x23b403a811d1079 0xc610f88990062 0x22ec58584a1161d) (w 0x236c465881b0556 0x275c3ef818f01be 0xc443780230976 0x22641ec88ed1156)) (q (w 0x7fe03a883d043e 0x22140db83f501e5 0xf6447682650bce 0x20f4018886f03fe) (w 0x2264015881d00ea 0xc601184bb043e 0x221426f8a131621 0x12ec40e86510bce)))) (q (q (q (w 0xc41b588bb0046 0x1d620e821f1132 0x23b20ffc36d0c49 0x226401581ff00ea) (w 0x156c3134075843e 0xd4444c407580ea 0xc401184bb043e 0x1d433888ed0b42)) (q (w 0x87c44c802b03fe 0x8e01885b30942 0x2572018c0e50ec5 0x241401840758c66) (w 0xc62628c7f09aa 0x1f020ffc19f00e5 0x20941b483a7007e 0x44390833513ca))) (q (q (w 0x14c009800900a2 0x26605180a10132 0x28600685370fe1 0x28e3d283b315f5) (w 0x1f0402a80530141 0x28600480130022 0x310c38e896715a5 0x185c31c802b00aa)) (q (w 0x2641b3839306ca 0x14402980591002 0x14c02a853680a3 0x14602887f100a7) (w 0x14402980370721 0x28405180590026 0x2600980090022 0x8a008c4c305a5)))))) (q (q (q (q (q (w 0x14fc20e4013930a 0x14e286802280a3 0x246a02ac5130045 0x154401140598a7e) (w 0x2862ac80228133 0x952051c53f0bc1 0x15d401142138a7e 0x87e2b880228433)) (q (w 0x8a126c24d0045 0x176c01142558a2a 0xa462ee802284cb 0x8a159ca610045) (w 0x2f3c01142d39752 0xda629f8baa86a3 0x8a1b6c9f30045 0x3494011439190ee))) (q (q (w 0xfd64c8802287b3 0x8a1fcc53f0a5d 0x31c011441d9ace 0x10d628e8022818f) (w 0xb82224cd630045 0x204401142e18a7e 0x11fe29f893c88db 0x8a129c2530045)) (q (w 0x17401144c38da2 0x13464af802280bb 0x1e7a270c6bd0045 0x3794011450d8a7e) (w 0xb6629f82d88047 0x1012289c53f17d1 0x14fc0f644058a7e 0x36e29f80da83db)))) (q (q (q (w 0xec2130c53f04c1 0x14fc0db43b18a7e 0x180c3048ab4836f 0x1c9448587388a2b) (w 0x343a28ac5150692 0x187c1fa451d81d2 0x13a45d684f88a43 0xe0c16480aa89f3)) (q (w 0xb0c4808297070a 0x54c0b489e90aaa 0x24229845d0116 0x14c10f853882d3) (w 0x1bec08d8d848707 0x2ae00480aa870b 0x28ea1d5c0090755 0x243af45258012))) (q (q (w 0x14de00489be8a5f 0x230a29cc00913cd 0x2421b453f8012 0x152600487e2886f) (w 0x110a1fec00907f9 0x2422044438012 0xffe00483fe8883 0x213a2a7c00913d1)) (q (w 0x2438445518012 0xdb6004836c8ab3 0x28a22b8c00913ed 0x2439445758012) (w 0x16260048a348b0b 0x248a2d7c009146d 0x2452445b18012 0x17160048a7a8b67))))) (q (q (q (q (w 0x13a129c00904a5 0x240c5404f8012 0x27e004809e8317 0x1020a4c0090291) (w 0x2430e40418012 0xf6e00483da8baf 0x15b2125c0090495 0x242c3456d8012)) (q (w 0x176e00486f48b0f 0x5922ecc0090bb1 0x240db41658012 0x177600489b8836f) (w 0x662004c00904e9 0x66600a82990186 0x17640a481c50a9d 0x64406080aa8293))) (q (q (w 0x2d8213ac3e905b6 0xd8216dc4ff1a0a 0x39455745e19612 0xfaa266c727099a) (w 0xeac1c545e98a72 0xe5c0d283d68bdb 0xf5e12a85ca834b 0x260a2e5c06f0281)) (q (w 0x2e02305c34d123a 0xabc57a4613840a 0x19241f3868b03ce 0x79e52183ad065e) (w 0x1582197c4a10721 0x1ac41a4461580a2 0x18be08c80728c3b 0x15b2318c05112d9)))) (q (q (q (w 0x15242a782b102a6 0x193e02986188c77 0xc7e250831f0ac1 0x10120e6c1cd06d9) (w 0x1c21b6c335077a 0x1c61f6857105ce 0xb9e2c984010751 0x13c1248139138d)) (q (w 0xc7c2508b108273 0x1016565861c8753 0x152230ec2e1024d 0x161c1f242af855e) (w 0x153c6264655855e 0x2f422b8c1c30ae2 0x19665a58c3901ee 0x6c2018c9290061))) (q (q (w 0x2fe40d284cd0fbe 0x7ca018c0310e7e 0x6962d0856b0412 0x6c614d864b051d) (w 0x23c20f9c2891b39 0x3cc1ba4289834a 0x21c2003c0070056 0x3ce47488ad05e6)) (q (w 0xa3e233846b0a85 0xa3c2a3860704b1 0x96623584670056 0x18941b0861108fd) (w 0x1a266c6970766 0x1e6a2a1c6990d26 0x158441b464b8a06 0x22d400e800d11c6))))))) (q (q (q (q (q (q (w 0x2e0a00ec0510056 0x249c393828f0c0e 0x19c21387530eba 0x7434c891f106e) (w 0x76233802b0ace 0x237c00e85e510d1 0x157c2038b708cbb 0x197e23584670a06)) (q (w 0x22d4337c6991519 0x235c32e8837001a 0x74434802b0cbe 0x18b44cb401d91be) (w 0x235c2bb8c9911c6 0x11ac01584c90cbe 0x1684325465d88d2 0x119c2ad857711ae))) (q (q (w 0x1334471464b88d6 0x259c2a3858b047a 0x19c2138753124e 0xac32e88690ace) (w 0x74234846b08ce 0x3445a44cd906e 0x235a266c837099a 0x2054266458b8cbe)) (q (w 0xd0c12d84268cbb 0x249c39387570a8e 0x1ec43de87b50c0e 0x119c1828c2b1a3e) (w 0x197445a856708d6 0x194428c425b8056 0x1dd412c82248a8f 0x151c3f687e90e4e)))) (q (q (q (w 0x7431685670056 0x1e6a112c25b11c6 0x140c12cc5a10aba 0x7423584670056) (w 0x96e2f288d6803b 0x13341128869003a 0x89602883a8803b 0x21a4298803711c5)) (q (w 0x8941d4c83706de 0xea2112c01d067e 0x247a00ec01d067e 0x47400e43a98d32) (w 0x7412c88de803b 0xac11288d70a06 0x96a00ec46b08ce 0x259c28c42258b1e))) (q (q (w 0x319434b878111c6 0x194400684c9116a 0x89441b83d904b3 0x1a112c01d0056) (w 0x237c003cda311ee 0x89600e8219044a 0x74197858f11ad 0x96c08e88de84b7)) (q (w 0x4746648836823b 0x21a400e801311ae 0x96446f4225844a 0x47441b82250a86) (w 0x274125411d8056 0x92e1b582f2844b 0x22da122c1930489 0x1694070425b8d2e))))) (q (q (q (q (w 0xbce1b78b6681c3 0x79a266c6930025 0x192c10c41e78d2e 0xc761b5831c8a87) (w 0x10ca2a3c6970025 0x18e40c34433823a 0xb4631c82d0830f 0x14821d2c36f0749)) (q (w 0x168403545218d2e 0x5162b4814480d7 0x22d4303c6990025 0x10bc0498c5d007e) (w 0x10c404780950856 0x1d5425d81508c97 0x177c210859314f2 0x5462358467080e))) (q (q (w 0x197617781a307d9 0x23dc434855b02a1 0xfc45a869907b2 0x224a0a8c64b03ea) (w 0x4760a8811d1326 0x119c342860519ed 0x4c62e4151880e 0x21a42c9856f02a2)) (q (w 0x1a4c25d83d90cca 0x254049808f089a 0x18f4218842f0856 0x1212047c11d11c6) (w 0x199c6a084bb01be 0x18e445a88a50d32 0x23c00e8893007e 0x20da049c6010c56)))) (q (q (q (w 0x119c04ac91f18d6 0x24c471811d8d26 0x1e8c3ad879d121e 0x23c2ff85f7051e) (w 0x5462b3808e8127 0x238c2f98ba50239 0x544235803f060a 0x238c2c98986823b)) (q (w 0x11a42358c150bd6 0x1d5c4b387b5011e 0x247c41b8b610ea6 0x119c08e88b50d32) (w 0x24e43481510126 0x1a4c006891f106d 0x1cea08ec03f11c6 0x24c4d889a7170a))) (q (q (w 0x546047801d1126 0x29c66885a505ed 0x11ac34c8a8d11ae 0x224c049811d116a) (w 0x54441b808f003a 0xf64546858a803b 0x96453b8836811f 0x24e311801d11be)) (q (w 0x24a404985f70cad 0x237c2648c650f06 0x25ec6324093803a 0x17dc00e88df0992) (w 0x1e143ab8094823b 0x23c43484c918ca 0x156c00e88df08ce 0x22d2047c11d0126)))))) (q (q (q (q (q (w 0x1464471869711f6 0x1e043c389670f42 0x13242a18c6510d2 0x11ac049811d011e) (w 0x17ca00ec01d11be 0x21e2047c5d305e2 0x2564158093801a 0x40400689e10f85)) (q (w 0x40404a810501fa 0x4144f087c0823b 0x2ac41b2415181fa 0x4c409a810f016e) (w 0x2de38686b900c2 0x40404a811d02a1 0x1fc3aa842882a3 0x15ac3fd847100ce))) (q (q (w 0x152a03fc01d1106 0x300c50642598032 0xa3e1b782fd0402 0x2352178c5931579) (w 0x2e0c41342f7814a 0x14ec22b8a788857 0x18345f78b91111a 0x116c01f86410c7e)) (q (w 0x266c546442f9326 0x2e3c2bb8a6a8863 0xfc320863f0c1a 0xec1d0446788b6) (w 0x3d419f84cb006e 0xcfe33784668077 0x210c48f803b1051 0x11a634c852288cf)))) (q (q (q (w 0x14ec33584571129 0x11a4320863f0c1a 0x11ae22d803f085e 0x3c41b78c030691) (w 0x146448f8b688a33 0x27e44a6820105fa 0x11a423585bd0b7e 0x1e42178323067e)) (q (w 0x190431f8643007e 0x23dc3e0433f88b6 0x5c0078019007e 0x116c19f85330b7a) (w 0x1342007c63f0c82 0x9344904019849a 0x2c00a8238885f 0x5600e8a408017))) (q (q (w 0x1aa211cc01d1589 0x743b1446b803a 0x25e00e809689a3 0xe32291c01d0d8d) (w 0x74356438d803a 0x150e00e87488a77 0x1f122a5c01d0d3d 0x744c6458b803a)) (q (w 0x1de00e80768b7f 0x11822d6c01d0b59 0x746974461803a 0xf3e00e83ce8ba7) (w 0x25122fbc01d1205 0x7437745ff803a 0x192e00e86ca8c03 0x11ba0b0c01d02c1))))) (q (q (q (q (w 0x74016446f803a 0x197e00e890c805b 0x12d20a3c01d028d 0x7402444b5803a) (w 0x15fe00e857e8093 0xaaa09fc01d027d 0x7401842ab803a 0x30fc28c839e803b)) (q (w 0x1e4191833f03ea 0x116c01f84690c86 0xd841c981468063 0x9c4413806500be) (w 0xbf45cd85d1042e 0x247c2b383230056 0xac38e8b7f0e56 0x297439186b30646))) (q (q (w 0x18ac3088607028f 0x764321807903ea 0x11a4700833f03ca 0x766007845b007e) (w 0x3d41a48bb30e45 0x159c41382fd0ba2 0x7641b78013123e 0x1e419f832303ea)) (q (w 0xfc2348e010c86 0x964018800f08b6 0xc619f863f0c82 0x20ac03381e10261) (w 0x76642280f5123e 0xdbc0f0c91f1055 0xd243928a6503b2 0xc4700884501ea)))) (q (q (q (w 0x96400781f50c22 0x1e4191863f0c82 0x116c01f84690c86 0x119a018c33f03ca) (w 0x3c01882179c02 0x18fc320833f04b2 0xc622d803f08d2 0x8f411f814703b1)) (q (w 0x1c94532806704da 0xdbc1a387230d66 0x209a0a3c0f10646 0x1c9c1a480f512de) (w 0x34045d387bd0726 0xc8c4b382fd0ba2 0x9c648f882683b3 0xd2438e81d903c1))) (q (q (w 0xc8c0a3827101ea 0x18ac3088e0108ce 0x1e4007833f03ea 0x116c01f84690c86) (w 0x10429a821f0ab6 0x2c007860d0062 0x18fc320833f04b2 0x308448f882c8017)) (q (w 0x188c2ad821f05fa 0x21d442f8e01108e 0x194412c800b1336 0x3c19f86410c7e) (w 0x2d62005c45b007e 0x247c4168031806e 0x311442f8e01108e 0x106007869908b6))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0bf823f1431 0x29fc098826d090a 0x66c278414780ce 0x37608f8cc301ba) (w 0x299449b86b3028d 0xdbc1a387250e46 0x1e419184bb01e2 0x42406e41478c86)) (q (w 0x51c48f87c303b6 0x18442ad821f00a2 0x18f4320863f0c1e 0xcfc11a822103ea) (w 0x2c0078a790d32 0x115c21e400b8082 0x29e4306800b0a6a 0x85c4fc400b801e))) (q (q (w 0x18fc34c80410016 0x2e007845b0c82 0x1054425803b073d 0x3c335863f007e) (w 0x223422d803f08d2 0x2e22d803f0016 0x68417b819507c9 0x10dc067849f09e2)) (q (w 0x5bc5dd8d008083 0x253417e84dd0ba2 0x4c33580510082 0x183c3088699069e) (w 0x18f4320863f0c56 0x8cc11b800f08b6 0x37619f800b0446 0xfc19f800b06d2)))) (q (q (q (w 0x10d4313410988b6 0x1d74386826b047a 0x14d420c8401084a 0x19c084821f09c2) (w 0x94461f856f1062 0x18f4308860d01ba 0x116c01f800f03ea 0x3e19f800b0466)) (q (w 0xd3c00980510081 0x3c43189f90d32 0x2c11b82230466 0x190431f860f0c22) (w 0x116c01f833f0c7a 0x15dc00384308017 0xcfc01f800b045a 0x10a005c65108b6))) (q (q (w 0xcb430c400f80d2 0x2e6c5c68b608083 0xbfc2b480ec8087 0xc6c662887280d3) (w 0x374034885a81bb 0x744085406991d6 0xbfc1968b3f10b6 0x19444f08db681bb)) (q (w 0x98434d80dd0f4a 0x2ef41e486251646 0xa3a06ec32f0942 0xbf402140ed81d2) (w 0x18ba021c20106de 0xdac0d241098136 0x162c0a68378828f 0xa2c0b080af072e))))) (q (q (q (q (w 0xab46a582b7004a 0x1c5c48982410552 0x1c74391872b0d66 0xdac381824b0646) (w 0xb8c05540258412 0x5362498c6c815f 0x153a0b0c45b1345 0xe9c2ec83e7048a)) (q (w 0x2be0c980ae82ff 0xf9c1d78c090a71 0x2ec057419b8876 0x1372057c2c30576) (w 0x6962e380bb888a 0x2f2a060c0c1039d 0x1e920e7ca0f12ea 0xf2a0e8c0ff01f2))) (q (q (w 0x167442041d98612 0x33644444217894a 0x2c342c24217842e 0x85c42d42418a72) (w 0x19a421d80ba842f 0x8c30c82d900b2 0x30b422d80d5019e 0x25644c989b11306)) (q (w 0x23c202cc32d094a 0x16618d8059042e 0x1e9205dc4d71599 0x85e4d3875113c2) (w 0x168403582110fa1 0xdbc26480f10412 0x180c4058ac080d7 0x84626480f10fa2)))) (q (q (q (w 0xa6c3d282470745 0x29a416182bb0116 0x18741a842458186 0x2ec47885a111d6) (w 0xc4c31d85490536 0x1e92123c593055e 0xe8c061815502d2 0xe9c32a416982ae)) (q (w 0x15943d985f48497 0x23ac123835118c2 0x21cc17784bb00d6 0x250c1d582450626) (w 0x58c44e81d11082 0xe1c158817101be 0x92c4a183ab048a 0xf6c05d88f10186))) (q (q (w 0x203c1d1416982d2 0x23c20b4c16908ba 0x2274475887300d6 0x8c411a82270b86) (w 0x55c2b887a50746 0x161c0b3884102aa 0x30c1e881c907b6 0x2aa035c1690c76)) (q (w 0xb0c14b8455018a 0x1e9401e85550066 0x2340ba815502a6 0x15442f640338186) (w 0x55c2b680850116 0x59401983a30c9a 0x6c40b4863b00d6 0x58c5d787a48067)))))) (q (q (q (q (q (w 0x49a035c9af16f6 0x15405040c5849a 0x2ec11e84190b92 0x216c134842111f6) (w 0x153438287550f66 0xdd42038433008a 0x146c46988230d7e 0xac18282570ad2)) (q (w 0x1c5c9836b0412 0x222410b8374808b 0x2e4c022889d198a 0x67c0ca8140808b) (w 0x186202acb2d09e2 0x1e9423980db03de 0x9ec0368c910576 0x2c1c02a805704fa))) (q (q (w 0x101c224851b022e 0x83c23d40558976 0x15a4330805481b7 0x1c06d888908b6) (w 0x16425082df113a 0x1144398b9306ea 0xac5c983750a9a 0x1144398059113a)) (q (w 0x34c068404591e2 0x346188804e80ab 0x116a069c2eb0a25 0x76402440db807e) (w 0x12841c240499252 0x9dc2d841658272 0x12846a7416582ca 0x5a62e281c502ca)))) (q (q (q (w 0x5020bac4d30871 0xd6c1ab83eb0c3e 0x5a413f82870272 0x5a64b7816582ca) (w 0xf7c037861f050d 0x29520b4c1690a72 0x172c120419f82ca 0x67c124804f0236)) (q (w 0x4e20b2c16502d2 0x291405540d181a2 0x9240b2811906ba 0x9dc2f44119833e) (w 0x67c068816500de 0x34608c80d1083e 0x9cc037853906cd 0x157c59d40d181a2))) (q (q (w 0x13c20f41198a06 0x34608d89c701a2 0x36ba09cc323153d 0x26d46fa41658c5a) (w 0x344128416996aa 0x130c30b8630833f 0x8920d8c11b12de 0x9340558051097e)) (q (w 0x6c41e981930492 0x2234036802b0282 0x274408b87c1033e 0x1b625080d10236) (w 0x2cb208bc4a10361 0x2ac0d0819f80a2 0x1bec52a8249049a 0x46c0a08d8500de))))) (q (q (q (q (w 0xf4c37d406f822e 0x50608b811b06ae 0x25b423c856109e1 0x45c037819305be) (w 0x50452a824d033e 0x8e196802280df 0x2222037c4a100dd 0x3740348117842e)) (q (w 0x16f42db801680d3 0x3764fa8074802f 0x50644382e51b6d 0x1f6c3d085a11579) (w 0x2554051419f8dca 0x15cc34786110c8a 0x6d427f41a18766 0x35840d289868363))) (q (q (w 0xcac27a41a5889a 0xc7c44141d19a02 0x19441e4869b0b1e 0x76641581e10282) (w 0x7be0f0858f0281 0x1284064c0c9132d 0x132430d85d100a2 0x21e434b88890c5a)) (q (w 0x7640f78883065e 0x7660f081411056 0x182a0f0c5b70541 0x1e544c941ef865a) (w 0x135c0f042178016 0x78600586650cce 0x85c43a836f16b1 0x78442281d90c46)))) (q (q (q (w 0x2a3442e86510282 0x22220f0c6510282 0x1774422803b0316 0x896328814103b2) (w 0x7844418cc903b1 0x329a112c22510ba 0x89e0af89b11b8a 0xd5403fc1f500fd)) (q (w 0x21d4113885d03c2 0xd32120c1d9044a 0x4143b0833100fe 0x2dec113885d0482) (w 0x89443a81e103b2 0x76409181ee80ff 0x1fc112887503c2 0x3ac58c422784ae))) (q (q (w 0x26741a642418996 0x46439b81f50b26 0xf641f9876f1226 0x1fc422822710ba) (w 0x784441822510ea 0x24c328814103b2 0x340ec407f83b2 0x221c68688748127)) (q (w 0x1aba0a0c1d900fe 0x163c675888301be 0x221c2148755121e 0x15bc0ec806700fe) (w 0x1abc23841e18282 0x8960f0814101be 0x15142e8825b1111 0x17ec32f823f0c4a))))))) (q (q (q (q (q (q (w 0x304424285970472 0x249c4878c611a2a 0x21ec3fd87810f06 0x1324049887903b2) (w 0x2112049c07f110e 0x26bc04983a10226 0x8942b781d90d5e 0x11c400984030812)) (q (w 0x2172049c14103c2 0x220a049c093151a 0x1fc44380930b1e 0x44e01b8d088127) (w 0x1fc44381d910ea 0x327463388828283 0x1fc44381d90b1e 0x195c3ee87890282))) (q (q (w 0x1a5c444862d0992 0x25403f88870126 0x1e203fc1d90246 0x31fc268409398ea) (w 0x25626a84c501ca 0xf9a072c44b0851 0x2c327414184ea 0x786005866683b3)) (q (w 0x1a112cb571735 0xc042fa42278432 0x91622488708473 0x2a0a123c4bd0905) (w 0x139c693424b8a76 0x199420380b884b3 0x157434c845b1ade 0x162442d88eb0a06)))) (q (q (q (w 0x2e6337818b00b2 0x15a42f585d10839 0x16840fe87db0f42 0x344298842a83fb) (w 0x1f64484425b90b6 0x1684191825b1216 0x1f920fec84703fa 0x19e425d81f517a6)) (q (w 0xfb41c98a79015e 0x29c1898ae30b26 0x209c03f803701e2 0x211c015891f0776) (w 0x18e434c83d90ba2 0x2d8a057c1fd10b2 0x357c0d285bb07f2 0x216c22d89870cce))) (q (q (w 0x216434c83d9015e 0xd4a057c85503fa 0x69622e84dd19b2 0x17441a681f50bbd) (w 0x1134333885b0c22 0x1a641ec8855034a 0x7d437441a58b26 0x17443a6834d00fe)) (q (w 0x261c332885b0c22 0x215434c83d9034a 0x7f62c78854834b 0x2be05781a510b2) (w 0xbbc0138d4700e1 0x157402c8bff01ba 0x16bc1ec83930a6e 0x2dec6e282571a42))))) (q (q (q (q (w 0x1fa013c6330b42 0x18cc0cf407199b2 0x37410c83f481bb 0x6c013869700b2) (w 0x1e9c1fd84430b12 0x37145bd89b107fe 0x15d42d94027815e 0xfe45c840dd8d2e)) (q (w 0x67e2058d610cce 0x26e04d81c503fd 0x2234250800d1059 0x716006888c834b) (w 0x27340d086110299 0x4c0e2814d8d2e 0x34020d0c1c50d2e 0x11fa0d0c1a10b92))) (q (q (w 0x195a0ffc63d04ae 0x13941d9868d0c56 0x7fc44d84c909ea 0x1ecc49481c50d2e) (w 0x151c0d087bb0f12 0x15bc6fd41a1838a 0x7fe0d0889700ce 0x25a212dc5a10be9)) (q (w 0x1d54333890f1366 0x18f44a984070852 0x71434b825b1136 0x68444b80670ade) (w 0x18f44a941a183fe 0x163c39b889b03ff 0xf643d989b304c3 0x71434b8a8d112e)))) (q (q (q (w 0x17bc2e4814c84d7 0x96c44d863d12a6 0xf6444b855d04d6 0x1a5c0d0885f151a) (w 0x37442f414d838a 0x1fc1f982fd108e 0x1e5c31e819f126e 0x1a5c2c782611136)) (q (w 0x2e4206ec14d038a 0x211c31e840b0f96 0x191c2c782411136 0x217c17e807f00ce) (w 0x71434b80dd07b2 0x56c333419f829a 0x226c423863d0f96 0x99403f858f0482))) (q (q (w 0x217c03382fd033e 0x71434b80dd07b2 0xdb403c40dd829a 0x1e0c49485470ece) (w 0x1fc6ae889b193a 0x1a5c546885f05fa 0x37444b81c5029a 0x67c2ed8846833f)) (q (w 0x2a3442f82fd00fe 0x1a5c0a680dd112e 0x1bfc0e240dd838a 0x205441640dd81ba) (w 0x53631281a501ba 0x20b42c7831f112d 0x534349889b01ba 0x18142c687d881bb)))))) (q (q (q (q (q (w 0x18b42d084650ca6 0x1324329414d880e 0xe8465d812e833f 0x33aa097c1af01d6) (w 0x160c04c4125824a 0x68665080928133 0x217c44b810f0862 0x22345ac8cd1025e)) (q (w 0x37444e8037007e 0x4bc5108846825f 0x37444e803f111a 0x31a422c8d00834b) (w 0x1c1c49487890f6a 0x19c13787050e16 0x716264862d0ade 0xf9403f83030b0d))) (q (q (w 0x225c0e282ef05fa 0x8f40a0899b0b1e 0x31d41d38127101e 0x211c01b888f0ffe) (w 0x227401f888d025e 0x6960d2885f01ba 0x1e2120c59714dd 0x176c03f41a5834a)) (q (w 0xfc4468cc504b7 0x37444e812f108e 0x7846af815a84c3 0x98444b81290016) (w 0x227401f889b1336 0x56e097884701ba 0x116427384b51a01 0x31a432984f50b2e)))) (q (q (q (w 0x6a449487850f6a 0x2d8416d87550eae 0x327c12042618992 0x1e145368c690ca6) (w 0x1d543ab89671252 0x99626486390ea6 0x12d432f823f0389 0x24a468a86530b2e)) (q (w 0x265c27384e9121e 0x716264861b0ba2 0x327c55e89dd0481 0x10240e287830f66) (w 0x265c13284290806 0x1064270861b0ba2 0x13242c7889704c2 0x1ffc033856f02b6))) (q (q (w 0x69431c8037111e 0x1fa0adc0dd113a 0x7162c985a90a82 0x31e217824d018d) (w 0x225c0e287b3157a 0x211c0ad885f0b1e 0xfc4468123025e 0x194c49480dd113a)) (q (w 0x13242c78897038a 0x211c091803f111a 0x22740d28639025e 0x9060ad885f01ba) (w 0x164c3328e011889 0x16bc2b18393039e 0x90444d899b07b2 0x211c0d2815b10be))))) (q (q (q (q (w 0x227401f888d025e 0x266c48f412f81ba 0x227401f812f105a 0x163c44b415b81ba) (w 0x56c097882d065e 0x18b426480c8834b 0x186c028815b0193 0x22740d284a10ba2)) (q (w 0x376097882d01ba 0x354a097c55900fd 0x263a0adc50b047e 0x1d2c20d84270166) (w 0x1782059c5430b7e 0x6600c824d00ba 0x17621b844109b5 0x278426f8b7b0f22))) (q (q (w 0x8fe1288830834b 0x62120c58f1075 0x164432987d312ce 0x13244188241038a) (w 0xe0a00cc02b0c5a 0x7d4200853d05e2 0x3d42bb81650916 0x1f6c3d087d90eda)) (q (w 0x986264862d0cae 0x1db413088f51075 0x18b407a86570fb2 0x6441342618992) (w 0x256441d401984c2 0xf2400c882d0b1e 0x8a6114807e8033 0x4fa130c00b1345)))) (q (q (q (w 0x1c5c3ec89fb0b3e 0x7c1a587231216 0x11c00180010042 0xc8c0f8813e8003) (w 0xe0158a2b0c66 0x14216846113f5 0x52002c5230e1e 0x6ac023859f0006)) (q (w 0x52001c3d507ba 0xf543918a2b007e 0xf740d580470402 0x7e1b5858105f2) (w 0x242c3ec803f0005 0x4002880d0686 0x148c23587170e1e 0xf5453e8201003e))) (q (q (w 0xdac1ee81ab0b02 0x3402000c04705f2 0x132450a40058f42 0x143ed87230686) (w 0xdac1ea820105ae 0x24e4001400585f2 0x140008a2b1352 0xdac2c0820105f2)) (q (w 0x99c02580148003 0x1c9c52e82010002 0x6ac2c083d50e1a 0x617c874707ba) (w 0x1fa001c00d1075 0x32c45154005834a 0x7e110807e802b 0x22e2010c5a91629)))))))) (q (q (q (q (q (q (q (w 0x150a025c8eb007e 0x1b3c3a5806501ca 0xb342f540658836 0x133c47c413f8bea) (w 0xc140d2c1b507ba 0xb9c45141f19062 0xbfc3c1868100fe 0x7c441481a50362)) (q (w 0x1fa0d2c831099e 0x278403f41f1977e 0x8ce119807e8443 0x996070891507dd) (w 0x6fa014c0291859 0x16fc37984fd0982 0x20b2133c38d14de 0x9ae0fa8b251326))) (q (q (w 0x1fc5b483130335 0x29c2c985a512a6 0x9e41ec883b0ba2 0xfc41886990cde) (w 0x9be289866484db 0x9ce42086930c7a 0x27405284931295 0x341c2278b2f04e6)) (q (w 0x9b4420869307b2 0x1f2c3418664813b 0x5a4572807f104e 0x209c0da80b4814b) (w 0x294416802919de 0x62c418863d09da 0x2104298869307b2 0x1a4c546883b09ca)))) (q (q (q (w 0x9b4420809d0726 0x294054882c8053 0x198c21d844509ba 0xa434485130146) (w 0x62c418809d0786 0x1a4c54683d91076 0xa613688410c7a 0xfa204ec623017e)) (q (w 0x4841ac83e70182 0x2f7424f86191062 0x209c25784ad05fa 0x18a403f85930a5a) (w 0x9846af866503b6 0xa441481e10252 0x2102052c6230016 0x3d423f8aed1402))) (q (q (w 0xba410940a99052 0x274052883a816b 0xa4414856500a2 0x210401f8830813b) (w 0x108a052c6930d32 0x164c344866309ca 0x1e2447d85f50b92 0xc743a187450f42)) (q (w 0x2fe2b78305036a 0x92060c45b0cc9 0x16ec41d807f0ad6 0x164c22681db0b6e) (w 0x209c048882f0182 0xfc22d88411066 0x2fc4148305014a 0x116c42080291052))))) (q (q (q (q (w 0x2f72012c0a5007e 0xfc420830503fe 0x188c2ad80291052 0x331408e4091814a) (w 0x20ec0488827069e 0x20b41968623043e 0x2740148829004a 0x23fa012c831014a)) (q (w 0x176c2ac88270346 0x33143cb807f0f12 0x254c048c0a50d76 0x181c135883b1052) (w 0x29404e80250052 0xc3c18b8584817f 0x24403f85930336 0x18443218b69198a))) (q (q (w 0x181c41d826b017e 0x20a4052809d004a 0x1942fa40258052 0x1372014cd5b060e) (w 0x252032c6671abe 0x180414e40919252 0x2765cf8354812b 0x16d205fc63518e1)) (q (w 0x218a060c54b0f56 0xae403f411d80de 0x66e14b807e82d3 0x1d3a0edc26100fd) (w 0xbac05141e18c82 0x18603082fa83ff 0x1fa109c31700fd 0x8d403f4261862a)))) (q (q (q (w 0x8c6118807e846b 0x1fa135c2c300fd 0x170403f426d8b86 0x236046807e84e7) (w 0x1fa13ac2bf00fd 0xa9411d42779266 0x9ee189807e8477 0x1fa13ec29900fd)) (q (w 0xa942e3408b8116 0xa1e2dc807e84ff 0x1fa147c5bb00fd 0x20c03f4297861e) (w 0x216042807e8107 0x1fa14cca0b00fd 0x14fc03f429b9652 0xa86598807e853b))) (q (q (w 0x1fa157c54f00fd 0xa9461f42b193da 0xaee1f8807e8573 0x1fa15fcbc100fd) (w 0xa940ac42c395c6 0x36606c807e82b3 0x1fa164c2c900fd 0x104403f42cd9672)) (q (w 0x30e061807e85b3 0x1fa15ac2b500fd 0xb7403f42df891e 0x206040807e85bb) (w 0xe920ddc1bb00fd 0xa9448e42e3854a 0x6de0db807e85cb 0x7ba173c40b00fd)))))) (q (q (q (q (q (w 0x66403f41ef854a 0x5260a4807e8333 0x1fa174c2a505ed 0x58403f417f82fe) (w 0xce019807e82c3 0x1a2203fc2a506a5 0x12b4258801301a6 0x358433284dd00fe)) (q (w 0xb945ca40d3889a 0x9b414784b6854b 0xac453c8667020e 0xb9e31f82e68563) (w 0xbde41f8ccd0265 0x209a085c3050215 0xb0217dc83f034a 0x163c3d342c1801a))) (q (q (w 0xcb407d82bf0442 0x1a2181cc2d0206 0x7544c94069807e 0x75661680fb0606) (w 0x1a643498069047d 0xb020eac12303aa 0xb0611f88bd17b6 0xc0e264843f092d)) (q (w 0xef41188055054d 0xc0c03c89930c92 0x20fc0a88bcd104e 0x1a5c34982c1001a) (w 0x90202ac1d5185a 0x29441f832d057e 0x33c0d040a583aa 0x6862c787a71b42)))) (q (q (q (w 0x33c63a85530221 0xafc11881a10036 0x30b4196899300e2 0x88400280a503aa) (w 0x334402540058d32 0x2f6c1a6884b0466 0xdd40528005065a 0x9c2002c1d500aa)) (q (w 0x6c2025c005001a 0x132402581750f06 0x12e616815101be 0x3402ac025107d) (w 0x110426e40a58096 0x40c1108d61089a 0x44608b8c2d01f6 0xd8c43883930215))) (q (q (w 0x6c198885913a2 0x3ec31281370222 0x54402580a50206 0x12e01f8005185a) (w 0x30b40a88cd11095 0x12c11f81db1172 0x12e02582c1000a 0x30b406f80671631)) (q (w 0x82c6688842814b 0xd7c17b40a5814a 0x12a085c4bb0992 0x292088c0050c42) (w 0x48c311810b00e2 0x1402583c90442 0x328403c4071985a 0x216c0b082df05ee))))) (q (q (q (q (w 0x1c4088816311d6 0x8840028c2d0c46 0x8cc4c940718246 0x2f2c1c982c2814b) (w 0x1734127410b8d7e 0xd8c2a18cc30726 0x43c3a5832d1306 0xb6c09684190836)) (q (w 0x52c085846d00ce 0x57c46381230c46 0x1e3435c878112ce 0x1e0c487848b0806) (w 0x37c0d7807109fe 0x12c1108da10996 0x29600280a5185a 0x14052817f00f1))) (q (q (w 0x96c15840a58096 0x30b425d84c905ee 0x1402586230442 0x18c537410b8246) (w 0x13d453685a3008e 0x11e04f80791632 0x141402385a105ed 0x14ac28085f907ee)) (q (w 0x1e0c3f289130a52 0x42c47a8a510ede 0x88461680df03ea 0x188c2ad80710246) (w 0x11e0528005080e 0xdfa04fc14d05ed 0x2c646688067004e 0x37c04f86650cce)))) (q (q (q (w 0x1c40918221185a 0x1431180a50a36 0x290c03c834d0c22 0xbda013c04b008e) (w 0x9c25d84c90cce 0x30b4023834d0c22 0x1431181230442 0x259c60e83e6804f)) (q (w 0x366c209878f05de 0x20ec07d87a6808f 0x30b41a682bf0462 0x12e19680270442) (w 0x94038c58f107d 0x1448f80270096 0x2dfc3b48c62800b 0x12e006883e804f))) (q (q (w 0x28aa04fc0e915f1 0x39c3a387270afe 0x132424b818f0fbe 0x3ee0068024814b) (w 0xac31984c90f7d 0xb3c288410b8646 0x45e00280dc8223 0x192a096c6e70a45)) (q (w 0x4de5e284e7191e 0x52e14e83350399 0x5e1858159002d 0x1ea401f89ad1095) (w 0x209a0a6c21d045e 0x7d401080d1006e 0x8b406e83230452 0x216c0a680790c72))))))) (w 0x10c5771932 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8782595357052403401315897615687721),(1,125354526933057),(2,1482796),(3,16980443189),(4,140750441750688),(5,16980599013),(6,532505),(7,59243416382305122873606277),(8,186925366075412),(9,17181745254),(10,4612100382032457539620),(11,9335083931727123603501),(12,7121204404360320098328),(13,1134996176338190460),(14,2535464628188866009958833853800454),(15,125905155678252),(16,69218124377349029343764508),(17,99517144940646),(18,16979787800),(19,549504031899803698),(20,500950144605641540115054013633800555446289),(21,974901),(22,56494339984080850929768318058692288518),(23,129659803073003585993244677),(24,810717754666754073),(25,9371815286987409047596),(27,98964569792537),(29,69822545371161),(31,1040449),(32,137454121795765),(33,315281113994305561),(34,1157564750667677797),(35,633883635470933599863337426980),(36,1032535084664100762504999051270),(37,138548666662977),(38,22012559367),(39,106114550341785),(40,1630311),(41,15369789542),(42,10201563160),(44,139650124816510),(45,89464347826476211411034117),(46,1135028613005066372),(48,732891937394493123879929847825),(50,1153060609606762652),(52,139650124685377),(53,1144040211581476990),(54,11342651456),(55,1384601),(56,138548666474520),(57,7969750132551123648656),(58,208915598368813),(59,147016937663583123305432121102346550976518),(60,1523770),(61,11068393247788337758237),(63,130307430506541),(64,1058473471150161964),(65,79724056453164),(66,86321394720812),(67,138548599554072),(68,186923755347988),(69,86321126219820),(70,112710479093804),(71,1657381844389584941),(72,8458527413568313446440951959756806),(73,12953239610),(74,7139598842595948287203998586503174),(75,1823983139865886726),(76,8744815164409276579942),(77,8228220740508119720089),(78,9371761231147832647806),(79,15385147538217069944857),(80,1071980969417031782),(81,131407344418919),(82,2535464628188866009958833853808646),(83,60480388128869),(84,23386814085841428539745724987327769377064710545432),(85,11678236816),(87,8412584585258840055836),(89,3925377626178127571254007055173499179805949958),(90,1076452681126789223),(91,1072109875057287160513301741585),(92,1139516819939246183),(93,9372085528807869751422),(94,25502392411),(95,1720444884563615806),(96,307042076882518959892279607340),(97,102815277228076),(98,106115422822502),(99,125905424023654),(100,65289299858963734782197870),(101,9297974257601974780028),(102,9335119974268372779052),(104,12953395353),(105,9445881522749269311533),(107,68727664844836),(108,761199606222594092),(109,16980598849),(110,1474612),(112,195719848173613),(113,1148523468296757301),(114,1477240608141189128),(118,238715522013962265),(119,186923150942213),(121,762647234938983030485412151349),(125,16979787841),(132,972869889227481241),(133,563003834994483253),(134,1126024166623617202),(136,742796666966718245426170273833),(137,810717760304095257),(139,426028),(140,195719982784548),(142,105563384447016),(146,102770796294344274207842329),(147,12953542822),(148,140754468823269),(150,1274543985326686214),(151,140750441676844),(153,9297974253752610160668),(155,63473212966842432948207730744480628742),(156,3800484175185682210836),(159,202317388120111),(160,1153027620230979735),(162,68727664844820),(163,563005483121025065),(164,1153027620029538348),(165,869297542688194604),(173,108203546859985970909224995),(174,56220954281838906400981132),(178,4686035995256739364884),(180,792727003912568876),(186,229256563236884),(187,202317388111920),(189,3800484175185883602989),(190,792376530320781444725915140127),(194,61662227405353549721600024),(195,115464000900497403604779039),(196,1044961019443880099),(197,17114833089),(198,14093884496544902529055),(199,4612100382032457539604),(204,9224353924389826486316),(205,102816082649132),(206,11946737823),(207,208915598884972),(210,69218087407277691315134488),(214,68726254968857),(217,193520220741649),(219,7121285477951450439724),(221,71333117376881922187239468),(226,69218124377344631028818029),(231,4685959440663499489339),(232,911230263795131451651622567977),(233,193527335297116),(235,1148522371134759059),(236,1139536613900435558),(237,140754468773932),(240,140754468692125),(241,124825206662251983023669283),(243,140200686084277),(246,16040419431),(247,8412530541513556557869),(248,1139548160047939628),(249,7748573753404834224675799364214804),(252,13134568226422339739683),(254,125354795573276),(255,131407344558183),(257,1556627),(262,1387139475112828933),(264,4612172437977026560025),(265,106114751537196),(266,2028404381750012634529708617285636),(267,1153060608466002101),(268,15637749862),(271,15638241382),(274,32644834304590289467375641),(275,139099563147317),(276,125905424130092),(282,125905155432492),(284,1657384043479932945),(285,8412471993069535789101),(287,105565263495192),(289,17114292377),(290,1135025861675499560),(291,186923084300356),(293,38084668604584081062232070),(294,11342766182),(296,105565264224320),(297,869283249037426790),(298,15235047526),(300,1720444884563640411),(301,140750441652268),(304,97318121644076),(306,454896001715970093),(307,479138676269238046918599652006098244861958),(309,1062946280089681964),(310,139104127393836),(311,9445872513900009078887),(312,140747957567512),(313,130307497500716),(314,1062946280492335148),(315,71335257271255916770066476),(316,139101174456489),(317,106114751733804),(318,102815814148140),(319,1067481769849749549),(320,138551284424828),(321,186923755388948),(323,130307900350508),(324,76776087272051184352272425),(327,139104127639596),(328,140203772993638),(329,8412467489468834676836),(330,1445706061679337492),(331,106114751782956),(332,137451504263212),(333,129205368479788),(334,869297543158374444),(335,12752036003),(336,995408229403279404),(338,8412530541513355190317),(341,1072076023695505432194163482630),(343,106114751643692),(345,911223009169924257954392473648),(346,1139515171880017964),(347,881503981245039526144649830436),(348,105556404969513),(349,869299193633833004),(350,10920927385987764789286),(351,125906229542956),(353,1153027620230996012),(355,15637995689),(356,340316931007193313763440865909393920663596),(358,1126004372997955628),(360,115464000900497403604779055),(361,15680777423667730366512),(362,1270060726664527899),(364,1044961021389742124),(366,8560320698775344807980),(368,94019519832167),(369,89467594489466379626160153),(370,1026913085091373101),(371,140754468823084),(372,97318054649901),(374,8389353492),(376,202326045352039),(377,1261037035473575961),(381,76170776109284297544237080),(388,169328549208083),(390,15237983452230778151013),(398,1441187618443567133),(399,17114636441),(407,15369183334),(416,140754468700347),(424,129757741351014),(431,139102985896000),(436,8449473576404305895488),(440,139648178307137),(441,1044941228167471256),(442,17046896705),(445,8412471938086101909540),(447,76473302842704113206362140),(448,14094726672420039811101),(449,125907236061286),(450,118759269597337),(451,104466155389082),(454,1805968741356404742),(456,15369699430),(460,8052879203663255250249553943773188),(461,11806208970289970487328),(462,11363487112521276825641),(464,23622557721),(465,1144042962843959422),(468,16980123801),(469,106115691405456),(472,140752790552679),(476,102816284008614),(477,572013784303312941),(487,3501383064931814719133109222015810133651668996),(491,137453047668838),(492,17181253734),(503,11363649245406799765549),(509,109412279795844),(510,116009349562500),(514,309517654655852345187541221396),(523,99516809453721),(525,21878325319),(535,11342602342),(537,15385039457323571290118),(540,229256563752980),(542,1062977070778040524),(545,129203489095812),(547,68721423097876),(548,14496899174),(552,8388845593),(557,16980598910),(561,519972560543174243121513048712232929722374),(564,141304223236149),(565,1783450743219552262),(567,207182077077110800),(576,1765480329537863710),(580,208915598254109),(582,9335183026312423407644),(587,25502392379),(588,10330901791606432800788),(595,106115422789795),(597,2398315445104255696916),(602,262470491963644311155090112518),(604,128452205509045803070816264),(614,140204712960102),(616,1783483732595408962),(624,139653346279526),(625,563009334029017136),(629,1576329145188302878),(632,139652943790238),(633,139654889414721),(636,115465402853049208513724447),(637,17114833049),(646,1126004372997996647),(647,1253481),(649,131407545745511),(650,4612172457768235859988),(652,1955580078185611821081),(654,10330428911995486150678),(655,25502392397),(656,77682118004399246631510118),(658,122607426191521),(663,131403519107230),(668,12953575568),(669,1841997538375368710),(673,1769972933713297474),(678,1157564207220334710),(680,120409074065540),(683,12550791337),(700,62870636617056572025176197),(702,1211524377943007266),(711,1024101),(712,69827377856615),(717,193520221036561),(718,68722496872473),(726,841831266642686466243967451142),(735,262470491963644309505084358662),(738,106114751733918),(743,18444864029235710338798312429216382980),(745,7748194936497560645985242823393286),(747,95668317429913),(751,60480388112420),(753,12953542809),(754,15369314457),(755,563007134200340521),(758,9224241334399142150288),(763,158471136067117589551607054342),(766,1053967671761666148),(767,56498437072918305689282993579188494342),(768,158470228893074475671022075910),(771,139103590424678),(777,195719848108073),(778,17114013799),(812,983017480915924713164960317446),(814,140750440767521),(815,262470491963644302907209203716),(823,139103590424745),(832,68726725025821),(850,500916747792812259683756678651354122797062),(857,3481897),(860,3547417),(863,128108406833255),(871,459406197741830160),(882,208915598884965),(883,3219739),(891,881506399244266231986234236964),(899,3449129),(902,3547433),(907,3481901),(908,3547437),(915,3547445),(917,3383611),(923,195720318345317),(931,3547457),(939,3449161),(941,3514697),(950,3449173),(964,3514721),(965,756693807639068712),(969,3449189),(970,9445872513899606876325),(976,3481969),(979,1026909785281298532),(980,729668911339962396),(983,208915733127260),(992,864780198695960640),(993,729666712316706840),(995,12953542695),(1002,1026904284635504661),(1020,138002401026172),(1030,14647012061241271173124),(1052,12953542679),(1113,175926222979089),(1128,415961757322706005379592093700),(1147,16980443329),(1154,3416373),(1156,208915598770235),(1157,3449141),(1159,3416405),(1160,1896074823529340981),(1161,3481957),(1164,414366903604477984),(1167,2097305),(1168,1360019),(1171,3383655),(1172,3416445),(1179,3514709),(1181,17181769881),(1187,15237560108916392214578),(1189,855776848537370768),(1195,118759202431124),(1196,15369412777),(1203,3383679),(1207,12752142489),(1211,1661896990164615260),(1223,23623344160),(1225,1482916),(1227,4686022498755334094940),(1239,15369412771),(1240,12148088995),(1241,3416421),(1243,572025875911319581),(1245,1337599879211679769),(1251,106114617516182),(1252,2924885),(1253,27918041120),(1255,15975132598552018321428),(1256,11342733462),(1259,208915598639163),(1262,202317052108841),(1263,19647110842791150504640532),(1271,8117405149934025408553),(1276,1053962173263708200),(1281,69826236964965),(1296,106115422822557),(1301,1387141124581662756),(1305,140754468831419),(1308,1441187619047645225),(1313,12550840484),(1317,137451907014810),(1319,57430876315712655801376914),(1322,11946737817),(1330,3514649),(1331,139652540383256),(1334,1720444884563222575),(1335,314468810017930061360973086726),(1339,1900697),(1343,10330428905398617710612),(1346,314470320990737138909272211462),(1348,10330428899900589785108),(1349,1720444884563222559),(1350,17181745321),(1351,186923755151389),(1366,563009334029287472),(1369,563017029805293588),(1371,1878051625906905108),(1374,202318663221351),(1375,57733070796056225020788876),(1388,7084364968756828586048),(1391,563000534714720281),(1398,1387141124380196884),(1408,1026913077574344741),(1421,2109509264084285687177835008262164),(1422,50581293408275),(1424,102816485187737),(1427,3984951634063914205204),(1430,122060287819929),(1434,12752142495),(1439,99517748977817),(1442,4259943249667425820695823979991911906329042950),(1446,186923151171603),(1455,99135754590576420189356048),(1458,4058535924186264895513),(1466,186921540558867),(1469,12147990675),(1470,2695449),(1471,1860053724232704050),(1472,195719848108068),(1473,1387139475112869913),(1481,141304223744064),(1485,10920724719606218129433),(1486,10330428905398147907601),(1491,1720444884832018494),(1506,1720444884563484734),(1507,563017030879133788),(1509,1720444883556614203),(1513,15384998919429366775828),(1519,495453136836861977),(1533,89462576925535985947975705),(1535,38387896264764402700894256),(1544,22817759252),(1545,1603340298196131876),(1547,3023157),(1549,202317387661353),(1553,23623090253),(1558,1482900),(1564,119988322805682997972582406),(1569,1387141124581662745),(1571,986392784549593245),(1573,1441187619047669801),(1577,1135035763589218428),(1584,1878069771338743828),(1588,208915598884941),(1594,12953542806),(1599,25502392427),(1600,84626873556996129510555656),(1601,15385134061506068439059),(1602,193520220758039),(1603,3394453133683826302996),(1612,17114661057),(1614,193522435334169),(1615,193522435301393),(1617,2793801),(1625,209464347951208),(1626,563017031013466216),(1631,129205166956698),(1632,38387896309803697845370974),(1633,14899789971),(1634,6778363945),(1636,55528894308377),(1638,1135035207523737625),(1640,6778232857),(1642,12752167078),(1653,186925365886996),(1661,314468810017930061361174618118),(1663,16980312257),(1664,202317521879081),(1668,68723235266585),(1670,68723033841689),(1675,3837377668280903606297),(1677,10920724717956950687769),(1678,140754468831467),(1681,2097257),(1686,486445938924453896),(1696,12550840468),(1704,193522570068059),(1707,107606942218118060183158804),(1709,1477237857080123409),(1711,140754468946125),(1712,17114833101),(1714,126035128867282859900444708),(1722,208915733127197),(1727,864783497632882741),(1729,15302197353),(1744,8412530538214551486492),(1745,17114833128),(1750,4612100382032256073748),(1756,68726724730905),(1769,8412580087702768525337),(1773,9371630605863823515689),(1774,208915733127213),(1775,138004749836462),(1776,562982392571396121),(1786,1603338098971156525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc010800710b1 0x10ba010c22d01ba 0x13242d48aad0ac6 0xbfc42d8da310b2) (w 0x1ea4010884b007e 0x15dc10e8229045e 0x342f288268043 0xb2c2fb414d9096)) (q (w 0x16445d385f30b52 0x54631685d10ac6 0xe0c20c84010249 0x327c0d4815109c2) (w 0x1db43d0878909fe 0x1f7441389670eae 0x17943e987d90fb6 0x95c3f984c90f5e))) (q (q (w 0x326442d83c90042 0xd42010c14d0aee 0xe4400985210132 0x19bc42c409980a6) (w 0x7f4010c14d0042 0x49413c8858824b 0x2be01080af1092 0x209c2c784fb10b1)) (q (w 0x212c01f885b001a 0x860108855015e 0x209c0108d0d1085 0x293a092c32f015f) (w 0xcd463a82e1023e 0x2ba0a6c127074e 0x26c2784151863e 0x26e24d849d08f2)))) (q (q (q (w 0x128402881598236 0x54442d803f1096 0x7f40108125015e 0x216c01f884a815f) (w 0x1f6c3d08c1a824b 0xbf4264865b02a3 0x16a4010884302c3 0x2be05780dd000a)) (q (w 0x216434c86930249 0x33241384125815e 0x4c42a80211086 0x33140024163824a) (w 0x210c0b1817f81ba 0x49400988550042 0x49406981da8027 0x8400986bf0c7a))) (q (q (w 0x58e05788591b46 0x85c06e803717f5 0x12843de88270e1a 0x210c0ed82fd1a02) (w 0x216c00985d10042 0x494312862302c6 0x188c35f80af10b2 0x4e01081250026)) (q (w 0x13c1d7829707cd 0x19642684021825e 0xc2405e851f18fe 0x2be29d877e809f) (w 0xbf42d481510911 0x2f6002805910e6 0x1fc4d785330139 0x23dc22d866500ca))))) (q (q (q (q (w 0xf2405e88f11726 0x4ea032c15f000a 0xd40b8815d032e 0x2cfc0f4823b0072) (w 0x724080841700d6 0x1940098b7b1642 0xf9201ac00500b2 0x1960ae8abf05d2)) (q (w 0xf241af84bb164d 0x163c478409d81be 0x8142d28c2d013a 0x21cc009806b11d6) (w 0x23c2035c00500b2 0x8142d281ad013a 0x1ac002805910e6 0x2f610b8622813b))) (q (q (w 0x2f4092c59d11e1 0x1a6409240bd800a 0x1404e88eb017a 0x1674002409d80d6) (w 0x116c3ca8354817b 0x2f44788b9311ee 0x57c04e81ef0792 0x48c002805900d6)) (q (w 0x1641ba88be80b3 0x1a412840598246 0xd602c8841006a 0x16617e820100f5) (w 0xdac4208b93123d 0x1a601a889d06de 0xd444e891f1bb5 0xc140da89de80d7)))) (q (q (q (w 0x3d4034806b08d2 0xd444e88eb0412 0xc74265829480d3 0x227407a846906d6) (w 0x6d4255407b806a 0x1dc48f80a8813b 0x181c67f8a4b00f2 0x128c259809d117e)) (q (w 0x164c17e82010746 0x357c33381db0252 0x208c07a807b0cca 0x95c01a889d11a6) (w 0x242034c0690016 0x69c2e74077920a 0x13fc2148d0108ee 0x81c0fb8ab30366))) (q (q (w 0x1e0c3d9826304be 0x36b417686330eaa 0x5342b280790872 0x208c1b78841065e) (w 0x134c0af825711a6 0x1ee01a889d01ea 0x342403c85e31081 0x134c45f807b031e)) (q (w 0x1ee01a889d01ea 0xd8408a82e1149d 0xcd451c839306c6 0x1dc19780790e7e) (w 0x1ec1b58375003a 0x57c12b88d31046 0xd444e806911e2 0x1dc39f831c803b)))))) (q (q (q (q (q (w 0x3d4202407786d6 0x15ac10485a109a6 0x1a4478801d11d6 0x56200ec035113a) (w 0x11431240698942 0x1ac475407b8942 0x357c0f083a30b6e 0x1ae5c9845b0cca)) (q (w 0x306a048c4c90bcd 0x1e8404ec2fd0b52 0x132432d40a98fb6 0x4562d48160817b) (w 0x1802092c06b11e2 0xc1c5e384ff0306 0xcbc2b285f505ea 0x48c411858f11d6))) (q (q (w 0x1e243ed87a10c66 0x132403c89090fba 0x23c445f81250066 0x74a09dc01300d6) (w 0x1684475832f00a2 0x125c3ee87890276 0x49401980790992 0x4c03588f1117e)) (q (w 0x227468688408067 0x1ac4788033006a 0x2cb2019c01d0026 0x1442a684d709e2) (w 0x128419786250212 0xd444e82570056 0x8f41dc406b8026 0x28ac1348321115e)))) (q (q (q (w 0x1d044828707073a 0x68c2eb839b0e7e 0x8041b5856f00d6 0xd444e801305f2) (w 0x1ac03d88ea80d7 0x13cc00e86510066 0xe4c15a406b8066 0x1d1c1558a39115e)) (q (w 0x22741b588d31046 0x194403d4109806a 0x2274019836b0512 0x24a4027407b806a) (w 0x50c02b80e4809f 0x16b43d680df0b6a 0x6f42fa89dd012e 0x1dcc3de81a30356))) (q (q (w 0x15ec08489190eba 0x2c0f884bb0176 0x12841c884f30ca2 0xc1403d88eb0ade) (w 0x74009882300d6 0xd444e803306d6 0x1a00ec03306e2 0x21cc01a889d0aee)) (q (w 0x2e445f4033803a 0x21cc1ec812306ea 0x23ac328801d008a 0x1143128a670066) (w 0xce328803311d6 0x2ba022ca210025 0x158c0e284eb027e 0x13d406380130352))))) (q (q (q (q (w 0x1ecc64e898f193e 0x10e417688eb0f06 0x208c26480f10b1e 0xcc4788035113a) (w 0x7443980d11082 0xcc00688be8067 0xcc03788408067 0x26a00ec01d10e6)) (q (w 0x14409185e5010e 0x7401f88bd065e 0x11a4312403391d2 0x7401f8251111a) (w 0xce0198cff0066 0x1442e8861b0191 0x263a01ac033003a 0x1e246ad8d75037e))) (q (q (w 0x1eec20d89290eae 0x1d2c37887b30f6a 0x139c67d85430be6 0x374015899709d2) (w 0x16a42d38597000a 0x1ae264862d007e 0x18b40358cb30ca5 0xa45af406b8992)) (q (w 0x139c3ab87a10d4a 0x2f1c3ec87db09d2 0xa6264862d0ca6 0x1e2427c8d510165) (w 0x1f643ee89670eae 0x1ebc2d3862d0fa6 0x16a400280dd0056 0x1ac2ea85cd0052)))) (q (q (q (w 0x205c4638d8310da 0x7401a832f0892 0x128401984c90246 0x331450182448053) (w 0x163c00285a50942 0xd612d80128067 0x22f2035c0d11179 0x108420c803f00d2)) (q (w 0x10cc3aa856b080e 0x37440f88cf10e2 0xce00e80290066 0x74019803f00d5) (w 0x247a014c0290b1e 0x94406e403388d2 0xa448f84690d32 0x20a2014c01d007e))) (q (q (w 0x3417f85f50a1e 0x218a034c0050b52 0x1a4c34c801d007e 0x21c4436800b0cca) (w 0x1ae2c985a90b4a 0x21c203dc4a71485 0x2dec00b80131b72 0xf403d878b0476)) (q (w 0x140358d411486 0x5e33680291052 0x1e2c5bd8c9d0025 0x1e2433680291052) (w 0x5c03c80750fba 0x35c436407b800a 0x18e40fa807b046e 0x1ee4c9801700f2))))))) (q (q (q (q (q (q (w 0x13fa04bc00b0f29 0x1943c4809b8346 0x2e0425d80130f2e 0xd3c308866719a2) (w 0xb9411d803d0072 0x1a6400b800510da 0x1ec438899303ea 0xe633680291052)) (q (w 0x264c01c80970c45 0xe603d88710d32 0xacc54583010b7d 0x177c2fd85d50b9a) (w 0x1ed404484871822 0x1e4c4b3875b126e 0x2e04203878f0f2e 0x219402388f70ab6))) (q (q (w 0x18e4002806b0fee 0x7ac0fa801700f2 0xd3c06f834d03ca 0xe44d7886d0662) (w 0x35c43840478d32 0xd3443681f5008e 0x18e401c8331135e 0x17d200bc01700f2)) (q (w 0x1e2426484ff0cba 0x24243ed87dd0f42 0x32642ad869700d6 0x740f38079000a) (w 0x62c4384039802e 0x5e00b801d0072 0xd542db81f506f5 0x19940f0810113f2)))) (q (q (q (w 0x36c3498d6101a6 0x20a401f801d000a 0xe600b8863001a 0x196c3ed87a100d1) (w 0x218c01c88710992 0x5e002806b002e 0xe6438858f10d9 0x1c64000811107a9)) (q (w 0x196c6b287df0e7e 0x8042d482ff0992 0x11e48280488003 0x17c2024c5a90179) (w 0xe64459846b05ae 0x1f7c393820d0612 0xf541ee81810092 0x1fbc023873f0f66))) (q (q (w 0x20fc2d482ff1066 0x11e01f801d01c6 0x4a024c04b1179 0xb44237404b89ae) (w 0x196191802b0a3a 0x4a034c1790025 0x974154406b988e 0xa3419481f903c6)) (q (w 0x2dfa03dc2050a0e 0x22601586330646 0x133204bc4fb0039 0xc7c00e40b38c2a) (w 0x13ac2cd80ae8177 0x99a057c47508fa 0x17d40d980590b32 0x1c5c3d0838105a2))))) (q (q (q (q (w 0x1c8c39589670f12 0xc8c576871d0e4a 0x3d417e82010056 0xd8a02cc4cb01da) (w 0x3261968cd50282 0x72069c6930039 0x34012803f0166 0x13e482804e8167)) (q (w 0x294417864903a1 0x312c1ee83930302 0x13c39f87830f66 0x38c41987ef060a) (w 0x13241e4803f003a 0x36e00680b3107e 0x75c3e182d90309 0x30c06d88290aee))) (q (q (w 0x38c05982fb008e 0x341e4803f003a 0x30e01f801d077a 0x42c1ca812d05a9) (w 0x7740ef837706fa 0x1d1c10a817d1166 0x1f7c07b80e70e56 0x18cc00a818f0fa6)) (q (w 0x30c03c84970646 0x146c02384c901b6 0x38c0d288330fde 0x20fc1e4803f003a) (w 0x2ea023c00d0166 0x42a023c047007e 0xf540ef8395015e 0x29407b83cf042a)))) (q (q (q (w 0x18cc191818f002a 0x1d1c3e980890e56 0x1db45a684f50fbe 0x1e2427f81ab0fb2) (w 0x22626484970fba 0x12a40a786e70901 0x6ac04483cd06f2 0xc8c27f84f5169a)) (q (w 0x1f4c39584c90c66 0x1f743c487d90eda 0x90c0144089892e 0x2be0688372814b) (w 0xa2059c31f0051 0xcec0cc4029899a 0x30e13081ba8177 0x56a06dc475048d))) (q (q (w 0x87c04c40e38c36 0x39e00682e28133 0x6da063c06f018d 0x192400e40ed81a2) (w 0x42e34b801c8213 0x72088c6950039 0x1a1c00e4125877a 0x4ee1d9801c825b)) (q (w 0x720a0c3ad0039 0x13bc00e41438522 0x53e276801c829b 0x720a8c3c50039) (w 0xed400e41598786 0x5761db801c82b7 0x720b0c3c10039 0x1a2c00e4163877e)))))) (q (q (q (q (q (w 0x5f6346801c82f3 0x13c200ec6890039 0x19b41e341858cda 0x5560aa80128317) (w 0x4a0b3c1670025 0x5b4009415382a6 0x55e0ab801282db 0x4a0cbc4d90025)) (q (w 0x404009408d811a 0x3f607e80128203 0x4a07cc0f90025 0x71c00941998392) (w 0x6960e580128343 0x4a0b7c16f0025 0x3fc0094105820a 0x5ae0b5801281ff))) (q (q (w 0x4a045c08b0025 0x70c0094085810a 0x6c60e080128357 0x4a0b9c1730025) (w 0x57c083401382e2 0x57e0af84dc820f 0x39c6bf82011375 0xda44c940e78246)) (q (w 0x1466288b902e3 0x169450141b590c6 0x6dc4ac88b8836f 0x2b620dac1b5000a) (w 0x218c1aa834f0666 0xae40bb41b781be 0x169439b87930f6a 0x22f20ddc0051172)))) (q (q (q (w 0x122c2c784bb06be 0x1e5c49b81bb036e 0x22e42d284070e6e 0x5f20dac1b5000a) (w 0x6d20dbc01d03fe 0x3f43e0417182e2 0x76445e41b5820a 0x6d43e080d508a2)) (q (w 0xcb40b8823f0446 0x6d66168993007a 0x8ec3e080cf0045 0x377c0c54023807a) (w 0x28402082eb025a 0x1094141841908e6 0x101c3cb875b126e 0x6742b580670c26))) (q (q (w 0x95414f81e510c6 0x6d445c80231362 0x30b406f832d1326 0x8e0b8823f000a) (w 0x22f407884c90a29 0x15dc011888d000e 0x22f42d485e51062 0x15dc011888d000e)) (q (w 0x2232020c22903ea 0x2862bb8023000e 0x1dec2c9813f0719 0x10a420084eb0a7a) (w 0x13fc27a81a90256 0x1e0c3d98037193e 0x10e468482ed0eaa 0x28445e84c90ac6))))) (q (q (q (q (w 0x1040638577100e 0x22342f2883101e2 0x124c0be40418046 0x145c3e040a186c6) (w 0x124c06c8619036e 0x2ac08f835d0922 0x47e050815102b2 0x7b428980c307f9)) (q (w 0x4ae00e849f1986 0x4ac0a780cd0cc9 0x564055811f13a2 0xb1c09c80a102a2) (w 0x11a4003862507b2 0x22e4011888d08b6 0x56413740cd8082 0x11a422d817d003a))) (q (q (w 0x1f0208fc023111a 0x4e41ab833901b2 0x56444f80ab019a 0x124c4e8814d024a) (w 0x11a431283d9023e 0x10445c858f117a 0x30a066c023111a 0x7b4289889f0272)) (q (w 0x252c19a82490f82 0xd8c1b3820302f2 0x53424989d1019a 0x11a431283d9023e) (w 0x22342c788bd08b6 0x30e02088b90046 0x3c445e862d0289 0x1994246866a819b)))) (q (q (q (w 0x17440538cd10b26 0x30c066846907b2 0x223407880411172 0x47441840418046) (w 0x2232020c2570082 0x10443180231992 0xce01988bc8187 0x223406188310b1e)) (q (w 0xcbc6bf40c38046 0x22e4011888d0082 0xcbc41840cd8186 0x1c45e80cd1a12) (w 0x22e410f8023111a 0x320453f40cd8186 0x259c0c640d980ce 0x2b7a06cc0d90db6))) (q (q (w 0x132405988311afe 0x30c45c8023111a 0x22e208ec8bd0082 0x47423480c303b6) (w 0x2f4a061c023111a 0xb6078890f005a 0x8c44680910065 0x10443180cd0aca)) (q (w 0x39c41840338186 0x8c44680c30066 0xe3a011c04110c6 0xce13e80bb02ae) (w 0xfb2020c1970cd5 0xf408340918332 0xf61a6834f05ca 0x5f205dc13b02f1)))))))) (q (q (q (q (q (q (q (w 0x56c05540c38276 0x1e4c37b40cd82ba 0x31445640e79216 0x5542f640c58646) (w 0xeac166801b067a 0x94a083c0850116 0x21a08ec123010e 0x1284039411f8246)) (q (w 0x1ce08e80d1023e 0x1174229857904d5 0x12c2fe40838106 0x19943338d5f051e) (w 0x47e0698664823b 0x48e115821b0f4d 0x255c08182930699 0x1bc2508a55054a))) (q (q (w 0xe002832d0006 0x69405583af0191 0x19441a089ef0356 0x48c43686990202) (w 0x22e41a6834f01fa 0x12441eb41018006 0x18e45ff862506ca 0x43467f41038726)) (q (w 0x40a00ec699003a 0x164c2c1801d1a46 0x18fc65f86651152 0x5ac0b785fd07d2) (w 0xbf4080804b032e 0x48c0f281eb10da 0xd3c1a680fd1b42 0xc45c8699000a)))) (q (q (q (w 0x357c0af401d865a 0xea445c41018cce 0x184401e41038006 0x43634c80050cca) (w 0x1fc01e86110201 0x22e434c8005021a 0xf6081801d0006 0x19946af807f02bd)) (q (w 0x1fe34c80050cce 0x23dc2e8855b17bd 0x20ec00e807f08b6 0x1a6401e83d90206) (w 0x127a01ec0031172 0x190447b8185058e 0x1fc06a80cf08b6 0x264c0918333069e))) (q (q (w 0xf9c1f6886d0326 0x7401e82ef05fa 0xc45c80050d32 0xd3c6dc80fc803b) (w 0x7447485a90666 0x22e4068883b000a 0x48c4c9403d8006 0xc64066403d807a)) (q (w 0x18b4054819e80ff 0xf443680050b52 0x12067c01d11d2 0x188c2ad84c90bce) (w 0xf443680cf0216 0xc45c801d11d2 0x760d280aa8007 0x1e9a01ec13b0191))))) (q (q (q (q (w 0x16443640c98116 0x225c463881701a2 0x199202cc3c90006 0x124c4e340cf8c82) (w 0x28e31283d90146 0xdbc06ac91f1075 0xc44b80a310da 0x20ec0d784f68147)) (q (w 0x28c55b8783123e 0x30c33184e50976 0x10407a845b0176 0xc44b80cf0bfa) (w 0x13e4032883a8147 0x1f9448f872b0366 0x2adc38e86dd0f06 0x3d40158345163a))) (q (q (w 0x18e400188970646 0x16401040658996 0xc03280371076 0x22a402086230ab6) (w 0x33c2fe80a31466 0x1b7417940599a3a 0x199c08e84bb156e 0x9b42fe87d50c82)) (q (w 0x20ec1b78059051e 0x21b400188970042 0xbf44dd8b9a80cb 0x20ec1b780651602) (w 0x21b40018897123e 0x5e2051c0d100cb 0x305c55e40cf8282 0x22a401b83231706)))) (q (q (q (w 0xc44b82790172 0x1941ec80590b26 0xf9a02cc0a31076 0xcec01940658a4a) (w 0x2b404a84628067 0x2561e483930a72 0x35202cc69900b1 0x22e401f80d3001a)) (q (w 0x13c39f405980b2 0x554064404f9896 0xf92051c17300d2 0x42c01a40c984f6) (w 0x842080c8b901ab 0x4ba081c59303ea 0x44c41d410d8332 0x22e40018897021a))) (q (q (w 0x43602c88e90202 0xa7202ec27d00b9 0x2b42d6411d8332 0xe4c29c80df017e) (w 0x46c1c28363027a 0x1db4250818714da 0x1f4c3ec872b12ce 0x474454832313ae)) (q (w 0x225c01588170332 0x16447484c90006 0xa84041805c815b 0x4c0ab815509b6) (w 0xaea02ec08500d2 0x9d2034c3a7066a 0xe1c0b381690206 0x6940d580ab0336)))))) (q (q (q (q (q (w 0x1e403483e107c6 0x20ec3ea8037031e 0xc44b810d015a 0x23a408084c91172) (w 0xdc41d406980b2 0x21b4130805c8107 0x5840b1804f0156 0x23a446388170726)) (q (w 0x1a4001889700b2 0x22c2a884da809f 0x4e009838b08be 0xe2405582c9001d) (w 0x115c22983350532 0x54c0b684db0f4e 0x28c009815702aa 0x3441d8059009e))) (q (q (w 0x3e084803300d2 0x3c07f80f90f4d 0x3441d81090066 0x224454400f80d2) (w 0x1644748817001e 0x3e001889700d2 0x6c405581090531 0x3441d800f0342)) (q (w 0x205c044400f80d2 0x22a4001889700d2 0xfc02c88e9001e 0x1bc41d400f80d2) (w 0x21b4019c00d0027 0xc007889706d6 0x3774474400f80d2 0x42c1f4404f80b2)))) (q (q (q (w 0x49400080230332 0x343400a883b1152 0x21b402c88e90992 0x3c00188971602) (w 0x23a468480128003 0x4001889700b2 0x5601988b88003 0x23a400080a9009d)) (q (w 0xce007886d00b2 0x22e40688d091075 0x225c02c88e9007e 0x601980010006) (w 0x23a4007811510d9 0x374c009403380b2 0x4e01980010006 0x318400487830135))) (q (q (w 0x42c2d487d50992 0xc44b801301a2 0xcc007805911d2 0x22e406880828013) (w 0xcc004800f807e 0x1da000c0030002 0x443688b9102e 0xc44b805911d2)) (q (w 0x69c2754009918e 0x30e427f84f50ef2 0x2acc6d6878308ee 0x3d4319817505da) (w 0x231c40b81491152 0x225c2f380090216 0x23a400084cf0006 0x26436856f00b2))))) (q (q (q (q (w 0x6bc074836f190d 0xc44b80091076 0x1644748001099e 0x2a14680400990da) (w 0x13e40d9840304be 0x4424589b702ca 0xac463881701ea 0x259c316886d099e)) (q (w 0x1e843ec876d0fa6 0x35d43ee87890fb6 0x23a400188970012 0x54004c00100b2) (w 0x6bc04f89ca8023 0xc44b80d11076 0x1644748001099e 0x22009c0110012))) (q (q (w 0x16a4161401580de 0x5441d8db90276 0x23a400080110216 0x4a000c00900b2) (w 0xc0048001001e 0x45a001c5690003 0x27e2004c02306d6 0x160c13f400f851e)) (q (w 0x5e2008c6651abe 0x21c1b340138286 0x9a451c823d0726 0x1c8c48586b30e82) (w 0x15ac18280a501e6 0x410481470092 0xe4000817f0046 0x46628008802b)))) (q (q (q (w 0x8a004c039002a 0x260048015801a 0x34c004891f0049 0x199a004c0150012) (w 0x3a00ac66506fe 0x163c000400f84da 0x24037883e8067 0x26011800d0066)) (q (w 0x92027c45b023d 0x8c004800d012e 0xfa403f80908013 0x21c2006c1990222) (w 0x1afc47b4059817a 0x162006c009001a 0x1694004800d01a2 0x46fa87930fb2))) (q (q (w 0x1660688008801b 0x1e5c49b8a8f0019 0x3606e80011bea 0x95c35f810b1275) (w 0xf2006c009001a 0x16400b405d8222 0x42c1d8400d801a 0x3600682570012)) (q (w 0x14ba02cc0b90011 0x5f41f483e7032a 0x1a60848141019e 0x242409c80f1107d) (w 0x1e4c3ec806900f2 0x37408585a51bea 0x4006800900b2 0x116c00880ba80b3))))))) (q (q (q (q (q (q (w 0x1432008c0090216 0x1b9403c862b0282 0x1f6400888711212 0x1642d28df50f26) (w 0x16600080dd0012 0x2424037c06900f1 0x1e203bc10b107e 0xdbc0bd82bd0f8e)) (q (w 0x1e4c38687d900ee 0x442d28df50f32 0x2400080dd00b2 0x4142214059801a) (w 0x694066407781fa 0x16402e800880ff 0xf9c03f83ec80bb 0x3340d583e880ff))) (q (q (w 0x42c03f83190b8a 0x6b4666407f802e 0x42c03f80710c46 0x1c412b83b080e3) (w 0x24006805900ba 0x36004810b0002 0x34004810b07b1 0x25ba02cc0110072)) (q (w 0x172409d80bb0c22 0x99448887b50bde 0xc03c82fd0b4a 0x374004810b00d2) (w 0x1f202ec0590002 0x16c030828b0afa 0xab415482b7057a 0x1c54359891300f6)))) (q (q (q (w 0xfbc073871d0e46 0x1694107883f06de 0x15ac271856b05fa 0x4402e85a505fa) (w 0x400680dd00b2 0x36004810b00de 0x169426580f5164d 0x1640068001041e)) (q (w 0x6ac00e400d81ba 0x42c01e800c8023 0x354004400d8012 0x12b40db4059801a) (w 0x4c032405b82be 0x4e09d812f0186 0x9b4147805b0ccd 0x24088845b009e))) (q (q (w 0x116c0888013001a 0x4e02c800d0012 0x2bb43928937151d 0x3444388209009f) (w 0x3d4085814900f2 0x42c311405b9136 0x16c004883f199a 0x2400080590026)) (q (w 0xcc0068005001a 0xfb40d285388013 0x1c438400d87ce 0x13a46118542800f) (w 0x4e20d86cf0e96 0x4a02cc20f01ad 0x1ed421080db0472 0x17343ad89370f12))))) (q (q (q (q (w 0x177c3cb87930baa 0x1694467840701c2 0x241dd8003041e 0xbbc00640138002) (w 0x3843c987b50bea 0x37400180010b4a 0x2401f80230d32 0x3844e48a8e801b)) (q (w 0x4c06e8001001a 0x164000400d81ba 0x37400680090c5a 0x16945018008801b) (w 0xccc06540138002 0x26c40998355069e 0x1a64250883f19a2 0x400983d90892))) (q (q (w 0x3400b803f0046 0x2006c0330012 0x1b2006c00d198a 0x82009c009007e) (w 0x8c00988710d32 0x1660068009007e 0x16432880130071 0xe612c85be8027)) (q (w 0x243c4d985ff1aad 0x1fb43f280598e4e 0x2df4214405b81e2 0x1a6401a405d826a) (w 0x2adc3f24061801a 0x9403c80371796 0x3d426580dd04f2 0xe4c00280dd00c2)))) (q (q (q (w 0x8c00686990586 0x72030c009007e 0x155c63a80c90322 0x19603c8281003b) (w 0x17603181b900b9 0x16c5458a6d0071 0xac00480010646 0x168c2ca805d00ca)) (q (w 0x15740118407014e 0x233c40f85d10002 0x20fc0788009006e 0x3344006800501ba) (w 0x4c0008061107e 0x1d5201cc009007e 0x166078875d00b2 0x10a402b824d0509))) (q (q (w 0xdc001840700b2 0x207c467883f018a 0x37401c8219044e 0x34000827b000a) (w 0x4c004803f0046 0x3c02089f88007 0x334417380150c82 0xc43888290d32)) (q (w 0xfc011800d0002 0x41a001c0130012 0x21429c400f8ff2 0x3e046800e8027) (w 0xc9c32f85cd1689 0xac4b38947064a 0x149c3c987b50f1e 0x56000856b0012)))))) (q (q (q (q (q (w 0x2e746088c130b7d 0x25201cca6d1516 0x1f945e28a6d1516 0xf9421983930f06) (w 0xc00080730426 0x207c00280dd0056 0x66414e8079119e 0xd434c8033107e)) (q (w 0x34004803f0046 0x1284186878e8083 0x1406e82090232 0x1e431c80010006) (w 0xcc41f8199053a 0xfc01180350d32 0x1060208009001a 0x1f9405b81f3026d))) (q (q (w 0x30445e987730dba 0x8240158637097a 0x1a6440f80010ad6 0x2401f8023006a) (w 0x374020836f01e2 0xcc001800d000a 0x2a2202bc079066a 0x2c6c39284b514ca)) (q (w 0xdbc268880d068e 0x1e6430489ce80b3 0x18d42ca8c13002a 0x43c02b80590a0a) (w 0x1e40938c75047a 0x1a64467881f0412 0x2401f8023006a 0x103c206836f01e2)))) (q (q (q (w 0x3400280dd1a2e 0x10401980030ad6 0x244c01c40158002 0x1c8c4b38a65126e) (w 0xc8c1a3871d0e4a 0xdbc68b840d002a 0x207c467804101e2 0xfc01180350d32)) (q (w 0x1406e82090056 0x42b58009001a 0x52a00ac0330006 0x13c03c403981da) (w 0xfc011883f0072 0xcc00182090012 0x37400a80f50002 0x9201cc00d000a))) (q (q (w 0x3401c86990042 0x86004803f0046 0xac5368b1d08dd 0x43c642809306de) (w 0x1e0c3f28b9d0a3a 0x841b78bd30dba 0x8c00a84cb01ea 0x3741048009007e)) (q (w 0xcc001800d000a 0xabc13a40018002 0x261d3801c8007 0x3629c808504ed) (w 0x200ac51b0001 0x8b4000401d818e 0x962bb80008043 0x2019c53d0001))))) (q (q (q (q (w 0x8dc000403984e6 0x1061438000807f 0x2027c2d30001 0x26bc0004057951a) (w 0x16e16e800080b3 0x2030c43d0001 0xe0c00040638102 0x1a610f800080cb)) (q (w 0x2036c3510001 0x14c000406f8312 0x1c6303800080a7 0x2039c66f0001) (w 0xa4000407b8166 0x2e00580008053 0x203ec1290001 0xafc000407f842e))) (q (q (w 0x7e00f80008103 0x200ac0150181 0x8a4000408383b6 0x21e11a8000810b) (w 0x2044c0990001 0x80468d4001808e 0x600080dc808f 0x236002808b8046)) (q (w 0x892048c23d0971 0x10462940938ade 0x16a44bb40398072 0xfc1aa4041813a) (w 0xcd41d3806a812f 0x2662b785e680d7 0x26e19980fd069d 0x2422051c3fb0a41)))) (q (q (q (w 0x108403c87551252 0x10042c9841900d6 0x194036808900b6 0x20a42b7806900a6) (w 0x1f643b68ceb01e2 0x1b420085930ca6 0x18b4264801d00ca 0x16e03486230216)) (q (w 0xa6c63a84950a41 0x189c3118053074e 0x354404a408980d2 0x1e245368203030e) (w 0x1fbc3e1872b12ce 0x378401387d30fba 0x7d400f808713ae 0xac264862d00b6))) (q (q (w 0x22403c83230216 0x11ba013c0690c46 0x243c0f9813116ea 0x1d5417a89670d72) (w 0x10a469687530eba 0x1b4200859300ba 0x15bc078802b00ca 0x244490405b80ce)) (q (w 0x21c1a3801b0e46 0x19c02d81f5003e 0x1c01b80f10ade 0xc8c0138639107e) (w 0x7406e808900f2 0x22c03486230216 0x44c04c8828803f 0x10ec03040278992))))))))) (q (q (q (q (q (q (w 0x24c20c85930a42 0xdc10082fd0086 0x7c013883f000e 0x42c00e80dd00a6) (w 0x22c03486230c4e 0x7e03486270942 0x26c01f80770145 0x14c4c98c2d00b2)) (q (w 0x9e03486230c4e 0x5c00281150091 0x128400f8027003a 0x33aa00fc0690c4e) (w 0x7d43b680650802 0x132c6ba81650fb2 0x20fc0188006804f 0x37400f80f5004e))) (q (q (w 0x1a4311810b003a 0x1e03486270942 0x36e400c8041002d 0x132c002862d0b52) (w 0xbf42b7804e803b 0x10040328021002e 0x1e0c3c3890f0916 0x20fc07581af09fe)) (q (w 0x1400f84cb003a 0x1a400386230216 0x1e03486270942 0x29dc02485a90d01) (w 0x7c0038023011a 0x76038800780d2 0xa400e80fb0045 0x20e428e4007800e)))) (q (q (q (w 0x27c0c786dd00f2 0x17ca00ec0e9099e 0x7e00385d105fa 0x13f2013c5a91969) (w 0x174c2df8a6f0302 0x23c2d585990602 0x96455e804d0be6 0x1f94003861b0ba2)) (q (w 0x158c3aa87830f66 0x4242864029800e 0x2d2018c0070276 0x226a01fc367066e) (w 0x197a020c871008e 0x249c4b380e304b2 0x2af2021c0070ba2 0x31a42d387db0f42))) (q (q (w 0x20a026c0070c5a 0x1ecc680404f8d32 0x1c2e88cfb005a 0x3240098168805b) (w 0x1bc03180110546 0x2413d8085015e 0x44c06e4009804a 0x2cd401c80028027)) (q (w 0xe9c035800f05c2 0x1c0278127066a 0x320c61c83468007 0xc1c36e846b120a) (w 0x14245b28a7f058a 0x27bc00a81a30022 0x3c401584bb097a 0x127a007c0070646))))) (q (q (q (q (w 0xaec15786170242 0x46003805107ca 0x441d783df0019 0x68c272802d0af6) (w 0x3640078c87132e 0xac2e880f10c72 0x122a006c0070b26 0x131c22580e51946)) (q (w 0x19c0788563001a 0x1264008400d800e 0x1ef41c984e50d72 0x3455e81cf1982) (w 0x21c400180790c72 0x174401580350012 0x233c40f80370ac6 0x374027801301e2))) (q (q (w 0xe06e803b000e 0x102407b80b1005d 0x10c61c81bf00be 0x1e245a68d75131e) (w 0x1ecc3dd890f1252 0x134468086f10f62 0x13a42738cfb0a86 0x644cb85971052)) (q (w 0x18b402684c90b22 0xc41987ef107e 0x37401583c9009e 0xe00385630ba2) (w 0x1c2e8862d004d 0x1cc02389f88013 0x12c55e87bd0e1a 0x199c03e8d5f0b26)))) (q (q (q (w 0x37400586990cca 0x1e2006c007006e 0x7a007c0dd1886 0x10443887070f6a) (w 0xa4482800f008a 0x158c004800d119e 0x37401d8007006e 0xc00480550006)) (q (w 0xe03d80070ac6 0x60c468400981aa 0x263c0778b4d03f6 0x13246f08bc7011e) (w 0x1f643b686331052 0x1e8411c87dd0f12 0x16a42b180750fb6 0x1f6c3d0809d000e))) (q (q (w 0x247c018807900ea 0x24001810b00ae 0x12c4fc400d81ba 0x2c333807d1abe) (w 0xc085805710e2 0x80417e8518801f 0xc403c832300aa 0xc085805701ba)) (q (w 0x247c006800f0012 0x20a2004c0030216 0xdbc00e400d888e 0x37448f80f5001a) (w 0xc08580570012 0x27740d3824a801f 0x1ecc0d9898f09ea 0x1fbc0ba82ed0f06)))))) (q (q (q (w 0x247c07a800d001e 0x133c001810b00ae 0x3600380dd0012 0x2ec0508493007d) (w 0x189409d80570186 0x3e00380030216 0x3c0058ccd107d 0x188c0068009123e)) (q (w 0x25a001c0030216 0x16404d801b0266 0x2042d485908013 0x2e0038003065a) (w 0xca004c0090005 0x10043d0802105e2 0xbf42458787002e 0x132c5ef80eb0742))) (q (q (w 0xa44878009199a 0x20fc46785d10ac6 0xc19680810d32 0x22006c0070016) (w 0x188c03f883f199a 0x1ec001800b001a 0xc085803c8013 0x2601180038012)) (q (w 0x5da000c0050002 0x16a405e87db0f42 0x1c004800105fe 0x1607d80088003) (w 0xc00280010091 0xf6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h42 h48 h56 h58 h64 h91 h92 h94 h100 h106 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u48 (R u42 (R u36 Z2234 36) 42) 48)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,Z875,Z1712,(R u57 Z2924 57)⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R Z1018 u92 92),(R u42 Z2135 42),Z3241⟩,⟨Z478,(R u56 Z1198 56),Z2488,Z3505⟩,⟨(R u7 Z713 7),Z1487,Z2722,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R (R (R u36 Z1839 36) u40 40) u44 44),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z327 71),Z4051,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R u124 (R u107 Z2259 107) 124),Z3319⟩,⟨(R u107 (R u91 Z538 91) 107),Z1235,Z2551,Z3566⟩,⟨(R u71 Z751 71),Z1569,(R u56 Z2764 56),Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u27 27),(R u101 Z1898 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1127 u94 94),(R u48 Z2333 48),Z3375⟩,⟨(R Z597 u92 92),Z1302,Z2613,Z3616⟩,⟨Z785,Z1595,Z2798,Z3835⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,Z982,(R u101 Z1941 101),Z3198⟩,⟨⟨Z443,Z4129,Z443,Z443⟩,(R u71 Z1167 71),(R Z2379 u112 112),Z3436⟩,⟨(R Z675 u30 30),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2651,Z3663⟩,⟨(R u1 Z825 1),Z1642,(R Z2855 u120 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,(R u42 (R u36 Z1727 36) 42),(R u57 Z2928 57)⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,Z1023,(R (R u42 Z2142 42) u58 58),(R Z3258 u123 123)⟩,⟨(R Z489 u106 106),(R u56 Z1202 56),(R u57 Z2499 57),Z3512⟩,⟨(R u7 Z722 7),(R Z1495 u94 94),(R u101 Z2738 101),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,(R (R (R u36 Z1844 36) u40 40) u44 44),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u71 Z332 71),Z4059,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1098 u30 30),(R u37 Z2291 37),Z3325⟩,⟨Z560,(R u57 Z1253 57),(R Z2565 u58 58),Z3582⟩,⟨(R u48 Z765 48),Z1581,(R u56 Z2768 56),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 Z948 91),Z1905,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z395 1),Z4092,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1135 7),(R u48 (R u42 Z2341 42) 48),Z3385⟩,⟨Z605,(R (R Z1313 u30 30) u58 58),Z2620,Z3620⟩,⟨Z796,Z1606,Z2806,Z3854⟩⟩,⟨⟨⟨Z178,Z3988,Z178,Z178⟩,Z992,(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z452,Z4156,Z452,Z452⟩,(R u71 Z1174 71),(R u48 Z2392 48),Z3447⟩,⟨Z682,(R (R u91 Z1393 91) u123 123),(R u56 (R u36 Z2659 36) 56),Z3707⟩,⟨(R u65 Z845 65),(R (R Z1655 u92 92) u94 94),(R u56 Z2866 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,Z1757,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z314 7),Z4021,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1041,(R u107 Z2200 107),(R Z3263 u123 123)⟩,⟨Z494,Z1213,(R u121 Z2523 121),Z3521⟩,⟨(R u71 Z736 71),Z1499,Z2748,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,(R u37 Z1880 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z336 7),Z4065,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1105,(R u101 Z2310 101),Z3333⟩,⟨(R Z570 u44 44),(R u121 Z1270 121),Z2577,Z3596⟩,⟨Z772,(R u91 Z1585 91),Z2772,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z958 91),(R u37 Z1915 37),Z3158⟩,⟨⟨(R u65 Z418 65),Z4100,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R u42 Z2346 42),Z3408⟩,⟨(R Z625 u5 5),(R (R Z1338 u92 92) u122 122),(R Z2641 u123 123),Z3651⟩,⟨(R Z807 u112 112),Z1623,(R u56 Z2811 56),Z3868⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3997,(R Z189 u100 100),(R Z189 u100 100)⟩,Z996,(R u101 (R u71 Z2000 71) 101),Z3228⟩,⟨⟨(R u42 Z456 42),Z4167,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u56 Z1186 56),(R Z2432 u112 112),Z3470⟩,⟨(R Z699 u94 94),Z1411,(R u124 Z2675 124),Z3713⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R (R u107 Z2219 107) u123 123),(R u124 Z3303 124)⟩,⟨(R u91 Z525 91),Z1225,Z2537,Z3534⟩,⟨(R u71 Z745 71),Z1557,(R u56 Z2757 56),Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,Z911,(R u101 Z1891 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z361 71),Z4073,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1123 u94 94),Z2325,Z3339⟩,⟨Z577,(R u121 (R u91 Z1277 91) 121),(R Z2591 u122 122),Z3611⟩,⟨(R u48 Z776 48),(R u91 Z1590 91),Z2786,Z3830⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,Z971,(R u101 Z1937 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z428 65),Z4121,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1158 71),Z2375,Z3430⟩,⟨Z644,(R u91 Z1379 91),(R Z2646 u123 123),Z3656⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),Z2824,Z3876⟩⟩,⟨⟨⟨Z264,Z4002,Z264,Z264⟩,Z1003,(R u121 (R u107 Z2102 107) 121),(R Z3233 u64 64)⟩,⟨Z467,Z1193,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3491⟩,⟨(R Z704 u94 94),(R Z1470 u30 30),(R (R Z2696 u100 100) u120 120),Z3753⟩,⟨Z868,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,Z876,(R u42 (R u36 Z1723 36) 42),(R u57 Z2925 57)⟩,⟨⟨Z285,Z4011,Z285,Z285⟩,(R Z1020 u92 92),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3246⟩,⟨Z480,Z1199,(R u57 Z2490 57),Z3508⟩,⟨(R u7 Z714 7),Z1490,(R u101 Z2729 101),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,(R (R (R u36 Z1840 36) u40 40) u44 44),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z328 71),Z4052,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1075 u69 69),Z2276,Z3321⟩,⟨Z546,(R u57 Z1242 57),Z2560,Z3568⟩,⟨Z758,(R Z1574 u27 27),(R u56 Z2765 56),Z3791⟩⟩,⟨⟨⟨Z87,Z3960,Z87,Z87⟩,(R Z943 u27 27),(R u101 Z1899 101),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z370 71),Z4083,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),(R u42 Z2335 42),Z3380⟩,⟨(R Z598 u92 92),(R (R Z1310 u30 30) u58 58),Z2615,Z3617⟩,⟨Z787,(R u91 Z1597 91),Z2799,Z3839⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3984,(R u36 Z159 36),(R u36 Z159 36)⟩,Z984,Z1957,(R Z3205 u122 122)⟩,⟨⟨(R u42 Z444 42),Z4130,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1169 71),(R (R Z2381 u106 106) u112 112),Z3437⟩,⟨(R Z678 u30 30),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u56 (R u36 Z2653 36) 56),Z3665⟩,⟨Z833,Z1652,(R Z2856 u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,(R u36 Z1728 36),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z290,Z4018,Z290,Z290⟩,Z1025,(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z3259 u123 123)⟩,⟨(R Z490 u106 106),Z1203,(R u57 Z2503 57),Z3514⟩,⟨(R u7 Z723 7),(R Z1496 u94 94),(R u101 Z2740 101),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R u37 Z1873 37),Z3105⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4060,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1101 u30 30),Z2299,Z3327⟩,⟨Z563,(R u57 Z1254 57),(R Z2567 u58 58),Z3589⟩,⟨(R u48 Z768 48),Z1582,(R u56 Z2769 56),Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R u37 Z1911 37),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z398 1),Z4093,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R u48 (R u42 Z2342 42) 48),Z3386⟩,⟨Z609,(R (R Z1314 u30 30) u58 58),Z2627,Z3644⟩,⟨Z798,Z1611,(R u56 Z2807 56),Z3855⟩⟩,⟨⟨⟨Z179,Z3989,Z179,Z179⟩,Z993,(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u42 Z453 42),Z4157,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1175 71),(R Z2408 u43 43),Z3452⟩,⟨Z685,Z1405,(R u56 Z2660 56),Z3708⟩,⟨(R u65 Z847 65),(R Z1657 u92 92),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z885,(R (R Z1759 u100 100) u106 106),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z315 7),Z4023,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1044 u5 5),(R u107 Z2203 107),(R u124 Z3291 124)⟩,⟨(R (R Z519 u27 27) u43 43),Z1219,(R u121 Z2525 121),Z3528⟩,⟨(R u71 Z739 71),Z1553,Z2753,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u101 Z2311 101),Z3335⟩,⟨(R Z571 u44 44),(R u121 Z1271 121),Z2580,Z3608⟩,⟨(R u48 Z773 48),(R u91 Z1586 91),Z2773,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z961 91),(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4101,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1146 7),(R u42 Z2348 42),Z3424⟩,⟨Z628,(R (R Z1339 u94 94) u122 122),(R Z2642 u123 123),Z3652⟩,⟨(R Z808 u112 112),(R Z1627 u30 30),(R u56 Z2813 56),Z3873⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3998,(R Z190 u100 100),(R Z190 u100 100)⟩,Z999,Z2064,Z3229⟩,⟨Z457,Z1187,(R u48 Z2439 48),Z3472⟩,⟨(R Z701 u94 94),(R (R Z1416 u27 27) u60 60),Z2677,Z3715⟩,⟨Z859,(R u37 (R u1 Z1672 1) 37),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,(R Z1791 u43 43),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z320 71),Z4032,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R (R u107 Z2220 107) u123 123),(R (R Z3314 u112 112) u120 120)⟩,⟨(R u107 (R u91 Z529 91) 107),(R Z1231 u120 120),Z2541,Z3545⟩,⟨(R u71 Z746 71),Z1562,Z2758,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z913,(R u101 Z1892 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),Z2329,Z3341⟩,⟨(R Z593 u92 92),(R u121 Z1279 121),(R Z2592 u122 122),Z3613⟩,⟨(R u48 Z777 48),(R u91 Z1591 91),Z2788,Z3831⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z973,(R u101 Z1938 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4122,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1161 71),(R (R Z2376 u106 106) u112 112),Z3432⟩,⟨(R Z647 u69 69),(R u91 Z1381 91),Z2647,Z3658⟩,⟨(R u1 Z814 1),(R Z1631 u64 64),Z2843,Z3877⟩⟩,⟨⟨⟨Z267,Z4003,Z267,Z267⟩,Z1012,(R u121 (R u107 Z2106 107) 121),(R Z3234 u64 64)⟩,⟨Z469,Z1194,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3495⟩,⟨Z705,(R Z1471 u30 30),Z2700,Z3754⟩,⟨Z869,(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z877,(R u36 Z1724 36),(R u57 Z2926 57)⟩,⟨⟨Z287,Z4012,Z287,Z287⟩,(R Z1021 u92 92),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3247⟩,⟨Z483,(R u56 Z1200 56),(R u57 Z2493 57),Z3509⟩,⟨(R u7 Z719 7),Z1493,(R u101 Z2732 101),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,(R (R u36 Z1842 36) u44 44),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R u37 Z2278 37),Z3322⟩,⟨Z557,(R u57 Z1244 57),(R Z2562 u58 58),Z3569⟩,⟨Z761,(R Z1579 u27 27),(R u56 Z2766 56),Z3801⟩⟩,⟨⟨⟨Z88,Z3961,Z88,Z88⟩,(R u91 Z945 91),(R u101 Z1901 101),(R u121 Z3142 121)⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,Z1129,Z2339,Z3382⟩,⟨Z599,(R (R Z1311 u30 30) u58 58),Z2616,Z3618⟩,⟨Z790,(R u91 Z1598 91),(R Z2800 u120 120),Z3852⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3985,(R u36 Z160 36),(R u36 Z160 36)⟩,Z987,Z1958,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z446,Z4131,Z446,Z446⟩,(R u71 Z1171 71),Z2382,Z3439⟩,⟨Z679,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u56 Z2654 56),Z3666⟩,⟨(R u65 Z840 65),(R (R Z1653 u92 92) u94 94),(R Z2857 u120 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,(R u42 Z1729 42),(R u121 Z2939 121)⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,Z1028,(R u107 Z2197 107),(R Z3260 u123 123)⟩,⟨(R Z492 u106 106),Z1209,(R u121 Z2516 121),Z3515⟩,⟨(R u7 Z725 7),(R Z1497 u94 94),(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,(R u37 Z1874 37),(R u57 Z3106 57)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R Z1102 u30 30),(R u101 Z2304 101),Z3328⟩,⟨(R Z568 u44 44),(R u121 (R u91 Z1265 91) 121),Z2568,Z3594⟩,⟨Z770,Z1583,Z2770,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z952 91),(R u37 Z1912 37),(R u121 Z3150 121)⟩,⟨⟨Z410,Z4094,Z410,Z410⟩,(R u7 Z1139 7),(R u48 Z2343 48),Z3388⟩,⟨Z615,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2630,Z3645⟩,⟨Z801,Z1612,(R u56 Z2808 56),Z3861⟩⟩,⟨⟨⟨Z181,Z3993,Z181,Z181⟩,Z994,(R u101 (R u71 Z1997 71) 101),Z3211⟩,⟨⟨Z454,Z4160,Z454,Z454⟩,Z1177,(R u107 Z2420 107),Z3458⟩,⟨Z687,Z1406,(R u36 Z2663 36),Z3710⟩,⟨(R u65 Z849 65),(R (R Z1658 u92 92) u94 94),(R (R u56 Z2881 56) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,(R (R Z1760 u100 100) u106 106),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z316 7),Z4024,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),(R u107 Z2205 107),Z3294⟩,⟨(R u91 Z522 91),Z1220,(R u121 Z2529 121),Z3530⟩,⟨(R u71 Z740 71),Z1555,(R u56 Z2754 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R u101 Z1889 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R u101 Z2316 101),Z3336⟩,⟨(R Z572 u44 44),(R u121 (R u91 Z1274 91) 121),(R Z2588 u122 122),Z3609⟩,⟨(R u48 Z774 48),Z1588,Z2778,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u101 Z1934 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1148 7),Z2349,Z3425⟩,⟨Z631,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2644 u123 123),Z3653⟩,⟨(R Z809 u112 112),(R (R Z1628 u30 30) u64 64),(R u56 Z2815 56),Z3874⟩⟩,⟨⟨⟨Z247,Z3999,Z247,Z247⟩,Z1000,(R u57 (R u42 Z2070 42) 57),Z3231⟩,⟨(R u42 Z459 42),(R u56 Z1189 56),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3477⟩,⟨(R Z702 u94 94),Z1447,(R u124 Z2682 124),Z3733⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z894,(R Z1814 u100 100),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨(R u71 Z321 71),Z4033,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,(R (R u107 Z2221 107) u123 123),Z3317⟩,⟨(R u91 Z531 91),(R Z1232 u120 120),Z2547,Z3563⟩,⟨(R u71 Z748 71),Z1563,Z2760,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u101 Z1895 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R u48 (R u42 Z2330 42) 48),Z3372⟩,⟨(R Z595 u92 92),(R u121 Z1280 121),(R Z2593 u122 122),Z3614⟩,⟨(R u48 Z778 48),(R u91 Z1592 91),Z2796,Z3832⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3980,(R u36 Z156 36),(R u36 Z156 36)⟩,Z977,(R u101 Z1939 101),Z3186⟩,⟨⟨Z436,Z4123,Z436,Z436⟩,(R u71 Z1163 71),(R (R Z2377 u106 106) u112 112),Z3433⟩,⟨(R Z651 u69 69),(R u91 Z1384 91),(R u56 Z2648 56),Z3660⟩,⟨(R u1 Z817 1),(R (R Z1632 u30 30) u64 64),Z2850,Z3878⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4004,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1015,(R u42 Z2124 42),(R Z3235 u64 64)⟩,⟨Z472,(R u56 Z1195 56),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3500⟩,⟨(R u7 Z707 7),(R Z1472 u30 30),(R u37 Z2703 37),Z3756⟩,⟨Z871,(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,(R u42 (R u36 Z1726 36) 42),(R u57 Z2927 57)⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,(R Z1022 u92 92),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3252⟩,⟨(R Z488 u106 106),(R u56 Z1201 56),(R u57 Z2497 57),Z3510⟩,⟨(R u7 Z720 7),(R Z1494 u94 94),(R u101 Z2736 101),Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3939,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1097 u30 30),(R u37 Z2285 37),Z3324⟩,⟨Z558,(R u57 Z1245 57),(R Z2563 u58 58),Z3570⟩,⟨(R u48 Z762 48),(R u91 Z1580 91),(R u56 Z2767 56),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3962,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z392 1),Z4091,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),(R u48 (R u42 Z2340 42) 48),Z3384⟩,⟨Z602,(R Z1312 u58 58),Z2619,Z3619⟩,⟨Z795,Z1603,(R Z2802 u120 120),Z3853⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3986,(R u36 Z161 36),(R u36 Z161 36)⟩,Z991,(R u37 (R u7 Z1971 7) 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u42 Z450 42),Z4153,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u71 Z1172 71),(R u48 Z2385 48),Z3443⟩,⟨Z680,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u36 Z2657 36),Z3670⟩,⟨(R u65 Z843 65),(R (R Z1654 u92 92) u94 94),(R u56 Z2863 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z882,(R u42 Z1732 42),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z306 7),Z4020,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u107 Z2198 107),(R Z3262 u123 123)⟩,⟨Z493,Z1210,(R u121 Z2519 121),Z3519⟩,⟨(R u71 Z733 71),(R Z1498 u94 94),(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨Z61,Z3944,Z61,Z61⟩,Z906,(R u37 Z1879 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1103,(R u101 Z2307 101),Z3331⟩,⟨(R Z569 u44 44),(R u121 Z1268 121),Z2571,Z3595⟩,⟨(R u48 Z771 48),(R u91 Z1584 91),Z2771,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,(R u37 Z1913 37),Z3155⟩,⟨⟨(R u65 Z415 65),Z4099,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1143 7),(R u48 Z2345 48),Z3390⟩,⟨(R Z621 u5 5),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2636,Z3647⟩,⟨(R Z806 u112 112),Z1614,(R u56 Z2810 56),Z3866⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,Z995,(R u101 (R u71 Z1999 71) 101),Z3227⟩,⟨⟨(R u42 Z455 42),Z4161,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1182,(R u107 Z2427 107),Z3469⟩,⟨Z691,Z1408,(R u56 (R u36 Z2666 36) 56),Z3712⟩,⟨(R u65 Z854 65),Z1659,(R u56 (R Z2882 u40 40) 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z890,(R (R Z1762 u100 100) u106 106),(R u121 Z2944 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R (R u107 Z2217 107) u123 123),(R u124 Z3297 124)⟩,⟨(R u107 Z523 107),Z1222,(R u121 Z2532 121),Z3531⟩,⟨(R u71 Z742 71),Z1556,(R u56 Z2755 56),Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,(R u101 Z1890 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1115,(R u101 Z2317 101),Z3337⟩,⟨Z576,(R u121 (R u91 Z1276 91) 121),(R Z2589 u122 122),Z3610⟩,⟨Z775,Z1589,Z2784,Z3829⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z970,(R u101 Z1936 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z2365,Z3427⟩,⟨Z635,(R u91 Z1378 91),(R Z2645 u123 123),Z3654⟩,⟨(R Z810 u112 112),(R (R Z1629 u30 30) u64 64),Z2817,Z3875⟩⟩,⟨⟨⟨Z261,Z4001,Z261,Z261⟩,Z1002,(R u57 (R u42 Z2074 42) 57),(R Z3232 u64 64)⟩,⟨(R u42 Z460 42),(R u56 Z1191 56),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3488⟩,⟨(R Z703 u94 94),(R Z1469 u30 30),(R u124 Z2688 124),Z3752⟩,⟨Z866,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,(R u36 Z1822 36),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z322 71),Z4050,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,(R (R u107 Z2222 107) u123 123),Z3318⟩,⟨(R u107 (R u91 Z535 91) 107),(R Z1233 u120 120),Z2548,Z3564⟩,⟨(R u71 Z749 71),Z1568,Z2762,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3958,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u101 Z1896 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z366 71),Z4078,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R u48 Z2332 48),Z3373⟩,⟨(R Z596 u92 92),Z1288,Z2594,Z3615⟩,⟨Z779,Z1594,Z2797,Z3833⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3981,(R u36 Z157 36),(R u36 Z157 36)⟩,Z981,(R u101 Z1940 101),Z3187⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,(R u71 Z1165 71),(R (R Z2378 u106 106) u112 112),Z3434⟩,⟨Z652,(R (R u91 Z1388 91) u92 92),(R u36 Z2650 36),Z3661⟩,⟨(R u1 Z821 1),Z1641,(R Z2853 u120 120),Z3879⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1017 u92 92),(R u42 Z2126 42),(R Z3236 u64 64)⟩,⟨Z477,(R u56 Z1197 56),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3501⟩,⟨(R u7 Z710 7),Z1473,(R u37 Z2710 37),Z3757⟩,⟨Z873,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
