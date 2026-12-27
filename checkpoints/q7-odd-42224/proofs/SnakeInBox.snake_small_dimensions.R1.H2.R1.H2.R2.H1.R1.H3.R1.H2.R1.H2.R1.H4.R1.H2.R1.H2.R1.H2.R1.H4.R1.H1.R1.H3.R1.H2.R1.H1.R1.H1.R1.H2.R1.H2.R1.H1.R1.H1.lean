import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 4362584112) (lf 3244303) (lf 17314234372)) (node (lf 10404368998033204142098) (lf 120960574849172) (lf 2080894) (lf 10404368998033204142098)) (node (lf 1384489) (lf 1144037465621479582) (lf 1384489) (lf 1384489)) (node (lf 30239925518358) (lf 62129655382064) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 112711552966797) (lf 5704851525) (lf 3195211) (lf 112711552966797)) (node (lf 6936696433977169445004) (lf 696393) (lf 138551887888456) (lf 6936696433977169445004)) (node (lf 3288719403) (lf 884804) (lf 3288719403) (lf 3288719403)) (node (lf 104466222637210) (lf 8523833451) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 14026940553) (lf 1044949476249747652) (lf 85772107743256) (lf 14026940553)) (node (lf 35736342749209) (lf 68725987057749) (lf 35736342749209) (lf 35736342749209)) (node (lf 26941055115281) (lf 8389501035) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738356244535) (lf 69827176415294) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 100615985504407) (lf 15906611405) (lf 102265856147496) (lf 100615985504407)) (node (lf 106113677893785) (lf 139103053717709) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751766697) (lf 131957301805228) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115691405471) (lf 141304224686273) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 4630814725) (lf 106115691421881) (lf 3211543) (lf 4630814725)) (node (lf 120409073901723) (lf 1761367) (lf 117659958689846) (lf 120409073901723)) (node (lf 26391030824968) (lf 6510338081) (lf 26391030824968) (lf 26391030824968)) (node (lf 104465954168982) (lf 132507057856721) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1302673) (lf 117111747322053) (lf 3244369) (lf 1302673)) (node (lf 2214846487) (lf 598041) (lf 139652204838996) (lf 2214846487)) (node (lf 4228243495) (lf 901190) (lf 4228243495) (lf 4228243495)) (node (lf 106115557187741) (lf 8389607532) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252833928) (lf 181426532859980) (lf 109961363914776) (lf 7674638256168252833928)) (node (lf 53328528777233) (lf 68725718556701) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737416572945) (lf 7584194605) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356211759) (lf 140754603065566) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1253401) (lf 62128917192721) (lf 138549740404776) (lf 1253401)) (node (lf 123708011454621) (lf 69825498701915) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607917) (lf 8523751535) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200686117047) (lf 1157564759124213952) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 40134926082057) (lf 106115557171361) (lf 3277089) (lf 40134926082057)) (node (lf 1286173) (lf 14899929238) (lf 117660629778496) (lf 1286173)) (node (lf 127555698237576) (lf 123710025212065) (lf 127555698237576) (lf 127555698237576)) (node (lf 106115288719513) (lf 9445818464106941382832) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 3288473613) (lf 179226167279687) (lf 3318163) (lf 3288473613)) (node (lf 6375596059) (lf 6241869851) (lf 138554572243056) (lf 6375596059)) (node (lf 16040583343) (lf 16108036296) (lf 16040583343) (lf 16040583343)) (node (lf 139100906021021) (lf 140754468831420) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10470228117) (lf 6241787981) (lf 131951596797976) (lf 10470228117)) (node (lf 87046200935750735069642768) (lf 139103322218715) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 91880723694654925561987088) (lf 8389501005) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69823350956063) (lf 140203706269886) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 88520954912905) (lf 132506252353737) (lf 1523770) (lf 88520954912905)) (node (lf 123708011454609) (lf 12913288357382577635358) (lf 123708011454609) (lf 123708011454609)) (node (lf 132503030800529) (lf 13503584177088541573166) (lf 132503030800529) (lf 132503030800529)) (node (lf 140200551866551) (lf 3252619) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 110512261243017) (lf 9445602264933595480224) (lf 3350935) (lf 110512261243017)) (node (lf 414348759850450956) (lf 794711) (lf 139650862661696) (lf 414348759850450956)) (node (lf 59926672416811) (lf 9445746397716005126304) (lf 59926672416811) (lf 59926672416811)) (node (lf 549473243359494186) (lf 8523849851) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 3288604689) (lf 40136939708425) (lf 3309935) (lf 3288604689)) (node (lf 12819095703) (lf 1810525) (lf 12819095703) (lf 12819095703)) (node (lf 35737416622121) (lf 1941613) (lf 35737416622121) (lf 35737416622121)) (node (lf 139100905906333) (lf 1153060608667254972) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 30238650343447) (lf 15906513101) (lf 117658213859356) (lf 30238650343447)) (node (lf 106113677910169) (lf 139103322218709) (lf 106113677910169) (lf 106113677910169)) (node (lf 132503030849709) (lf 139104396091597) (lf 132503030849709) (lf 132503030849709)) (node (lf 69823216705567) (lf 141304358904033) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 828750302635278472) (lf 1080978823225868432) (lf 1753174) (lf 828750302635278472)) (node (lf 2751766533) (lf 140202833862871) (lf 2751766533) (lf 2751766533)) (node (lf 3691405331) (lf 62129789829200) (lf 3691405331) (lf 3691405331)) (node (lf 140200551833759) (lf 3326217) (lf 140200551833759) (lf 140200551833759))))) (node (node (node (node (lf 2483101701) (lf 4362584096) (lf 3260687) (lf 2483101701)) (node (lf 10404369013426501148690) (lf 14765695124) (lf 102266795671606) (lf 10404369013426501148690)) (node (lf 26391030841380) (lf 1144036915530088606) (lf 26391030841380) (lf 26391030841380)) (node (lf 34088551759894) (lf 132507192107241) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 112160656195725) (lf 5704884293) (lf 3244363) (lf 112160656195725)) (node (lf 8117414157133615939724) (lf 696345) (lf 139651399532616) (lf 8117414157133615939724)) (node (lf 3288719399) (lf 884772) (lf 3288719399) (lf 3288719399)) (node (lf 12617998490) (lf 8523833435) (lf 12617998490) (lf 12617998490))) (node (node (lf 11879587985) (lf 936859236700815496) (lf 92369177608216) (lf 11879587985)) (node (lf 53330676293663) (lf 68725987057741) (lf 53330676293663) (lf 53330676293663)) (node (lf 62125695672361) (lf 68726792478765) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738356244527) (lf 69826371108926) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 118208171548823) (lf 14832738445) (lf 105564391079976) (lf 118208171548823)) (node (lf 123705863938201) (lf 121510330736797) (lf 123705863938201) (lf 123705863938201)) (node (lf 97318390276241) (lf 1957999) (lf 97318390276241) (lf 97318390276241)) (node (lf 140200686117051) (lf 141304224555201) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 22541666164741) (lf 106115691421873) (lf 3277079) (lf 22541666164741)) (node (lf 102265185861787) (lf 52232641372183) (lf 131953610063926) (lf 102265185861787)) (node (lf 101166882300040) (lf 53332555735073) (lf 101166882300040) (lf 101166882300040)) (node (lf 12349530262) (lf 9445818464107210014896) (lf 12349530262) (lf 12349530262))) (node (node (lf 1433745) (lf 13691846853) (lf 3195219) (lf 1433745)) (node (lf 4228128799) (lf 1794139) (lf 131955757547606) (lf 4228128799)) (node (lf 7449600047) (lf 901158) (lf 7449600047) (lf 7449600047)) (node (lf 139101174472891) (lf 8389607516) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1812111379) (lf 1794253) (lf 116558433779736) (lf 1812111379)) (node (lf 53330676293661) (lf 68725718491165) (lf 53330676293661) (lf 53330676293661)) (node (lf 62126769446953) (lf 68727060930637) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738356211743) (lf 140754603065534) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 88520954929301) (lf 12396644407632368042000) (lf 1409068) (lf 88520954929301)) (node (lf 106113677861009) (lf 69825498701911) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030833297) (lf 7584210991) (lf 132503030833297) (lf 132503030833297)) (node (lf 140200686117039) (lf 1157564758318907584) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 9740205143287027277828) (lf 7121298999747529801888) (lf 3178801) (lf 9740205143287027277828)) (node (lf 51129505521691) (lf 14430027926) (lf 123158187999296) (lf 51129505521691)) (node (lf 1044936280432255112) (lf 1153045214564942032) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 101717107875993) (lf 9445818463007429755056) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 2214731785) (lf 1638599) (lf 3342687) (lf 2214731785)) (node (lf 6375596055) (lf 14967087323) (lf 139654083887216) (lf 6375596055)) (node (lf 1450033) (lf 16108036264) (lf 1450033) (lf 1450033)) (node (lf 106115557073053) (lf 140754468700348) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 14228357269) (lf 7315628109) (lf 138548666662936) (lf 14228357269)) (node (lf 88521357631641) (lf 139103053766869) (lf 88521357631641) (lf 88521357631641)) (node (lf 91882494582086001678942224) (lf 8389500973) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 34638576148527) (lf 141304359002353) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 101715631349909) (lf 123709085524113) (lf 1572928) (lf 101715631349909)) (node (lf 7084274890716363292816) (lf 123710025195735) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 132504104607889) (lf 140203907735727) (lf 132504104607889) (lf 132504104607889)) (node (lf 140200551866543) (lf 3285391) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 109962438246537) (lf 9445602264933327044768) (lf 3227973) (lf 109962438246537)) (node (lf 103914654638235) (lf 712777) (lf 116561655005256) (lf 103914654638235)) (node (lf 103365905588364) (lf 1153045214564843680) (lf 103365905588364) (lf 103365905588364)) (node (lf 549473243359494170) (lf 8389615723) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 5436088337) (lf 44535120437257) (lf 3252619) (lf 5436088337)) (node (lf 14966841503) (lf 68725987057755) (lf 14966841503) (lf 14966841503)) (node (lf 62125695688745) (lf 7584194667) (lf 62125695688745) (lf 62125695688745)) (node (lf 864795044787617948) (lf 2089087) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 47832447000599) (lf 14832738501) (lf 139648446742556) (lf 47832447000599)) (node (lf 123705863954585) (lf 123709890928797) (lf 123705863954585) (lf 123705863954585)) (node (lf 106114751783081) (lf 139104396091565) (lf 106114751783081) (lf 106114751783081)) (node (lf 69823216672799) (lf 141304358904001) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 828750302635262088) (lf 12470404365078758055954) (lf 1835104) (lf 828750302635262088)) (node (lf 30239724216359) (lf 123710025162911) (lf 30239724216359) (lf 30239724216359)) (node (lf 1499191) (lf 62129789829168) (lf 1499191) (lf 1499191)) (node (lf 7084410014100092207262) (lf 3326221) (lf 7084410014100092207262) (lf 7084410014100092207262))))) (node (node (node (node (lf 4630585349) (lf 35738289045536) (lf 3293455) (lf 4630585349)) (node (lf 102815008792731) (lf 14295793812) (lf 109963377180726) (lf 102815008792731)) (node (lf 22542538801160) (lf 1843297) (lf 22542538801160) (lf 22542538801160)) (node (lf 104465954168982) (lf 132507192107217) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 112161730035853) (lf 5704818693) (lf 3260747) (lf 112161730035853)) (node (lf 8117414157133615890572) (lf 794697) (lf 117661971955796) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 7248314404) (lf 4228259887) (lf 4228259887)) (node (lf 12752216218) (lf 8523833403) (lf 12752216218) (lf 12752216218))) (node (node (lf 14027071633) (lf 1044949476249747592) (lf 1245208) (lf 14027071633)) (node (lf 35736342732825) (lf 68725987057693) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416605713) (lf 8389533805) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356244511) (lf 141304358756543) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 118209782161559) (lf 1712209) (lf 109962437656616) (lf 118209782161559)) (node (lf 106113677893777) (lf 139103053717661) (lf 106113677893777) (lf 106113677893777)) (node (lf 132503030833321) (lf 7584211051) (lf 132503030833321) (lf 132503030833321)) (node (lf 106115691372719) (lf 141303419248833) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 22541666230281) (lf 106115691421857) (lf 3326235) (lf 22541666230281)) (node (lf 119857371906203) (lf 14899929286) (lf 138550679928886) (lf 119857371906203)) (node (lf 127555698294953) (lf 436900847076114464) (lf 127555698294953) (lf 127555698294953)) (node (lf 12752183446) (lf 8892402629997261095088) (lf 12752183446) (lf 12752183446))) (node (node (lf 1433759) (lf 14228750533) (lf 3277149) (lf 1433759)) (node (lf 6375612447) (lf 6376104027) (lf 138552827412566) (lf 6375612447)) (node (lf 12819243183) (lf 573478) (lf 12819243183) (lf 12819243183)) (node (lf 103916399599773) (lf 8389492828) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1812127763) (lf 1786060) (lf 117657945423896) (lf 1812127763)) (node (lf 35736342700049) (lf 105180088500219139439820828) (lf 35736342700049) (lf 35736342700049)) (node (lf 62125695639569) (lf 68727060930605) (lf 62125695639569) (lf 62125695639569)) (node (lf 69823350956087) (lf 140754602934462) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 101715094462613) (lf 132506252353741) (lf 131952938975276) (lf 101715094462613)) (node (lf 123705863905425) (lf 69825498701855) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751733905) (lf 69826572574767) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200686117023) (lf 3195139) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 92919001391241) (lf 9445602264933595545776) (lf 3260721) (lf 92919001391241)) (node (lf 414348759850500116) (lf 5839167561) (lf 131954281152576) (lf 414348759850500116)) (node (lf 1044936280432255112) (lf 1013431976714698912) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 106115288604825) (lf 1007667) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 3288473609) (lf 1753287) (lf 3211631) (lf 3288473609)) (node (lf 12819112095) (lf 14967070875) (lf 12819112095) (lf 12819112095)) (node (lf 26941189365801) (lf 7449976939) (lf 26941189365801) (lf 26941189365801)) (node (lf 139101174472877) (lf 1153060608667254972) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1237015) (lf 14027432133) (lf 139648178307096) (lf 1237015)) (node (lf 106113677910173) (lf 121510733455517) (lf 106113677910173) (lf 106113677910173)) (node (lf 97318524526761) (lf 7315497005) (lf 97318524526761) (lf 97318524526761)) (node (lf 34638576148511) (lf 141304359002337) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 720660063086346376) (lf 132505178546321) (lf 1638472) (lf 720660063086346376)) (node (lf 24741763391493) (lf 140202833862875) (lf 24741763391493) (lf 24741763391493)) (node (lf 8855234388183685070992) (lf 1974385) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140200551866527) (lf 3350935) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 9887797121270329483268) (lf 9445602263833815416992) (lf 3227975) (lf 9887797121270329483268)) (node (lf 103914654638229) (lf 712729) (lf 117661166649416) (lf 103914654638229)) (node (lf 129754184654988) (lf 1153045214430625952) (lf 129754184654988) (lf 129754184654988)) (node (lf 104466222637210) (lf 8389615707) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 5436219409) (lf 114912455614661) (lf 3187075) (lf 5436219409)) (node (lf 1318945) (lf 68725718605909) (lf 1318945) (lf 1318945)) (node (lf 62126769446959) (lf 68727060930667) (lf 62126769446959) (lf 62126769446959)) (node (lf 1135011022429847708) (lf 69827176546398) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 47832446984211) (lf 15906480325) (lf 1376296) (lf 47832446984211)) (node (lf 123708011454623) (lf 139103322218701) (lf 123708011454623) (lf 123708011454623)) (node (lf 132503030849705) (lf 132507057627309) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115691405495) (lf 141304358772929) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 32437539397651) (lf 1744981) (lf 1966192) (lf 32437539397651)) (node (lf 3691323431) (lf 140202833862815) (lf 3691323431) (lf 3691323431)) (node (lf 34088551858214) (lf 508967238280806448) (lf 34088551858214) (lf 34088551858214)) (node (lf 9371806279240076607646) (lf 3162383) (lf 9371806279240076607646) (lf 9371806279240076607646))))) (node (node (node (node (lf 1409392645) (lf 4362469408) (lf 3326223) (lf 1409392645)) (node (lf 120409073885339) (lf 120960574849172) (lf 116560447045686) (lf 120409073885339)) (node (lf 26391030841352) (lf 53332690051105) (lf 26391030841352) (lf 26391030841352)) (node (lf 12752191671) (lf 132507192107185) (lf 12752191671) (lf 12752191671))) (node (node (lf 148437157003280) (lf 11953868503918762827780) (lf 3342667) (lf 148437157003280)) (node (lf 2214846491) (lf 794649) (lf 138552693194836) (lf 2214846491)) (node (lf 7449485359) (lf 557092) (lf 7449485359) (lf 7449485359)) (node (lf 106115557187757) (lf 68727664902236) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14027202705) (lf 1044949476249731208) (lf 105563317338136) (lf 14027202705)) (node (lf 35736342732817) (lf 68725718556749) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446957) (lf 7584194637) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823350956091) (lf 140203773386943) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 117659959279767) (lf 62128917192781) (lf 117659019165736) (lf 117659959279767)) (node (lf 123705863938193) (lf 1826911) (lf 123705863938193) (lf 123705863938193)) (node (lf 106114751766673) (lf 69826572574827) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691372703) (lf 1157564759124345056) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 40134926016521) (lf 141300197744817) (lf 3178785) (lf 40134926016521)) (node (lf 119859250970779) (lf 122060220711062) (lf 109963645616186) (lf 119859250970779)) (node (lf 127555161366664) (lf 123710025212113) (lf 127555161366664) (lf 127555161366664)) (node (lf 106115288719529) (lf 9445818464107209818288) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 11678236816) (lf 1630279) (lf 3211615) (lf 11678236816)) (node (lf 4228112411) (lf 8255152219) (lf 139653010145376) (lf 4228112411)) (node (lf 16040468655) (lf 132506789159081) (lf 16040468655) (lf 16040468655)) (node (lf 139100906021037) (lf 140754468831452) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 117108525703317) (lf 5436448837) (lf 123155503644696) (lf 117108525703317)) (node (lf 53330676293649) (lf 123709890978005) (lf 53330676293649) (lf 53330676293649)) (node (lf 62126769446929) (lf 62129722466349) (lf 62126769446929) (lf 62126769446929)) (node (lf 69823350956079) (lf 1153061708313116862) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 88520954929289) (lf 132505178579089) (lf 1490998) (lf 88520954929289)) (node (lf 123708011454617) (lf 12913153249393756520478) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607913) (lf 8523735087) (lf 132504104607913) (lf 132504104607913)) (node (lf 105015911309487) (lf 3227907) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 110511187435657) (lf 9445602264933595545760) (lf 3326257) (lf 110511187435657)) (node (lf 414348759850500108) (lf 712789) (lf 138551351017536) (lf 414348759850500108)) (node (lf 1417261) (lf 1153045214564941984) (lf 1417261) (lf 1417261)) (node (lf 101717040758936) (lf 8187953202) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 5435957257) (lf 1646665) (lf 3285391) (lf 5435957257)) (node (lf 12819095707) (lf 122060556427418) (lf 12819095707) (lf 12819095707)) (node (lf 35737416622125) (lf 7315742763) (lf 35737416622125) (lf 35737416622125)) (node (lf 139101174472861) (lf 139104060407996) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 30238247673875) (lf 14832771277) (lf 1277980) (lf 30238247673875)) (node (lf 123705863954589) (lf 123709890928845) (lf 123705863954589) (lf 123705863954589)) (node (lf 106114751783085) (lf 68726792233005) (lf 106114751783085) (lf 106114751783085)) (node (lf 69823216705591) (lf 141304359002305) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 828750302635278484) (lf 132506252353681) (lf 1736788) (lf 828750302635278484)) (node (lf 3020234789) (lf 123710025195679) (lf 3020234789) (lf 3020234789)) (node (lf 3959873587) (lf 62129856946225) (lf 3959873587) (lf 3959873587)) (node (lf 140200551833775) (lf 3227913) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 95118293082253) (lf 1613893) (lf 3342663) (lf 95118293082253)) (node (lf 121506572181645) (lf 794709) (lf 131954818023496) (lf 121506572181645)) (node (lf 129754989961356) (lf 7315431461) (lf 129754989961356) (lf 129754989961356)) (node (lf 12752224443) (lf 8389615675) (lf 12752224443) (lf 12752224443))) (node (node (lf 11879456905) (lf 114912455598217) (lf 3219847) (lf 11879456905)) (node (lf 35736342749213) (lf 68725718605853) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737416605737) (lf 62129722712109) (lf 35737416605737) (lf 35737416605737)) (node (lf 1564735) (lf 69827176546366) (lf 1564735) (lf 1564735))) (node (node (lf 10256777031044749778962) (lf 13758931085) (lf 100066832859176) (lf 10256777031044749778962)) (node (lf 88521223381137) (lf 139103322218653) (lf 88521223381137) (lf 88521223381137)) (node (lf 132504104607919) (lf 139104127393965) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115691405487) (lf 141304224686305) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 50031738724379) (lf 14765695172) (lf 2064508) (lf 50031738724379)) (node (lf 3691372583) (lf 140202699579551) (lf 3691372583) (lf 3691372583)) (node (lf 34088551858198) (lf 62129789599792) (lf 34088551858198) (lf 34088551858198)) (node (lf 1581121) (lf 3211535) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (ReplayFast.packedGroup 6 0x93226dc2d309b609fa023c041008e044a231c1af076d10e60e0820086bb088c190434b86960b2c1d6419d812202320c1c2df03620ed20b1c0fd0305047e0e382028237051425f405782f2015c0c040a382ee168a021c1ad0b52010c0ce811a808710e40d685a90b4a046c021835d02c6047c04280a286bb16942d4835d08c606b408d81330b590d762d58439035a16a408f835d08f916b60df82008b5706b40cf81bf0ace11ca21cc4390499028e13080a28a8308bc2a045238a460f020b1c11b02ab058c0aa45a98872008412645a78a9611f22d2c1ad033d15fe2bf83b08b47075c0be4439835a021c0d14027804e10e22d0c0870341167e1a882c3075916761cc859709ee0eac1a882bb097d0fe600983f9083d0ff61fe80d089e713cc284456186ba093224cc2d3075d10ee0a7843a88db158423644938932124a2cdc2b3060515e601480150987019c03c437d807600e41be42eb85d60ba42bc424189860a120e7c1cf06de0efa116c22d0481166600c811487e30e641f8459787360d041d444ed89da163e2c4827e857f0afc2c7459586b606ea01ac035006e0e021a1c39b06860ea2196c34509ed0a4e0c0832d00aa0a4a2c9c3450759164615d858f873a0eaa2c6c34b0759033e10082070af6072406784be8b170524067820686db073c0e884be867b0cf41b6443b827a10ec25f836d87360ea21b3c36d06ce12fa2c4c21f06410e8e1af83b687430da4194434787420e8a19dc33b068d161e1b4854b07860e8417643a3874612fa2c2c3a30779160e1a4837a8b030b4c1d9457f84c20eca2bec16d0439130e261828289b7136c115448389060e7c246457b8396030e061820282bb05c40ae4579846210742114577809e0a0a2bac22b04fd14de1ca83be84df03dc0a1850482d705ac13785368ae703f4083440d82d206cc10c433786a612f2040c19903360cdc040840d049112be1b183bc894712bc26284a2814f071410180a7033503ee0bb80fa8ae304e40e782008adf05dc284456d83ae0efa212c2a909350fce1f982cc87df0b1c1a583a680170fbc00584248ad7114c15184a68ad3159423b4567829608022b2c2a30889158e235856186be09322afc0cb0405000e0818003020d12661eb83e3095d124e2498498863f04ec094812b02060c7c1bd41c38272070c100455d885e0bba2adc0ab015a0f021a3c347084515660e383c08aaf071c2a64555836a15422a9c3690779154610e821703ce146a2a7c1cf03a210022a6c3a50a970da41df454981fa0cb22a3c26507010bb617482ed097d1516005810488db13f42364433881a10ca2a1c2e7045e0a3a289c13f040113c60a18380899f03dc289443f828e0e020bac02902e9025616280cb012910ee09e833d097d10de1cc8521040608041d580ad055a0bbc01c83f5086510c60ee81a70322084c0c4851a885705840ca82128843005c13a8048833b069c0ab816703be06740174419875a0ea415f82cb0736108a20bc419082d103620c840c87f710641fd43f988320fe2013c431004d107621d841c84f710fc13d4405887e1082000c43f000109ee215827a804f101401344018802009a201c17709e10fb6201802680030fb400040438086133a0acc16b02b200ba20ac2e70781104620a843708211506173828c8a7f064c0c3453d8546114229dc01900f514e61cc83a6887b06440c4440f84ae09841c74293845e0a4a1fec02707fa10f42074403886e100a145c28b0659113e14f82a3089d14de1ae838e8a6b0ce4299c2b9075914c615c852a84c7098c293452f872614b6130824c8a570e641d54529803201e212dc25b04ae0902265c1e703ca00ba255c2970955122614b848883f305b426541f783ee07e40174527802a01220c4c061031114961a683ac8a47015417382908a430e641e0441b8876106a28fc12302f90fde21d83f6899b063c2664427873e0fc616283aa8493109c124405980b2015c1f8451d84420c820cec0850339146e0b38157005d14661a283a887ff0ffc01344238846092228bc0c50405145603282928a270d2419145118296081a287c065031114360328193031101be037810a884b03d408443f3885a074e12483f3084903ee07d81d302f9142e032818a8a1303f40be4507869a12e2282c0fd0205140e07e81048a0302f410144ff839a08020aec15d005d057e0b9815f005d13f61ac824c89f7019414844f9808604bc01744f787320ea227ac369096d13ce1ca83c087230dcc0ae839089e3075c0bf44ef86d20de2276c339076d1086210824889d707cc0fa802e89d3075c24c44dd853e11da268c04f09b9077e0ef84d082ab055401744e785ca06c41d944e583e6067a271c2e5036e0eca270c1eb03da00ba26fc1dd03111376172828287730d6c1dc44db84ba096c1d740538122014a26cc39909af0d4c1d444d58592134e1cf83aa89a3078401744cf825a02d401744cd83ca0612265c15b005d13260ca8472898f09c412244c584e20c72249c3d50925130e12d822a8983075c1e044bf804e09241ff843f0841101e16483aa84c7098c01243f5804e0fd420344bd81ee0c8a1f8c001004e0fb421f83fe87df00041f883ee805700a401581fa8977000412483ef0876108a25cc39f0751104e013815307fa10f420944b781fa0caa07fc0ff06d60caa25ac1470401) (q (ReplayFast.packedGroup 6 0x1bc2664009868a00220ecc32f0b31002e0058107001a1002067c24f044e0764135400986420c8c1d6834b0832002416480ce81b30dc406c815e877317341f7439d838a0e6e05f820286ef06fc25a437186ba08540f285b286db06ac15843678996086a1aec191042e08740b984ca841f0654107818903f103ae18480eb01b2146a046c04301190d5616483ac868f0dcc0f583ce80230044281430b832a06ac075821702da077a081c103040d0c2610e821702ce077a15ec39f0a310ac60ca80ea82530f4c1d7403f874a1302014c029007e130a053c21d042e079c0fc409385460002040c0cb0a2101361cf81c102ee05fc0cd80a704060ea41d5804d0562024c0404127869a0cf41d483ad07020e741858126820708040818109015604a42df4285858a1492075c21d042a03ac0ef41fb8b5e0d2c11281cb03f5089619e82bf069612fc21d82bc829b053408340b383ae02ca111c3a50ad908860a6813b097d08161cd8341074d076620d8428816307640cd80b1078107ee15f8201040602fc21d41998196081a0c5c39905560afc1ae83a8824307042b74119873e066405382010752048408c8412804f009c1b84183853a12b20bcc1c1040504de0e481370401054e14e84a4828b1624142412784a20fca05ac0b503f5048e2358457073e048a05cc0b90521048e0218470822b0d441d640d1868a0c82054c2c70b19017e1ce818a80770a5c150849c8027129414d849a800311dc091818300260454000805f060a049c01d8201040600e406880a9072a147c1fe41278246060c009805f060a080c05485c48247060c0098115000200ec091815302f2004c08a800100be049c1508475065e09c41ef8144824f0f7c150846504e2049a0a2c201040604cc05e84c505a214ba093c2010406051409b80bd017e0c6c102841481a300e41df855b024e0342091c2010406031c05f8123082508161a3822306aa0c820c1c11508dd0006000846e822b11140bc801300be054c0c1845d03260a8408a8474830700ec289816304e20f7c1008203026602f4262831b05a20b9c1e1836308da0e3a0a9c03b08f903460a9841101a105e6009830908fd033626a8470802711dc0e6846f038e11c402f81bf080e111401d80cd02f208dc0df803b08fa081422e801307be0d9a009c54f07ee0aac1f680f7027e0894009810882f311f422b83df0362060c2d084fc819b017c0bc83df08ea0884066845d07da0d9e23581af06da0ddc1b340cd837e1434066436d88d606bc1dc417985420db202fc3bb03fe017c0bc844a880f11dc205847f038e11c41cc840702f9102e26c847e881316dc2424403854211221f7c22904fd0dd61b4828e835b115c0d6846a86db126c01d849e85df15fc2eb425389ee14ac1a1825307e509ee177827b085d0146028828286bb0d441b642ab82920af2102c0190a1a081212fc32d08f90206129808080770a8c01d40a98152156c1ca817e82c70a8423a403b82c60fbc01d84b502f900ee1ba803b02c70fbc1ba8471074a169a08dc1370235053e0c885b0827b097c115403b80760fbc0bc82010406051c0a7813d017e06bc235816305ba0d9a0b1c3b706720d7c12682ab06ba058a1f7c1cd07de11ba1ffc29708f10fbe0df8445052e11e4032818c857b031c103403b88fe0a8c18482bd08a200ec25581bf039a1434245430987320efc0bc8305052e08040938436857b0c240e8852b057a0cf41cc83ef02f20c142a98405085e0a5c177430987320efc18483a8852b0a8425041cf82fa11c201dc2a308fe11f422e8369073205e4182814b0a96073c203837f03a200ec10340cd852a11e2060c0c101990dde16e835f07690d9e168824c86130ddc100417d82fa11aa0aec011020d045600c832f02ba0452102c23504090a3e0a38582828b031c0a2428b852e12b2102c32f098d062e15e83aa82f30eec0ff8178819b03341ff417d8086115a0bcc05f089d046e1a1811a819f106c113405f80be1202036c57b0686046c067405f88f611cc036817900da11bc0e685cb0b9100060e6805f000102360cf808d034505e6237847f07320734184416386ce0d1c1df408d816e0232031c063051d048e09181270a6e05f20a2c145040902ce1d28523080500ee01d83fc80bf03f4279828b02c500060e680fd0a1213cc0b184b702f202cc1b7805f0812102c0c5800087db03dc193418b87da0524001406d80da12020aec19302ba01840c545d787661756169824c8ba714542e8c22f074106be0d7846a8b9b0b4c2d145cb89a213722ddc2a508e901b6036847a8a9f15c42dd82030a9e081a036c06d0a16173a036c06d08e517262af845680db0a7c23b85c900da013c2e584568b93172403285ce8b93173423f85cf05220b9c2e485208b9b0a7c23b85cd0b9f0a6423c45cd85220a0c15985a28b97032c0c681bf040517260df818c86130f041848202886b10d41b845c782aa042a2e2c203040200e409b83fc8b8701942e0c193031515661d285588b7f00cc1fe45bd827e081a2a7c1490a9d16ee05f80c7080116e60e880c28b6f0a8424345b5854a126a2d9c0eb01b200ba2d8c06509bd01de03b807b00c6005401745af839204f410045ad83ee14fa2d5c017005d109615184248b530a8c252454380aa150a114c2290499027604e80508b4b08cc14645a385c2) (ReplayFast.packedGroup 6 0x862056c2b3063502ae138818e80bf16a4226405981fa03e4006834500b204ec1b5837a8067017c019825e80db02f41214033818a11cc02f8299057202ac0368251058e0b2c1ab845704a610fc240847300be0a6423e827107aa0c7406b803302121172055c2af09ad01b615c8473026e0d0c02f8299080a074c21680ad0182111403684bf0236031c27f8457090202ac12a847c80db02fc03640ad8406081c0e5811a81570d0c0e9842d053207ec036c2970599017e2398479026e02b4062806d018a0ae41a984f709020be4073847d028e017c05540e784e20f5418940c586a60eb2056c475054a11cc056848108f208cc1f640ad839a0e6427b852109fe14ac101855b06ae0ab408d40a988220c6a02fc147069a04dc1008207068602a402f81bf03960f4425f836306f9010e153829d05460aa423c847708ea010c056848101ce0dc423e85d10189039e15382a308ee010c16c83af0672163a062c28d05e60ee2056c2d904fe0be4158828d047a0c4a021c2a908ea0a7423c82a7008611cc056848104d60892056c47f0732010c239829d08f20aa423a82a7065a11f41bf8271038a057c27b8339071e0d8c19485410779010e23f80e709020a9c15182a908ea03141cc804309b211ac27b833906820d441a2847d075609c40b2832f07e60e3415684ae808711fc07384810732117427b834106a215c41d580ad038e010c23840c581ce120423f80c503a21174093820281cf0a8c23b829d08f20aa4153806901ce07de16782d70499039e23a805105f20a34117847f05b60ca41b180e7061611c41cf804d0a3211bc23e81f707aa0f3a185c4eb07a1039e07382730629010e23f830b08ba074422b804309b211aa0e8c47f07320aa423a829d054e0314004847d04e20cbc1d4820704060ce41a08351026607441c682bf06c610142ae83bc861711fc26c83fd02f90ba62aa846a85a705a423541438266050c10c8249834e11aa00ec01d07f60922161c1b508d506ae23f81ab08e1099e14d82a5046e16f410182a90466099c16183ed08f10b0e23781cd0901099e13383670889099e2338515088508ee174858481af035c11d426386d208c420f841d04c613bc1bd803d04ce0fd40ed858684c70cfc1a782eb0b0a108a0adc15b061505fe1b4854b072a0e840bf85430785089617c822507d6138212ac3d50585092e05f84be848b080c05e82fa84870b9c18a420b84e20c6a0b8c37f061104461ed8347026a0c62053c27f0aea095418e409f85a609fa03dc0ed002a012403d80a7013e0c72012c02508ee011e14b8366804b09141b382890326044402783e30b82018403585c70832011c0c3820b046a11ac012817108fa0cc41a48589048500960248263014e009418a824b078a0c0a105c2730415011e1b38289046a1064023825e88330f8c0c985c100c200bc29f812d0215044608883e386ce006412fc29b08e904461228367032601ec07685ad0902044412f83e308fd097e14d8475065e097a122c29906cd04460c98110808f00540c9804704890d9e2e18478841f09dc024420b84ee0cc20c4c3030629029e131831c80df083c03780a703260d9c0fc820b031101be0ad806e841f064c107810b002a132c29f4415858a0eb21b3c193021601bc00a8366882303b406d802e8377045c0dd440787920f340fb84eb026202d2200c0ed04e60c6a1c8c27706390cae12783b282b7056c2d941ab888a117423981ab08f905361bf80ef043505260a4857281f303e42a2400d801a0532161c27105850bee138831c8587038c18e4247865e09c412342bb880a10d212bc2d9075d02ae05582008477039c017406d85860aec0364033827e03f41038513026e041c1a181cb0066009c19541c581ba0bec18d4109865e0e42067c31704ae0c6a01ac34901ee050c0848325070200d4002823b019d030e0e280c287fb049c28b415d82b20e3a09ac0dd01e200ba07ac2f30625004607e801102ba03d409a814100b10fde074821887df09dc18d439386fe0c6a184c32f0725089617c83cc8257069c184821501e2077a093c5970315005e032819101de01e400b84cb0a1d02b6290820104060ab40568149097d02ae10380ab069a0dec093812b04490d7617a824c84db09b418e4175805a05d206cc0d906b90fb617c828c87d709cc078831a87d30b3c12643e784ee1382022c317008a0c4a1f2c2dd07bd0e4e138839287c70b6414143df85a209321d2c2d90765063e077831c81630e94058406f832a01ba06cc19101b1029e0c780a6868f0f6c1a34305860a0f9a1eec30507d10f6618283ea86030c14180431b863611ea18ac31508f50c6618c847a862f0c5c23d4313862611ea18ec31d08f503b6076847a81e303c423d40d781ae11ea06dc0db08f5037606e847a85e70bcc23d42d185a211ea167c2cf08f503be077847a84ef09dc23d427384e611ea138c27108f50c46188847a861f0c3c23d42fb85f611ea17ec2fd08f50bde17b847a85eb0bd423d42f985f211ea136c26d08f50b5e16b847a85bb0b7423d43d587b211ea16dc2db08f5038e071847a81cf039c23d42df85be11ea1bfc3e508f50b6616c847a86e30f7c23d42b187aa11ea135c3dd08f503a6074847a849f0f8c23d423982960dfa0d5c1ab07c205bc15840eb834e03aa113c3270a0608e42a4406f8b66))) (q (q (ReplayFast.packedGroup 6 0x11dc05683390572000417b40ad800202ac056826103ba0b6c15982cf01520b8a16dc261070e0e0c0568271015614ba130c0ab05b614b2056c2e105f6098424d80ab052e0b9424e82f9070a02b217dc2e1054211da17cc0a504890bde29c82a308a50bd614d84ac85d30aa425042e5884a100a171c5350ad50b8613083e8815b077420880ac85bf11a425b848c815b02b412642db8566091216ac1ed03d600ba166c37f01de132c13b831b056603bc1bf81e90996079c13b831b0a160942163c1e904850aee0ca80e104390ad624a8001092d0ac604e81d3045709b417d822a855f0a5c18b80a509210a0e01d8282813b013c04e4253856a094a156c0fb0765012600f8048853b0294146429386c60912114c1dd047d0246138831301ea08a202dc09100b5008e04880228117024404540a18142115a07dc0fb08ad0a1e16f845681a7034c22b40d581aa115a00fc01f08ad0396072845681bf037c22b40e181c2115a135c2e508ad06c60d88456835306a422b41b7836e115a010c02108ad09a61718456810f021c22b4085810a115a133c3bb07b1098e1dd830484ab0eec1ee41fd877607f2129c3bb060109461dd8302848b0f242404243879a120211fc3cb090108ee1e7848084430bf424041f584d612020f9c1f3090107c60fa848083db07b424041eb83d612020f7c2ff0901078e0f1848083d307a424041dd86e612020ddc3c70901069e0f8848083130f6c240418587a612020b8c3d70901026e04d831c82cf0e641df415382de05c20a4c29d08f103e6000847c801f003c0a4409d813a115a07ac2f5090103ce1708166812b0ac4240401d89ca1202003c095012e001c15f85970b3e0072061c4b906a20d040e180c3034d031e18380c681cf0a9c22240ab87aa1202052c2f90901027616d828681370ac40c44093814a115a028c2f3063500ee16a8456800300ec0288001084a111201dc0e705a20dc413880f500a20004009c06b088900061b880e705a2000402880ef0156077401d801280a300041b880e705a2014405584da80a30dc407382d10002138c028400188e603e4240800108de07341b880e705a208fc12284da8113024c23b407384ce11d2000c37101ce0b44000806900e60e9426d8283013a0bea039c001011201ae1518152800303e4222806b09a20002035c0e701e60bdc222808901f20dc4168809b04e20884208800104760a0c0f7806b00e60612000c0010901026e04d848081e703e4240837101ce0b4418982710137136c000408981ce0bcc04484fb0889022604480e705a20bcc15b8371062e026c1d9408980d2039c16882f3056e0dc41d783b300b206ec0448317008a03ca000c00108e5039e27e837101cd08fe07c8481025311dc049847280ef104403b41118912121a07cc12906b20d7411f80f906e204441f383cc847f04a41ac83de82530f9409440f9847e03e416e8128847f0d6407cc371049a0bd416880f8806711bc019847e847b057c0a6423b86e20e942ca825681c7038c22b41d183a20f7c1d9422581460b0c10e4221863a166c18d42018aee115a0f2c21f05720b14140804f809e115a013c02708ad0776168810883ab139c22b41d385b6115a074c0e908ad074616e8166838300fc23841bd832a11720dcc151043106d6127825683670b9c18b41a78b22162c25f418f81de04ea0c0c057061105d60c882c305d216cc0f2811d042905ae098841082d30774060413780e60c7208bc13708d50306060846a80f7045c03d415d82ba11aa0b3c3a308d504ae095846a82cb045c0ba40eb81d611aa046c08d08d505560aa846a82c31544235415b88c611aa0acc56108d5055e215846a82a3146c235413b886211aa090c15908d5007e00f846a823b055c235410b822e0d8207dc1b908d5028e0b0846a80eb04742354021804211aa02ec35f08d5016e08b81bc80b30d6c235405782ca11aa02ac16708d5009e0d9846a803709e418d401182b60db2006c10b021a0064198400b80861112001c003053211e407e81770525000e07e80a30902048407e80a302ee000c28481bf096e0d8c1e5849304d6125a001c0fd014603ec09084b7073e05a400181510016146402e400b82ee060402a810108e609ac23b80ef08ae0b6c027831d050201d411f80410035000e0b481770a1207540df80fd0302028c07d84b70006115409d84a90016116c15f805d067a00340d3400b85b6002c02c84b2801703a41bf84a3081a0044235400381fa05dc0c080550a1207540df80a301f604841b1800300ba111402b805b031e05ac235834300160504013405d873e0afc1d483ab066a0b2c15d400386c603f41b2850708d606d4223826b02d60f3c15f834b05f20884226800300ba12ea0dac50708d6015402d800d031e05ac15f81a7869612fa0c7c49105f20a420b5c26b079e0be417e851b02d606cc1fb416b8882016c22c416982ee14240df8121096e0d8c0b4847304d60f3c17c83fe82d303f40a8c0a3090104ee0e084e881ff0da41d080ff047608c4131841f083a105c19d837906f609a40a84137836a0bba093c34909e1046e0a382068233132c10a410985e60c5a07cc317008a101a073c3e5075d00e60bb81c1040610e401c811881af05ac23540c7855a0fca04fc339049a0c8410f809e815309c405440c5804a11ba060c169034e) (ReplayFast.packedGroup 6 0x4c015845f032200d406984b908c100ae19b801b805a004c0fa802b088a12340c880ef003500ae016802b0889011e0ee80b68057004c015804700b711bc23e82d30299011e1a2846f031e011a015c1e303d2120c28c802b091500b623f845d066e00b2015c1ed0055011e25c84708057057c015402d88fe00b422e403985ae09b2015c0ef03ea07b401582d4805b004c016803903ea046201cc1f503da0b540a880f1007100b60bd81f5068a12e423881e3049204740cb80ef028608641c0815104ca00b2015c277005602940b0403988fa039413b80d7026a03d4126403583ea03bc0c881e90436085c030805b02ca02a40dd819c8037027c0c08150802f064406a4013802e11cc009801b012a095c19c80350072000423e82d9028e046c05e8547063900e6005809500b900d6000847d012a0e9407d81d5028e11c421c801d818a002a00dc043088a005c062817b006611fc239801b003a02ac0fd847c803b11cc00d8013002e07ec23e8091036211d200dc09d002711cc0098095000211f400d8103014a0ddc121401b802e11dc1518445008e004c23b82a3088a040c04a80a505f2090c0988363003610040178063045e0ca200dc0bb05a2006c0d7808c802711dc2b2801308ee005c0238032802b019c29440138ad2005c239847f002611dc00a80ab08fa0a241b3800908de01340e7401585120d9c05284770202005423e8057003a00ac01a82a1090a00e4247402b81da0fba00ec27101b20c2200ac47705420d14144836706aa11bc0268475003a11c2009c477002602ac23e8015052e017a00ac28b001200aa009c0150025021614b8476802b11dc023828b002a0b242c9847d00ae0a841d6847506720c2200ac02b08fa0054237804d08e206b40ff401580ae038c00f8015041d00ae1a284b908e2147423a801d835a038c042801d02aa00bc00f82730a4d006e0008095014a02ec17c824305ba04c405a802b003500d605282f903e2090a00bc45d002e002a016c2210635005e2398017005a00d423e800108fd00d613e814b006a11fc04a82570672158c1bd80f5052501261658114802f11cc016801701a211f4055812103661044024412188e20e74090404983ee0122090c597057e0aac23881c309a60b2c25f40bf817e072c10140d18b2e0afc15580d10ace14441a5831f049500b623b8565002e00b404a847f015611dc23e800985420022016c473002e040c052802d08fe03e417c824302621044090402d814a11dc16482a108ea0eb4004833906a600b423e410387fe11da054c1a7034900b6138802d015207740ae402d805a06a205dc095014a0be418b816b0485005e00b800a809302ac18e831704ee08840f9401788ba012407180bb0156005c1588476802f02ac14a8271002e0c7205dc10301ee082c05d847d08ee0d240e240bb812a0a1c071847d04520a3c1b182f9047e091409380bb01ea099404d422981c6025414382ae8417040c02484cf0961040e024810308fd0486052831b05f209941b182388207025414382ac809301a4239804908ba03dc09f81028093012423b809d813a087c09080d108f9048604e81d301c602ac115404981c6082c055816304e20c7418d80ad044204840ae81dd0b560124017420b88fa05f415e847083ff0074042802e838b027410f83248127024c00e8085038907c609881f1005d07ce01781b383e608a20c0c221058d036605683128123060400c80ad0122091a030c19101b208f402d806109bd05360c8814c8353088405440df843606cc0fc40d381d207d40f181a9042d028606f80d3005e06b400e408f8126028401d808e80f7074c027807a826f090c10c822102a1036e065811a8117097412c81370501017616c83a504ae06bc02e824d01ea0adc18b80db0115042616880ef021106ee07a82c682c306ec18e4135863202b41c74119847e03961b184b6804309a4010809281ab058406a80e502a2046208ec215042e047409a41fd81e215f2042c1f1035a02140d041c5803e00ba0d9c221048506c6119829d053611e20d1c1bf036614820c6c00b05320a6c23a85a704e2000423f83c105ce05cc23985310a020c520b9c0ef0725056e13a838e80c70884031412b814a090a073c1730312086a05bc1e9047d027e0f481f504350196032847e80f701ec04e406580ca02dc000847d01120b641ba81af02b603cc04f40b7800211f42ab847080cb039c0e285cf011207fc09580cb051206c41b3806508ba0a442de81af031a068c05b82528363022423781cd03fe157c095c26b009e0a0c0d8812b076d07160448471038e157c09ec26b040104ae1d984fd04cd02e613583b3076e0164133407b827a024a028c0ad02a60144077837f032a05bc10d807b017602e203dc06f032a02b40a9807b061e169203dc23d02be03bc1bf8001015a0c6c1c780a506c604c401781fd025601ec16f41bb815a0c6c1c782b304a206ea028c00105ea128200bc0ad002e0142096c25b04590146055827100020a8c14b8453095a029405481dd071e04b411d401784fa09c400080ad0112125c1bf815305460a5c22984ad01de014400b81c5049a0b7c0af8363081d02b629680ad06720ae400082cf0112082c1bf8539092d082e056833909ee098405682cf01120acc00084a7092e058c077820a852b000414a4261859e)) (q (ReplayFast.packedGroup 6 0x3bc00381a3062e030417381c0800300040198019004900ce00080318032008e0028022805f093c112402388fe0b0c12782d90b02022a00cc32d000d0006000845c8027132c1668390800311f40028057001600041978019021d0006011800b0002004c01780070732031423c81cd031900be0038233051a0b9c29081cd08dd00b6071807a8027004c23940238016001423e805703260764005825f06cd0086238801b00da156200ec471038e11ca00dc473023e11c2009c47d0002002c1bf8005003a0654075847100de11bc0bb800700ae03bc10d81bf073209f40c683970162066c1e0807d00fe09ea000c47d000200140038065056a11a4169837f002603bc0ca8051003a00e418e8277004604341c480748027000422982e9000200141bf827102a602b40ac831305e6060a008c19500350016009800508fe001c032847300220aa42224011854a0a8423b82d9049e08dc07780a6800b0044267800480231174003806508e600bc003806508fe00b4005845d08e6093c008802108e100b600284cf005a009422e802f88de01bc005402d800e0a6403280ff00090096003806508e5008600381d7000a1534003401b81c200b2002c00508fa001c000840a800b004c005800700ca11cc23e847f07c20014237806f08ba03dc25e83270672087c14f84770932168c13f400580d20a6400d845d01ee03f42a48505064e089c0828231028200141fc401b800e0a6423c806900ca040405981aa802b13dc003401389b2001a006c2870655001e01084450026006c0068007002a109c23881e30069005600d8013001a005423e8345004a0b0423b81e5064100961a28123074d005600380e1001a009c169818904320b5400f84210029006e00d847f001a001c0b88116802f009c00b401d804e028c15d400d801a002a00ac5bb0025003600985bb001a0094003801500620074017847c803b001c009847d08de00cc00e847e8067039407b817106460ce411f81ed05aa057c0ad4031801a1172017c189008e06440f485b301ce10f40174015801a0054012c349097a117200ac47d001a005422e833708fd00560038189002606dc17784dc801b004c012847d000e00c4006828508fd003600980250b9e001c0ca800d02e205b40fc82d5002900960038019032a0092018c19501c21374016c04f0a7500960b78044800f001c239401d86a6105200ac1ef0485001e00a801d0026036c005800708fa004c00a801d019601cc1038019065e04cc0874015801600540058007003a0094019401d800e00742398013005a00c4065803b035e05e4238403b802600b426e80f30baa13b2018c043088a00b400ac015006d00b600982a708fe11cc0038013008213742228101005a031406582070abe049416284270af61644209803d00620c3404c80970532012c041843305e100b6062804d005a09a401d824c805b013c23881ad005901060098445068a137402082c50b25011619781128083013c0a2400788ba004c1538473008204fc0098199000e004c26e826b09ba08042224041800e005423b8473008a014c23e8059030a0102029c0810025011609e8444808317341d74037827a11da016c0a10125001e0038021854e004a003c45d08fe11cc00d8013005a11140098337000e00840618470800f0b14065855f057e0814103858b0b3e04e425f80af000d008602781a7035a02840d08021010e0932016c02d08de0134238402d805a0b14237855f040a01242c582bf017e072425f402d866e05f2014c037020d006e23b8015853e004e0218029008a006c000801303ea111403780ef008206d416c831d04b20c5c11080a5002a00b413c4041802600a4222804503ea03bc06f801b002601140148445008206dc0f5805500a601da02ac01300520b54222806f010a0182020c1f503fa0b5402e4029808a01040c38013005207d4020812b029100a600981f500360104095805505860114000844501de086c0b28029005e04bc11f40418036004c02a804503d207b416a820d008607d4222804102120294067824c808311140fa810305b20c74033804100f10156009804500aa01760fa805f047d015600981f500360b540788045043a017402a40458026023400d8001002607d402281e903220b1c0dd812b088a088403180950422024403581b50216096404d409180360b6404840958036004c0fa806300bb000402e4091802607d400d82c7061e07a40958001066608d4096842480bb01741d84063802607d400d81e903760b1c16180630117158c1da405d8afe042a022c01303ea0114095805d032d018e0fa8221062206e202ec013008a006c077806303ea022c02e8110811700040da82d90116042a02ec01b00260114077805d00c7006c00981f5058604da022c1970036004c0fa8209074a0b540228063080201742044063808a004c00d81f504120e94052811100bb03e413781bc808b004c00d820903ea074200dc47f008a006c00981f5011a017410d80ef001501760fc822100b90116031801305aa03c40fa83ef00c6004c16a81f508fa0d142998044811b065400540638086004c16a801b014a07a4078802d08890186078802d0899017e10b821501ba13e202ec1f5048500d6124819e805b06542bc402b832e086a00dc04308fe006c0158337088500ae00d8353005a) (ReplayFast.packedGroup 5 0x50002001c00183f100c90016009847708e6003c00580050002002423f82c3001a11f42e785d3000d002600085cf0002000c14484270011003e239800f00220014161800708de003427a847c8023001400782c30016000400381bd08de003422e829908fa028c23c80ff02fe08dc0df83310226055c0388240801f002c0008007000611fc16282a5053211bc007853906820d442a484b701fa0bac118836f09e6107c0ed83f501920c3401e8028801f00140018001058a164c23e82d308ea06f40ec845c801b0f8417740038026000c23b8001000a001c00a8003001a00440078001000e15c42c585b90b39003e007817b0016031422e400f8026000c23b8001000a001c007801581f602e2007c00f00060054006400f800600341a08351002e11cc23780070ae200040e6854909e60bb400782ea802f001c001800d068a11f419c800104aa001422e801100ae11bc0e6816706c60e2c19785ba8023000c239400d800e019424b40038086000c0068444800711140018005004e0004003801701c2064409d8011009e006a008c0050006038400b8191000e009c009800104c60b4c10984cb003e10842da400d802600da001c4450032004423780030019006e13182d30426132c0f3801f011d0046027845d0022090200cc4dd0001004e14f8000801b00140e7400988f2053c2384001800211dc00d800d0032004c00e847d000e0024074800506fe030401181bf04ee14841738172803b004c00c801d001a040429e800901d200141bf8169000e0024074800505a60dfc0158023037e09dc0b3852106c60b9c09a4013800a002407480190026001c238847d05a60dfc00b846f044600fc1b182e7026a09c40b14019803200360048005004e003423f401d803600240748005004e007423e82d306fe08740de800a803b006400380050002022400e85648013000423b8565003603bc01082c9000e006c00280090a720ce426a847d08e20dfc0608023037e078413b816706c60572010c0210036001c002847f049e03e40ba84f508dd0086010801b000a06f4004847d06fe03ac06640218036001c0008089000a0076077845d08fe1324017401b800e000409440138ad20006009827d000a001c0128001004206b427b852b0b2e0d4400e801b018e1482010c0310026001400081d3001611f40038033005a05f413880208067004c2394001804a0004009800708e613dc02483410ae20aac15f8007097e062c1cd40318032009600980248047077c0604013804600c4002800b01de05ec0c8847d00b60dfc0094023800e008c018846f08fa14c41bf80050016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 5 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h59 h60 h64 h66 h73 h90 h113
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3385,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R Z621 u5 5),(R (R Z2165 u105 105) u108 108),(R (R Z4033 u26 26) u90 90),(R Z621 u5 5)⟩,⟨Z970,(R Z2432 u103 103),Z970,Z970⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z293,(R u50 Z1726 50),Z3663,Z293⟩,⟨Z699,(R u60 (R u44 Z2237 44) 60),Z4112,Z699⟩,⟨(R u7 Z1132 7),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u57 Z3116 57),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1865 u108 108),Z3939,(R u71 Z367 71)⟩,⟨Z764,Z2341,Z764,Z764⟩,⟨Z1194,(R u50 Z2758 50),Z1194,Z1194⟩,⟨Z1554,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1554,Z1554⟩⟩,⟨⟨Z525,(R u101 Z1939 101),Z3983,Z525⟩,⟨Z796,Z2372,Z796,Z796⟩,⟨Z1219,(R (R Z2802 u114 114) u117 117),Z1219,Z1219⟩,⟨Z1582,Z3305,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1633,Z3424,(R u1 Z45 1)⟩,⟨Z641,Z2170,Z4042,Z641⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u44 Z2442 44),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2897,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1749,Z3691,(R u71 Z320 71)⟩,⟨(R u7 Z710 7),(R u60 (R u44 Z2243 44) 60),Z4139,(R u7 Z710 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1529,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1529,Z1529⟩⟩,⟨⟨Z386,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3948,Z386⟩,⟨Z773,Z2348,Z773,Z773⟩,⟨Z1199,(R u50 Z2766 50),Z1199,Z1199⟩,⟨Z1558,(R (R Z3258 u123 123) u125 125),Z1558,Z1558⟩⟩,⟨⟨Z546,Z2031,Z3997,Z546⟩,⟨Z800,Z2385,Z800,Z800⟩,⟨Z1223,(R u51 Z2811 51),Z1223,Z1223⟩,⟨Z1586,(R Z3313 u124 124),Z1586,Z1586⟩⟩⟩,⟨⟨⟨Z161,Z1644,Z3472,Z161⟩,⟨Z652,(R (R (R Z2219 u105 105) u108 108) u123 123),Z4071,Z652⟩,⟨(R (R Z1020 u82 82) u83 83),Z2465,(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨Z1426,Z2910,Z1426,Z1426⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3756,(R u7 Z337 7)⟩,⟨(R u7 Z720 7),(R u37 Z2285 37),Z4163,(R u7 Z720 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z2694 u114 114) u115 115) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1536,(R (R Z3206 u122 122) u125 125),Z1536,Z1536⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u37 Z1907 37),Z3956,(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨Z780,Z2358,Z780,Z780⟩,⟨Z1203,(R u50 Z2770 50),Z1203,Z1203⟩,⟨Z1563,(R (R Z3263 u123 123) u125 125),Z1563,Z1563⟩⟩,⟨⟨Z583,Z2054,(R (R Z4018 u26 26) u90 90),Z583⟩,⟨Z804,(R Z2408 u39 39),Z804,Z804⟩,⟨Z1227,(R Z2830 u39 39),Z1227,Z1227⟩,⟨Z1592,Z3322,Z1592,Z1592⟩⟩⟩,⟨⟨⟨Z187,Z1656,Z3613,Z187⟩,⟨(R (R Z678 u30 30) u142 142),(R u60 (R u44 Z2229 44) 60),Z4078,(R (R Z678 u30 30) u142 142)⟩,⟨Z1080,Z2485,Z1080,Z1080⟩,⟨(R (R Z1469 u30 30) u157 157),(R u57 Z3106 57),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R u7 Z342 7),Z1822,Z3824,(R u7 Z342 7)⟩,⟨(R u71 Z748 71),Z2329,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1187,Z2753,Z1187,Z1187⟩,⟨Z1546,(R Z3210 u122 122),Z1546,Z1546⟩⟩,⟨⟨Z499,(R u101 Z1934 101),Z3972,Z499⟩,⟨Z790,Z2367,Z790,Z790⟩,⟨Z1212,Z2793,Z1212,Z1212⟩,⟨Z1569,Z3298,Z1569,Z1569⟩⟩,⟨⟨(R Z597 u108 108),(R Z2060 u103 103),(R (R Z4026 u26 26) u90 90),(R Z597 u108 108)⟩,⟨(R u50 Z880 50),Z2414,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u57 Z1251 57),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1598,Z3359,Z1598,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3386,(R u1 Z38 1)⟩,⟨(R Z625 u5 5),(R (R (R Z2166 u105 105) u108 108) u122 122),Z4034,(R Z625 u5 5)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2434 u103 103),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2886,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u50 Z1729 50),Z3665,(R (R Z295 u66 66) u69 69)⟩,⟨Z702,(R u60 (R u44 Z2239 44) 60),Z4113,Z702⟩,⟨(R u7 Z1135 7),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R u57 Z3117 57),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1866 u108 108),Z3940,(R u71 Z368 71)⟩,⟨Z768,Z2343,Z768,Z768⟩,⟨Z1195,Z2762,Z1195,Z1195⟩,⟨Z1555,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1555,Z1555⟩⟩,⟨⟨Z526,(R u101 Z1940 101),Z3984,Z526⟩,⟨Z797,Z2373,Z797,Z797⟩,⟨Z1220,Z2806,Z1220,Z1220⟩,⟨Z1583,Z3306,Z1583,Z1583⟩⟩⟩,⟨⟨⟨Z155,Z1634,Z3427,Z155⟩,⟨(R (R Z646 u69 69) u73 73),Z2188,Z4046,(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2450,(R (R Z1017 u82 82) u83 83),(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z2907,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3699,(R u71 Z321 71)⟩,⟨(R u7 Z713 7),Z2276,Z4143,(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1530,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1891 101),Z3951,(R u1 Z392 1)⟩,⟨Z774,Z2349,Z774,Z774⟩,⟨Z1200,Z2767,Z1200,Z1200⟩,⟨Z1559,(R (R Z3259 u123 123) u125 125),Z1559,Z1559⟩⟩,⟨⟨Z573,(R Z2033 u39 39),(R (R Z3999 u26 26) u90 90),Z573⟩,⟨Z801,Z2388,Z801,Z801⟩,⟨Z1224,(R u51 Z2813 51),Z1224,Z1224⟩,⟨Z1588,(R Z3315 u124 124),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1653,Z3545,(R Z163 u3 3)⟩,⟨Z656,(R (R (R Z2220 u105 105) u108 108) u123 123),Z4072,Z656⟩,⟨(R Z1021 u83 83),(R Z2482 u108 108),(R Z1021 u83 83),(R Z1021 u83 83)⟩,⟨Z1428,Z2911,Z1428,Z1428⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3757,(R u7 Z339 7)⟩,⟨(R u7 Z723 7),(R u101 Z2304 101),Z4164,(R u7 Z723 7)⟩,⟨Z1182,(R (R (R Z2695 u114 114) u115 115) u124 124),Z1182,Z1182⟩,⟨Z1540,(R (R Z3207 u122 122) u125 125),Z1540,Z1540⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R u37 Z1913 37),Z3958,(R (R (R Z491 u66 66) u73 73) u90 90)⟩,⟨Z785,Z2361,Z785,Z785⟩,⟨Z1205,(R u50 Z2771 50),Z1205,Z1205⟩,⟨Z1564,Z3292,Z1564,Z1564⟩⟩,⟨⟨Z584,Z2055,(R (R Z4019 u26 26) u90 90),Z584⟩,⟨Z805,Z2409,Z805,Z805⟩,⟨Z1228,Z2841,Z1228,Z1228⟩,⟨Z1594,Z3324,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1657,Z3635,(R (R Z190 u66 66) u67 67)⟩,⟨Z681,(R u60 (R u44 Z2231 44) 60),Z4105,Z681⟩,⟨(R (R Z1123 u82 82) u85 85),(R Z2486 u108 108),(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u57 Z3110 57),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u7 Z343 7),Z1831,Z3854,(R u7 Z343 7)⟩,⟨(R u71 Z751 71),Z2332,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1189,(R u50 Z2754 50),Z1189,Z1189⟩,⟨(R Z1547 u90 90),Z3211,(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩,⟨⟨Z503,(R u101 Z1936 101),Z3979,Z503⟩,⟨Z791,Z2368,Z791,Z791⟩,⟨Z1213,Z2794,Z1213,Z1213⟩,⟨Z1572,Z3299,Z1572,Z1572⟩⟩,⟨⟨(R Z598 u108 108),(R Z2086 u33 33),(R (R Z4027 u26 26) u90 90),(R Z598 u108 108)⟩,⟨Z922,Z2415,Z922,Z922⟩,⟨Z1341,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1341,Z1341⟩,⟨Z1600,Z3380,Z1600,Z1600⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3388,(R u1 Z39 1)⟩,⟨Z628,(R (R (R Z2167 u105 105) u108 108) u122 122),Z4038,Z628⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2435,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1388 u83 83) u89 89),Z2888,(R (R Z1388 u83 83) u89 89),(R (R Z1388 u83 83) u89 89)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u50 Z1732 50),Z3666,(R (R Z298 u66 66) u69 69)⟩,⟨Z704,(R u60 (R u44 Z2240 44) 60),Z4132,Z704⟩,⟨(R u7 Z1137 7),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R u57 Z3118 57),(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1869 u108 108),(R (R Z3942 u26 26) u90 90),(R u71 Z369 71)⟩,⟨Z770,Z2345,Z770,Z770⟩,⟨Z1196,(R u50 Z2764 50),Z1196,Z1196⟩,⟨Z1556,Z3247,Z1556,Z1556⟩⟩,⟨⟨Z529,Z2011,Z3987,Z529⟩,⟨Z798,Z2374,Z798,Z798⟩,⟨Z1221,(R u51 Z2807 51),Z1221,Z1221⟩,⟨Z1584,Z3310,Z1584,Z1584⟩⟩⟩,⟨⟨⟨Z158,Z1635,Z3449,Z158⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z2217 u105 105) u108 108) u123 123),Z4048,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R Z2459 u64 64) u176 176),(R (R Z1018 u82 82) u83 83),(R (R Z1018 u82 82) u83 83)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z2908,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3746,(R u71 Z330 71)⟩,⟨(R u7 Z714 7),(R u37 Z2278 37),Z4145,(R u7 Z714 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1534,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1534,Z1534⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3952,(R u1 Z398 1)⟩,⟨Z775,Z2351,Z775,Z775⟩,⟨Z1201,Z2768,Z1201,Z1201⟩,⟨Z1560,(R (R Z3260 u123 123) u125 125),Z1560,Z1560⟩⟩,⟨⟨Z575,Z2051,Z4013,Z575⟩,⟨Z802,Z2392,Z802,Z802⟩,⟨Z1225,Z2815,Z1225,Z1225⟩,⟨Z1589,Z3319,Z1589,Z1589⟩⟩⟩,⟨⟨⟨Z184,Z1654,Z3548,Z184⟩,⟨(R (R Z675 u30 30) u142 142),(R u44 Z2225 44),Z4075,(R (R Z675 u30 30) u142 142)⟩,⟨(R Z1022 u82 82),(R Z2483 u108 108),(R Z1022 u82 82),(R Z1022 u82 82)⟩,⟨Z1437,(R u57 Z2925 57),Z1437,Z1437⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3820,(R u7 Z340 7)⟩,⟨(R u71 Z739 71),(R u101 Z2317 101),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1183,(R u37 Z2703 37),Z1183,Z1183⟩,⟨Z1541,(R Z3208 u125 125),Z1541,Z1541⟩⟩,⟨⟨Z493,(R u101 Z1932 101),Z3959,Z493⟩,⟨Z787,Z2362,Z787,Z787⟩,⟨Z1209,(R u50 Z2772 50),Z1209,Z1209⟩,⟨Z1565,Z3293,Z1565,Z1565⟩⟩,⟨⟨(R Z594 u108 108),Z2056,(R (R Z4022 u26 26) u90 90),(R Z594 u108 108)⟩,⟨Z876,Z2411,Z876,Z876⟩,⟨Z1231,Z2859,Z1231,Z1231⟩,⟨Z1595,Z3328,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z1658,Z3645,(R Z270 u5 5)⟩,⟨Z690,(R u60 (R u44 Z2233 44) 60),Z4106,Z690⟩,⟨(R (R Z1125 u82 82) u85 85),(R Z2487 u108 108),(R (R Z1125 u82 82) u85 85),(R (R Z1125 u82 82) u85 85)⟩,⟨(R (R Z1494 u85 85) u89 89),(R u57 Z3111 57),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩⟩,⟨⟨(R u7 Z344 7),Z1845,Z3866,(R u7 Z344 7)⟩,⟨Z758,Z2335,Z758,Z758⟩,⟨Z1191,Z2755,Z1191,Z1191⟩,⟨(R Z1551 u90 90),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨Z509,(R u101 Z1937 101),(R (R Z3981 u26 26) u90 90),Z509⟩,⟨Z794,Z2369,Z794,Z794⟩,⟨Z1215,Z2795,Z1215,Z1215⟩,⟨Z1580,Z3300,Z1580,Z1580⟩⟩,⟨⟨Z605,Z2117,(R (R Z4030 u26 26) u90 90),Z605⟩,⟨(R u51 Z926 51),Z2418,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2883 u64 64) u184 184),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1605,Z3382,Z1605,Z1605⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3390,(R u1 Z40 1)⟩,⟨Z635,(R (R Z2168 u105 105) u122 122),Z4041,Z635⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2439,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z2889,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1734 u33 33),Z3670,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z707 7),(R u60 (R u44 Z2242 44) 60),Z4138,(R u7 Z707 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1528,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1528,Z1528⟩⟩,⟨⟨(R u71 Z370 71),(R Z1870 u108 108),Z3945,(R u71 Z370 71)⟩,⟨Z772,Z2346,Z772,Z772⟩,⟨Z1197,(R u50 Z2765 50),Z1197,Z1197⟩,⟨Z1557,Z3257,Z1557,Z1557⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z2025,Z3991,(R (R Z545 u67 67) u73 73)⟩,⟨Z799,Z2382,Z799,Z799⟩,⟨Z1222,Z2808,Z1222,Z1222⟩,⟨Z1585,(R Z3311 u124 124),Z1585,Z1585⟩⟩⟩,⟨⟨⟨Z160,Z1641,Z3469,Z160⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z2218 u105 105) u108 108),Z4053,(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1019 u82 82) u83 83),Z2463,(R (R Z1019 u82 82) u83 83),(R (R Z1019 u82 82) u83 83)⟩,⟨Z1425,Z2909,Z1425,Z1425⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1765,Z3752,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z719 7),(R u37 Z2284 37),Z4152,(R u7 Z719 7)⟩,⟨(R u71 Z1165 71),Z2692,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1535,(R (R Z3205 u122 122) u125 125),Z1535,Z1535⟩⟩,⟨⟨Z479,(R u37 Z1906 37),Z3953,Z479⟩,⟨Z778,Z2356,Z778,Z778⟩,⟨Z1202,Z2769,Z1202,Z1202⟩,⟨Z1562,(R Z3262 u123 123),Z1562,Z1562⟩⟩,⟨⟨Z577,Z2053,(R (R Z4017 u26 26) u90 90),Z577⟩,⟨Z803,(R Z2404 u39 39),Z803,Z803⟩,⟨Z1226,(R u51 Z2824 51),Z1226,Z1226⟩,⟨Z1590,Z3321,Z1590,Z1590⟩⟩⟩,⟨⟨⟨Z185,Z1655,Z3551,Z185⟩,⟨(R (R Z676 u30 30) u142 142),(R u60 (R u44 Z2226 44) 60),Z4077,(R (R Z676 u30 30) u142 142)⟩,⟨Z1076,(R Z2484 u108 108),Z1076,Z1076⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),Z1818,Z3823,(R u7 Z341 7)⟩,⟨(R u71 Z745 71),(R (R Z2325 u105 105) u125 125),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1184,(R u37 Z2710 37),Z1184,Z1184⟩,⟨Z1542,(R (R Z3209 u122 122) u125 125),Z1542,Z1542⟩⟩,⟨⟨Z496,(R u101 Z1933 101),(R (R Z3962 u26 26) u90 90),Z496⟩,⟨Z788,Z2366,Z788,Z788⟩,⟨Z1210,Z2773,Z1210,Z1210⟩,⟨Z1566,Z3294,Z1566,Z1566⟩⟩,⟨⟨(R Z595 u108 108),Z2057,(R (R Z4025 u26 26) u90 90),(R Z595 u108 108)⟩,⟨(R u50 Z877 50),Z2412,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u57 Z1248 57),Z2863,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1597,Z3353,Z1597,Z1597⟩⟩⟩,⟨⟨⟨Z287,Z1712,Z3651,Z287⟩,⟨Z696,(R u60 (R u44 Z2235 44) 60),Z4110,Z696⟩,⟨(R (R Z1127 u82 82) u85 85),(R u50 Z2560 50),(R (R Z1127 u82 82) u85 85),(R (R Z1127 u82 82) u85 85)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R u57 Z3112 57),(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z1857,Z3868,(R u71 Z366 71)⟩,⟨Z761,Z2339,Z761,Z761⟩,⟨Z1193,Z2757,Z1193,Z1193⟩,⟨Z1553,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1553,Z1553⟩⟩,⟨⟨(R Z515 u3 3),(R u101 Z1938 101),Z3982,(R Z515 u3 3)⟩,⟨Z795,Z2371,Z795,Z795⟩,⟨Z1217,Z2799,Z1217,Z1217⟩,⟨Z1581,Z3304,Z1581,Z1581⟩⟩,⟨⟨Z609,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z4032 u26 26) u90 90),Z609⟩,⟨(R u51 Z935 51),Z2427,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1606,Z3384,Z1606,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292856 ok2292856)
