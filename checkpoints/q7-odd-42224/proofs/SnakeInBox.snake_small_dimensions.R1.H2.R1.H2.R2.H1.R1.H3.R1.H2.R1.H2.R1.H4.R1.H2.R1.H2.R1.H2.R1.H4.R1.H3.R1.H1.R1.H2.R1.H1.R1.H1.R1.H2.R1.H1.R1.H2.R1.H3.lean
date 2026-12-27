import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105565330604086) (lf 286725) (lf 286725)) (lf 101166882259080) (lf 14832738445) (lf 679987)) (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 119311441666201) (lf 572024230805094462)) (node (lf 7969822190145161576584) (lf 549473243359494170) (lf 9298167940976811344028) (lf 3309861)) (node (lf 35736342732817) (lf 1153027620231053472) (lf 1108012517094375590) (lf 17046683655))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 123709085556881) (lf 974903)) (node (node (lf 46730922074117) (lf 138553498501216) (lf 46730922074117) (lf 46730922074117)) (lf 12282405043) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 3394345040695296950284) (lf 35738356211743) (lf 123710025195679) (lf 3342661)) (node (lf 88521223381137) (lf 1468216364241534982) (lf 16846282987) (lf 138548666662936))) (node (node (node (lf 112160656195725) (lf 15436611648) (lf 112160656195725) (lf 112160656195725)) (lf 792728653582860428) (lf 51132995624981) (lf 8523833451)) (node (lf 117110136348821) (lf 99517749035156) (lf 51133398294557) (lf 3326211)) (node (lf 990879889489084556) (lf 140200686117051) (lf 53332488618016) (lf 3342685)) (node (lf 6644080675) (lf 745549) (lf 139104127590573) (lf 138548935098396))) (node (node (node (lf 113261375897744) (lf 15034024032) (lf 113261375897744) (lf 113261375897744)) (lf 11879702699) (lf 531476438915366982) (lf 68727732019293)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 123709890977949) (lf 3227925)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 15772459235) (lf 10200743943)) (node (lf 12282355879) (lf 6241787981) (lf 909421) (lf 139649520484396)))) (node (node (node (node (lf 1161964990027055108) (lf 13893025846) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 10994520702001000833058) (lf 647239) (lf 2023635)) (node (node (lf 1466517) (lf 123159530176596) (lf 1466517) (lf 1466517)) (lf 12953460911) (lf 123709622395033) (lf 141304358953151)) (node (lf 1270064574955225115) (lf 855786745484361882) (lf 1826911) (lf 3326247)) (node (lf 53328528744465) (lf 581699) (lf 7449976939) (lf 100065759117336))) (node (node (node (lf 10268844169) (lf 15302344762) (lf 10268844169) (lf 10268844169)) (lf 216197523944275980) (lf 1008921229322190992) (lf 17114783975)) (node (node (lf 46732801122309) (lf 17047519358) (lf 46732801122309) (lf 46732801122309)) (lf 1499315) (lf 14832853147) (lf 141304291885248)) (node (lf 414348759850450956) (lf 34638576148527) (lf 140202699612319) (lf 3342663)) (node (lf 123705863938193) (lf 126458200178887) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 385041) (lf 1695811) (lf 385041) (lf 385041)) (lf 1062946280693858444) (lf 414377900465750036) (lf 8255135803)) (node (lf 47832447000599) (lf 279253416822489110) (lf 53332555767837) (lf 3178765)) (node (lf 2214846487) (lf 140200686117039) (lf 141302345474265) (lf 3277151)) (node (lf 1351717) (lf 876611) (lf 1067481769849749676) (lf 102266124582956))) (node (node (node (lf 5435957261) (lf 17047289982) (lf 5435957261) (lf 5435957261)) (lf 11745452199) (lf 119311441649815) (lf 8389492828)) (node (lf 17593863946260) (lf 101717107974297) (lf 123709890928845) (lf 3277079)) (node (lf 12819095703) (lf 4362584112) (lf 129757741859012) (lf 12214255623)) (node (lf 126456052433063) (lf 7315497029) (lf 7449747505) (lf 12080144436)))) (node (node (node (node (lf 4630585349) (lf 15302311990) (lf 4630585349) (lf 4630585349)) (lf 129204361732267) (lf 1695943) (lf 2056371)) (node (node (lf 1728663) (lf 139652204838996) (lf 1728663) (lf 1728663)) (lf 12953460881) (lf 1794139) (lf 140204578824383)) (node (lf 120407194837147) (lf 1126002723126591642) (lf 53332690001951) (lf 3326251)) (node (lf 87046200935750735069642768) (lf 1459208065340948484) (lf 7449960491) (lf 13423018008))) (node (node (node (lf 109961364504713) (lf 12885450816) (lf 109961364504713) (lf 109961364504713)) (lf 486413501586505740) (lf 6107619411) (lf 16577781943)) (node (lf 12147957909) (lf 3557179428) (lf 14698569883) (lf 3162371)) (node (lf 121506572230797) (lf 69823216705567) (lf 9371954918370892693662) (lf 3260747)) (node (lf 123708011454617) (lf 114912455614601) (lf 8389501005) (lf 13423050780))) (node (node (node (lf 647215) (lf 1867843) (lf 647215) (lf 647215)) (lf 4228259887) (lf 119311307415701) (lf 16980599003)) (node (lf 10256777044239291965446) (lf 531458844581478422) (lf 68725718556749) (lf 3162383)) (node (lf 4228112411) (lf 140200551866551) (lf 8302034753247350751392) (lf 3342691)) (node (lf 1315075282931302404) (lf 1794253) (lf 8523735087) (lf 11543371820))) (node (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 9076770979996205891734) (lf 1153060609606910172)) (node (lf 119307817394327) (lf 12953526453) (lf 123709890863261) (lf 3277083)) (node (lf 1318945) (lf 4362469408) (lf 129757741613220) (lf 1638407)) (node (lf 12416589991) (lf 7315496973) (lf 60480387940400) (lf 116560312827956)))) (node (node (node (node (lf 4630683653) (lf 105565599039546) (lf 4630683653) (lf 4630683653)) (lf 128654538801323) (lf 6510223437) (lf 1126035161941164210)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 6241869851) (lf 9445881521099197104318)) (node (lf 14698373275) (lf 35738356244527) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 123705863954589) (lf 125908377247941) (lf 15906726115) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 14698602707) (lf 8523849851)) (node (lf 14295670933) (lf 101716973625493) (lf 53332555817045) (lf 3252619)) (node (lf 121506572181645) (lf 96114251522628260181950494) (lf 53332689952801) (lf 3244369)) (node (lf 8265006124671624741008) (lf 972888033719779464) (lf 139104127639781) (lf 117658213859356))) (node (node (node (lf 1695889) (lf 1638479) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 990909030104334484) (lf 17114816699)) (node (lf 100615985504407) (lf 7010591510958326464662) (lf 105180088500219139439820828) (lf 3293455)) (node (lf 6375858207) (lf 140200551833759) (lf 9445746396616225063072) (lf 3187075)) (node (lf 125906229502117) (lf 1925339) (lf 131407411994799) (lf 123156845821996))) (node (node (node (lf 10805715081) (lf 1867983) (lf 10805715081) (lf 10805715081)) (lf 35737416622125) (lf 119311441764553) (lf 140754468831452)) (node (lf 6789122479188201341064) (lf 864792845495992472) (lf 139103053717661) (lf 3178789)) (node (lf 53330676293663) (lf 141300197630113) (lf 135805189808295) (lf 15033171975)) (node (lf 101166882275492) (lf 14832738501) (lf 974899) (lf 15436513332))))) (node (node (node (node (node (lf 548869) (lf 12214362166) (lf 548869) (lf 548869)) (lf 1400875) (lf 15906480269) (lf 549504032302579762)) (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 123709622493385) (lf 572024230804963390)) (node (lf 7969822190145161560200) (lf 549471593488007194) (lf 9298167940976811278492) (lf 3211559)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 1108016365720617126) (lf 85772107743256))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 123709085524113) (lf 8523800663)) (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 14967087323) (lf 141304358772929)) (node (lf 414348759850500116) (lf 69823350956087) (lf 140202833862871) (lf 3211591)) (node (lf 106113677893785) (lf 127008023060679) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 112161729937549) (lf 138551351017536) (lf 112161729937549) (lf 112161729937549)) (lf 1062946280693907620) (lf 50583239802948) (lf 8523833435)) (node (lf 954862087519273109) (lf 101167217803412) (lf 68725718605853) (lf 3350935)) (node (lf 990878240020267148) (lf 106115691372719) (lf 123710025212113) (lf 3162463)) (node (lf 2886000675) (lf 745551) (lf 130307497500845) (lf 139648446742556))) (node (node (node (lf 1187857) (lf 1867976) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 531476438915366934) (lf 68727664902236)) (node (lf 1253401) (lf 9076653868811560468630) (lf 139103053766869) (lf 3326229)) (node (lf 10671579287) (lf 1581121) (lf 15772475619) (lf 10469212167)) (node (lf 15503581351) (lf 7315529805) (lf 7449976913) (lf 100067638165556)))) (node (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 778319) (lf 2023603)) (node (node (lf 1728661) (lf 15302557780) (lf 1728661) (lf 1728661)) (lf 12953460909) (lf 1008925627905638600) (lf 141304358887647)) (node (lf 1270064576834289691) (lf 1126004372998078634) (lf 53332690034775) (lf 3195179)) (node (lf 53330676293657) (lf 680003) (lf 7315742819) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 15436562490) (lf 110511187435657) (lf 110511187435657)) (lf 486415151055323172) (lf 1728595) (lf 17114783959)) (node (node (lf 10182836931263069331460) (lf 16913318012) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1532083) (lf 14967070931) (lf 1157564759124213952)) (node (lf 88521223397525) (lf 34638576148511) (lf 140202699579551) (lf 3162443)) (node (lf 123708011454621) (lf 114912455614661) (lf 8389501035) (lf 102265050841116))) (node (node (node (lf 647185) (lf 14227767363) (lf 647185) (lf 647185)) (lf 1433647) (lf 50583239688212) (lf 114248139091603012690067514)) (node (lf 47832447049751) (lf 531458844581576742) (lf 68725987057741) (lf 3195149)) (node (lf 4228128799) (lf 140200686117023) (lf 141302345474209) (lf 3318163)) (node (lf 29140078338083) (lf 876635) (lf 1135037413930401964) (lf 105564659515436))) (node (node (node (lf 2214731785) (lf 14227767375) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 9076798002144061571270) (lf 141304224768221)) (node (lf 13745371906056) (lf 12953526455) (lf 139103322218709) (lf 3326231)) (node (lf 14966579351) (lf 4362584096) (lf 129757741858980) (lf 12482723847)) (node (lf 11879637157) (lf 5167947789) (lf 893009) (lf 13423247412)))) (node (node (node (node (lf 2483134469) (lf 15436529718) (lf 2483134469) (lf 2483134469)) (lf 129205167038635) (lf 1827023) (lf 1859795)) (node (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (lf 1466419) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 12550643867) (lf 9224227823600260169882) (lf 69825498701855) (lf 3178801)) (node (lf 87046201075363972919820304) (lf 117111747322053) (lf 7181459499) (lf 10201194520))) (node (node (node (lf 1155085) (lf 13423345728) (lf 1155085) (lf 1155085)) (lf 486415151055273996) (lf 14430150867) (lf 16577650871)) (node (lf 14295441557) (lf 3557179412) (lf 16846119067) (lf 3187075)) (node (lf 88521223348365) (lf 69823216672815) (lf 9371950412022486253726) (lf 3293515)) (node (lf 123708011454609) (lf 119310502125705) (lf 8389500973) (lf 10469629980))) (node (node (node (lf 9961593105864873607174) (lf 1884227) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 990910679573217476) (lf 16980598971)) (node (lf 10671562903) (lf 105015777091735) (lf 51132995575837) (lf 3211535)) (node (lf 6375596059) (lf 140200551866543) (lf 9445746397716005191840) (lf 3285391)) (node (lf 12148121765) (lf 1925325) (lf 69826438324271) (lf 13892943916))) (node (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 9076798002144061472918) (lf 140754468946156)) (node (lf 119307280507017) (lf 106115288703129) (lf 139103322218653) (lf 3326235)) (node (lf 18144022470681) (lf 106115691389105) (lf 131407143526599) (lf 1695751)) (node (lf 11879637129) (lf 14027432133) (lf 1007735) (lf 117659824472116)))) (node (node (node (node (lf 4630814725) (lf 12482797626) (lf 4630814725) (lf 4630814725)) (lf 128655344124075) (lf 6510223377) (lf 2023543)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 8255168603) (lf 9445881518900173848766)) (node (lf 1286173) (lf 35738356244511) (lf 105785658223678075989245982) (lf 3178821)) (node (lf 106113677910169) (lf 116561924391109) (lf 16846266603) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125925) (lf 1761491) (lf 8389615723)) (node (lf 99516339658901) (lf 101167217918116) (lf 68725987057755) (lf 3260675)) (node (lf 720662262378037388) (lf 106115691405495) (lf 53332622934096) (lf 3178845)) (node (lf 2617548835) (lf 972891882211819656) (lf 130307900350637) (lf 123155772080156))) (node (node (node (lf 1433759) (lf 1695944) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 990910679573102740) (lf 16846250171)) (node (lf 118208171548823) (lf 9076653869361651925158) (lf 105181121531399715726917660) (lf 3326223)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 1859683) (lf 3219847)) (node (lf 1368103) (lf 128657491869900) (lf 140203773452463) (lf 15302230060))) (node (node (node (lf 11879456905) (lf 1884239) (lf 11879456905) (lf 11879456905)) (lf 4362477615) (lf 119311441764505) (lf 2089087)) (node (lf 7969714099905612644488) (lf 1531963) (lf 139103053652125) (lf 3195173)) (node (lf 18143888220177) (lf 869299194036617376) (lf 1108016365720846534) (lf 1867783)) (node (lf 96768164659336) (lf 15906480325) (lf 1007699) (lf 138550545711156))))) (node (node (node (node (node (lf 286727) (lf 13423263798) (lf 286727) (lf 286727)) (lf 32438613270563) (lf 1695823) (lf 2056439)) (node (node (lf 1237141) (lf 17047347326) (lf 1237141) (lf 1237141)) (lf 11879702701) (lf 123709622493337) (lf 572024230268092478)) (node (lf 1269787) (lf 105015911211163) (lf 9298154428528259072156) (lf 3227943)) (node (lf 53330676293661) (lf 1153027619828400288) (lf 9076870067985174806694) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 26941055082509) (lf 1008921229322191048) (lf 8523800631)) (node (node (lf 29139004465157) (lf 1884388) (lf 29139004465157) (lf 29139004465157)) (lf 1482931) (lf 14832853203) (lf 141304224555201)) (node (lf 414348759850500108) (lf 69823350956079) (lf 140202833862815) (lf 3227975)) (node (lf 123705863938201) (lf 117661570236615) (lf 15772442795) (lf 94568469331996))) (node (node (node (lf 112161730035853) (lf 139650862661696) (lf 112161730035853) (lf 112161730035853)) (lf 1062946280693907596) (lf 50583239802900) (lf 8523833403)) (node (lf 1237015) (lf 1499191) (lf 53332555767885) (lf 3178761)) (node (lf 990879889489035404) (lf 106115691372703) (lf 141302345490653) (lf 3211615)) (node (lf 6644097059) (lf 876623) (lf 139104127393965) (lf 98967589650476))) (node (node (node (lf 1140957193) (lf 1884360) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 531472590289027094) (lf 8389607532)) (node (lf 18143619768341) (lf 106115288719541) (lf 121510733455517) (lf 3211543)) (node (lf 12819095707) (lf 35738356162593) (lf 128658297356515) (lf 11543085063)) (node (lf 15503646887) (lf 5436448781) (lf 909393) (lf 102266661453876)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318601250) (lf 909391) (lf 2056419)) (node (node (lf 1269911) (lf 15436775508) (lf 1269911) (lf 1269911)) (lf 11879686289) (lf 1008925627905540248) (lf 141304358887615)) (node (lf 10671595675) (lf 1126004372998078618) (lf 69825498701915) (lf 3260715)) (node (lf 53330676293649) (lf 811075) (lf 7315742763) (lf 105563317338136))) (node (node (node (lf 13490069641) (lf 138550948364346) (lf 13490069641) (lf 13490069641)) (lf 3984712917445207425036) (lf 5839167571) (lf 17114783927)) (node (node (lf 10182981046451145187332) (lf 17047535742) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1482805) (lf 16846151899) (lf 141304291655872)) (node (lf 121506840682651) (lf 69823216705591) (lf 8265145767599913156766) (lf 3195211)) (node (lf 106113677861009) (lf 119310502125765) (lf 7315742765) (lf 105563585773596))) (node (node (node (lf 385055) (lf 14362001475) (lf 385055) (lf 385055)) (lf 3288719403) (lf 119311307530437) (lf 17114833147)) (node (lf 10256632915856673923078) (lf 531458844581576726) (lf 53332555702301) (lf 3244301)) (node (lf 6375612447) (lf 105015911309487) (lf 141302345441441) (lf 3342687)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 1957999) (lf 11543273516))) (node (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 8191327264458147414166) (lf 139105067180253)) (node (lf 17593863946248) (lf 106115288719513) (lf 123709890928797) (lf 3195163)) (node (lf 14966841503) (lf 35738289045536) (lf 125909249589412) (lf 12885426183)) (node (lf 12416508069) (lf 7315628109) (lf 892977) (lf 12080242740)))) (node (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (lf 129205167055019) (lf 1958095) (lf 1859763)) (node (node (lf 1728667) (lf 15302574166) (lf 1728667) (lf 1728667)) (lf 3691421747) (lf 6241869907) (lf 9445881521099734106302)) (node (lf 14698127515) (lf 1564735) (lf 69825364418591) (lf 3244351)) (node (lf 88521357631641) (lf 125907840344261) (lf 4501501009324950700074) (lf 13892780056))) (node (node (node (lf 9887797112474236461060) (lf 12885549120) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390292621) (lf 14698586323) (lf 1144050110474928310)) (node (lf 12147990677) (lf 29140413874196) (lf 9224371956933029675162) (lf 3195139)) (node (lf 121506840682645) (lf 69823216672799) (lf 1843297) (lf 3342667)) (node (lf 7084274890716363292816) (lf 972891882211819716) (lf 7315497005) (lf 13892812828))) (node (node (node (lf 1302673) (lf 16912449603) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 990910679573217428) (lf 17114816747)) (node (lf 12282175639) (lf 135802505322663) (lf 68725718556701) (lf 3244303)) (node (lf 4228112407) (lf 140200551866527) (lf 9445746397716005126304) (lf 3309935)) (node (lf 15369347237) (lf 1794255) (lf 13503584176538449985582) (lf 116559775957036))) (node (node (node (lf 5436219409) (lf 15034081376) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 140754468946140)) (node (lf 119307280490633) (lf 12416622745) (lf 139103053717709) (lf 3178785)) (node (lf 35736342749213) (lf 141300197744825) (lf 131407143526567) (lf 14227767303)) (node (lf 12416508041) (lf 14832771277) (lf 974947) (lf 123157382692916)))) (node (node (node (node (lf 73735) (lf 13423296570) (lf 73735) (lf 73735)) (lf 1417261) (lf 12396644407632502292496) (lf 1040503)) (node (node (lf 46731190542357) (lf 15302656096) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 6376087579) (lf 9408965512754617893054)) (node (lf 18143888236565) (lf 69823350956091) (lf 123710025195735) (lf 3195205)) (node (lf 123705863954585) (lf 125358017413317) (lf 15906726059) (lf 15302066200))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 130303739125901) (lf 1794259) (lf 8389615707)) (node (lf 117108525703317) (lf 101167217918100) (lf 53332555816989) (lf 3285391)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 53332622934048) (lf 3244381)) (node (lf 2885984291) (lf 972891882211803272) (lf 139104127639725) (lf 15302098972))) (node (node (node (lf 1695903) (lf 14228717652) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 1761367) (lf 16846119099)) (node (lf 118209782161559) (lf 9076653869361651925142) (lf 123709890978005) (lf 3178773)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 1594332548849745954) (lf 3277179)) (node (lf 30239724199971) (lf 1679437) (lf 1076488969238724782) (lf 15436447788))) (node (node (node (lf 14026940553) (lf 1884367) (lf 14026940553) (lf 14026940553)) (lf 35737416605713) (lf 123709622509769) (lf 69827243663423)) (node (lf 7969822190145161576596) (lf 279255615845777434) (lf 9298167940976811344076) (lf 3227941)) (node (lf 35736342732825) (lf 1153027620231119024) (lf 1108016365720846502) (lf 1884167)) (node (lf 101166211170440) (lf 13758931085) (lf 1007667) (lf 139650057355316))))) (node (node (node (node (node (lf 548899) (lf 12214460470) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 663631) (lf 2023651)) (node (node (lf 1269909) (lf 117661971955796) (lf 1269909) (lf 1269909)) (lf 106114751783085) (lf 119311307448473) (lf 572022031244836926)) (node (lf 50031738724379) (lf 138001528610987) (lf 9298167940976408625308) (lf 3309863)) (node (lf 35736342700049) (lf 565315) (lf 1925227) (lf 98966247473176))) (node (node (node (lf 1188959098322862084) (lf 123157785346106) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 59926672416805) (lf 941365585509941392) (lf 7986667575)) (node (node (lf 46732801187861) (lf 16913301628) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 16846135515) (lf 141304291885280)) (node (lf 414347110381682700) (lf 69823350956063) (lf 140202699612375) (lf 3293511)) (node (lf 106113677893777) (lf 126457663258823) (lf 9224444023324234498218) (lf 98966515908636))) (node (node (node (lf 253969) (lf 1638467) (lf 253969) (lf 253969)) (lf 1062944631225090188) (lf 46734747664404) (lf 8255266875)) (node (lf 30238650343447) (lf 34638307680279) (lf 68725987057749) (lf 3227913)) (node (lf 2214846491) (lf 140200686117047) (lf 141302345490593) (lf 3244383)) (node (lf 6644129827) (lf 745539) (lf 1135037413930598604) (lf 100067101294636))) (node (node (node (lf 2214731789) (lf 16913072252) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 531476438915268630) (lf 8389607516)) (node (lf 144128933447761928) (lf 12416639157) (lf 139103053766813) (lf 3227927)) (node (lf 14966579355) (lf 35738289045536) (lf 125909316706469) (lf 12080021511)) (node (lf 127005875364007) (lf 6241755205) (lf 909361) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 1712335) (lf 2056403)) (node (node (lf 1466519) (lf 138552693194836) (lf 1466519) (lf 1466519)) (lf 106114751766673) (lf 1008925627771322520) (lf 141304358756543)) (node (lf 102815008792731) (lf 1126004372998013082) (lf 69825498701911) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 7449960547) (lf 10201096216))) (node (node (node (lf 13490135177) (lf 139650460008506) (lf 13490135177) (lf 13490135177)) (lf 486415151055323148) (lf 6107603027) (lf 16577781975)) (node (node (lf 10537345173) (lf 139654889193596) (lf 10537345173) (lf 10537345173)) (lf 29140480991253) (lf 14967070875) (lf 141304157438144)) (node (lf 121506572230805) (lf 69823216705583) (lf 9371954918371161129118) (lf 3244363)) (node (lf 123705863905425) (lf 110514274869385) (lf 68726792478765) (lf 10469531676))) (node (node (node (lf 647199) (lf 15033172035) (lf 647199) (lf 647199)) (lf 3288719399) (lf 117112149942421) (lf 16980599019)) (node (lf 10256777031044749778950) (lf 531454995955236886) (lf 68725987057693) (lf 3326221)) (node (lf 2080595991) (lf 105015911309471) (lf 9445746397716005191888) (lf 3309923)) (node (lf 10773132750418740527108) (lf 1695949) (lf 8523735147) (lf 13423181868))) (node (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 9076798002144061571222) (lf 141304224653533)) (node (lf 17593863929864) (lf 12416639129) (lf 139103322218701) (lf 3244315)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 1062975421309026468) (lf 548871)) (node (lf 11208532105) (lf 6241755149) (lf 7315529777) (lf 13893009460)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 102266259734699) (lf 1712209) (lf 1728691)) (node (node (lf 945853788618670228) (lf 15436791894) (lf 945853788618670228) (lf 945853788618670228)) (lf 3959857203) (lf 8255152219) (lf 9445881521099733975230)) (node (lf 120409073885339) (lf 35738356244535) (lf 105784551419033653416149022) (lf 3277119)) (node (lf 106113677910173) (lf 125908377215173) (lf 16040960235) (lf 116558433779736))) (node (node (node (lf 9887797121270329483268) (lf 13893107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130304007577771) (lf 1745107) (lf 2056315)) (node (lf 14295474325) (lf 3557064724) (lf 1810525) (lf 3227907)) (node (lf 121506840682637) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3211601)) (node (lf 8265006124671624773776) (lf 936859236700815496) (lf 68726792233005) (lf 116558702215196))) (node (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 972894631594852500) (lf 17114816731)) (node (lf 14429659287) (lf 135802505322647) (lf 68725718491165) (lf 3260687)) (node (lf 6375596055) (lf 140200551833775) (lf 9445746397715736690848) (lf 3252619)) (node (lf 15369412773) (lf 1925327) (lf 140203773485287) (lf 117659287601196))) (node (node (node (lf 10805715085) (lf 1867855) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 123709622509781) (lf 139105000063196)) (node (lf 119309428007061) (lf 12953526425) (lf 121510330736797) (lf 3277089)) (node (lf 35736342749209) (lf 141300197744801) (lf 131407143297191) (lf 14362001415)) (node (lf 828759099600830600) (lf 15906513101) (lf 974931) (lf 15302295604)))) (node (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 123709085556937) (lf 974935)) (node (node (lf 29138736029701) (lf 15436873824) (lf 29138736029701) (lf 29138736029701)) (lf 3959840803) (lf 6107586587) (lf 141304359002337)) (node (lf 144131132739452940) (lf 35738356211759) (lf 140202833862875) (lf 3227973)) (node (lf 123708011454623) (lf 1630279) (lf 16040943843) (lf 15436283928))) (node (node (node (lf 112711552966797) (lf 15302393920) (lf 112711552966797) (lf 112711552966797)) (lf 130303739076749) (lf 1744981) (lf 8389615675)) (node (lf 117110136316053) (lf 828761849185206420) (lf 68725718605909) (lf 3293443)) (node (lf 990879889489084564) (lf 106115691405471) (lf 53332622835744) (lf 3277149)) (node (lf 3422855203) (lf 647245) (lf 139104127590605) (lf 15436316700))) (node (node (node (lf 1695919) (lf 14362935382) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 52232641470487) (lf 2072701)) (node (lf 14429905047) (lf 9076626847213796245654) (lf 139103322218715) (lf 3195157)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 15504023779) (lf 3342715)) (node (lf 1324083581831888902) (lf 5436448837) (lf 1144045712696787118) (lf 138550008840236))) (node (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 4362477613) (lf 123709622509721) (lf 572024230805094494)) (node (lf 7969822186296669536392) (lf 549473243359494186) (lf 8265136760400524181660) (lf 3260709)) (node (lf 53328528777241) (lf 1153027620231119008) (lf 1071983720075411622) (lf 16912449543)) (node (lf 101166882275464) (lf 15906611405) (lf 811091) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac291855707ea108c45f8a9692970a444a54a9f86ae0d640304a9d8846155a54dc0dd02012a6606d8060952f25f434b469b8052020a34cc69b0c0a1a6254ac2f707092a4e25b8a8c9523199c547c5fb08852a362d98668951700bc0fe4a89885a1192543c1e30bb615f2542c55f0af5141e14883848a03141c1e88500950717e41594a818c72199a53fc0c508dd29f64df82b294f70314284846e94f3168c10c4a778392255404c8a75822604fa539c02d03fd29c6218850b08c129be31c868294db00e40d0814494d71d6435880088e3f1d5c38f4a69849e0b2a533c1e514cb00bc0ff46c78eae1b1a4a6c2eb1299298e2388473087214ba530c0a7146728cc1594a5f88b2116c219848c94bb18fc52dc4cf0ccd296617882c294af1cd41e64a5585460b02529c295059d2946219847908a9293e27184b4949b13b4241845a929f0b7c16e826f129d292e30985849493028c0774a4781de0ad401281c903ed2916500894c948700bc0d180af0205290601783b8947f131c2224a3d874627942bd856307b528ee2fd844494730a541584a37818e233a51ac2b5146718042224a318cb619741ed4a2f8192189c1664713851e0a1c030428385061c4c0294a2d82fe1502369c6d300a528ae05f82bc9453030415e4a2783ca0b6a512c1d705e20aea511c1d90581288606f82de943f188440b472f8e5e0f3250ec17d06d5286e29b80e89433062c0744a17862a0b6a50ac1a30289284e306856a9423037417782dc941f028c2234a0d872a15a2505c27f06e12826326888512fe28242df88a894131934454864d110a25fc504839510d128263068568940f16fc2b547318e7e1af61e686bd0e61281601f8248940709a410d48c98c1a158446486709403031407448e7833a239a4d5c55f135527fe2d988c293fb007c01082ce93d3138c4f449fb81460ada4fcc2a706760c324fbc3ff0b3a0f6a4fac2a3057527ce029833913e31b5c3a9871693df05844f6c07f00c127ae00480ad0d621d6436e49e9886a11624f3c64d0abe175c2dc857d0d2a169c2b581e30682075410b49e58a3a278e21c846a93c3036403049df83920ac24eec32306d1276e21a845293b315842b4472b87221cac3ac871a8d671acc39583cc93af0a5c15849d58eb61ad24e9c6390cc92746136830a939f0e8c4b086130b012736036806b06dd272e0b384af0a5d272621684628d0f180422346858d0e17cc34249c78c8a0bfa4e2c5f90bfa1a0a4d2c1a3134a20624e1c1a3034a20f24e0c625065a0b324acc1b112b1264e2448992937f17f433349bd935201844ddc10f069e0c324d4c20f1351266e107899a93730a241bd826f03fd26de1cb8568936b183433b49b38c660b72485c6a1121526c61d18474935f083c03049ad82262492396c72d079926ae1d1862f0b0126a61a6830a934f075c15f49a58556044c4b949a386a60d5403049a18ca61964353499f8d3e2676291862b0d2d266e087806093331ab433a4997862a0c8c4c8830c932b02f427c843308a9264e0d280fa9323194c32c88ae931f0d7c186495d854e043c1a7895c8d871b0c39a4953867a254a4c6c50f0d05262e0ad8973861a0c440af897293130a14030498786a20b724c2c1e1069a0b624c1c61308a9260618a836c92ff193c32883da92fb0d241a5806092f7131c2a0497983c201824bbc489034a04024bac2ab061925ce135806092e3157c2b4496f83b225b62e0856a92d70e5c4b4c55f0ad9259e0f281fc92cb12d41ed49638c9a19c21b3c31706cd25861d1862f08e1257e31f86668aef15dc34e495d85ba256e302830c92b31a941c24957872e15b24aac2950569254e19f8060929b07844a683430c160b824a8c265129f057c030494d86860b624a5c28900c125261a0830c928f10d422a49458c2602cc22b4943885a111a4a0c62b08dd24fe1d185808ddb1d6c376493d854a24ee05882bc92730a2c0e982f103ed24de2e08672926b1324225493383aa07ea498c487125f02cc07f470b8eb61c2a496c1d30fb524ae17a82f70fcd24a61cb83b8920f241c3f5492790da0182492c437012d248e34f883c924320fc0d8889c8e1b1bc43a9870c923f12240d88100923b02fc24380fe92370bd40eb81fc923318ac3494917865a1a0a48ac053079a1b4c3ad872c92270f6428149118c2611342b6490f89da1152486c4f90ce9242e326867292130a9405c82bc920f075c43149058992061429e49038ca61862480c55f0af923fe0be837091fb142433f48fb886611ba47cc4f90ced23de15081e505b616042c1856304e6177a47ac4350c3123ce0b284b491e313c427083da91df10cc23548ed816610dc22a48eb89aa199a474c1c90401239e0d7806091cb07242b546c580a6009c36887590d89238e06082c091c300e412446db80a61b0c36d48df899e14f246ec19f0366018246dc2ff0cca08841b448d9852e0aca46bc21b048923560c5836a91a70bc41be48d1887a1862467c00900a61ad43ad86d2919b002435cc6b90d6d232e14a82b29193137c27783da918f015402b835a918b00241e686b70eae1cba461c63f0cc91c4e36887590e2523061828244917f195432b83da917b06a40cc8060917706ac1c048b98c4e22de06484648a23032c288832108c6180416648b5897a142c29e48b3872e114a458c27f06d1) (ReplayFast.packedGroup 6 0xac25b8a610f5900ae1d8813702720a2c0d58975096e257c19d84e1096e20841a1803900561e2c0518a35039209244fb824080570cec4108343087e197c015881c82730ec409b883711e204e45568265051a20dc1d884b700c20d3c562413982722064573c2a715b7196c109830a955b04dc41b88f1155a16ec41f4aad906e12dc5568ac592be206209bc137051604dc32f843f158a0ec456d82eb06f60df40d381970d4e01843168ae583c22b8e15482da95b7197c21f8ac515b60d0a4bdc0a3146925d6175837a826f04dc40c8139896e257a09bc65f087e0ec457088450c3a18e441e883510621db456284b70cc616c42d58137027218e4331883f0b520a1414681d5142625d209cc639062a0d341a78a6f0d020184289850d0ba2018c48a4137907a12dc32f843f07622b8442286390c3a198c2d482a7158a04e44bd8ac709fa100450283f5039204da4bdc639062a0d341a7868100c2178c01c897b02e20fd2570c2a70cb20d442fbc113061904de51a813701461e321d8ca93076217dc3e74adf8cb6165c2ce86950c160c2a37ac08d01f517de2fb86f5076212dc530895f10b620743d888f10cb62b7c143828f12a625d256fc85b11e22ab42dd8862955b23c4109865b155a091237ac3b115261bd43e74ac983b607fa37ac3b1096e257c37a881c8a93152402946f58bee0a2c37a48bf8c561a7237ac5f70cbe10fc28081390dea2b240d388be935f28141cd8570917f00e41fa46f58cbe10fc5628adb12a517de1d88832831f014c0c785498da21d6437a44a58c5e24021fac113027504de09b81a1032a26bc12243b1952612dc25283f5076222fc2a487cd0fa21f4c3c280a315a223c42c38a35088a112c2fd842f003617dc33148bf8bf2188445f855703561ea22a4c4b70a922b465308783014628d4222844b039217ec1c786630b522b362b887bc8a9312dc2a48789157f028c53e454985161522521c05700aa0d8245dcad1048915260d584b7087e197c55f8a430a922b3445d86a315af257c3c5882f014618e451a844b0cc607241c78ad4959b0c5414a82cd12be03143c580a3145e1114412842b12c220aa2a4c295096e11f42a48381062a257c3c58a2f10492afe20784110f2a028c222844b085a0e3c438847d0769290e27081ab1486254c47882130cb62aee155830a9487108c0168aba876312dc1d88a4314c21e9255ec5d70d29290e2448a428763197c21f8a99076222fe3108ac3143e202445f43b185160ec22abc0a7056511ce209840f0aad0ec632f843f15320ec456e446d88da182423946fb8eb61bea521c2f71485141631783a308e50ec632f843f005612dc4af8a6107622afc1e783d50a090ec625b895f0cbe10fc015831509122a6409c8acd12fa254c55e87ff105e142414a82cb059a18e434081db018a17344c980fd10560dd4414855f0aae0ec42bf4acd862a104c20788090aae0a541668375018a03f2015c4891532108c0158abb0946155c1ba891f0e57021408143f59526129425b8acd07ea1f343e887c70f0a028c4aa8445089617ec217801b0cc616ac2fbc5b10e560f321fac4b707ea17dc3108789146f028c22243f585160fd24bac061021e25d21faca3715ae197c21f8501034e0a3c01c802d027204ec04184a907ea13f251bc65f087e2b1425b8adb12a60c544af878b0ffe209c40d876b103e25f4051829505960b344178a35089618e4340801b0376198c2f185d112f6062451b4adb8cbe10fc2808057034e0a3c01c8139027612a427e83d307fe230446b4acd8cbe10fc56285011526129425b8a9915b61f1c3ec8621052a257c3e48acd15be0a4414482f7005e01841bf810f0d4e2684187830d15c2182c07c8a7902d61a7256fc4b715261f64310829512be1f24566865f087e2b7a570c12f12e92b3618a8acd05961f5c0ed87dd13561f6a56dc4a50516129432f843f15b62b7e54c8add85ee0dea4f8c9f100a51b5e3a986d695b70a2c56d865f087e2a64562897d0d4e2a5256dc65f087e140454c828f005600e404183f509fa12a456cc0af02752b5e32f843f0a0212dc4af813915921e2c3ff80a312aa111422581c90bf60e3c3318ad58b5215c44144ac98a022b14564812d032e0184107830f861e18441844139896e026409c8a35088a07242fd8ad384922b462d48662943f187450f4acf839207ea566c31506821f842878a6e95932b2456683ff09f92b365628501159213f4200813b1597266c1224ac985562b1e25384a906192b161e783d509f92b0e30f862110192b0601c813a957f254c3d54abd862a29bc4a9882e9577020c20080390a092ae60518782956f0d041c048bf88fa22fa55ac06b0d892ace06282ce956310b42214aaf8cb60f6a556c13115570aac1884aa98bf6198a553c0d708dd129640084b7094a1e340518955088a112c0e485fb071e20fc33185a90ae11296420802f15261f2c41b84b7087e197c252883b085a110c1c7883f0a8707544b444a58a861292552c42d088925e616e82db01b225e2551c0d5154302bc07c4a99834606c428044a5890218bc1d18aa109fa1294251846a947b187445645d9818a118a2a1c4890c5e0e8c4f28aa1077628f41ed85430846176454c847295430fe41fa83b491fb18bc1d1855f0af611cc2e688fc952f00bc0814343868a0d0c03048bf8d46)) (q (ReplayFast.packedGroup 6 0x3d4213855084df09bc0fc47478282021c0a245778cbe1a9a184c5350d4d08d61d8895283e3131c51a40f7935e08d418480f7106e07c440c8a31107a0a1445e41f1869e01fc15389bd131218140ae894f03e20b8a1a7c07f12a108d64d7823510320a5c1a780f7146220f42bb878d0d87028c1594235869e20dc0158309046a0504087828d13110d3e1a7830901ee20dc361828d153d1b0e40c883510621db4422854b8c3a162c540434f8612099407b8837069e1b0a184c54b0f1a028c5658ad30a961e3457587ad155203dc41b82a70e8e131c41e88bd041e044c184474781ee152c3c68aeb0f5a2b4c153883712f607243a385a915da211432c85f695db18e43314ad38a961e340518acb1552057c2a5878d15d61eb407b883706a20d344228061117a18e403b883d098e25ec0e48ad29553152c3c680a301ee20dc0158aeb0f5a2aa456582a715ce266c4b2803f04720f6c08b830893371d1c4cd896495d7028c26a8a7c9553152c3c680a301ee20dc0158aa91597236440c4aa9869a0d3c0308593807225922a5c54b1032164c51889c315512abe00d86b18012074435887590df1164e2a588190b262aa63d68a9989aa257a2c9c54b103228c441e80f70b2615de2bb895f106a20c43b6858b89a212fc14b82b3015211042c545778c36187430f88451076210406e847f0a46250423686170c1e15dc171458b8c7e0a5c3018665056207042c588c48b27152c40c895f062a152c40c863f01ee20dc0158a99153e211430e863f052e20c43b682b3015211044e38603056206f42c9875095330c5440c8039052e0acc04c813d11770414180454b8a9603dc4d782a7106e270c0d08195098e26f403086370cba196c10783db007e22ea2a5c54b135f1eb435bc4d514c1152e41b802b0a9626bc4cd86b68a9703dc41b802b069a0d3c2a540f7900203dc3d68a47814e232a183c1d50ae103de400883510621db4156811b01ee0be418382d910310c1e3c6883700560c1c523823512ca20dc11a80a312aa072454c8247041e22f441e84c708960e3c2b8883e953320dc11b830f022e1ae441f4a478f1a028c41b802b12aa07243a385a9133609044b2820f117a20f44d2c4c7155228fa4cdc03f155d259608981408e8f090c502821307b61cd615586ab822619741864307906e00ac18382650d550c1e18a878d060e05c405182950c420b2c0ed8a46860f1e3418a80a3052a188441b88350eda00ac51782cb059a255406381c9134a00fc01c89a3108a18e43408a6f0a120c1c26386ee860f198c22285a90856090c182830704262592377c25d037612fc28b87470eae1c140ef40f78236200407b86ef103220d4418876d05b318fc14a86210566257c22082d90c051bbe41b899b046a1bbc03f8195131108d601f823515311bbe01586b7815e051216cc8d901520a5415881c100121adc3ab86ef0d821c6439a863f097e134416c83cd0656164c0848302933720c43b6899b15962062574c0c503b60b3a565c63f052a18844af82b3015211043018665056207042d587518012157436087190ea1266e41b899b03420654030820f158b044c18749af935e0ec4562803f04722a62562cacb0281266e41b802b076229dc4cd803f135e266c557c23d15330aac187830b022e2aba4cdc141133609024d7c249007226ba549c65b061526be1218a05041e084c155806107b6043c05780d3087a025a07bc0f7062a046c40088310eda00ac4d78819148b18844af84bf05b128c6263895e935f099441b86ab8d561b0e14680608d73170c2dd83da8d57057c0b28141007e08d41558a3106210b6631f8295059a0bfc18088d9056206f40a780a9026f042400486b90ddd03de16c8ac5100203dc41b865f026e06940d089a30d5504de09b880085b3200418a8621106a20c410e84bf09a21b0c40c829505b11b0e40084c7138604de07b88370056197c09b89a30d510b6636182ca826f00e453689a5013207244aa40f780560b6409b89af0a6a03dc56249af85b20c543108837107a257c40c89af02e206842a089a3108a18e434085e30cc526be18a8621052a20f416581db05b2257c40c8837005610fc53b89a50072268c422863914de143c331883b0b52210441f89ab135d26960a08711860a090209bc2d9062a0a5431088370056257c40c82cb059a031409b81c914ee255415581a10132044c04b860f13490b6618a82950c4220d4418821d0056131c25f84d105961b0c40c80f705b11b0e31f82ff056219940de82550b1a082c1e686c30e2103de4e1883d062a188441b80f70a1205b4537884506a6152e03083b1815e29b207bc5530aaa122407b8a6d028a00fc21342d98056270c18a82950c420b2c53b813783b607e2015ca93076200ac3e581370f4a029c25b8a7c826f12dc09b8abf0f0904de2a58a4506f212dc09b87d3015e0b62522c4b7026e1f4c54c878501460bac1bd8171034e065c5228060953312dc09b843f0cbe2a64176837a8a9712dc09b87d30a960bac556c29105120dfc4fbc19700c1152e25b813705d60df216cc2ed05220a2403080d901f207cc09cc2a905b104de19d895f0f9100ae1d8802b026e0a2c09c40e18c66038416e44a7894e128c34b41398272197c21f850105d6152a478c61105b5152e1bd854b06f904e619d8347096e2a044af882e826f) (ReplayFast.packedGroup 6 0x203257bc57b0b0209c42994af58972131452b4af38c462632578c6bf0e4a0e82568c50d0a262452525ca4b08e91c364108ad084170424386820a95df0a94575c0b505792b7620c891495b7164456bc0090e1e082a56ac3a30af62b4e309846a95a319d433c864f0ca217141ed4acd8a121a5a564c56d0ad60fec1cd4ac58c4a0b2a55bc6290bae15ea55ac60f08a92aae42788730ef2233a554c27b0b56245253cc1db059e03140fac0fb03ea03f253bc6db0e99293e2eb85630b4d291621a851f13dd290619d8a3585162b724f8c2ab15b60f6a4f7c65d0969279e236846f0c5e0e9a4d7c5610c3126a608b865d13f1256e14c88cc92930ffc1fd8458924b197408c830c91ef19644a4475f8c16256a3aec2ab12491d6e30784568eb3185c22c4757852a0b323a9c29505951d3e32e8119155515fe2bf86070b051d2e436821307b51d0e31888f68e67189c4d747198ca226a21d4c41107510e9620883a4874f10441d343a188120e241d046c18e321b02384c7190e111bce38c86f28dd71c6437546e38e321b8a367c7190d9d0f363a583cc80a71d2c02940098e960022393c74b0e4d1aee3a986ba8dff1d4c37f47058eae1c1237ec7570df91b9e3ab86e68dc31d5c37047258eae1c92396c75b0e591ad63ad86b48e3b1d6c38e46df8eb61b7a365c75b0d951b463ac86d08db31d643a1464b8ebe192a36ac75d0c9515763a7855c879b1ccc1e640538db2014a368c6d100a51afe36a805280131afc00446bb8d760022360c6c1001123de17388f692f30bbc4bc49cf8c52279a4dec2a7137914463138510931701744c546c5803a1b124e5c62f139d27063148a86935310d45274985854e26a24bbc2a71309246e14d89c08e8f00bc48d40cd803e03320efc02103bd15761c6855c87230e1c1c845d5881a175228dc40b0a35145e20585168a33102c28c4027803a009a1d0c02307411076203841c81a3007c06840cf803e033a1d8c35107611bbe20989ee884f103c2134429881e10a2212c40f0849177e13481e88bbb10542ee452f882614ba299c4150bbd14c620985328a5b104c2964275882614c20f8c26d14f103de20989ca81eb03dc07a81f104e91b5e21180608aef28ec333454b805e21a21c1c6a307050b66291855284eb1adc3b187af0f661eac4af82d90a96131c3d487c30f760d1c46c86a30706028c176878283e303d40f886b70f6907c607b81f101ea09d43a380f70d6e1ea44bb86b701ea1f0c3a38783014625540e4857715da112c2d4838f159915de14a85770c72028c4aa86b70f661ebc3b184c70f761bbc19987bf0f621ef44f887b908fa1b5a4f8c0c9128603a4075801b1569275631783a30af526be216899b8192118a4bbc6b7156e1a8c3dd84c715a11d1e07b874705da254619d837a8e8f03d43a380f691fb0e8c520474784ea1adc3d4829505ee0dec18a8953059600a456446d793562ba447e45938dae014a2c5c00913aa1b9213ac5f90c42155c3d4410d8b9a1a7207ac0f5021a1e54051827511b220821d8c62d0cb21a72086c10d01ee00ac1d88974866f27c419b43b18b260d0a13ac10d01ee07c619d8974821b04344048621052a03d43ca80f70056028c3b988490236101416c882112aa07c443a8413081e155435188850aee0724377831512ca0aac562823d02260c34509887883e307242088413098e28fc225842b0bf610b41c7823510e216a443c8113027e021423a86070add043607a81f1021a1e243ff816581462362086c1f102ca03d407b802b076203dc1c086a3052a188407a811b13fa25dc086832d0b1504363108295023603dc1c086a313fa25dc07a802b0f16028c4aa81c90e8e00fc01c810d0b9a20ac13a80a312aa072441486b98abe15aa13ac78b0146255401c81c9047a2074108806110521ae429089508423078c13a410d8c72188433f8509103a20ac414895107b61ae4121810d042204fc030808502dd25462af8115027e022c04284b512a21814030856d03c607ec1d785808ddf028c31c829513fa0b2c3408a6f145e06ec12e81df0dde1c0c225875b00361ad635a800887630ec44be859380721d1a1d8c3150a6a046c14a862113fa25dc1d8858b91b22914051878e876318e43108681081a0a542bb8a6f059627f43c580a3145e25543778ad683e303dc01583b11336259411c8ac482cb03d407b802b02ca164c2c5878b104e028c26381f1147e112c0e485fb071e2b5411a458b8c420a544fe8a3112be213c439858a8b27203c51887fe82cb0ec42c98789101e266c05181648b2729dc4cd43b18b26254a07ac0f7005603d4202877310920ec440482ed06f60d1c19d88850a9620821d8c8490ee6101408d83b105b220821d8c40f08260ec44c4c5510912216a1d8c65f05ee0e141bd826f86821a9a07ac0f7005603d4176837b07620d0a07ac0f701ea2b72086c10d04de01824bbc88310ae0b6441749518a4205ba2bbc335059a055c537426f842204541ed4235898e198a0b2c1c903e103d607b802b076225f411a831505ee0e142bb826f01ea026409f810502ca0d84135824303aa20a414b863f060103d611a83b112fa0bdc1c2857704de1d1c01f895100c205b40b28169027e03d44bb88d91039254617b826b048607544dc802f10c509be3a3803f047e09bc030816d02ca04fc10080f5805e))) (q (q (ReplayFast.packedGroup 6 0x5a416d4cb18c7219fa657c65906a21a52656c45708aa0fe41ce4cab854a02d415f4ca983c20d5c16d4ca7886e021422c4ca5851a2382651c1e505bd32860e588cc993f16cc4e94c9d85b607fc0168342980b07942be82db05be05a4602442987ee10a264dc4c70a1e18e4331853b0bc62eba64cc5cd0be1325e05a87bc992b194c6374c9395de1ea2648c4b70ce9323e2e6857e991b20ec13f87d6991720e413f87d49913210413f87dc990f20fc13f87da990b02e422a4c8384d608622ecc5090bb12d563128b550da63206289868298ff1054209869298fb09fc3c24c7b805a08022cacadd0bd2165263cc18d06ca0bfc0de824d119d31de05e848708b531d628f86570d2d31ce26a8aa480f707e403d81fc98e3029c04d879694b718e452d4a2185522882637c2a3061931b63da83da93db1874191868282b7056c4f645838c5e0e8c2c14c6b8ca619745ae4b658cae18ac5b24c69854a0bcc49d4c67887a021c25a4c659476198a631c4bd0a1a14f2170c2f705220a241a1806101b20b82630c0d51261317e267809b14f930762618c1c98bb17f4332495985ee0a2c4ac42ed8c620bb262dc4c914c1259e177896698b301b44f94c5785de03640804c5584a2150429e807502b21afa629c7050d7d31460f2863105de0b6a4fbc1a713ed2e5e0f28b96988720842738c4283df07bc1db4c4f8b8231360ea86b89897034c07c4c49854a2e9a623c13f027610040214c4585e22e360eb8b8c952b068c54a4c4389f60f6a620c06f00d614fa61fc5cf0be130f60e588ce95530c8455484bb0996303a61dc63b0b5e1992554c6670cd218f45544c3983160dc261bc281155316c45544c358e8a1462619c0c901da052c5174c318976132c3964c178566305c3334c2f8a4630b621d846a9857062c263853c985318042324c278182243a612c0a10d69308e1ef8914984318942c081db0ea5307e25d8c1d8c7a199a60dc6670cca0fb425d872e98330da41b88bcb063e063448a4c17813212dc22a4c15856e0ac404f895a98271ae40e482b698230c941938914981b16ac6064c0f84f62aa448a8c0d8c761992605c5d10b9e2452604c42d014628fa603c17f11bd3016346827306b9300e21988b29427284c33b4c01810a11c25ffc5e915ba19043404a6388da11c4531861702da03825fec1d305752fee16d83150d092fe61cd856897ef1b44364803497df19045f74bf5885a11825f9c32504f60dba5f8c43308a52fbe321891497db02ec15e4beb89c611525f4c6430cfd2b7620d8adc97cf0e44360872097cb19445f1c4e30ce91c3638687c897c3069c2834bdf8c9e19ca5eec2730bb92f6e0bf80e897b320842dc85bf07b52f5e2af858097ab031428489e697a7185c22a4bd183ae29625e7c48708ad2f363ff863f10292f2e1908bc982f20daa5e3c6e9019d2f1613482188bef0aac2fb4bc3852a0c8c1664bc183a627d2094c1230252054401b86cb0da52efe392872e977b03a453d853c9777182c30a857a8daf154c2ac85250dad2ee604d82b293c317f434042ed85da0d0c16d82dd03ce27825dbc2a105d20b7a5dac29d0d692ec61cb8bb10ad92ece29188ee9763184c22b4baf8c46143c33f4bad85fe0c042c681090de6295a5d5c2a505792ea606f843b12c12e9e05a82c0974b02642234ba3887a0a9430c4ba189aa2a025cfc4c70ccd2e064398b80973b00cc103822e973702d43df4b9984ae08ba5cbc829135620725cac14902ae14f20a3c31b06d6051c180432b8536031c1954b938ec61ebc48a4b918e5a2d545938914971f031c0744b8d854a0aea5c5c1d905752e261968680970f0c0c17f815102112e162e9868097071e0442b891497031de4427891496ff061c1b84b7d8b9e1a02398c73109b1053e0a7830096f702d43dd4b7989a22dde2d8866296eb0b941508b490576076405a87a496e7101c205853a96e30e2c1c3844296df27f43b44b6d96222ce448a4b6b8fa21d943e6891496d321dc428877b12292d9e504867496cb10e430c49b18c5e26c21f8c1870d7d08a6115822907e200d25b1c5fb0c8e19245a08a5696c305dc1b5432b86560b325afc5cd0b4d2d7644083da96b721b41ed4b598c3e27225abc6210fc52d5619a83330da52d4e4ad872e92ff1e544bf4b51830a0daa598cb31088a2d3e5a08b3e969b2cac14d8802969712e429e401d803e00740764b4985420b9415e4b478d421a944514923924621125a2c407081614fa5a1c419098a14ea5a0c44507ce111a59fc6bd0e7e136a39dcb310da2164c39d87490a2e10b44a1844507ce136a59ec6b50e05041e217810709822cc42504b3b9662145a59cc38b070e111a59bc17706360daa59ac5c10ced2cce0bb815701d12cc6217849308892cbe28780d08b17162c06841938a92064a596c40d081619fa595c38b071a180a594c645065e2c9e2e88680936b26d42b74b258b9a15f2591c31d0d05087e10f89c6964314fc2f48684963f10bc25c8444963b041428484b49637193c2dc86769633080c1174b17863a2872589c7a50fb22c4c3eb4b15906e0f6a589c42d16012c4600f801d01d52c3e19283270d7d2c362df85b916112c2e322831d15e52c263f783da960f021416f4b05831605f43dd4b0390120f6a580c09d0992111257fc0910c312bf63228af295f70a8415d4af995e6) (ReplayFast.packedGroup 6 0x256617b81cf110228d44ac8171034621d43da808d152a21c4287853d10b613240178d56952b10442098d8108d92a162c2887c8e531b043944a4b949621f20f9c1f31a8915360d18a3483e7153440481db03e6262441041f38a9a2a140f985de950b073c1e78c6b0822017c20a830b0c2a15ec0f44989839e220414d8d5b05951536175887d076b104420a81e505b618542c24237813e1b020e7c87d039e221431481f390f2104420a8a84839f08dc41b865f081e104c33d8a950d4e07cc0d881cf0fde34ac436802b131107ce43c867b0cbe2a543538237106e34ac43683b50a9a35ec26a87b5193634ac4368a950cf6197c35383b50a9a33ac438842d10b61e5411b88370822103c6bf80a311b2283c410838f076e009407580c50192202419d813903e60dea1dac87910b6104420783b5071e34ac4368ceb10e210b43ca8237106e283c4a187ef01322f426bdc8790c7208dc41b86630b661f4c14580f5188a1fba64dc7ef05e2326a695c8791af6216c208840f1a5535ee33d865f152a1a9c241885a9aef0a2c07a4a95952a1fbc0e7c879046e20dc17881cf1aed326e0eb8caa98e7289443c4a959af608dc41b840f082600ac54a8871193621d42aa8d8303561e543da80a318e5360e2078413036215526c0c48110b52a566bd8d7f046e20dc54a8293052e0a544108809067618cc16d81e510f92a566bd82370056155c3da8a951b021e5254acd7b0c7208dc41b840f0826068c2aa8875046a16cc3e9828b152936063618d7a9aff08dc41b82f705d61e544048d7d8146232a6bdc70110d935e64388ceb90f235dc64ec62f10f91c06380887c83df33ac208840f03dd1c06208840f10f233ac42d81ef872e07bc4b541cf83ae197c1eb83cf0c1632745c585ca8013002438081ce846f08dc43c4d7383a6312211bcd770c0e197c1eb83cf1ae6075c11b85cb0ad508de6b58809046e208418b88c3197717b41b442379ae6075c6bb8607046e35e42d48cbb1af508de302860b04ee0da464e8315046d35ee52a809913a6221431588711286349c4364d7980b20f3c1248c49008135de2088415150a21f26bac63110f935ce43c887d0fde104420a855f19d634c42bd81db03ca18a4404888506461d4a6b8c4bb186d35be0ed8cea9adb20246b5c87d03ca33aa6b4c01710921dcc202836b0eae1d4c0a48d678376233a6b2c1db1a8933ce2d88cf29ac716c43344d618b62135c3344d5f8b6619926aecc830619292e2088413082a292a6adc413082a0c541968be1110908de11b830a9ab30bcc5154d57926221b26aac08d0271354e28789c89a17342c15b4d51984a1cea6a7c0bb05d1353620984150c9a18b434e4d4b854628a26a4c4930ccd351e06a82de9a6334c46a2cceb10f90ba615082e90579350e27986789a830c5c5a84d3f8546017c1eb8219061534f60ec8a549a772b4c2c24d39831a1b6a69bc1d314b1343e14d8d0e985f18ac6174d318c4234c269ac2e7178134ce13e89149a6321f40f28808958b0a541918ac49a5f1cb413c827d0da534b634c88849a570e5c1da4d2985ce0aea63fc62d18fd349e15180b9058134963148c7e949718bc5254d238d4a06ac279855497c31a8434c4aad97c2254c5564d21898e19a268fc15501d1347644580a30f390b4605d82c285930b442fc82c89a3700ac41c48b7885a22da68cc65b0cb214ca53dca7b0d05099e13385329a2f2dc435a4d158ca62432689c295145d2be657c880e9a2319cc1ff86749a1f0cb4562491385460af21e9c3d31225343627184f51605342e052895a95a3170432886768bc7178c2e885410a7606245684d098ca62c6c33b85bf16050cf619e830e9a0f13cc5b34d05852e0c0c15882230cc9340e08b81409a03131c2254cff8d06097c33f4cfd8c1a1a5a67dc20f048133e608b830c952716745494aa788762a9a67bc5930dd2034267ac8a906462042679c4cb0cd115262a48190978718945e14cf183b62c92677c11713dd2ffe3098568880f101c5ff4b918c4a2e42598cb391661337e04e8cde99db196432a865719cd33ae20884150afd32d62638a80981f0a046074b91965a2e422cac4070b291cee205873a9663102c5984c55968a3152605c62319692b762068c0a8daf101c56e447388e61b5a083c649020d2b462058ad081c30bac0704cc18c263302663c2eb198d2e0e4418b8297271ecc5c94cb9852e2ee24e7c6a1139d249632e8924995318b46544a0d8abe2832522c4dd1489262e02a898a944318cc5104b478c6632e2491cb471245293e32a8a4e956f158c55b4ce98fa60f6a673c82107b531ae32d8c6a99cb0ff40204ce38c0a17da670c36906e20c640c686be99bf13542224cdd841e0c2a66dc213062133661cb845699af16f43394cd581922f6a669c31706d533462fd8664999f22141ed45958bde1652666c4c7157d109e1f9842699070cf410c8310924b046415583d9124a320c1884ccb80e601c42f84c9d8c0e15aa63dc1e50c622f5a49fc29118f5038631881e5074624fc2c082910512038249fc1e5127e185430381e5193933261cb89d8998f2ab45f08342998b16e433940e18c2a0d0c070806099870a9c0f0834d05b533060428454997f116465ec0b70f4d2ab6556837c99770e3c2b64cb98876037c23a4cb78226050a65ac50f15e617ec2304cb385be)) (q (ReplayFast.packedGroup 6 0x343252fccc714be218c0f284330c3611e41d189610b022adc6608a83013634b252fc1e5198e038c30d855f135615f415485d715062d9404c809b18e634b452f4d3186a20a9c1714d2d887e0d9c1da4d238c3e224c44c885f0c3e225c6918099112a34ae2af8397136e27a4693c5b91a4b16fc1ed4d238316187c44b8ac303ca03bc4ac8c39004a22543eb8277126533ae0f08060837304fc0a1815d00ee06e2663c61d1152187430f889b147a287c0f28c9d935621a264dc43b0c31320e27483da985f0e8c6174bed89de2fb263fca3d0c3e226c50f847d175131ce1cc83da980713d45f6c5bf12c52f86350890c977b0e642e18570930f0a9c4c34aad8d3e193454fc4eb0ce92a5623e84eb18052a1632c82a70c311ed63da8457096e026453e4a638b5207242b745f38be6157c4db8a4b8b521992508c18b08f210cc30d83970f6a115c25b8099177927de504890c93e3222427987b6937b228c27987c29347139c5ad498f92a621724c0c4a30d2525f60aa80ec92f309444674973812612d24acc27f1871254e2fc86c2929f223c3ea864d126d252e45c851a923313b4473c4330f69016602c8aac81c3016407048dd80b2252a0adc05902b50b8602c82e091af016466348c980b2298a45fc05913ed0bb602c82ec87b701641ed48bd80b227c2389c0590e250d0e02c8342869f01641a7488580b22a7a440c059134521f602c897c90f301644bc487580b2253a438c059119121b602c88e690b7016446e484980b225ca41bc0591379208602c89528e8701643a1406180b20182404c05911791fbe02c8ac707b51f4e0518a18895b12b430c47b588f222ca3cac4b70ced1dce2708413887233ba208c6ad0cf110161cb845a87af1f5459a888a87ab22542e087d6879f14f41f0853e876b223c3e084f709ca2d721b3c4f909c613d463641ef863a0daa0e7c0c5037f0a9c16f40599a62016202ec2a1144901660f78837037e1fbc02c836710120174410831705360b2c0ed805f0fa6074c0e782771ae61ed450e879505ea07e20e7c1bf0fde07bc41b805906ce202402e84151041017e13f841480bb0d9c0e78881079e31ac33b867510b60ed417a8795039e220415183cf18d620dc40483d70fa6172413f81d70582026402e88850d3e21d40c5836f01d20c54064877310e101760e783cf18d6017c02e83d70cf60d7c54a830a876b0a8c1eb83cf17820ed21b3c1cf11020f5c1e782e705422ff41b3882118d619dc1dac2bb03ae17221b3c83705ce073c44082a117fa1f4c13f82fb076a0d9c442864d18fe1a7c43a818503161ed46a7879480b3073c44081bf0fde07bc41b83d5079e0164202882108221f4c13f8413082a202417382a1076a221463f869f15d613fa1dac05f00ba19ec1ae887d0c620ed220ac31706d1104e41b884906d110460f781bf0fde101441088370822105420986150526182c1508809062e0b2c0ed8a84882706fc3f781d303de1014410805910da12dc41b8bfd05820b9c04c8809154a0c5c14d8871059a2564165440580b221b425b81cf110220dc02f805d08260f3c20a8c6b054610143e98bc103a621e41738a550cde02640438aa5061a21c448c835e880b09fc2024879839e22041e78c6b0ce60a8c1ea805f00ba2f040e98d7305ce295427f80870d3e263a202c1cf079e31ac10e8d3f062a0da21b6c2f517d901660e78881106e0f3c27c84eb0f6a21d40c2836d00b231ac43c405980be01641eb83cf10420d9c13b827f0fa6010446b436d839e220427c87b5106e13ac43a866f117e20845a88413082a0c5418e8d2c86cf073c440836706da101440448bf839e220433684f90f6a20dc2758875030a21e638087d31a7e09fc4c0470183a6349a0dfc701037d21260e788810c9a194c442831d10411dce2098415117d07ce31982a7142106fe6bc81cf079e21b40f9882118d607bc41b8881085a06fc4248443096e22c43b9484983de20dc1b4827f0fa60e3c0e7888110f207542e08570837f21b42168a4b168206fc223477390b61f4a0dfc8490ee60acc15b81bf1777006c5f34afd8e360e42525c315039e0f3c0f9882118d6029c2fb87b490b72cd443c440f831a0bf6140837083e707bc41b81cf1102275c14b88d9002e026405381f310120bf4202c315063a353444242fd8f6a073c440840f08260da41b5817105fa21d42798555027e1a7c08288850c8a0c0217ec27b050221243b9840502f21b4c63c86ed0d6a192408481bd05f907ce0f7883711b2275c18b8369050209ec6b441ef839e22040f788850c9a1a84692887c83df07cc02f805d0cf607bc6b5836083df07cc33d81ef10e2216c3f78315067620243ab875312b303140ed8a4a90b7073c02f805d07ae0f3c178885b06c231ac1518bc1057a021c641485b8822104c5a341ef9ada073c4408413081e256469187b50d4a19ec0f9841100be01741e78415058a0d84635887d10f2216c5dd81ef0cea289443684b70fde262621680a7088925660f9831510ea2bf4579850f104217ec43e833b08c62024064879518d21fbc6b7875283e707cc305898912b21e545f0887118e61fbc6ba88090c6a032414a8d6f059d2f8664e81f292b3262444281f31aea25624c4c1cf1102104c20a8be092b320240f98959104235944c449598c0a182c1eb830b061a256454acbc51a89) (q (ReplayFast.packedGroup 6 0x3c607880f3113d36260dd8aaa81e30ba40784cc1920a3302078c0f301e221026c1cd830a1e225a6c3c6ad121903c607880f31b0e121c4464691802e0a5c18e864503de1a441b44d8781e621926a6c029034203e2078c0f101e633ae65a88aa985f32d444c495d9982316c097ccb50ff503de0ca8c2e81e303c406280f7090203cc6a6889681e303cc6c280f101ee00bc0798ceb062a0c7441582ef0272257455081a1025e03e2675c0f10c0a03dc24080f310a621ec44b8bbf05ab12dc4cc412f8c0a182c16a830d025e3592078c0f701e60aa40784aa199d604e2078c02f05de36140788aa081ef03cc07b8d858ff2316c3df40f7815e10fc24580dd0c660e9c07b8617054e11d42848d8390562c8e3228b229b0314dc1b54d7f89ce0f6a6bdc073031d35e63db8a5b111d35d61c4838b109a143c2304d6f832a04ea6b6c4fb199d35ae00f802308cd35a63f987b918b6221a6b2c6051331356e13e83709583044c56080609aa7139c09f40f38c6203cc5dbc1e501aa2eda6a6c50f16b1263644c8d53111d26261b5818519821eda174c0b105d11ed62648988839f20ec28781e50c6218542fd864508c6073c40c40f381e620f442282ef0e4e20ec6a688190c8a1852393c481106503ce0f28631131a1fd44518873109e1de439387bb01e6209c08ec2970c8a0c740f788d9023a0c02079c2ef054e06fc16d80f3062a0dac1b4827704f607dc6a281c917591c9e4c688a30fea1de443980e30236355c654848b0f6a209c14b8645063a07bc59487268f6b02f43da498d9ab61ff46a687e50c8a0c746b2898d0fe5353617781e50c6235326b2c4810fd5356e6548d5a8c2b143c0f2863115e619fc18a85cd05b618542be4d5b8c6207946ab83a517ae218a6abc2ef03ca18c4017896703fe072413b82b106d20a4c50b4d4d81aa06fa6a2c17503021afa393c14706d201c42a447078e4e1c1a69fc327179134b62878bf495e3102457844118b8a1042605c38918162132691c01f00462a243bb4bbf8a1e2bcc6058ab10a76190432183a107be2efa685cc5b198332d43e04bad9a160ac2585c7b916161eaa5a3c58919812a763568d14947b16e43568672935b05e429e461b8ca619ca078c0f10c350fd63298837015e00e40d083f491fb10d467747b5854e03544d6461b834221d207bc43b01be025c07b8b46829f053c5d6446f8a46037423f846f0c1e1a7c4c7899d04e62a7444243d591fa1ed41ea879f0c361204432461b91fa186c3da83d50f3e18844098a3d01ba0bbc4c3882b10ca00bc07f89e38132236247ec62113c623f2663c113012d278e0f289e30c36331c06e8a1f85de32924f1c61f03ca0f543cc8a1f0c36278c1a888251a460e945eb889493c70f5430f8c9d0f3123f630d8a1f15860f543c4880509020e8c01788fd156e0eec1f98b030a4e278a691c02f12ce34360e489d6993b035464e4cc787aa079430f87990f3a26ac3c8403b89f600ec0a24cc1881e245250fc61d07aa1e8c30f889b143e32a617781e51441329615482de993b0bbc0f2813887730e8c1ca83b8957b195455e42e183ca0b840ff4c8f8cb217da641c1ad033601824b6c1d512d931fe1ca856c81b703f408180db0052018263cc31f04f60da2617c1a100c1293e1098a4e953b21b454e44698cb211a2086c10d0be12f864428878836f015c0db48f1935e31ca348c17918f117e60ed839f191d11a6536883687ab186c23483d50c42331c35185f90f6a204c291834705d61a5c34c86110caa2f822fcc3d508d2331c35186210c361a4429185f911e220125f0cca90bb923c623e8c2e8bf307941a382eb11e21a5a1eac3d50c42204c2348a3d0f6a148c2fc861b17c21b0c4464be188ee10cc556c0df08dd2a0e2c3891491df329441b43d587aa23bc3108a82931f193434f869291df0f5450f84690c422b0c291861b08ee23bc1d1880487ab2ab41ea81e508d2186c4c7861f0bf21b0c44343d5955a0f540f2846917c210cc23b852301be2502609c4dd19052f8630f8cc111312ab60f2861d0c3e226c64e88a887ab0794234861b17c22ab41ea898f8a46263c569c47d07462b4c2c043d598fe0c5430f883b110e028c458889507aa304a556caad08d131fe30f84690d3e193430d899d0d2a31d42eb83db17da22525f0c61d08d231fc4344ae38d42193433a495396021ea23adc2eb15c511a6234875b12a622323adc75b0c4211a4541c95310151d6e4a981e508d2187c443888b1356263a2f9c4e709f62c0a234c75b114a1d6c6638469150622ac2f987b4950717e43268be117721efa508c5b90add1ed630f88968eb718843ad846914222044310861b0f6a2012508c1e505d628823dac43308f20e8c1cb8c0108ad1d6e2348cc70d23186c30f8ac303ca0d1c17582db0c22185c52f889488d32844234861f112e22942f9c865086611e41cb87b488d328443108469102217cc4024469998e3434691886303ca10cc30d855f17ae297c2be86110caa195c3488a8318e60b8c04c84690eb5348e23c8ba89a1b284430f8ac303ca33066608894875b11541d684589983186c2f983a517ad2846508861b10821884400861f107610cc66388430c9a20fc52fc55f05521862508cd2314be227c4328a1111492d9627a83da94bf1884663861b14be2054402843308f20e8c6008455156e) (ReplayFast.packedGroup 6 0x20ec3da87ad0bf20cb41af8818808f1b0435d86b50dd2033c0268047172a2d543208af49393272451e83230916036449782ad1ad20d7c6ca49c9890228f4191848b01b2316c66389eb108e1a444e440f3855a36741af80f293d71034205868493931ec41af881c8dff2b145e1821d052a17040ea89c903760acc5e580a9019e074437f86e893932b145e18323198e0a5415a80a9142612dc5b98b71172a354c067850d0dca1ba468b81dd0b2606341b784070a81122e51e829501c6122c41c877510961f5419182b316a228e40e581cd13d5122e51e80e31b4a122c393883b0a1e272406587b50eda20d42fc832d066620646188bbe8bf3143c2fc8840891736a42458acf805e2b3a6d4c32309021dc442c88470e9d2b3e1918ac506d228e40ed8277159d369651e87cb0646369449787d69b4b12043e74a3d81b220044058da5147a1f8c49d81b70ffe191434185090a1e20346d3c2f5016210ec06b80ff005e279a51ec0d91002201c401876918b628f43d48da70f8d369606c8da50f8e36a43f18dab85ea0a945fe4da99002201c401876918b61ea46d3c69106be1ffa67dc28519f5369606c8801147a1f8c49d81b70ffe1914341850f101a1204402493b85ea0a8c49d4a3d9002201c401876918b61ea434887ff0ca61d3c67a8999147a17ca3a7cd3f06d20dac13c827d0d7e1b4c3a784c50a6e2fbc341474f946602a468b84fd92b6072c1584239827604fc01f82390e9e13f253dca7b0ead368e42a8639165536866748b1b0fb5365e3fd87f30c72143c4f64d918a1e0c8c4f685fd0c82190c16585110d0a14fc12e86d697ab0b345ea8a6e9b0318e41918a811b0227b26c7c457072e20126c2cadd17de1a026c1c6850d06190c56e4d7f885a033a468c2ab11a117e63a98d2d0bf21a121afc653015e0aac08985f70622084c107835f027604fc01f8d7e99b70aac0898cdb07b530c625b84c71861354e1918cc70d0a10346a94d7b831a09f41b74d5386461a0c4e286850c6e17ec32086430596266412e84b70a7614f422183df1a72295a53fc2930c2e29fc1664d3b87461414062862f05920b340ed85fd138a1a0428485cd1a7503c605780f096cb138c5b2496f8abe25ba69cc1791a7133ae5478680998f007c01082c8995b2c6c654c60f0ca2329663984589863210c5fdc65313312efe29e8d7b0a7503c615580d701e11ca639483a0976f0aac078435f82be0d7a592c1171aa5287e1518902942f170430d495d80e2363a498c5cd03b615fa497c45d181634b45798409074219043218bbf0e46131439648c9822617dc307809690eb202c3afccb5102906de191831d0ffd03c621d8cc681b3036442280f1036e073c3fe88ad1aae21a230ac017037627aa2f4cc3b0cce0fd661886d2836f03640db889085af10bc28d41b781b2152c06c80f105ae1ff417781b685af03642a580d901e2228c62d8d970f85073e15082ef05ae06da06cc0d9039e18c45db42d7805e02fc15f81d7086e32b20e7c0d9037f229415082ef03ae0aea0dbc0b101aa03fa06cc0d903ca0bbc06a86311949036644f82ef01b2210465481ce81b306fc07880d919520b5c5fd81b707e90b5e16b863105de02f443a80c50c2a079431888990fe62a0450b84b70a6e260c5928cb085af0bbc498812d018a1852096c1e50c62287a06cc1bf01e2232406c8d0b05ae143c1fa812d05de1d7c06284630c0217ec1598baf0132040c0b883710bd214fa3afc2ef125d0fd63d38a5b0ff50b5e44c8a5b0f7104b64ae83f50fe1036646480f101b233ac6858609017a115417780ff02060b5c096875f1b05342e017886499d706fc67540d9837e232417780f119d621d406c8d850052342a6c2c87501b202f417781030342342e0308cc31b0521d605e82ef01fa35341548874926330bc44348c985de03c431980dd119236441d3802f126236121facd0b1af106fe07881bf0fce2104654883b106600bc6cb87ad0f6a20e406a83f49b2f0bbc6cb43f5805e0bbc49841bf87ea36840df46158a1e118c2fd86149b4332a45fd850f036e36841538b230fc936860f2863105de351a5fdc1e50c620bbc3dc87f3030a285e426877710de1a44412836b054e285a0dbc50f01e20bbc31881e50c2a17f42fd82b308c6026406281b701f90fd60df8ca905de0fd43f9850f0fee079431882a9120217345fd43f583ca18c417783f50a1e18542fd8463018a32921fac1e50c620bbc6ca82a705b60fd418a88b10fad367644587f718b61ef26c8c2ef015e36426ccc02f125106fe6ce8633075203c40df8865005e24a445241bf9b3236120dbc1bf036e04e26cec0f11b3221946ce83a9005e0bbc1dd82a901aa040404088749b3b00bc17780f11b2236743de8d9f0fee316c4454d9f81ba24c26cec2ef005e03740808d9f1b3a06da6cfc2ef01ba0aa416e4d9d85de00bc06e8101054e194c0f98875069e020410083bd0ace366e04586189b3303c443282ef005e365e06a80af01fd36564378777109a1a4441248c981ba2322675cceb111936166c2888c9b271ba4066469191b21a444eb4d6f821e35ba6c8c2a90c66037407f80fd00f221d26c7c0750a7d36361b387b69b1732d44214b4b8a1a2d2a079c8290ef6214443b80f298d731ac42440f38d222362078c0f301e222b21aec28d00c106de0af81b706b9))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc497c5f71253183c32e865b194922d65e58c3b1a6630622adc88310ae1e0453e8bcb1472257c333882f0c6e18f43af8315063e17dc3e18185014a0dc2112c04d01b2205c45180ff1122144442288af098e220c42b8781146628e45cf8a91179619a4054863b0c7a0fa4112872d18320c7c1b28b550da503fe02680ff0a232bd43fe4457872e049621b845681e703cc54440ff81b2013440b88451146220c42b87810ab6224407f87c3030a1444190831f062e20bc32988b5024a10cc43488cb0132115c1cb88a8916b013442280d9102e156c44880ff0f86144418b882f0ca60c7c19088a3030a220c42b878108f604961b8889b116a0492288cb51114503fe026855b1122036440b88450a220c5c07f451191460a5444188570f0224a44ca851092530a5444188570f0211ec288c2b31136144451c875f802e08922adc04d108a228c06c8817052a220c42b87811412316c3e182b3179628e40548225062a0c5c2fb882e88bf072c35a86d307cb06346ad422586d20dac3a98071049e359a07fca9d105d03ce39183a0809b0134079822501fe1fd2112c0f3009a0f94450883d01b2203c112889f052a18e4191875714de0314494889308be180c2ad875f0c12305a494c43312c22f523afc323158a1b7e67886808853121c43043e587ca03cc026889d005e121c1cb83bd113e25c421485b901022d940598ca701f50f960268860844b0a54191847b11261d5c56280cb05660da41b58a39002e093c0388d8881e7013407981dd95ea1fd2079c0d9009a203c14a8889107a0c8c3bc887301c61d5c0798ac482c3158450840f386d20dac159824f00e205240538548809b03cc112883b0a1e0134059816110660f9421581dd08ad0f960178461073e24a441f436d886a2faa129c25d17dd0586026848702c1089602680b301e6013423d843308ae05840eec397107d058641980f3809a03cc07fc2f5121103ce0b0804d01b203cc07f825281e703640b080f30ff636043f140f3809a03640b081dd06da03cc21f80e3052a0acc6c08da30efe0894562436d886620440598d8e83bb11ec0ee82539b2e1f8a0eec47b01ff10fc07182530ed2200c4038815101a18e454080ff099612ec1938325175e2d1c4e9416187ca013405f82f512261d7c0b080d903ba1b7c1b680f31615058605f843308aa138c4978da702c214ba497c2f5017e243606b80fc8dbf24ec0db87ff0c8a2be417a8805005e035c48e43e581b207743f1832307ca1b7a3afc75f009a077423d848701b2201442f8af5030a1d9c3f48d908ebf01340ee847b07ca1e9c05f82f512262c2a1f2c04d03ba0db635684f9017a243433c86110c1e1944327894906da2c220eec3e503ba013421f80d901c6094c4ca829506460acc5628b6f13d634fc5a8836b06d228e43d7818d049e06ec30ac017119d0f960ee804d087e038c23d825386460a544fe82b318162b145a882258c2a28e20eec0d9009a038c0ee80ff036e08943298d870f51077606c804d03ba26543d48225830a201c401876906d60dc43488327064a06dc3298c63024b0b54052c54118aa01d45d685930da21bc4364810b0246049405283e5044a00da0eec0d9009a121c40240ff9a7e203428788070ed22be434283690bf6094c4ae84630b26364a026c0d9009a03fc40588391b02223a07fc04d01b2362c3af887501e621d4497845d10ea0c8c0718cc71396262409782f503a633ac161802f013203fc51f8b39098e18040ee4989864627244c449cb93962b3c0978a3d005e32d407fc7c10176035c07f475f9b161d7c69d892f925e30ba69dc481159d0b460e982d099d704bc0e982c301761ec2567ccb510cd28f617a812e939303c465a89c893970c8c65a88550efe21fc3a787de939321543bf887f0d2220b2079c32316a1013657a8a3d009a20e4079832310d6212c3ba80d90fe23644348818510461edc458835f0fa903ce57a8887064621ac42587750fe21a444118b5101e21eda026c0f3009a33aa2fcc55f13a901360798a3d009a316c2fc832d1032194c3d6883f052a266427384fb05622c540e489ad8ac216e42b545f98bf21d5c06287531076076c42089cb106503ce57a80f289170c8c663892f16e20772023c92f052a0acc054804681e728f402680f3125e26b43f941dd8646367437f82cb09160614631836f03ba1502245c2cb09160b324d6c9c906461fa46a985091a761fe237fc5131359101e1b7854104a6101a0eec24f080d03ce51e832301b2331c4f580f318161d3c4978d950fae0d7c6b440f388ba28f4191804d01b2038c56786ff01e6011c25b8d651332183c31b8a7a808f0c8c4f58ac51786331c5b88b95019e011c37481dd0b2636760c6836f16ab01d42a040f3815203cc4aa4acf947a2b3c5aa84b7064627ac66382950f9e26643a7863716552d5619189eb198e2dc43a787ce809b01345aa8af50fe12d560268b5519d724ac49e87e6977f02c41614b55947a01345aa8323125e1fcc3938b510f7124be191892e96ab28f4026848113930c8c4e486df15eb0bd449e49c98fd61c9e152836c8dbf2d443d3448b93d6122c22285fb1afe1a04374825d0b25122e4f580cf0dca1ba436f85930156097400c8cea809b28f406c848b009a20e43ba884b10d60c8c348882316a20d7c3db404d891628f406c89c90e4e) (ReplayFast.packedGroup 6 0x209c40782e70372228411881c913e906e65d08a7e8013003433d8363087e011c3fa804d0f36213c3bc87d903a606e416a88a104622b2c4e6880f070e209c322829b1236343c19586810d0628bc06281db0376097444980090766005c0c3873a85ab003433d8363087e011c3fa87d9009a1e6c0dc884f0ef221cc31c82d5104e2cdc540866506d212fc61b42d5801a19ec1b1843f008e1fd43ec8ba116f634f444e41b9863a0c8c4138d35101d04be0c386d281ff1b7c68740d1822606e465b8097007e183c21e8cda801b19ec1b1843f008e0134068878711aa034433d8363087e011c65a87fb063a1f9402687870ca60b543f687670019034606888d5196a04bc0e4867b06c610fc023804d0f4203fc24582c1096e18444cc40ff86c619ec02680d101fe02d43c140ff86c619ec0268761025e072421f8047030a132407f848b013228ea37fc1c10c0517e600d844a81a304bc37f85f906c619ec0978cb50dfe0c8c3a7818b003a263432982e7100e03424c6c2e710291d3e1b1804d05ce1e2237fc1c913ea2bec0db45f985ce06da097c67b06c610fc0974513803e33da203c43b155904be0268047046204bc203831506460c7465a8815105a0a8417384191132263428780c51982338c16e441985ce0a8431980df05b9101e203818b003a106431c84c701ff1a0c2868b7101fd10660c5801d10aa21fc20c84c50972144a07fc6ff01fd123e27d8a6e846308c42fc874f091e05f458b882706d60c541918c95101e0b9c0438912939b2c5c413865302fa027407480ef0ef221cc4cc84b7088a28ec5528601085e2b2c4078323018e27b416589cd0d02145c12e8a76891f08c42fc8779109e21cc3a7865f091e29fc407832315f2061c0bb8b210ba70294340868304a71cec12e85d30596180459840a58bfa17ec05282cb1682094c3424b218142039416682c90bfa0a74340825d15552be64078323158f09fc1b74a7f85420b9c5bd82bc8c2f2d3c51d448f846217e402687790e9e197c3ec8ac7101e0c8c1c388270c8a0a6c195891b1a1e1a043418a2f018a076c12e889303a60ecc0c380e50e750ece284877906de09dc1d982c1013203bc4e6873a8767182c30b8a7f08ea123c1d981fa958f08c43a78acb0fb10e1e3dd8653070e26623e9c28106dd08c63e985f903161d3c00e8af9158e131426484b7064a0c9c18e831503162d1461c827d0da21b245a380ef164208c45a9c1b716971eac575c2a115d52d1e18a8099014200d411881b7165f0a8417382bc8463194c151830b0cee080c2d4823095d70b9c5754b2180162fda585ca1901421b140764af98fa60c7456384b7159f1ab433a86530e192b1e2fc818b003a2b1c3e94acb85420b9c5fe4ac783162d14006441983162d2c4f58b710a82106428947d391aa17e23a7c0470fea17e40c58b4b0fda1fa43b387d30a260c743f2865301a30b54006c3270646062c5f9853d0a82143c20d8b0f0dce034407680e9001a1b12289c36f0502144a209c4e7082517e6023804d0f361e1c3b0878f0d5a2b1c2fc84b7098a12e433a86790c6e25fc3a785c51af61e12563c31506460c743c4878b054e194c64a86730cea34442548a9307b517e656384450bf610b434087990b9a1e7c3ce85f90f212b1e04c879d0f0e075c2454ac598fa0da2245c78705860b04173829309161e22023c047009a20e43c680a3159620f4618804d0f1a2ae60518a32953b157c1548c0494df16fc33b4a3f8ca619d23a7c6810e9e1a0a51ecc3b1a65284e62080ec942329f415984bf16a5272e217810890eb19d468888749393194c66d49898b7a084c121492789ce340a43acac709fd1f4e26284190a81144e5f9836f1b0a144c590474f8a262b723a5c5610ad5104627d83e58b8a19da113c653070e2cd2023c04d008e0f943cb88890eea212c435888f031636041b88d790d2221d413b8823054e34fc46a89d3082216a411381c90faa090c50288e1041e1d2c493865d13750f96023804d07ca1e6c439884f0ef2228437cc0a30dcb0acc55f8601053212fc26882b7141e006c4ad8a6b0e5e1be461d81d087cb101c66680a310aa1dfc1f284c51465101e65a87a081ff101c3404047809a011c3cd88890146059441387d3146502962fd86411661011e02680ff044a011c25b80a510d61a445fd88228a2301b400788ce88230c8c0c582b1056e305414c809f161e1ad4036895d0dca2cbc07640a5898a02941f2c18b1492262436140a5896e01343c9869117f61e2a023c04d1a7e089407f8b730d22011c1f287970f6e062c46a837118c60c9405243e598b62ae45194047809a089407f8b730d22011c3cb882311aa0c542ad4047809a089407f8b730d2228cc04c80a301521e2c3a783e50f0a104402387888823144432982a713762614560841102e20c541b543e5839623341f2474f809a28cc05180ff044a2dcc05486910f160ac44ad83e50f0a14444e48d1c87cb1d3c1f28b0e939307544cac5c1142526263008299141e00445f347d3896e2fea208c2a70ca62b9c186811708220f6a2adc6530bed1446329838789f6139c66d422587160e1c4258a0f0f1d03fe00f87750fa61d8206ccbcb1a5e3062026c04d0a220894026884501b2205c07f88af11520a54451888310ae1e04159855b013212dc26787c3179628e43af8315062e)) (q (ReplayFast.packedGroup 6 0x128616f8231094222c43d287bf189e1ef2113c4a10f060b7c57d8785044e1e7257dc2311161128662484a104620b7c1b4836b18f209fc57d8a1194221f2257dcc490462331c4f58d450e0a0a6c3228afb1a1d3126250867f04621ffc618c64518912c662d48b18894308c42508369014e08c42f386810bfa0aca562c79f0f3a313c3c244a184620da413b827f09420b7c13f8af51275128616f865300121e1c3c281d31312128459a879c942320ac62788288cff19fc17782df158a08c4004836306d209dc13f8a67142207544388201153a342a5a3c36b06d201c45a3467f846219fc16f445f839a117a51ec27914792fde0548d16953b18c454e42e18c620b825f6c63f1a092f863168be0975b0a8c5c545e38b9e178a53dc3d514f50b8617582e094bf18c452f425d85ea0972578c6231a59232615588c888df18b42374a5387aa294a011c02315e126ee15389ba95a3194c1864a858c5a2a123abc4e715a11d4e1ea87568c670f543a944078c66101a5cbc69f17d92e3e3168d30930f18b44c34abd8c522af25a5c3fd07392cee05a8912958b08c416f800906c619fc45883690ca609dc5088a67166a075427784df13120f6a533c2ef114a299c4314a1184ee0bbc6448a670f9d24ee3e287f7189e1fe233fc79f0f3a157c4b68ac48ab700a40fb423185be0c5418e8323046219fc3ff855b0f5119fe18e831518a208c418a82df0ca60a9c33f82ef037217dc3df467f8ca617dc3c145179b42123c3ed44498f7a2cd43d243eb961a19da118c323063a0b7c11887890ffe24ec3f18617014e0acc3008323063a1ffc32987691006201c33d8b0f07d62eb467a895b0892073425b8b350f8d08c618e83150462029c33f8a1105de0acc149851696672e5c4154a11846219fc18e8315054e07cc6188617062a19fc17781b9014e0acc2fe8b2d161e2fdc44b83eb128519fe30b87610f26029c193832506462c3c373879f15e21e743c881e5019a0acc4d5860108ca1e62118c31d062a0b7c118878b0fca0bbc1508517837220aa118c31d062a0a9c11882ef03720ba43fc4015885a250c5a0811f002a00da118c78705ce08c2250c4ef17a9049e2c987490a2e2cec33f84a115ba134c093844a894310bc26084a08463197c11846178502160e0c0837087d72eb453782b2824f0fac09345178bf6160a16fc0090a6a145c3bf885510fe284416f80a316961f4c50e85d18c2e1a0c59985d0969721fc42a877f064a0c9c36fc0a3056627ec3008b4b0036111a16fc51714221fec16f88150efe215443f87fb0dbe1d0c2e980a115a70dac63c812f01ca2ed416647438fa6002429a817d013a31345f980c9018e164c3a48b3b0d06360c2698a3a8ba71f4c00485350ba605dc5c7458396822fba16fc5170dbe19ec15082e71156079431882df018a160c544839f0e85160e455800911322b4c34285cd0b06219a569c899115614245698866989b05f404e80e88dbf0c5418e8323105a20544c682a30dbd284628b8c4d0ff6284443f88550efe31f440a849f97860dac465849f147131f645587a11aae219a626c51714220da413f87a11b561f7a55fc2f5177d28463d08315063a0c8c4168815054e0bbc36fc1b91155145e28b8c2e850b0a1403045178dbe18e421f851701c6028c1598abf0c02134459689fb162208942238c0d0036284228bc3230cf6145c4e98c9f0b521f1c4098c4d19e9145e18e83150a2e31463c58c9d1055145e1938315150212fc4e98c0d0c722de419180090a6a0a9c5968bf714ae1cb437587230e8a178406683a10cfe2a2428b4bf78f1e31444294b4b85322fda36fc6df0c721a042f089d2925b075c49647d3830e1f4a36fc31d17421b7c0db8b4b0fc91b7e64f8ba106460c5436f87e30ff21fdc3f582a703ca18c463d89ab05c60e7c3f98c63818a2a2236fcc631022075c36f4c6385460b9c69a81b90fb9315660687650f9a2dac6078b7e955b06940578aac974f075c5d34c498d02179c1b44c318ec2348c0f9876a8c2f190432186168ba31a0434185d10e75185e2fd8616985f32ec4e94a27944e20aa60bc65d11a121c62e0887112d9302e2708cee980b170c2dd8b0897fb2ff43eb412f82ee04ba5fbc95b119e0fc417e4beb8b7e33a25f3c4ef0b8a19e25eac4df07b52d562798a3e85731ea43e386df057227345a7ccb7007e2662513c2a30f7e289c3ee4b47829a15221f8c17707e12c8605a87c095f70bfc57cc1c303bd27b615187bd0fb6325c4f64ad5998e1da2556c113139a04fa53fc41d0be129be00d895a944f2e6c4f6c113139a32dc09f803f0072212432e8998939b1384278899999b61d3e32d83da8dbf31243d4449f82921d7a245c1d907672e6c16143878c5e2b52168c029020509763de82d10fb5094e25f866684631e2c3d08913010e325210fc48910c906e63188a26814b127c085400d88460182004c00d0cf60d8c21f80470fea01343cd800903720974450823105aa046c0528a7f104e203c14d821f0829029600683630cf601343cd8009037210fc02387f504ba228411881c905aa046c427877910e60a8c4fa82c105ce02644078af902ee061c05289ed04a61a0216acb0506d509760dc8009001a19ec1b1804d0f36213c3bc88731502134425f836906d609e40bb8a3c8373003433d8363087e011c3fa831d0646) (ReplayFast.packedGroup 6 0x315431f831906360c5c5a6880716fd33ae18a862b0a461a7462a8317102227fc3e38c6f8c56204c2eb8543100a0e5423e83a319d53156009876b103e206c3ff831f06422dfe6818253181a288e6078b7f1229004e009831514452e6e4398b8183162d12511c015110619642fb8c6f0f6604140be809d09aa048a4c3c27f0b6617c24b2c61f17e9134e05a8a231151004e18a801509a605c40be818b0026259411582a3062a0054269817102fa062c0098965061a2e040468b9b0f520b9c4c34b9b92ca17da5c0c01309a60c5418f86cf84a600540b8817d0316061c0bb82a30d9e2e043de8a23013234125c0c2a312ca0c2c10986ab17020f741ed4b8185462594355830b0426094c5cd8c0d17012e6e12983db09e200fc0a28099181a2db2367c2531a063152009c4d3030e05dc00a80130cb2196c32e878110ae333c1ee8b9b063e1b4c1298c3b0e59004e15183150616080c2698365030e05f436787af00251b3e18a85f68027094c61d8d1714ae1b3c2d9801295932b244314d29909a1ddc48a4d1789a2337a4b2c6590cb6197445187e10f86333c278803f12c908ae2fb87c2802708bc1158013006934262d18bc494ff012412f8a7e99bf16dc33445f58bea071416744d386e209fc2694b9b8cb2205c5cd88a891d723ac2fd8cde89a7134c12883709a0b30346818b6c89a7134c68f84d306e2007459c8b2d84a6340c60744d3965a0c8404c84d30546288c69a8810965b0a8c1b8801d04a602645968d0389a2358a596cc0f18aa288c4284a6f8f8e174c3ee42538c7a094a269c7db17361f1a260ca6f13f504a6596863910fd042e2698b41014a048a01bc6d10d92164c3788129006e1304085811e840b0a7c10289c699ef2c3c1f88d5a9853196c6144c6b828604fc01f803918d533c605a88c899df0ff41cd4ceb93ca2c0a671ccbb19b702a4660c1cd056d32ee27e88cc996f193c1ed4ca58ff20e8c3f94ca3802a222a64ec4470c020aca643c5d3105531f60eb80b91761315e5b2867498a3114c1c9c39307b531264cc87dc986326643e34c298b3a0c422e8c60f0c9e19442e849038556240a5f9c2a311c52e6e15381d71a5116be2db85af14ad1c46388813a96a719746394b1781922c5a07fc62501fd011e1ea8046964f02dc22a4b17985228ba498c27b07e10b7e06482df12620b2257dc397128b25144ab4ad58ca619da569c6531669289e0ce8c568e87072c46246cb8c1e196c32e85d198e6114a2b2c60105610dbe35583da81a30344093c4f709ca266200ac227024e00540518a1d0ba1005609380150272089c3f286450c3a1fe43408b170b9a17441b780e512361f8c31881e512021fda1b7c139002a049c30e87e50c8a1d0c3404127802a04e41938325063a049c3f24015827208c411380150c3a002436585d10132028c3d384f31276194c13f836f02e22c942b246cb864e0c9409386ca93c32cd445247d38c6207941714127844e18740518b1101c610fc11286c3024e1b7a365c1390462187400480150f4e13cc329831506461f8c15386ab0acb0fac3fb4015844e2874113809d0c3a2ce40be801d17e60c9c00a86df0566049e2fe8b2c802b04e419187e3054e1fb41938315044e05f400e8bf3013a08c43298371050209fc36986cb061a041400a8126827304e42b287d30ba202645978ad50c3a089c09c85650fa6174404c8b2f15f602844f58a2715a6278257dc81b0c8a2d324f0c27f165e278252acd730f8d289e3e9836893c31f1c6b987a88fa70c745a947438bce0dba2b2c1390c3a089c0be809d162e007459c881f0aca2b2c0db87430ffd159650587c882730a8c2b281390ba2026448982c105ce075c4288ad504620a8c2b281390ba2026416081d703a6089c050861d00120d8c3e98c8706dd1f4e04c89eb02e203943e982cd176a17f4593812e8fa7244c17387a9022613cc09f45d1844e2c4459c82270c3a1f4c4f580090a6a08c432f85d08273159409c82310546187400483150646174c3d484f30d56342440845d385ce06e22b2c13904620a8c30e822702fa0274626801d167203142e989eb06de1d0c13f856505ce18c465145d3844e05f411883150646325408289b3100e174c09383708a0b11f428245d3864608c411383151366201c64a8105064e02740be801d17e623fc140827f0da61b2c00a45658f8e145e6278810827308c415182fb0c3a089c004865f0272145c4f5856505ce204c66388530f7e289c2e984f304fe02641b7817114e915965cd82bc8a2f194c151867b062a0c8c64a85650c6a1ea404684f30a2e19da31ac0df0cfd159632982a30616325404a89b30f5218d427986ab143e34242d2856493670a8c64a82e7010e0af209cc61d044e05f404e801d167204e419189eb0e85049e193861d044e027459c817d003a2fcc00485350502049a33fc2e7136504e6113817d02720dbc13f881315961f7209cc227189a03140be809d01de00745f982310ca60a8c18a8327192a0c2c082867f050209fc08f8123001612dc2698677006e2a4c3648139100e1b4233fc8ff044d145e32982a306162a4c409813995960b9c5e281388943074c52a42df8c4a278451742318c3a0b7a113c61d044e08c416f88b1186228421afc7e305ea324a113c2270cf6002416f82310cfe0d8c25084f311620d7c32989250a2d))) (q (q (ReplayFast.packedGroup 6 0x267c4398779006e17ce0518015056617cc1b84635862a00542ca8a09133e203c305cd7d006d17ce14b825119d631645244595802621543bf803701460acc3008299141e2d045dd89fa8a2f0c5c611882c8937005428b41c7904e0c5c40740538836150201bc03700a6071c24d85950fe9126e01b8053038e126c3f1862d0fda005450483150d3e1a5c28485f30f4e187c216809d11d605f414f88ff04a2182a2f9c62d0d3e31d4279869f14120824338449b806e014c0e38c55006e014c06483150be6313424d45f3802a282434f86970a121cca104cb0d0fed071e22e83150412071c2f98b0506e209fc5658b128be700543168a090d3e129e34a8675094e127668885f30ce5071e1048315002a18b430f8a09085a117408d85171a0a348c14f863516b22a2428483890d3a12740e38a1901322cba0e3c40b038e209a31ac2a1062a031417382dc8c1703bc4a180110d8917ce2cb83da8413082434f86350236182c24dc61f053e11746918d050026005418f80c917361ccc54486d30db60e243a685f30192187c216873b0a32028424d8a6e8c6b10b422e8b0506e209fc589863512a6203a31ac3170192313407487ab01321282305c80f12b229522f9c18b16151276151830b0d56168c1368219082710441ed4209802a282418a8413093a182c3148209062e03242f986751a2219cc2738b590a121a642cb85dd13a2339a2f9c015141210b421f8875104e2c043d54209802a2824216880f03163244580853d0f5214241048698893b005450483150d2e1a542848733002a28244078209120a1ea2209c01514120c5468384130c1618a4409831701921ccc62685090f561a6418585a304da1772209c01514120c5434b869518ea14243998d110825082633a86730b2e17ca029c03700260c543fd8053058a18b41048c4d05fb18d43e041c78026005418c81c6853f061c17e41c78da61b6c39d8c250e9a0a7c28c8649093a180c0e383028c6b2634577420985420b14062898d05b9014e0098815062e20b40648315189a323c3e04037806e0c5c1b1805304121fcc40686350f7205f41b88acb191918d600a82a10a2e224c0c5837104fe0b9c5fe45178d3e341a104c053006e0c5c28b82088b2b256449d4517862e145a295c42f0889145e18a8419002a28244cf880f0316282c282c7c70a2e204a209c6730b2e2c0a1dbc7c109e22282029c0130ff600dc18b8013062a20541508c2a806f00dc0298209994a1f8a029c037062a004c37c87fb0fe6267c3fa818b0fca1d9c3f68015063e0c841b8827f0502014c04e88ee823f149c209403780261be418a8037105a20944cf811f16661ffa08fc82703161dac40f8015063e0c84207895918721f240e980530132042e15282c080a7014c38786bf0d8e03bc29582090002009a01bc013062a00dc08589b31131042e15183150c6900de28282a300261be418a80371126203418f83210616080c0c5886f0eee00541b18371050232340e982c1013214aa01bc505062a00dc01ecc8f160900de01e831500261be464a81050a0a0edc04e8bb5013a21cc3bc880f063e0c841b8800b84fe0a042c986f101de047c085800b006d0ede18a82a30616080c64a808d076e16542ffcc8f0f5116561518015063e0c8439b8b9b06e209fc140852b01320b040e98bb70f4914ae2c98749163e03bc59c851b0a7e1b1400884470bf617fc2ca43b7991e1eea01ec50500261be400988a103160a8c18a830b114218ac1b186af0d2e1a541b885090a4e14ac2d1826d04ee09fc5ae80610bba1f7c01e81d30a7e0924433841707f600b41d183b68a0b004c37c83150a0a2f52615c5d311552f5615188990d3e34443398675061616745ea450580260c5437c899d0d3e148c151830d011a18ac34e830b0b4609b42ee850510cd2ed626481228e6f1de40c5801c8df3193432c882c8027005437c80130ffa0054051885711061e0437246f98e6e1be432c8bb5199a05944134bb580261be431b8737173e1fd237cc7370df2004c39b8bb50c5a0c543fa865f06c61abc61546f9999a1de442788730df130ae34b850918551cde39b80a3087e038c1598a7d053213444fd8b11044a2eec64e4d2988ba348a68fc15911d533ae0a58d1e91df323c3d3473780261fa43b387ed0e6e19643f2831906362dfa39bc0130fd21d9c3f68535176a00546758253181a340c39687370e8a34145bf8c0f0a320c6447f837116b21f943d380e5154a29fc33088ee9a0b05540ac8b5899d7004c6528bb491df19943fb85a90b661f140ea88ee994b1fe43fb87eb194a31ea643c2531189315631487f898470c546474bb580262ed43f1880710061da437c4bb580260c7c1908d7d0fda1d9c3f48b7e944718f431d8a2294df30942facbb50bea180a475c15508c5122e4378d28802700540098c23062a315453788eb091529be5378611062a31540098c8698ab29bc32a86570c1a315418b8b03102227fc3e381d90b8615aa537c013002a29bc611c82f06320c6c00a885711061e045bf4a6f862a308c6758a6f02fa122e4ff848a94df0dc431f85ed0cc9122e15082c50ba60b9c537848b114933ae0098c23062a0a846434c2399d6308c18b8a31101d308e67580130ed6207c40d87ff104e0c7c190818b098e150461c82530cce2a4403a863b184533ae6758ac31a46) (ReplayFast.packedGroup 6 0x47c1b4827f0fb210444e442fd8c4e2c5a125c015006e1a7c683800b04960da4565827f0f49092e00a80370d3e341c3d987630f5e282432f87a9041619d43dc84df0c56148c24e898e806f00dc12587fb10aa21fc3bf82b9801609561b4827b06d605dc36f424b806e002c21f80e30496028c3618369053227ec5888c9d044a09fc557424b8fda1d9c3f4800b07cd08e641588370fb908ae3a4851883870d4416d4037806e0b1417e803700162bac3d787630f660f9a01bc03703861dfc43f8855102a082e064800b16b228bc164836b06d20a741278177030e062c6a8812e838700dc22e800b002a187c691836b06d2094c0bb81870316070c40188071659070e22e8d2301922c5c39982c9081214641278a76806f00dc1158037001623540e1880d101e148c45888110f8e31bc409880508fa0e1a0e1c63f00160a6c3108b4d198e0b2c195830105fe08841b482530cca09540e183c5041508ae3bf887f10aa2054110c29b0c42002c16682cb06560dac1b480e5049e061c09786db0dda2d8c180810913961264222420b8442082a01bc00b006e196437c8ced10361dac40f822a806f002c20c82a3049600dc2d4842104720da413f87df03a62c84160423980160ae411c8b9b0e6e130215cc68f0016136c40682b90f51136e310800b06d60da412986690cca05dc0c3827709a217f431d827f059a0b2c07281db049e2db45b5888110b227b4016893288430d4c00584210f82226426d88d51141136e31588090a461a4c3b9859707b60fdc1ff8554884316a421082390e6e002c5cd84c18c4219fc427888106d60da412986690cca018c0bb84d10bfa18ec53489148843002c26085a9001618841b5836904a619a4332817102ee061c25b84d10bfa18ec165824f1726122c31585230d2615543b988810b2e10841ed4419801620b440d876b103e0f9e1b5836902ee2cb201bc24b00160f9c01b87c111020da413b8418806f002c2f9803705a908e600584da806f002c21f8737173619fc427888106d60da40b8817704ee00dc11c467f801623522f9c00b0be61ea43d787630f660dac0bb8c7916fd17ce347800b0be60ae440645f38d1e002c1b5836904a605dc0c3827704fe31e46818c0d09162dac0e98773140a090c10983da87cf002c1f384c109b7235440744c1901a1ea429182b98ee622c415c8aee87cf002c663836b06d205dc1f387c10f5e1ecc59643e780160da413b83e71102106613f87df03a623821f3c00b06d209dc1b5818b02ee05c4663843f07ce2e6c4278037110208e63ec803911c22dec460823887cf002c1b4827706d605dc0b88cc707ce21bc4268881006e1f5c01c88c1139a05021f3c25300160da413b836b030e05dc31585230d261dcc13f8d0318f230345b581d3140a090c2d183da849717dc00587c10f660dac1b4827f04f61b3a115c3dd06d60da41298177181d00de68b82531479004e5498bc4801700dc00a800b0ffa0f9c01b80150496002e009817d006e00540058acb14161f82009c037002a004c4578a090f8608ac575870e845708ac01b80150f86341400988af1412215c44187810cfe19dc0c584b709f6139c1b88ab10a7a150466782510a1601d41ef8a82845700dc00a84190ffa08ac1f3c5a90146005401b885711061e041598a331afa327426084db0be60f9c39c83f106ca29fa20cc015006e226c18a87150832002e04e817d006e005400988af11061e0418a8817062e0c7c1908371105e3254082800a8e2b00dc00a8013115e08ac44d8a09062a1064387c7c3062a205c18b882f05461aac5498ccf091e22a2115c037002a08ac125c7fd014600540098037115e28243ca8a328457092c1b180370456182e29a86ac845708ac1508037002a226c00988af14120c5433f860b189919fe4de8676845700dc00a8013115e282418a8817062e20bc64a8ad5020a12dc115817d013a048a26dc015006e220c3c0870e849700dc00a84db0ffa092c16288830f0219fc387c18b0be519fe01b801509b61ff412582c511061e0433f817d0be519fe00a80371146028c00988af0f862d5446c882e8c17031433f44db806e005418a824b0832226a125c015006e205c21f8315002622bc5048317105e136c12585959afa1ff2125c2a3192a21d408b8d11049619ca26dc037002a205c18b882f002622bc5aa87c3062a282426d87fd052a027415944db854619d4688867309be092e5498cce806f00542ca8a09006e028c1ea8013062a10fc071860b085a34a468f870f02fa062c39d82c50c5a0acc1498297146627ec1128c9d168207241c784c10e2a1cf419c84db0496124c5ac80c505c6079441588eb0d3e00f2475c62d0d2a17740b088a48e771c3c1b2818b030e05f401b80a30c160f542168d1f1a52165400a82b3052a0a5c40388030f52203c4f9869f1a8632745a085a909821ce453f470f8c1600dc6be83d51a5217cc31ac40908162592305c0150b2a282401b80a3062a182c34f899f1afa0acc4068293052e18b44128c750d2a0c2c18685a3011a0f6c1718be71789182e2ca80150c160d940c5818702ee00dc051884f0ef221cc1598a330c020a5414b84b7141e2d044f989fb071e13040e4873914fe16a44da889c8c17182c4378777006e35f42f9460b8c6a182c01b801d168a17ca31ac635058a0c5400a85951412)) (q (ReplayFast.packedGroup 6 0x54e198830102a61a0a140c28104f6152219cc33917ba31d21f0cc3b0cd2132c39743d1983a0da41b58175181d0cf645f820f06790e1e314857c86cb06141b843398a3e263a197c2a105ce269a12cc32f05fe096434042db8b8616ec1ed42c987a20f642e4422f885a1ca423040cb88c61184065802281a302dc068422b831614f40ac8b45003a164c3a485410a36187c2c987170cd2199c1f1863b0c7e245419c80c90ae501d60c584cf150230e4128801d14ba30743348667180e15045a283e30bf618ec0ac8075122a164c4f983890e92252a0abc1570ea504be15082e505b502060a5897c807b083401e87c7100e1da4401867b01021f8c2d9827f0936002c20e410d87de08ba040c7c7010204bc3158387100a0e8c409408187ce203a01ec03d010218843eb80c90fa21d9433d82c907c214d414f8c79181a164c3a4854f0cca199c2d8843116d5020601e8621041a19ec1158535025e167a01ec20d007a0d8c04086af0c560e1c3e783a30fb90206106803d06c61abc23b85230c56282c0b885b30cca19a431b84b70aa2105c458831506ca043201ec081007a1f7c4ac88a0807b020401e87c712b2203a1f3c8d5187209e413e818b100e1da440183e70ffe2f342f443e7862a201c3b4867b05f627cc0ac88df0bfd00f6040867b007a0b2611587650f9a1f443ec841911a908ae31083e105b2061c164822a87c30c845b042c983162d1400e867f07120e2c45c884c8457213c3bc88930192124a0c3c1871ab500f6040862b007a08ac3ec429d87ce1f6a01ec8b1062e282c01e818b104d00f618a803d141508ae3e887cd0eca235461c8315062e2aa43e4895d0cb22b32040c08110fe21543bf87df102a08ac3fd8295053a22645058177030e0acc04f8d1314720c7c61e429d91620c5418b86f9133908ae04088150fbe08341b180e307c208aa01bc13f006e2122115c89901921dfc43f8a0b02fa1f0428b8369145e0b2413c829d07e21c140ef4081841a0204561822b0dbe1d943e687d10f8e1f143eb829501920acc04f8d13059e28e418f832103760a7c46746df958614d433d800b0b3e200c3b488070fc609fc2d9841d94160a7c45881770e1627cc12b825f045e261c2ee866907de1ce420e459f941605dc0c3859f06c61ddc646886f109a0ae43f945dd9976073460a459f819215cc16c84930ece0a544fe44938926102420584668ae70e241c58464845708340408ac30a6a19ec09787c70fae032414f857318f21f443e6876506e20dac18b83210f92164c3a4854f0cca1f6c61b81d7183a2fcc3d2412f9586282c0be812f0f5216cc4588315191e2f34332412f830e05dc0be81710a6a19ec2ee812f05b2167c115412f90361dac40f827f025d15ce0b8817d0f4a13b42b987c905360c5c51745dd8c7e0a6c18b88da8b3f13b42b9c0c114e9124e2c986db0e92153c33386650b5e10c6218849308c5153e2fd863d0783146423142d9863e09ce13c836884571d8c61d8273078216dc668822a84e71ee45c980c90c7a10c46a4846284571ee43d980c90b2608ac231408181021f1c1398315062e267432c87c884e728741b587a502e213b416c408181c60d8c291862b0b6619a433284b70c6e0b64040899d0d2609cc40443e188ee148c21989410c560e1c61383e10102304c32a899d0d26231c0b4827300c1020623b85230866250416c854f02ba02021f0c5230c561964151899d0d2618641a9859f0ae61772106c00b06c6223c1f0820d0d5d126e0c5837104fa09e446a8c3b09361afc4f98cbb0d9f027c46c449b8316056467583cf0a7a126c04f84bb0e850836005820d0faa212c3ba886b0cf60d8c29a8c8b0b6623fc505829f116205dc61d86650cd218f431f873113e60fbc5cc420d80161f54425877510d60d8c10642b998f222c41b88321030e0ae21f0c00b111e1f5436786df0fe21bb400587d5187618b4425886b06c614d438588230cb20d4434a85cd191616cc2f888ff0cca0f84334470b987618fc5f6895f1972199424c85b70e6117a659b85e88ddb256444446df8d9e002c44782e70dbe208c31f8d5f0fa91b7e150862d0cb20d4434a82db1a120c2a367c00b111e1f54425877510d60d8c405820d991604be4ff8a0b02ee22c418f812f0e16083233fc18b06e209f455488d481a30aac06845f38b761d2a26dc1d502c10b6623b82d8836b026c465407b80f60a140fc4081810206d2269c48318f9130627b84e507b51276397863d1835126e1588c150bfa1cbc25d866687c318f41f08730884306ec35844199872103c55443e783ae2fca106cc3b0b6619a43328a2307de08bc11981bd04190ae651c81cb05710e1e23b8bb2857328e40e688ce8497075c44e4221891e2c6c1ed411f8a3e302a01bc14300ee04fa005c015006e002c3fe885711061e0415c400b802a00dc0058aeb023e1f0a005c015006e215c44187810016205c125817d0f8608841b4882f054609fc26987e085ab093c1b44255869e01e40ff4037806e047e0be824a806f002c01b811f05aa1a7c46a800b109e21cc3bc82548657232c40742d5823e00dc051801514123244519420b852a0a5c3ff411f823e082c33f87f48497002c1b5420b823e1e9c24d8036823f002c12582d504962bac00588d5001600dc00a8a090cbe213c4398779101e082c1108893104e) (q (ReplayFast.packedGroup 6 0x26562438d988827030c0b1888d195a2c6c33b85bf07b6236c4f4416382c61e7c0058841037e1fe4051812b0f7e3334465816513f632744558813105607241c78b1b136a26a46924163837e1fe40b18412876702a464e801b056d058e0df87f9018604ac3df81a305ee342c07c83b3018a204c3a98315027e0dec0b188dc931b32ec39c43b383462a8a095c1bf18b61fe2061c1bf0ff20ecc446898d0826229443281d5051604ac061898f805e0bdc100412b931a22940ea83b3111a06fc3fc841306c602644ca88ab1aee263c095882a931b06fc04c87f9131a267e46c882a931b22941d9888d131a026429a89a1133e22ac58d8677134f16fc49283da933f06fc4cf87f8931b0ecc4468099037e1fe44c6882b147e22ac4cfc4c714f926762408a9a931f06fc46c87f8931b06fc4f187f8825704ac19e4987870a0dfc147882092ef24c443243b3837e1fe41d989e310550ece04c81bf0ff20ecc3ee8977115616cc62e82b292ef02cc3cf897702fe261a4bbc3b301661e7c04c80e9018a25da4c3c0b70f7d25de32981bf0ff21f743cf89591082261c15988130526229419d8b1b06160bac4bb8218930f06fc46587f8876702dc3df80b30f3e261c1d988aa930f06fc62f87f892ff257c415497d821e2b424bcc2f70e2925b6093813e92a700e401f88210bd617da4a5c2970605251604f8cc092630e5c243894491df0acc14c82b7031603a4077836b06e20554036800f12f11b463ee8039007e31244408734837f1b4442081bf111a002c57a879e837f02e40df82a311de0b02269c7dd07672b4c45241bf914a20ac1d9889f09a61b4442081bf10262394455894b115a1a7c49883b3113e1b4442081bf102620ac47288ab09a6252c456869f12c6170402f87dc92971b44487884087671b4442081bf102620ac18b8b510da21efc47783b28da30bc436849418c7a12ec33149178c8a245a498c4ef09be146c66283da8e3716e41ed41738b522bb2063c0c702e603a236cc60719f91b465c688a48a37194465b447f8546244c043846d98523572037c63f0c7220ac1a088ac80231324310809d01de03a449a8b1f147614f4236806f018e00441ef83910e361b6436886b30a360ccc5c2446f85462892236c4c914590e9e1c2837f068a23720dfc1bf0542289445240dd81ba11fc291846d08de0e9a487c0151119134e43284d31149241603a8b50865f0b9c48441bf837e223405c832f114906fe420800b037e1e7a477c1d7114923ae17780d5055235345f048e590f61df4470c63f062e0a6c310841506d60b2c17f8147049e01c46298af88ebf0a6c0a38a390ebe0aca1d9c11b0766238417a879e91c32104005888d054a238a46fc1ab06c603d44468849914a202640488648bdb17b44158659086222b430685690f2b16a44e9474f999221922f6c5ed052e183447282b08bdb18dc52545eb8cba1d3a2d6c39709f231da209c8a51082005462d8849115a1efc32684130b7215844b6856b0fba072445889d7062a17dc41544139082002c3cf8c5b0f7e212445280af002a22b432683d5091e21ec429877d08261f746448a0b1162103c0b881790b5a0f6c24884e7087a04542f58b25096a20ac2848319168624522f5c4e7164a04544158b9d027916b64528015115a193443285a90bda17ac1b483710296237c3ca85870b5a1f74209c7570825237e1ee85b50fba1d5c4b6856107b51e56456864d00161e7c43d88530efa1e5429d850911be142c44b84810c562a9a46fc00b1832295c39786bd0dd61c943a480cd07422a2428d484990f6214c4558c0d173e340c42448db872e2192463c865114a075457d473d80160d8c43d88530efa1f7464483690b6625642ee8a0b0cca19a439e83f10c7a095c08684d89183002c44688ad0c9a13e459a87dd12b2227c36f8864917321ec429877d013605f426b8a1d05660dc46758297052a094462c80ee8a232a5443244d782fa026c50e82b306e20c9c1928299056e1444077423990f6214c3be82390f7e05f450e832715020dc426b84c3181d08e6617832310260c74415831500162234276811b0a6a21ec4298a8113a616a41f682390392327c60687dd0e622b9c2488c730ae108e618e882b0646204c192800b111a21ec429877d182a0adc58783f10132018c1b8892904fa08e224fc323093d21d6587836b12620da2424c4c70c7a1acc548871b0aee20de00c839090130e5c5264773886611dc4874743815e29d239dc02f05de367a39ccc3b1a2e094c397473787aa10e423589e50a4e0132394c3d5052e191430144718876035c2384717899e2a3238ac38506fa06b4410470f822e0aac635470b859e0b2c0aa80ce8b23096400b89c70d0216440de8ad68e0b096400b832d1a1e271c34081bb15b51be604c82b287a331e46b0858306420f422c1cc0d183a358448a8c0f0b051bb610582b08dbf120c50486df0dda13ac45488b30c26349c4db46ed89d61a7c33a46df89d6120c21a88b30dbe1a7c45446df89d62d9a2ffc645171117a631f86028b3f026c66a454f981220ea28bc32d0ea5126e02388448927021c18644318cb62d4a20ec65b0c31106621b88b287cf143c23343e386621e441f187a10c7219943ce85a90abe26da1f1c3310f220d8c33d879d0abe26dc2df85b90d5a25fc62b4331802a1e5a0e1c62d0385) (ReplayFast.packedGroup 6 0x30c44f8059155a03763df81bf0ff20334455832905f21f7406e84b7019a2a3445542f98f7e0164061889f05f20ce206ec0590186037444f4339819a22ac0df87f906531adc44642f9890a231c02c40cd86520be44468015115a03343ee80c3113e1a7c45f432985f203343ee86530186227c27589e0819b0334061889f09d6016406ec48511d90336061889f037e1fe4446805901c60054456869f05f2194c429877d14160ca414a8299102622c41d980dd0c5a0d440a586bb112e1a5c3748509019a2d62194c0c3113e06fc3fc82b3014e2d543df42f98186227c41582f906720ca4200888d002a22b4316805f102510063028a9e86730164061889f0d3e22b4452890f090a14441d48d9910c90ca619488a500b2030c44f86731412146c48784ef090a1742194c0c3113e0ca419c88a5172e1c6a19cc3d906710ca641582f90a0222b217cc239115a030c44f869f0fba030c44f8871114908e602c80c3113e243c24288c70fb90166061889f037e1fe41ea88530efa1004446849f108208e445583290d3e22b426988a50a061efc200888d047222ac0df8059093e2104061889f09d60be4153865315a6123c58d87dd07b622c418a86aa8a0706fc24f884113521e7a11cc8a508022234061889f037e1fe43cf823901361efc04c88088473030c44f81bf093e100444687f91082229446c882b0cbe08e224fc1bf0ff21004446805905d6204c14a850288031e7c005884100b206fc3fc8d7d13650166452856510560164420849f115606fc3fc84010186227c11cc79f047222b42c888650186227c0ea83970ae20b6c08c8a448b2321044558c89037e1fe43cf88ff0e79140e3cf80c3113e06fc28187f88acb06fc3fc82970802030c44f879f0a07159404c809b10921efa24fc059108210040df87f90186227c1ea88530efa0ca434f88ad093e134e415829711b2275c18e86451162164224fc4010186227c27584d30ca6100402c88410652030c44f869f115a06fc3fc879f07aa21ec429877d043a09fc458849f06e20c54409817d054e1efc56888f915260c2c5e28d548653030c44f81bf0ff21e7c45288b90f7e23045aa882b0652140618e88b0865306fc3fc879f07aa214c3be829711b232e44eb87bf13ee0c7409140598a02030c44f805905160ca4415838506fa06cc4104329837e1fe43cf80c3113e140402c828b065232e43df432983560e1202cc501080206fc3fc879f0186227c1ea88530efa1f7428180990136027c3df805910560a5c15881cb0d6a1c0c3b988970652235c4094329945e0324167832903bd140e0df87f9056614040df87f9052a0a5c409882b06760dfc0df87f9052a204c3cf80c3113e05c442d8a011299140620081bf0ff21e7c061889f0d4a1a8c45588ad0c7222942f685010f7e026c2b285031abe1f72281c1bf0ff20a5c41582951026030c44f828b0a06261442d4565837e0acc3fc4503837e1fe414a82971026254441545018802030c44f86a5115606fc3fc86a3115a18e433285b30fba0a2c05b88de880306fc3fc879f0186227c446800b1082100435286a3115622b45d087bf035635dc64f87dc8803223420088ab0f3e06fc3fc80a3056628cc14b84b7147e20aa200c79f037e1fe4051887b10a61df437243d38c5a19341a386a10d2d07a632287048187030c452412b8562048e32285908187048c45580c30256138c27a83db0b721d3a095c1231156030c25b81bf0ff2223453087bf09ce13ec1ed85b90ac227642b5838f039215942214123818612dc4bf8123018612dc54687dc8247197c091879f018614d40df87f907aa04ac02684010a060ffc0f483d30a0225dc2e341e9843a02bc3688ae119f635bc0f48061051a00a40fd4503825610040df87f907aa048c3cf8535009a087428180af0da233ec6b7835d0491140e091879f10ca197c06185350a0224c4452412b8cbe048c3cf866b025610060ea88a482570a2c17b80c30a6a092409582430802140c10785eb0952320c4fc8a350bbe156c410466b818612dc2a6c5a90cd104ae14581a30a9a02bc4a987108247048c095888d1282030c29a884113421aba091c0c30246236c4da4123825622344a080c3096e06fc3fc82b30eb20a5414b88ab102620ac33584f913f21efc082817f0245272619d82a7061526d63ac88aa93670bac40948db837e1fe404d80a311b5268627c89b30f7d25064a087bf134221044d9c1bf135322e43fc49a181861d64455812b111a13d427183db037e1fe44a087bf01360acc1498295052e204c415861b06762a4a095c94102561efa4a0c7591156030c25b81bf0ff213e455c888c91b7223427c87be917f285c4524759837e1fe4666888d018612dc62f87bf12be19a441585b3024e1f722aec02905522f82061c0c31149104e0d182f702c700bc24081028187104c455855d02c62234061875911b611623acc7bf08660ea40df87f918be26843cf455d9352104c4558163111a06fc3fc80c310f6214c3be8865072e31dc3ac84590f3e10ac307855d105622fc3ee85b30bba25041f048bf94ea069c45f882119b915761ea829712be18fc4eb84cb0976303430183cd038215724d4c163111a236c4d443f586360c641fa895e9353058c4468841082622ac061845b08b2184c43281bf0ff2121c3cf8c5f0e7a07544ab49a190ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243ec8873109e1de42d985dd0e72199444485fd1025185e44e87d9147207240e68616912f0bdc532488d839224c2432c3971762244422c4617801221cc4278779131a1444432888888e3144430c442989aa19a20eec3a308e10026214800903b910a644e8429107a1e6c00588891142185c4468b6511ce2182446c0090fea075c4d688a08c2f00243fa81d7085220f43cd800b1112185c432c95710c1185e45080090fea184c2b080b916ca321422c83970919175e23c811e885300243fa8c451139004e1788baa801322840048013113a10d4328862f10c2203c1cb82950df227a2009c5d70c2e002445084290026203c14a886516ca0f6c44e83990b7e1be443dcbff08b120262dc85da802720f400987bb0f36026c41e82eb19722024159401385d621ec4138653054e0cec4fc89c911f2004c6aa487b89f20a5c159889d01322c6c654848f07b521c65b28c50885322840048429113a0e5c430442988522d94432c861113a216e2dc8cc8885310dc21484528baf175c450485383aa2272420c591113920ae3168cae8c2f0d8c00488a10c2e1eec27c882b1a2a194c35688f9043e227458d885a9057209c14b88138562072444e857f10c1185e4158827113a1c143ec82970c2e22c440982b1063207340e58aaa90570d8c41586ad108214ac10f84371205210610f86531082227428885db10a631ca42dc6530b7e14441ed8853855623d2420c89d0b82269a415c653023621043ee87d904fe0dc44158b0516ca1e6c430889d1093121c20c48418ca619c45b2889d19922182415c27f02360d8c1ea88b106e20c545828631009a1e6a409c31b02ea0daa3eec5bd18ad070e0f281c283e70d440f941c790420c320b2c5b912c50026004883d1112071c3cd80a30fba203c17582b302ca20261498827067606e23fcc2eb06760a9c0dc47dd838e1e6c6be88888baf1c1444e41c7914200244448861113a20f401782e1101e0a5438282f7148e232c15887bb013207244e180f9127e0234623400991120f54450800b00121e6c4518a09043e227428887050fb2218445883150bae18643e9809515a2071a2ebc02f05260ac40e485d70556071a3e9c2ef03711efe17781e51515098e064891a82bb0dfc131815d00fe018238ac9870e2a066c389479f85221a6a3bec0c906660cd4194c4670652008a3b9c95501920264231842b08b11d6606182e28e9f10cc02c861884e7133c3344187830e09ca30ac63f0cca257c5f684990b5d09ce14b82b103960acc59b8615063209ca2c5c01f0b151cf623c846a8e77026c5ed471b819203a2388c31714390036543800c87c70f8c0064387870e0032252c4a5001903fe07f800c85bf0b7c00647078fa600322e9c5d3001906e60dc800c8e0b313c006470392d20032372ca9d00191b464b7800c87730ee400646b992020032335ca4f001918c655e800c8c5f297c00645438a860032170c2e1001904b6096800c8c5334ac00640e181c20032302cbd7001917b6610800c8bd7275400645df95ee00322edc9710019175e4b3800c85db0bb400645d1975200322e3ca0d0019164635c800c8b0b2adc0064211842200322c0c9c1001915fe4b5800c8afb273c00641e783ce00320f1c1e300190e8e1d1800c8af7176c00645798bae00320f2c1e5001915d62bc800c8acb15fc00645638af600322afc575001914ae2b1800c8a23157c006450385160e02280c2f706fd12fe25f852a89a7194433a449f8b020032200c2f11a950eee2c2800c87530a8c11c4383936200321aec9ab00190ce61d0870703bd0ca60c48a12862715f4006423985e20af210fc629001906fe1b8827703f5047e4b0800c819b31ec00640c38c620032037c1890a7d0166317800d819a0264061889f001a210403786a500b206c40df87f901a6267a066c00d1082016417b800d1082030c44f80590362047c685810280df01bc446800d10820164061889f10ca229417b8995005e0ea406b891e80df22ac061889f00b2003442081b1037e1fe4015821f105601bc3ee8a41019a204c52387be80df030c44f800d108201640d8811f037e1fe4015806f04720c4c64f88ac86271a8c29285528473003446e884080df030c44f8059001a21040d881bf0ff203d43ee85b305ee030c44f8059001a21040d8866513a601bc1c188ac843f087c4ff87dc843f06fc3fc80c3113e01640068841036235da08fc0590186087c44f40d385ee1c541bf829110410336061889f00b2003442081b1015e254c0a2400d84720164061889f043e003441580cd11562294472881301a61f740ea80590186047c44f4239801a20ac06688ab11ca204c06980590aba08e4456411f85de289c0fe820104c60d72069c8a5019a22ac0df87f9001a20ac14b811f0f7e155c44688e510260164432873b01a50be615980a91319047e006882b019a22ac47288130186227c02c81a510ca00bc06982ef1339003617c87dd001a037618a88b0801b030c44f80dd05f21f74452886501a624644468015001a22b2069c059037e1fe406688ab10f6214c3be83a9132a22341d9898c801b0374432800d01a602bc02c40d380b200bc061889f1326030c44f8059091203c404883a9023e0eec20f83da801b1964061805901ba2194017889f091202bc08980f10556264c1d4831301a60eec10a800c85f3) (ReplayFast.packedGroup 6 0x10a6242800887c713ac00443b98d3e00221c5c6a3001106ae0d5800886ef1a94004433b8906002219bc5b9136d011e42c8877067a0cdc58d83db0ca2011c435857f072e10d40e489e90c5e02644aa8806808f011c42c8877067a0cdc58d83db0ca21444205840912ca21bc02c83a30cea1a842ef433790b221dc19e8047096e0cec435838b07b615f42dc88830b2207244bd8793066e0dda1c5c4b709be0dde5b98008867b16fc2e3433b872e13d4271880907b5011e41a833b0012011c25b8b72808f216441a833b00122e043c9802f008e087c43b840b08122124435896510de0e8c24083b90e6e16141ed433b90ee216419d869f11060ddc275848308310cee43b885906760cf4441837709d610621bbc01510d50cf643b833b0a22216433d85810dbe21ac005879310da11cc25b84f314c21eca19dc859081610241ea847d090621bc5fa886a866f1a9442c802f05ee06c44098807123e034c0628517103d0cae307864f0ca221c2142c0590746127a125c0c908cd07ce542881e81ff232c158801703a1020619189ea804f103c25d84cb03162d1400e837111aa23bc24e8c0f013e1b1c013808081a316f4335406d886e2c9a026c32d01fd011e1ea804d0012011c3c68845093607cc42188310eda20d400787ad09f201b404c883f195a092c06885b90d5a19c2125c9e9072e20ca068cb1518e616fc43d406d83e6011c421849b00120f5402688350f1a21143b68831001e1eb427c82b3052e2fec40c400f87aa1cec65c809b02fe0acc07782b7119617f414c800f00da162c2878af3188233fc19b406d99d63202023c0090496062c00e8b4501a2011c3e18857013623ba023c0d10012092c0c583d5168a34fc46a837104a20c8c02387af1aea1cec04d845d01de01b428940478012092c46a8323062a011c0f9818b003a2d14068832b03de135c3d587a9050a1e945fd8ae706cd0a160c5837111aa094469f8b45003a0a12195c7c110aa135a068c0090496062c5a2801d03e60cac457885501a234fc46a837104a20a161428cf681a307cc19583d5009a092c4578009031607bc41687df00160344447432b8496002c19588910d5a27da195c0090496256402384f90012092c0c581ef159d0a160c5837104fa2d1400e88ef013e13f4467424b87aa013414241f387aa013412581f3050b0f8c3d141f38496002c0f98047112107ce00483d5009a092c0f9828507160e3442b87291036256406887cc850b0024125818b07aa013400e8b4506e223540f9827f181a103c1fa8285105e03443f0428583162d1400e837111aa2a041938d7113a5092e1ea804d108a002454089d309760fb412581c913a616a42c8883e84971e34418876d106a0ac415b8299013e303446241f387aa013400481f30f5a1f0c3d789d300121e0c54084bb0f6630e43b18d3f186d07ce62f8a5b0f4501ee14682848013227443081f30f760024413824b00f620f40ea832b0fea0a5c2ab88ac8657092c17882a51715091e14588d2801301ec41e80090fea0a8c512889c8013002403d87f910790026123807b107a092c14580090cbe0cac4bc8c8306ee083c108857b0d4d0cae0f987bb06561e6a123c07b107a092c0f987bb0516091c4bc83810f360cec195424783e61eec03d883d04960a2c1238a3506f61e6c175832b81360caa137c05907463002123c07b107a002432f826e83e701ec41e811b03e6209c19e824708521fd2123c24704950cf61258113067910a6004824b107a0a2c07a8889016e044c4b6424796f634da0f9c0091186092c2d4889d038707542c8407b86c601ec3cd824709821fd41ea804d0cb207cc0e180bd04960aac0898127006d070e26087f507aa0d8c03d879b009a00241238873109e1de43dd83d1101e0a9c17781c283e7222426087f507aa0d8c03d879b009a00241238873109e30341298d030e5e1bf421481f309aa11a43dd41f38ef2213c00484c10fea21cc60682531a061cbc373871f07aa0d8c03d879b009a091c53e89bf01520ac446281bb0c2e224c38581f3101d185e1c88ab088d3092c05783d506c60134004821d096e1984234880f052a232c51c80a908821bfc0e844299112196412580090cd210a425b87bb015e29b444085f6898301ec57a879a848f002412388270c7e185a123c853049506fe1548d4680f7227403d800b1112218412581d5072e15b42f98613098202dc22c40e7842616ec123407b8f7601ec3fa809b06561eec12581e50e02209c0df885301cd06fe1538759062a2872073c1e5160a03140738025037d039e3dd807b0fea026c58280e68c2f185c33247018f7601ec65c87f480f701ec451824b03a600244e986178b52210203dc0090016222412588730ef21c04413807b11c2203a03dc21f0496074c15082e703ca32cc03d424b8fb2185c12587f48fb31f640048861113a14442bf856d11120e3c26a8a90915b15fc44447d98012185c3fa87d90f762dec45682a313fe209a456c6170fea22b44718888915b185c3fa88ad0f36002c52c883c877717341dd48ad8c2e1fd44568009017e222405d87bb09aa2a343ec48ad913a185c3fa82f51157075c15282be8bd30a6c2f448a5835a0b42450c63905360cb45d0891b13a6094c68b814e902700bc17046179026185c40780d51026185c096880e913f07242bf48138f36)) (q (ReplayFast.packedGroup 6 0x4b444881d30fe20f0c3cb81f7062a0c5c40583f185521f4a0fbc36306d2275c13b8c8b03920fc440581e505de15740fb43f18eea1b7c447870511150f0e0e987f10eea212c4eb81c91116061c4a788c3057716a42c8424d852e0bfc1b4836b13ae236412681bd07e2005c466412d90461fc43ba884b063a1914096880b11160f5424585cd0d0104b61ea86da81ab035409641d383a6222c15d88130eb2223c15683c3104618fc3ea8d5f111d06a60d480608eb3046c02387589027222c3f68797054a1edc0e98a251072322c47f480f808e331215dc88b03ae0a9415d888b03a61fb43cb87d505e2256441c4807899612ec35347f590420c2a3f6c1d7157d1f6624186708fa30d2c43e88dd03660e123ddc34303660e9a3cfc2f106fa0dfc0cf88dc84d70c6c5e441d384d616a40e947938492090c03b815e84d71e4c0e9415f82be09aa0e9c88b03a616423c9c793111e170444547938f26230c41147938f3e223c3c98651126e222a3cfc79f1122222c31c81d9149616423d9c3270b051e7e44582a30cb234f410f85111b351e6e0cf81b300c11e4e4478653111e19cc68885bd16b51de61dc875884d709ac03047738c56130434b475f805a07ea245c0c309151d662908674806f197408b80368e7b137c24183da8e7710d426e88b28e73135454c8a8d105e2eb43f04731814e24d2397c2a101861862258c655135d08860238220866f0e5c19b89e907b511b6151865308d904e602c84330271103638f85588817324c3f143c38fe20a8c5d3419380d6064a023c04708161034327865107b6171c419404794120f0c1df804703ae00543f8404794120f0c1df86530392275c258400f808e003a396c04711410be602382f889af011c26b4701808e21d21e8c04707a1004602380108dbf011c47046db808e1d7a30ac0470c29061e023818687eb011c1fa46d3808e23ba363c047190d0f8602383e08503011c14046c5808e1ce22c1c0470b051afe0238b3e8cff011c33f42b9808e0ae22d7c0470b5d1af602388c48d67011c60843f1808e0fc2357c047168d117e023845e8d5b011c51e40d9808e0362353c04711691a960238bee8d47011c69c418f808e063a348c0470d21152602385488507011c141469f808e3382336c047181d19ae0238c1a8c6b011c467414f808e053a0c9c0470325189602389148c47011c39843cd808e0f3230bc0470d6517fe02386bc8bbf011c39645d1808e295a2c9c0470db5162e02385928b0b011c3694559808e1cba2a3c0470d7d146e02389f28967011c36244b1802a208a205c40b0a3512ae06681e514420e92245c1e50d71102e245840d077e18342058569072a2172205c40b081a18342b483950fd5102e20683c303920efc329860d0956028c2b483fd07f2275c04c840b142a1e2a255c40d0c1a12ac3008447095b0e3c2b444ab8786072415a408186ee0202245c1d707851036328864f1a49102663884088817208c05387aa88131edc1e2c6c30f050f0e3068a070a350efe327865118e6183c30685690ada19b40eb8459161a0264328865311b22f620f9c37f070a0d143894129895612b2028c4b109661862027c78500161f2a025c47d08d5011e42c81f310d610343c9800b106a0f141e183bf00a2013c025840b091601641d180e1100e102423e80471106130461640478c42011c094440d83ba21bc205c1f30c6a21aa204c1f310d6011c43f84c716e5077602c81dc83e70f141e183bf00a2013c02581f30c3e1884245880710b211e42e841f390ee011c43f840b081a07cc658888283e715643f688590afe07241cb8511008e21fc2a3840b0812161425b84cf11ce1ecc4378c770f261dcc23089d7100e10ac0f9458596e6151a2bec67b0d51156642c855583ae15fa2a3c04710fe0f141e183bf00a2013c025885906762da420c857f096e075454687d088af14444db413987461cf2040c4830cf1011e42c8081008e1fb2040c1390a8e20d410f80c31106020440341398a8e20d42ac813910d6155422b8559027202e443541398a8e04e441a4559854a220c2ac886b0afa193430c851110ed15f61e283c3077e0144027804b0c6a122c1d184390b0a0f6c19e88768ab3151c41a85550ab202fc22bc45710ed15662a388350aaa0f141e183bf00a2013c02587930ab20f8c20c8b688ab3151c5c088348aab121c19d8b810f25154e195855187c619d22a3c0470fda0f141e183bf00a2013c0258c4516d1151631281e8802305fc008422f8c4e08ba065c62701950966322825882a719140a9453586c635da1f3c62307cd120617b88a483bb12040ee452f835a1e7a296c6250bfd14963128916874f0bac1d3432b86760caa291c4e511f914861f189f089ff14d427f448d8a6a123228fc5350d5d109629a84248a3b14d429745178a6a14b213ac53504e900262a880088a27155400444fd8aa60022279c559001106be0d78008836706cc0044199833200220cec19d0011067e0cf800889e3147400444e189c2002226fc4df0011137626e8008836306c4004447788ee002223ec47d0011122624480088847108c00444ef8a8e0022276c525001113ae290800889d3147c00444c18a46002224ec5450011126e2748008890b13c4004448389de002220fc41f001111ce2768008834b069400441a983520022234c4f30011) (ReplayFast.packedGroup 6 0x10fc5048047194509e64eb826b03962334092869e8447108c431412584fa09e42a341238cb202bc2fb888106a60d540d08ac081d700dc5a740e983b61734252406b831e048c3c180c904461e9c5e18753066a1d8c1998193013201ac3db87bd0f620e5c19d812480d703242168a0f0146255407580e9003601ac259422384461f0442481230f06032448d87ad0f5608e61518a250f79088e09187830192246c3d5818f0ca6088c3d683770cea12dc2908aa501320ea2111c1230f060c8c0e2c2fd073e0b7a091c18f02461e9c11181c50f5a0bd45df81d7194608b621483e311d9071609181c4844f122454b42238f82048c42487ad038b31a43d34123831e07143e0812310921eb2091c2f70362188409182950566274c04c85b30f4a14d414587b706f610a4240882082470a543b187af0f560cb44eb88d91186271c1118122838b038c0c7867b038a1edc2908429044e1eb419188b10f4a08b440987bc845b1eb419187630f5631e43578524844f06c41bb84fd01a6142429287aa838b197c07187630f5e063c310842d044e1eb40d8837701a61eac292852d1a1e1ca459485cf038a2cc40ef80a91679063e310850f02fe0a540338da300d2038c011843f045a32c452d885306460cd419982c516de063c26584bb05620acc4e980170b12174437180ac845b08b403388530646210c03480e302fe0b1414a862116de368c19983350a1e05c40d1853d079e14fc3e084bd0a1e106c23186a5175d08b603388530646210c03483150cf60c24280418f80e6063c29e402382fe0a54310806710a60ccc2878023111e08b4216850f12ca368c26284b90307060c1d08baf0e4619042ef41838cfa163a011c06901c605fc16282950c422dbc0338da310a60cb4191850f1962296c2f0802310721edc4118073034612dc3a140698c42214c034818304721e5a0c1c5e1030501a61f3832910a6060c52d832d0f161e0c18a8069018a2322011c333066a0c8c2878023031e29c41e78adc80d318840bf850f030632c42e68a5300d2119a1f3c18314b618844298239045f02dc3c141838c42019c42982390f4105fe287818310a60cb4117817f00ce0c544b28b59080203144168cf10f81060e0bf822f00ce214c19683230cf6060c266877d0dae032420083e68efb1df43d587b7054628aa3bec77d10460a94514477d9a960c240e946d78f2e1e2c6a58782899b214c191822f0c4208e426644018c42143c658885308ba35d431c802300e6132c25d84008b1f180c2c783a10c871c942ac440187421c8c2ef85890cc908e6287877c8307210c41687c10802223a0bfc22f00ce214c19683230c8605fc2678843105a223c1518239013202fc66a87a082ff08bc321862100ce214c19683230a1e14f40bf81831962210c41687a1111e0a8c6ac418390a60cd428786211ad60ccc039853d02fe11746ba83230306008e19983350045190e287885306661324116422f8fd6019c3fd85e10fe208bc3fb45e58512320a2f0c85306660cd428784c7058f25940398022845f019c3fd8511045e26dc25b8172845f019c3fd8397086e296c65f422d80e610b406540678652214c19683230a1e11743108067039235d46b582c7045a17843c587e50566005c508881d1052072c498822f10451786429832d06520c8c03381c9045a18842878d6b08ba35d42f286430bc21f9a321c50f10a60c8c033862108ba35d4194832d039208b42f286431ad61b5c3fb81c910c600bc545898f03b6078c1458a5319061f6c0628101039a072c243822f11151b5e03381c90a221c142b685910b7e0e3c2d485b90dae213c4928c72909f24945ad46d78c4211746ba88530666143c216896516862ac406583a10972213c20d8723187e177a321c6211ad60bdc49585e1839220cc41f870512621f2c2f088388bcb18846b581c90f0e1e443ce87050afe1e143cb85e1839a072c11744938112124a116c22d13ea133617a82f10f1908b63c58c691031019e4298333066a143c22e86211aea019c5d785fb0c861904230802300e60e8439185df079e0fb466540678c42143c4298d6b08ba35d41948333066a0c8c0338023030729c423140678a1e214c19685e10bce019c0c182331421060e28788530bca14fc0c180670a7612dc2f085e7062a194c1168203157508b63298853062a08b42fb844880e701cc29e44638b9e2b7436b83cf0a7613340c7432990a60ccc19a850f0c42032419442c78c020b1c231486195ea1e0c59d878a90b300bc243810290a7143c3108af30d0a27142fd85cd05961184034c1db073e1592033c06700d214fa039c0730a75213e287895c90930c8c61748418ca619dc58c830a833f0bac1bb83a70f76067c41ec8dd06f9064e074819301d520d61528c9a904f139c6b6481f81462552409ca1715a6182c1f1455d8172321422c833b073901762ae82e715ea1e8c02e800b1212224202ec8450aba0174454455d8aba2244454855510d11ce60eb89ac8abb2bd43d1800b108a0bc440b88a903ae15744fa87c3105e1ce404e800b108a215c3c08a99115e0ddc3acccd500211ce657a87a3001621142ae87c305e222a43ac8739115d1d6604e88a910ae1e0402386730cea34442dc84b7199e2a9400884de8db72374148810f038d15761788aee87870f8c33841f7863e0da2096c1d31046))) (q (q (ReplayFast.packedGroup 6 0x1f1414a82c70faa00f43e587cd0eca1f6c0238a4711960ac46be87a5013207243c2848f034615143e48b250a421d2c6744387810a1f1c10187c5052a0b1c3ea83870aae1e921c3c03d0f961f8416387d502aa1f7c350853e8407080c3ef82c70b59080e16387d5010a1f1c29183870e3600f43e586a10fc2063c3e687650fb6004402387a5091e11b433b84e719d2158439387c905360cb432282ff0a5a080c5af4727807a11bc3e5446d8eca0b1c2918387010a1f1c01e87cb0e361a843f0818f0f9a1f5400887a50fb6011c3eb866f0a4210e418087c9022e11b2180c29b065a19141808b1d0a491c6e1638523070e02143e387d50f9a1d9429f87a50d1302743ac453f8a7e1f6a1c3c7db007a1f2c1bb8387008e19ca291c03d0f9631a43c24517891206c408142c7858e1f3a20cc2f112110b1e163875a82cf12bc0b38516858f02143e38295056207243e7857f0fb500f601e87da853b10cc02c8a7a807b00f43e7404f886611dc22a403d86c60b1c02787d5007a10643e480850f8e0cec1cb85230f4a11cc14e845b0a9b0a5437c452386c60b1c02787d5072e00f419d8785010a1f1c291817d11ce116c3eb80990e350b1e16387df0b5a1f3c01e842911da148e1cb803d0a46126c67489d9096e0b1c2a687de807b1f3c01e84b7058e1f7c0aa87d5072e02143e3852308321f243e6876507a21e9427b8ce90ac20a7451c8a630cd100f616387df02aa1f541cb80850f8e1f343b288e70fae063c3f083d10f4a31dc01e87848ce30cec39d4523892219c416387df08321f2404287c70f9a1d941e888490f4a1f8427485230b5919c616387df010a1f1c5e58c79081e30346798b6a858f0b1c3ed85b90a4219c404287c708321f2400a87e106c6013c57a87c5148e1e942738117147e1bfc39a868d0d121ae237fc1db178a18cc374c315061d0e1e29084df0b1d0b1e33880150fc210643e48653058e0ee433942c788321f2432986770ce202143e3872718b61e9400a87e108321f243298765096e139c27d805319d214ac2bc83870c420a543a1800b0c660c7c2c586e9058d0e1e0ed8386858f087c31082950c661c2c18a82c70a121bfa2fcc6b517ee17e44aa4743972a0c8416647278ce20d8c0278af50f89014e0c680528ce31f5420c87c90ca61f6c3388677124a1482338c67109c613d43378ce919921f3a338c7db08321f2432987270ce21f3c27184f5199233a2393c7270a421f6a393c4190f92194c5f145ad82aa1f5220cc0850f8e10643ef87650dbd106604287c7062e10646a087a50e4e0dac0c587850f9e16b43ed4727810a1f1c20c8d410f4a0c5c14d86210faa0b2c1b1804f010a1f1c14d87cd0eca1c9c15881bb07661ac2393c7270f8902ae0058d9d172a151c37086e71afe110c2228019119a02ac0dd89d68833106426f848307c633a43ea80150fc21f6c1dc880e88331d0c3f087cf002a1f5419d84188eb71f142aa87da883300543ea84190fb51d0e1dc858f0fb51c2619d8418853b0a743e246ff8af21a72352c0f9018a1d4a1cec45912920e7233ec3b91805110604689e682ab19f435287c502aa1f8404287c70c421d943e6829508821a943e289d70f9219f405387a50132028c3c280150f96068c0158a74888318e45bc80a904a6303454086bd08821bfa0aac0850f8e1a943e2867d052a0ac405387a5014602a404287c7052a18843e6876504a6340c60686bd0ab206ec0e086e70c66294c18a81551afe180c31f8c8f0f91103620683908e03175466546d78c7618f42ac46a58cfa1a9402782f501322eaa352c7db05e219f404c88aa8cfb1a944d280850f8e19f4176892d0dae0bc465587a48daf1a9404287c70f9a1d943e5804f07a21e9463281a5096e232c33287c50c7e02d436b87c88dc7032452946d794ea1e92352c0850f8e1f6c2d485d30cfb232c3e245d3925a16422c7c0470ce9159e0238470870703141c1415d82ba0df22a8c2a10ba502162a887cf010a0d160f283448aa3021406181e50eb510c61bb8550869b1a8468842e9877211a44b14085810a1f6a136c47717e1021613680d5009e1f543c282e90f961f343b280850c1e10d426b87a5069a148447c434d8f961f343b287df13a60a7c2d48701182a07242c840858cfa0a9c2c78084866b196c2dc88f8810b09b433d867d010a0d34299848a810b035402787d50cfa0a9c317865d086233a438385db010a2522136c0d5009e1f5433e82a70fc218b41a886590d4a10dc54284b10ace0c2c5e2821904da2e3c02d83b11056037c653833509391a9633e87e10cb218bc06a804f0faa184c4ab87ce8cfb19f43ea80d5009d19f633e80d50f0919f633e82e90f920a5c159809901361e944eb84f903921f6c43287ce8cfb0ba43e482970fbe18fc3e782b103920acc3338099096e21943ed45e187c60cec21b8c8485d30ba43ea832f0f89163e061841c85d31f14174804e8b1313e4593441d8a56107229fc0470ce619d427385218b722faa280c4e313b50d1617583450686237453944cd80a212d225ec39f18c512ee38485d0894b177c61a4467852e0c74322861d0d221a0c12c86ae88c714c40044401817a21621f3c02f0912040219ac4a30a2d0bb626a857685c30b8401482a905d90ca6453882913fe1f6a0d7cceb0a3506760d7819d00c10bf667186c484fb) (ReplayFast.packedGroup 6 0x9543d382f1026900363d587af0ec609f400a87c3001a19cc33b83b9096e112418b80aa801b09f43d5800d0cde06fc224c00b0f060d8c3d482ef0dca1ef20dfc05f0891003613e80150f86087c00587830f56197c3d787630cea344425b800d0d261a5c2bc831518da137c05587a903ca0bbc0df40ab8c420a6c16582cd18f202aa006c43f002a1f0c10f8363094613fc16c84ed0b2e18c42958313001a07941ad466b85ea2182198c4e9066116be0e086b0835306a461d8cbb0b5e19aa1b7c72706dd1f763d0800b111d1f6e3c8800b10b91f5e33a8d11101e137c58a47c99002202c005878888c3222c230883e8a7f193c3e441d5806e1f4201ec1d50079087629f803c842f087410b47d5980a00f2164c21d0591080e10e82028dff087437f42ff85fe00f2194c21d06511286250803c8247048c01e43e587ca00f23e8cb4f00791f3e409803c8f271e4c01e420d843a0832073c0e700790346068803c8f9b1f7401e47158e2a00f23e5c21d191501ee03d803c83e707cc01e4247848e00f22a1c54300790c1e183803c88ff087423f47c999ae00f2368c6d10079140e281803c8f8f261c01e470f8e1e00f216dc2db0079049e093803c89b7136c01e45f38be600f23e2cad300791ece50b803c8e0b1c1401e4411882200f23d2c98900791e16565803c8efb266401e4765977a00f23adcd3d00791d6610e8d5c8eaf0874492474b843a2f123a2cbc100791d0e5c5803c8e7f22f401e473b946a00f2389c713007903d607a803c83e308740f8472795ce00f238dca6d00791bae502803c8d5f24cc01e46ad927200f201cc039007908f611e803c850f0a1c01e4045843a0112109c2130079172e10e85ca847f08fc01e45bd8b7a00f22ddc5bb007908ee11d803c8b9308742e4428b851600f2021c21d0085086610e8218848b091401e403f807e00f22e1c5c3007917162e2803c8487090c01e4249849200f22e0c5c100790a36146803c851f0a3c01e464189ce00da30ac653061516be2db8cbb0dad14d629a82fd0079111e14b86148037028c2fd8641088e2d0400d86bc846f0a541588c1f0566072c11b85af0351185615886150396073436044a58d5e056425243ef85f2066e29a803c81b70fbc01e405b85ee016c0cd80da841f083c01e46a78d4209920abc15902ad0906120803c8d3f19045be442f885e35fc37585d082031cac080406d88e601b20e9c1d30fe1119e1c584668777343c34081db07751a660ba878c8b07160c3c8878d0d0b0bac11945838d321e2c0ba87a306a2160c64787828b07160c3c380eb18b61a143cb46998b061e1c14b80eb0ec21e3c3428797056602a413c8ac484d7103c135869f04f6151a342c1750f4619343ce85ad886e18ba2c1c0eb159600f457587830a27061450544678fa21e7a192c34306f903ae19283b906ee1e8c075878c84670d141194417874611aa192c3250f390cc613f8a0b116205c418a85130d32105c64c43258b1e203c39e422f83ae31fa0ecc1d9007905d62d680eb88ce1e84342803d0c720cc43b08667096e0c940ba87830b060c8c18e87890f1608bc15380ea8b0718743578682864b0c9461741758f1e1d8423387a102ea1ecc1b5417588ce1e843b0878f02ea160a342c467193e1e82268c33b1165119e26880470f39047608e846689a30cc4206868506620f8c3ce85b90b7e0f6c26887908d0b0cc419d87908c772cd401e45ad8b5a1e722f2cc0d0c4916b62d687a113a6327c2efc5a90387070c01e45ad8cf60d8c30583310b1e203c5b24565855618621a6c90b0ca60d04350834d15be28fc27183da8abf21144ac87a2881b0f8c33b401984a6199c3348a910aee18ec1f480190819151606a87e283ab07544c7453f88e602dc5a7451989be0f6a079c0c9184a03ca268c4351165125e3ab803c88c3002c3ce43f587aa18fc59583f488131e64005888687df011c49b43b783aa00f216cc2d909060eda16ccb5d08d231b2119c2a9037105363f58a8d0fce0b640a684d10b6e0fbc3f8827f0466227c3fb42d9892e357a0a6c7e718761d9c3f482d90a1a177c2ff87450e7e11840a686ad13ba1464204414d829a05240ba8b5909b111861b5837106421ab2204cc3b0bbe1c8c31085b30cca17ec1d0846085b31f9c3f487670fe60b643f58a8d100e2a3425b87e90ece16cc4e986650ffa18dc31584c10a7e10243f8453f84fe16cc16c836906e230ec6818253062a0c8434e86250b9a332a286cc1f05b21a9c2658cde8307143c5d7850d0d0a17f42fd818308c1148e2658b76894f1964440869c8813239c3fb43ff80161e1a134c3530615095620482b2826b087c5d582a50d42148c57181350c9a242c1ff84a7017221f404581b304aa186427f855f1301099617b852319060d24144837c82d30dfc1c28a4302d20994030421783e2085c13483128a470dfc1c2834b11b9148665c88288a1b14345f4446d82f206342c243e1888610bc35e42ff808e11a459a41a987c2199465d85fd039a0ac20ccc199035101a60348798840f165c2b24023910e008c405417f808e163c247880f134505463f1817f0fe504de14b83cb040e191c4a582ff02a204da1c3c653008e20a2163c6450099080e306852b0ce634442e4415592f21794069403d858e1f5401e81550fbd02160f18896807b0e1c04287c70406)) (q (ReplayFast.packedGroup 6 0x19c4434406b807a01ac10885c1112216e42df8ccf035601743fe8295047209fc02f882f05660dc404c80a702e22c9400642399246163a108c06b008e19da035c03d035601743fe89bd07c6291c448403d915206ac02e87fd052a00f444882b1039224c4434403d842222bc454804700ba1ff421f8239071e1cc4006827500d61044145803d073509d602e87fd042222bc45481ab04720e3c398800d087e011c42b87810476211413a848f163612dc2258ab10132226c209839a84770a5416c423980ba1ff40d588a9042222bc14a88570f0208e4006823b058a211416cc2b1179631e422f42c5842222bc454823b101209d610888af1152011c24781a305ee06ac1628827199e09d404c813f028a2c9408888dd06f6290c0214275842222bc4548047091e333c17b805d0ffa06ac4aa88d9039220bc08b82ab0dfe071c36d855a8477011c31d84db104d08e60d5805d148e1ff2108c05d0ffa06ac14a82b30562005c60f865f01c6215c1848211108a0bdc6068239099e132c30b86dd098e02b211cc66912be16cc38a882e842306ac60f840f18f22f2c6068cf3170506ae40b81ab01aa1e8a0d5c05d0ffa06ac4228211115e08e442b818b11aa0a7c1b88c1f04a208ac6068026842322a410887a30472205c02e87fd10ae1e0411d800d013632e441787f90da6211211dc81710d2084411c86850abe01aa11cc8690422205c11c823b0d0a211211dc00d0f4622a400588910afe0edc13f88fe847308443d188a904722114005889108e61c2211cc685102d08ce239800c8423035440b41ab902e0bac119886881d3026c00640ab808e13e431d406b81b6182c17f406783560032026c48307c900363de800d0f6e02ac03387c1008e0d9c33b85bf18da10d4074858f0d421f0c03587ab009a18bc3d4406b80ce1f0400687b701560d9c074834d0f861fe43d4806b05b21ee2055c7b100ce1f042dc800d08ae1eda033c51100ce00343db80ab04220a9412a42118f4e0844055800d0f6e10dc28880670ac902ae11c800d0f6e183c05587a70422196c32e8c6d093613443d840ab801a02ac3db42118f5600343db89d70392084211cc7b1047200343db845701d200343db85a90b8616ec6368275096e12a411d4275801a1edc1cb82fb08b2239c2e185bb18da16a407488c30f56197408c82ab0926319c47b833f04e90bee00684370f6d08ee57686630f8618fc3d58341061e08ec2bf42d991ce1ec211cc7b113fe03a411c87a905b21e9c23787aa85b300343db87af0ec608dc51c888d0f0508e660f87af0ec608e43c182d90f4e0bce4a281a885b303a45a4800d01721eda11cc2e101d1073e24381ce837f15242ee8546835b0ee41e140e9801a1edc07481bf035a1ef43d389d70f5608e43e0865305620a4c033800d0f6e10dc2384239856217f46af41bf8f7a03a43d3823913ae1eac033800d0f6e14440df87c105620adc14989bf013212dc4948255886e186211cc00d035a1eda108c57f0f61019e0618066837f00343db87cf0f8a03446c641ad83921ec42bf87bc823b04740c8c645063a0932033c0670f51052e05c84a0826b187459440ff8866175a074c00d0f6e1ef4055c5550f61021e145803c801b1ef400680ff04621eb409a87ab0156021c3d38b750f5201ac2968d0f01d21ee209ac00d01fe08c409a40ff81561f0c07f87ad00161e0c0a587ab0f7a021c3d380b10eb5052e05580870f4e00343e0814b118503fe04387a701fe1eac0c882f108cd064600687c10c7e02ac04387a7046a052e2d485d30f7902ae00687c113fe1eac055800b026b1eb407fc08704721e9a055c0870f4e00343e087af0f0602ac02487ad05e603fa024c5b304fe094c6818c0d06d20dc469085ff079a052c37b87550322012438040ff810e24f43d340ab801a021c3d3823118d21eb2043c00d0f821ebc3b180870f8608c43d680ab026a03fc3c14135815600343e080870f8608c43d687af0ec6028c46c87ab0ff21ea414a895505f20fbc0e4828b02e21e6c07781e3004a07ea055c00d0f82021c65a87c2810f00343e080870f0633340438783014623643d5865900161eb41a0821f07161a5c3b985090f721ccc3fc87a8810f19ec00687c10f5e1d8c05587ad010e03fe0d88534810f19ec05587ad05c21ea414a800d0f821ebc3b184c707de257c17c81ad19061eac145887d0af6021a055c00d0f821ebc3b18253181a340c2ac83cd0eaa1bf417e80e307aa03543d48295119628e463c80ff015216bc2ea81bb0c66294c190842f0cda189430183711996198400c4087841e0842031c20f00c1003600680630f52021c3fc87ac810f018c3d4800b01aa1e0a033c21f00b21f0c03587b880c7003417d87af0ec6019c00587830cd61e9c14a87bd0e0a00541588cdb0f8607240e5821f0b22233435a85a90b7e16e4458827f18da31e419083710a8e11b4665806309d217342534067801a1eb404381550d4e0ddc3e180670f721ef402c8653055610ec2384087801a1eb404387a7052a0f12043c65305460ea417887450926022c04383410eb21f0c20e806b00b21ee2006c7ab001a1eb405581350f520bac3de8233095504d63e1804d80d61ee402c86450f7a144402640ab8c9a1a8433a8d110d42197c05584df05b2203c3de40ab887e13fc25183d30f520a6c350843f04ca) (q (ReplayFast.packedGroup 6 0x6ec0e88504842b2dc4401853719a5083600580d50b05074e0368015007a0f5446c80990766275c14b8c5b001a002c3d0877f10aa09ac46681bb03a223ac40a41d1862e0b2a02bc057003224ec3fd40f195620b5c221405780ae1f94036800b0f0e017c2a240578fee015c0788513001903c600c87050ff5015e03680190ff609f4005878706c603c43fb805701ee249c58686730556182c64781d303a1015e13e848f0556015c10688810291083630a86ab042a2c220e9c30515b104c6030888112f903c603682ab00321fec13e81d301e20154087813115a2328c440803c83a701b413e80570262328c01e8881191d04c62478043092e1df2078c06d055600643fd827d00c200e43fb80f10622045c09883ea81e300643fd806d00161e1c15580af043219040788d27044215843f984b7095a2ac20e8c1130621052600a803c803301b42638b71003104b6650812481cf087c20b4091852a0f542a68a7880db039c445806d007a02443f8812d0292144410f82a30c32022c3ad414980da00f444580e701221fc40e9812d029208343f687968293144410f82a30c321b4404a8c9506221a3418987390e9504b604887f111160d8c411812d111e1b443e5806d007a074c1dc87f112b20d9402f8797001a353c405412d9046024444587f10c7e19944ff85a90ba5024644580e70a2201b401e821f029202440968b5a8123222c04883b70be50246445806d007a15e4245880b10961dd4048880f04760ee2048c85d11161444036803d043e15e4245880b0b021dd4447820d06ce1b7c3cb819d0912208c01782ab083a024404580fa8293222c42e806d007a0cf42e383950b860fdc1068797005e0ef406a8367091104b64688363079a208c073888b0a2201b401e821f10961dd421e86190552202c36f888f077208ec38240e780da00f432c888b008e223c32a865716b6208c42e85c70b52230a03ac20f04d101b6445806d01ce327c03a40e7985e01b203ac775109601b403a80e7076e0d8c32f867b0d5204b418a83231016122c0a4817f89ae00320a4c2a70e4e0dbc13385c30dd5039e036865f0cf60d8c35481d280eb01d40ba4071864627741b588cb14721d4c3198071002e052412781bb0c6901d603686390c3a0354405832313ba179c340406d911601d4191880b062a223c0368823054e194c0618707012211c203ac8b103a201b4411888f02fe194c1b1888b07ae0edc03a873d051a136c67280e683a301b4411888f02fe194c23483d682ff223c0e883630cf605fa0e8c00d19460d9413b888f00da208c1b187cb00eb19ec3d987c5076e1e94305873c80db223c445831d11621c12003c00700061dbc14f806d001a05f404d8a1d06e2282c15b8ceb04a2074437d858480db002c425807500da0cec42340758016212c42888d500ea0c54006829f12b20edc1fa881b0be61d9439a83da87eb0f243b7829707e910062b9884c879719ec1dc89f6863318f410e86650b66177a144c4c10079087660f863d043a00342618666843b0a24414863d0922357c0718363043a1182144c28913ae100418c83cb052e18fc1ea877b10a2199c24c84950d9e180c18181c115ad101e14489d7023618fc3bd885108021b3c1bc44018ef621440c343798d620c6418d8297037a0de418143ef91860fb4311437982121bc414f858a851318fc3bd8851049909963bd8851023a00f205ec5b31a42222c38b800d034602f20b4c86303ba225205ec2f70179034e06980b106c6248417b822710c5034e1b1892105c20bdc04281450cf6229c1bb80d302d20f9c431414590c60514006802f05c220443fb82950aae222c17b8265190628e414488e884cb0b84408829505ee1be442c4145810a0b8440887f705ee068c4318145196a10044454145852a1be4113408585c220443fb829505ee1dec428803d0d4e229c04281a307de222c05ec0bd10b2218a042c863001a09941c582e110221fdc35388a7099e298444582950df20bdc42c8379010a320a094c3b908c5037e1458240812f0514006405181be10cc0288129012e114420344d19132063c40a44a989ce0032253c4e50019128e356828b14060902250cd2707850eee30486130c8a0eea220c4f1088212d224dc48b1009079e0f38312809f013c15944178982105a027c099013608cc02744838fba210a233c70910cd112e44380c91015112604e809b0fe110be27588f2882720a444a826310211026651883e87a71f6c41943cd825a20e21e2c40910750ea63f388310eda0bf441c417f8c1605fc651439b8fce346c42143679016223c3ba884b0a1905363f1814d0ff50d361ea8b56867f18e411a41d59002005440540c181820032093c12703a90c862d9823485ff0fdc2e442fb886611e466c42d98b1a2b5a0d2c1a50019013629f804d058b146433a426184c2018213ac02902010846046808f062106ae05e800c80bb16f41ed403d835601743fe8295115221a401e889113be15fa01ec03d0f4606ac02e859480d71714040403d9152152c02e87fd007a06ac14a886900d6211417b86f90a2d01ae434821100d622bc0d587810dbe20bc11c889100ba1ff40d5829510ae1adc159800d013229d425b801884730e5c0598437179d084603588af007a06ac42b8781034a06c400683d1108901ae454803d042216e42df8ccf00d6) (ReplayFast.packedGroup 6 0x94414f8c0d19e61acc013822a806f039c005806d01a2001c07480990136003418c8c0d021200dc40e83ef12bd00de15580368213039c00380cf001601b40748c0d0632026c04c877101a2042433286690bfa188c15883dd03920f6c2c882db0b2e09fc15c849a821300342d885b30c461f444af881c81d3002c03680cf05660adc2fe81c90cca16a4074810908a215c2084c00b00da033c1ea82b703920acc2fe86650b5203a408480e708ee217c46c881d0c020a4c068892908b215ac30388f102321d742ec89ee8213184c226856e81d30acc2fe86650b520adc0e4800b00da034406780e9130615aa074c00b00da034406780e711b2207436582b30bfa19942d482b703920a4c3b8800701d2114c2b5860711e22c9c0068c6709ae03de274803c81d3184c227856e81cf002c03680d1019e0cec45984050c2602644db82b30b523172068c4b708e603a453e40cf81ce2564005806d019e0cec43140cf81a20034005806d08e603dc41488510ef6039c13f80cf08ba282c14f817111620c5408488a7070e345433b8779059233d415389bb15260bfc094410982ee16cc0df85dd0cca19a412b810d0dad033e07380d1001a002c03688950212229c4318c9f019e00f2084c8950866162207bc8510ef6061c073c0d1001a002c09280f70ef6214445380e7024e20a431f8297166e23644eb895f1186027c35883ed037a0c0c24c84d902121bcc3a041278016015c03640e7824a034400688d5062a039c647882881cf049407b88a7183e0344203800c80a700f4006800b00da0d8c0c581ef00a613e4073860b0e19014e0c5801d001a002c0368855105a1b4c04c8052824b00f4068800d001601b43bd8851024e1a4409241278256049c453412b801601b4071805d0656218a093c0d1001a002c036821d080e049602b882881a321443bd80d081ef002c03680e30c9a0172067c0cf00d9039e005806d01c6194c02e40d1836a05f404d8371053e135c50e82b304f60a5c0d740cf8866039a02ec0f700ba138c56280d1019e0ee43e640cf958a03dc092805d09c603441b5837104f6170414f877b10a210d4248865f0da6027c04d800d019e20a459b89d706f2164c32385d1079e142408a84b4824b062c0be83cb001903de01e805d09c62b1406885c10cbe049413280f6824b17043bd885102fd034647c8ad5024d017602e80d1024a0f6c2e2812703861e72093c00d024e06b4095803c824b034402e800d024a00f40ba812b9972206c3b584d6824b16f4068805d001a06b4092812781360acc14b881b0ed61b4a092c79110b61e72068c12307b616f4206861b06c60344305412389ea0f9202ec8f90822017207bc829019f02dc387407580da002c00280ea80e70ee401e4057816e014e155812680770b94150812f02ba0b7201ac37709a5008614b83d50256236200cccdb19420ac2002c06d0032015c1ea800501e2052433d812501ee00ec00f8021078e0f2459c8803055e2cac5058c7900be1a8c325402180da007c0e58cdb039209f462d800d00e6014c53588110ffe1b24155848f168622c413f840f006a0c543558841160612dc2c38161071e0f8200fc01f0042294c3b4407387aa0a5c5b78278807703dc0e4812500da015c078827d000a316c0068075007601cc4088497091e17cc1ed407387aa14f40bc853b00e6002c14a8b6f0766033c319831f08da151c38e86e70e162ac41ef8390819f06ec2fc846d063e0b5201dc057000a03c409280f700ea01b462d800d029209f41b184b70c7600ec1ea829707662dbc13588cd03760744408407580da052413e8c5b001a002c1c4876f0f1e2ce45b8880312ca026425b8bcb00ea206c13583170dce033c3a940f7824a01b402b80f104fa316c4eb80f71472056203ac2ab00e903de62d8cdb1472200c3b4812301ed0496078820d00d9048e0bc8a0a81ef0ac414c895b0d6a1b34092837106d2063423682570451014e5e5805281e301b400c8057046203dc42a877f00161e841ea8c5b001a048c416829713ae09ac1d988cd037607440784123824600f207bc8550efe002c3d0823b01e3035440a400580da015c62d800d0032002c1b1850903a600143d0877f10aa20b4118851f007a264409188b1062a08ec34b862d1029014e51c845f025a07da002c06d001600142c1805311620c541f8405380da015c62d800d00160524002858304fa00640e9850906c600ec27d805301e20a9c1a887270fdd03c62bc8c4280a718b41d8869d1052310c1ab888501ee00e405782a902760254258400580da015c0a4867b04fa00640e983d518b60034005800501e2056414a8b6f00a61e3c59c8b7110360aac04c84b700eb01d438d813080a701b40ab814904fa316c0068363007612dc02985f918f216120acc215001903c64588a0b19b609fc20781590a7214dc5b881c10ed2146c35d86c104be1d2439085f101e216d41c841c187aa0a545b7823a807718ec414812308c1001614c806d04fa074c62d800d0562072c10a806d07aa0a6415881bb05960c5452981570382072c159800504fa074c62d800d0016103c63c858b178e026433d850907aa10b428586030daa161c10f869d0af61c144148d1d055604c407b8cf900760f6a10ac8110ffe125c2478c3083a701b41ea829713ae0ecc0e9820d16de09ac10a8279119a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac09b857511320cb416f40a7914e1fb443388a70472223c0ee8899005e035440a8621037212243fd82950202210c00a81370566026405381a5012203ec25e8604820300bc24482f703620402000c8a70a22219c142889903721e840e787fb0006210c342818b102a0004447833b086e1be466c40018192187c288842d01462d044a188b7073e0e8424f8723026e1c7416f83910666294c0008338839f14442aa81d7045e15b42c8848305e207e40fe828b075e081c2e541b990ce229c28881cf050a22640dc87a10596075c2b6895709061a14178881503fa063c1d78137093d0b2e30f87fb0006210c34288150b3e063c06481370c0a1ae41cf81ad151211941da888f08560e5c05b8458837314441428899047200bc06a8747111e20543fd80050372210c17b8c83112e1ed446e80af1895073e43388a703b6078c0f28815039e08e401787ed0ff6001442182f71906294c062854d01f1073e43388a70f42073c4218483000615fc0eb87fa839f1e8443388a7039e0b2c3fd82f1164222aa165c7a10596223c0c586c28157346405542d582260c3a165c1e5102a076c2bf81d70ff602dc17d86e31131073e0f28815114e21543bf8689111e15fc0eb87fb03162ee20dcc51103c60a1444c818f026e059435c418b852e0a5441687f91029054e1ea825902a618d208ec8a7023a218a0bac2210ce904760c5811d0fee328c1b18003045a1a6208ec18b023a05d400187f6823b0d8c651811d0372073c44a818f05960a9c40841b98ca608840dc42cb831e20445a883150fa5073e0c587f71946121c1b181ce823b062c3bd88510fee047441441cf81fe0e8c02c87368373086433a418b90c6229c1658ca3031620440c7816b1129062e17382a103720c5465181cf02ea0b2c0c58ac70f090b2e2f08ca2857705d4005806c85730a2409681d0856b1a640058aed1085061e0c6818700c10abe288872e853f04ac0ae81c084af229c428872d105107c6098812f07b505ae23c816a82731d2c0f8831281ff03fc12b813885330bdc0d18384843b087433c427d85561d3a13dc3b70afe1faa093c43308ee04b4144812713cd09e601c800c84df1a1c15a426b8a120e0a134c5a90b660edc2b5426789ba251a132c4a7128d097e0d5823308b5059e219816682d710cc07f813904de05ac0fbc36d03ed095e0b581f6828308740a040958c320254186414982921f4a041c02d084600e404142518846020a127c3a304de11ac24e84ef027d0936030807b0ebd05062548b1482370e7c1d188b71075011608d80448083046c020400d8282003209ec13d0019050e0a1800c827f04fc006423b88d20032115c485001908a6270800c832b06540064197832e003201cc039001904ce099800c834f069c00641a1834200320d1c1a30019088627c800c815f02bc00640b7816e003205ac0b5001902ee05d800c807f00fc006421f89ee003210ec4fb0019045e08b800c82230444006410f821e003208ac1150019044e089800c843319ec30542158cf60c22106c67b06c107de33d851c83df19ec29941d38cf614c201ec69d00790746349803c83831a5c01e41bf8d2a00f20dbc4ed007906be1c5803c835b15e401e41998a5200f20c9c353007906461aa803c831b0d2c01e4187869200f20bfc357007905e61ac803c82ef149c01e41658af600f20b0c341007905761a3803c82b31a3c01e41578d1600f20a4c351007904ee350803c826f087c01e41318cae00f2097c655007904b6315803c825718b401e41298cb200f2093c47911f503ce31380f2824b0f2409b41199622064a028c2a900a104361c685ae801f000c0074109808e1f5a074c38d0ea1039e02384a081cb10dc2ae40df8c721a02068c92d01bd033e1a78792806b137c01a40ad802a01b202ec06d1071015e05c894880a7023c57f404f852a0f540e889ff084100de158866903920aea013c297000609ac15982b10dc2005c056401d84260c3a003c1990019000e00e800307aa0a7c003800b00da033c50e88b106d20dac006802704f605dc3bf88550b261d3402b882d052e23640c8824d009e03942fd86490782226200ec00b019e0c5400e817102fa003401b805300ba034401e831d01cd0346001800b00da11cc06783b90cfa0ba40b280d107b5039e067800b00da0efc073803d0b5a06da073c003001601b423980cf077219f4174816519ce03462d4833080bb01b41df800d066a123c1ed8b2501121aaa029c003001601b400e817d001a001c067847308cd00de001800b00da00740be800d08e60c5400380cf004e00dc41680b7125d00de0678007004e0edc001800b00da00740be8036803b282c06780270006001c005806d076e014c00e8cb9006f2364006809908e600da00ec007019e282c0138855003a0c54416805d007a135c055c5f7001901760678a0b004e001c416805d06e209ec00e8315053e19ec647851b036a003202ec0cf004e0c54003831b064e33ac416803d0136323c00640539416033c1db8027000e002c036860d12ae219a013c00b00da038c1df805c80070a7c0c58c3911aa007413d80270da603bc67580030965009e46a83150316256400380cf001601b41b180990136003402980ab0a3e0edc01384b7006f219443340278a7a142443386d912ad001e00380370316235460f8c39003a) (ReplayFast.packedGroup 6 0x206408806f854e052201ac65f002620fc08e8a0900221fdc001879d006a001411081ab024619dc2de83db01ca099201ac65f002620fc08e80110fee000c3ce8073034a08ec33c85bd0b8a0f6c07b84fd0912218a009c013002200d41bb813b0fee21443bd800f006a04ec06383768027004401a837702761fdc428877b0102204400982e10f3a1fe4414829711b20ac404f80bb039622540a9850f083601ba009c0811022004c14582eb10c60d141bd8171034e065c0308aa103c20314076802503fd004e04080131021020601a8377027600443fb8295031e225404082b30177038c00887f7013202ec68e40818f3a02bc3ce803502760ddc0c782f7034622540b1886280d7045c13c800d104208f4187403580221fdc428877b00d6020401a800f018f1e741708811017f063c0b44035806a204417583a7034e065c1a1883c8177088405f40858d86222a01ac08100d6063c44a8035010a218c101809d8746016424f856303c6165c0f74085806a16f42e283db0ca20afa040c081013a2042040c085111602043ce80110fee282414a867517720882042c0110fee02043ce80a3010a20443fc80a591b220a204ec15d14120a1414f82eb074e0594377837c810b02043ce80111afa1fda01dc0a3019200ec50d873281030044042406b80221fdc069819f0f3a204414a86c31116154c431403d847628fa01dc0a3154900d65ef803b111600d41ed84f50cf100ee01a83db043a186c41480110fee0a5c2ab40358ca219ca009c2e10f39004601e883f0076229c008803506ee004c3398081196d004e035803d107e00ec453801106ee0bc43cf809d0286061c0cf8c690f3a00d400983db0c9e166420980591069004e0358013007a20fc01d88a700220ddc178879f013a20a40a18187033e2044310831510a20f7468886110c1e0af402b80991116343c10281350d3e041c25d81de80d700ec453803d107e00441bb80350a7e01ac1ed409d8ca611fc30d4011802600f441f88510ef602ec063888b014a1e7404e8aa510c6225400880e11021031e484803d05e220fa05dc03d107e0bc42648166807700ec3ce80a5807a31a441f403b807a20fc178803a80ff04a409b81c0808306b41ed403f843e00fc04b403b807a20fc01d881110c60d142a8403b80760104428877b0132325c66a801102cd01060208913105100ee0208829122600ec64b4065838e043c030403b807a20fc01d81af008221443bd81670c72135404e8aed0b5616c406384bf088a2e442e8817b0de603bc05280650241010601d803d107e01040d7801312122e844454013807a20fc64b8012808300ec52e803d107e18fc32f821513fe24b4009828b1212222c11a85a9049204cc01c818706f500ee01d8041196a059a01dc0bb008200f441f803b1022053c1be837f00fe27fc41482a30252262c13087f4829f188401e883f10a20c540b088290c7e0a6c52e88c3183e0b342db814e8177010401e883f0176056c0b0818710520a3c52e81a70709056e01e883f06fa0dfc143871302b6065c52e8829054604a4186403b82ba04ac01d40bb808200f441f80bb1022296c0bec1f3032e069c389832481770104428877b031e02ec41482a31212222c0088c970579057e0d38060817721443bd852d125a0b0c48480991116269468084c707d2178a020c03d107e02ec0be804105160e12020c03d107e019c0d9815f125a03440678403008105f61be837f050e1e6a05dc03d107e1e7c05d88110cbe00f441f8143030e208412b81679212222a0a1c1b30a0d02ee01e883f0176030c01d40bb807a1eec41f40b18522061a01ec363007a2bd4230403d817600f43ce817d141602c205fca5110c500f601e80bf086e1154072c48710c500f601e83e3114e12dc54680b0807b02ec0c280e50f3a2414453811d09c613d41ed832f102204dc08e88a71412073c1b58315062e20a430a89970b46169401e81670c31039605f80e502862cbc4084143816221443bd850c81cb229c27184f507b6047450482f510c600bc09b852b00a6247205dc36301762cbc1b182a501760b041b1823f08c202ec058843704ba07b407288a7023a2824110867708b20fec1ce85c9075a081a072c23f0f3a20441b18461017602c4428877b0cfe27fc119882908b2039408983fd028509761b182a501760af211fc2a506c602ec17a82bc81630d8c49680b10176097416081cf0f3902c605888510ef61e141e88810829704a40c882b8820304a40c9810081630d8c165814b016211820a5c2cb047e02fc3ce87851022052c388882885972bd43ce81cf125a0b0211fc8a7023a28241b180bb047e19dc110825d08c102ee05d80c108c108fe45385c50b7a0f6c08e8a09057e19bc12e879d039e0b0411f811502850afe33986751a2216f425483da8573043c186428582ba04ac0df422f836e23720fec2890381073e152800303fa24ec0e741fd8556000c3f2805f03f9073e00187fb05561f940e781fd85521f8a0e7c7670dbd06e641d80030fe5062e28881370b22172c0d6812f0ac60ae41d24101841e0c2a053c39f18c603ea000c8670372029c3d0800103b6079440a81010ff61b8c44c847d0876047c0628a528203029c00081e5102a1e8443388a70a2215540eb822f0b22120c178846f054a20b43a182bf0b96022c2cd85970c32)) (q (ReplayFast.packedGroup 6 0x21443bd812b004e05741758447105204a41538cc300ca069c148837a804f00443fb8013107e0024001879d003a01bc1944009801200740098c9f114d002640880110fee004c453801d10a21dec004879d046e1e7401380110fee000c41f823300ce06bc431833b09e613f421181b7030e23741c0402780221fdc3ce8295010900264088013114e0074428877b004e00d441f850d003a20440138035107e06ac2148233156a260c12f81a500221fdc43181371162024418a8313093e01040ab83ab001100d600e8035002602f44534035834606ac0d784290466097c27982f70902089c2134027911600443fb8013114e0074428877b05f9007600e8035004e00443fb80030f3a031c00887f7000602fc3ce4027807e20a400e8011006a001421f87f70ef6009a01fc01d00221fdc001879d007e06840ca8062807f00740088035000a03bc25387f700061e740d5803f07b6084c39f80e5025200443fb80030f3a06440c980610052084407d401d803a013c01a801304290076027883f00221fdc1ea88510ef60074414829705620acc0f4881105d605f200ec83f003a069c0cb80611042083c16a401d8026229c027863900221fdc1ea88510ef60074414829700561e741588a81056612dc04c809f04b2274c09f810500fa0c0a015c013114e0044036401d809e00ac41f8013114e1f1c00e804d10420dcc25b84a7043e0f6c01c821302e60912027c83f006a00443fb8013114e21443bd808d0346069c0cb879d00c2013c41482970c7e23644eb8523183e303404f86bd0ba206f43798b86811b00443fb8097014a00ac05b808c812f20fc01a80110fee004c45388510ef602640468829052e18fc04b879d0562027c3338c1f096e132c09f8105181a0c0c0de86bc812f004c45380110289023641f802b007e058407784a70e7d02060a2879c80fb06f416c406d828a20fa031c061009f0aac080401d805620fc1c080ef094e087c38983db021e0072015c035111600ac0098cb5114d00ae445883f006a004c45380110fee00ac0278a311051013e01a8013114e222c26380110fee04a40b0804f0f3a34744bd8c65039216a40cd828b034e065c0318242809f068c24980dc806b004c01a804f06c615f400887f7009e000c3ce806d035608cc2148bd3010220a40d2803500fa023409582ef05a221e203ec0110fee000c3ce81a502b20024046817902fe018403e80fb05a6040a046c013114e1dec36f881080db0204414806d009d020600887f7009e000c3ce81a5010208cc070408180221fdc02780030f3a0d8c2048081012d013e01a883f00ce06bc05d888b009e03f441480d3011a20441458974811b0cb404640d381a620fa07ec0bb111608cc41f806701df02dc06e40e183560372027c0bb111608cc00988a7006a20fc0d7863900ce00443fb831506ea0134414829701c20234408804f068502363ce80110fee344c44a847708660164431811f011a093a070c233085206ac07e808d027d01360268820817720fc03380ba806b00443fb83d5006a000c3ce81a501c208cc21481ab04be13f42798ab50a120fcc06e8829020e03bc4088b2301ee0f6c095811d835a06fa077c0110fee00d4001879d034a038411981ab01ba20a418b80ee820f00443fb803500061e740d280e1046606ac21480dd105213f428484f307aa0c540778811164605b40d2817f00c200e403e86f5027903be00988a700221fdc01a80030f3a0694070823303560374414863f052e1dec20a836b028e0a02070c0110fee00d4001879d06c610240408097105201b6036881100221fdc00180d50f39025e0d281290926025c06ec113027d01064318489026e13f427981bf01ee107c0204097845208ac39f408186c61024040882900da20440bc817f00c200443fb80030f3a0a34533406d80da00443fb8013114e21443bd803281030d8c20480110fee000c3ce81a50322064c0308039051a088c34d4035907e019c281883f006a1eec408403580221fdc00988a7107e019c01a882901ba222c1198081062a18fc04b879d1a26225423b829c812f08cc21481ab04be13f409f809702da12bc5a581dd03a5037641f80bb8026229c008819b0fed020618a8013114e00443fb863f052e061c027c8bb04f100d641f8067006a222c119804d1042140a026c11304f100d641f87c70026229c00887f70a060dcc07a40339472013c05488d880270204009883f006a00443fb804d000a000c3ce81ab141605c4019882900be02ec408403380221fdc01a8013107e013400280030f3a22c418a8a0b02e206ac110827f012e00cc4318841090e2f4a05dc86305de2162040c035002620fc289804d80221fdc009883f00061e740408829052e0134408886313be1efa040c65f002620fc08e80110fee000c3ce8081009b0134009883f002200d432f811d00e628243fb80030f3a218c244802f0176037444583c3059217241c983f7077903760088a470fed02ee09b81ad01ba06fa026c013107e197c08e823b00e62d9a01ac0110fee004c41f80030f3a00d402680bb10523504063c0d5102102ee00887f7002620fc32f811d00061e740408013107e004402680050cbe047450481230fee00d40c280030f3a0a54431848705660dc404c827714720db40e487a507b5013632f8013107e047450480730099) (ReplayFast.packedGroup 6 0x1fe0638137022601fc465880480ff000c04d807f1065044e09781c9086e0ac4149815c818f04dc06380db808e050c0608135025603fc5d1811e818f04dc3f5812f0182056c0638209086a27a4044815c816f04ec06d407180620002007c0bd001e038440280bd001e02dc070807101d6038420c83a510be20cc19182de816f038405b80ea81c3056c0a7814701fe0f6a038c3e3008e09b403880b9821e047a05bc0470fd6000c218883280e310d423b8440801f02f4038800f100a072451c8906801f05ac007806980d21e22007c1470182050c05c87e30ed2052c00780b68173063c08e854d0fe501c605e812b0286033c07f811f025e20142718435008e050c0c7830110be09f440e40318062200c038819301721fa2038c071006102e60a4884680e304bc42340318cbe015c15680bd006202e40c980710f1220040e482b70dda026c01a40b9806202f405c812f026e050c07e80e1086e03641d2812703e2023c30c40d9826e050c0c88562817300c405e81370286048c09884350172137407b89728063015c05e82ad00621e240388c5f100205a40e489d70ffe044c155812902c20c3201bcc1f05e500c602b819300ae00c405e801f006e15340bb4037852a08dc61d8c1f0f1a0364265803682ef015c0ca878d18be05da0cacc791796103c60f8cf30bc905de097814302ee048a018c057032600c20bbc4370262129c132848d022a05dc25a403180ae007c0188a39039a307c0d44031852a00c42678036806304bc0184193839228e20c8c143026a03f42cb80e10b9505a60978804824703f4091811e817b000464f80010f2a05c2031c143182e0b1c40e4031816e05b4091811f0516129c08a813f032e069c018806103c607ea02bc063017a015c1738168820f047c1ed80ef020d015e0ad812f125a10dc0c880570b36172a004c2690011064615780088317062c00440e781ce002201bc037001106162d6800882ff08e40044109821200220bec3b70011021e043800882f7170400441758e0a002206dc0db001105ce183800882e3070c004416d8a8600220b4c4ab0011059e3ea800882c7349c004415f8b1e00220aec5670011056e22b800882b3203c0044047808e00220a9c48b0011053e338800882970cdc00441498aaa00220a3c33d0011051635c8008819b033400441438a22002209ec5db001104d62c8800882671814004412f8afe0022096c35d001104ae3818008824717cc004412197f2002208fcc73001104763148008821f2c6c00441078ade0022082ca250011040e3578008820316ec00440ff8b72002207ec56d001103be2e1800881cb16fc00440e187320022068c5690011033e2b58008818f0e5c00440c183ae002205ec0630ff6030406a8009017a16cc33286370b5902f606387e70f0e241405e87ea818302ec03140bd80120e5c22b87d5086a129c05e84588177002434282eb0955018e03180c101a22bd434c80cf054a02ea067c699019d034620c80c180c603043c340c7818e1faa060c00904721faa05fc47b05ee06ac0d1890c80c7018c00040bb801214440eb80c10ada15fc1d2839903e21d3a05cc13101ee137421a84cc80c7018c05d80b9017d033e00481d9026e14443b285f307b604c45d140c1801204dc28881d70b2215b42b18399035a172a05fc00903ae042a05dc14d04f60022031c0bb017e03040d78063019e00242aa851103ae15b41cc818a819f06bc03b4063801206bc09b85110fc60d3413488c30fca04a40b082ab00c6070430c87f30a1210ac4cd40c1883200243f583970e2e150a05fca5b08322a0425b80ce817702ec05f80c0806b058401a40c1801204dc28880d113fe03043f2812901a70aac12a40d18012106413d40bf817e030411980cf8fd61c2400440c7801219c422b85550fa902fe0c780c10fe602fc3f540c1801203045e840bf801203fc25388e6817b030465e40bb88160bc43f140b18fe602be0ee87ea80cb19d42548064814b02bc06e409f80c2083c187409787460cb4292891b077609aa03cc12d026205dc0e04077925a0a2c1788247070a05840c380cf00ee01e4068859d0945023609b852b035a0c4a042c1a30ff60b8417b873b102a0c540c38029015e1a92040c28b053101fe09d8a0902e901f60cb815e80f7068c17b813b06fe02c414c40718f12000c3f1406f826e10e40bb83a308e901b60628706808306840ca8060806b06bc020822f0069019668883da80c704b40fe404f851600d2026c13109ba319c1334041835e01fa01fc2f704e900d60338380805704dc097811c804f2bd43f9401d805e122439583e6802706940a5810100f6018401c84230d35004607587a08013009c0088013114e1fdc004801d18be0202013c013114e002400e84cf107e061413985410bde0dc200ec027003a1fe400480110fee009c00e82e10a421e7200ec863004e00443fb883f00061e74177801d081200bc63040279022002400887f7004e06d43ce40279022004400988a7003a051400887f710a21dec038883e803b0074013883f035e0e9c0ae82eb02562b943cd402790c6007400887f700061e74177802f0026229c00486b718c2222a00ec81100221fdc14a8009003a2ee43ce401d902200ac00988a7001221443bd83d08013004c4538009193e0072004c009003a004c45380110fee))) (q (q (ReplayFast.packedGroup 6 0x50c017801f01f20224045815c803f011c029401b80061fc43b387e90276011c09b803f1a22006c26486890f0e320c3f582f700061fc40238143016200bc552809900a603e200dc04702b219d42548b08801f000c006803f001e202c3b488150fc600ec00f400f801a003c00d834d1a46009401180010077131c5b882fc804b00fc012801f11321ed4042803b0f4100fe09b8165011d00963fd87f3098e2ac41c7816c80471fec3f484c70d8a345c54885770e3e20da00dc01b0002131c546401b869a006c01180290b52009435b8000804b0004263819b18ca068c05187908047050c2f581650002007e35b807d0335006e3fd87eb025a076c0b885a902ce08d403785fd1565003e001888f00061fc414a877510960d34006800f003628e460f82b3002e06a200dc00310ba0a2c00188870eea0d8c09b8143010e1e5c517844b059e076c12d810302660c4c012839f075e173461980ed049605cc0c485390b520a0c2f8400f80061dd4425800f046e01e43cb400f852a000c0b880ef02022d6c42e812d15d201ba006c00d001e000c02e804d03aa063c00a883b00ae20ca007c003001a003c0028801031e20ec02c8143058e206421d82ab02b9003601b800f004600fc07280ff003600344018b030922007c40680571009007e30e850f15e22d0c0c183a10b9e190a006c023031e05ec07f80e5003e316c03183db0952217c0d182f7005e26e4006805505220dec3ab820c801b010c03081110019018e02c81dd00c60f6a00fc0af02a1006e007803f02f603fc072802300361e243f18b03014623643ab87fe8037003c01f817b01fe0394011818f0036054403483db014623643ab88248037003c01f805702f603fc072861d00461fac00f8c5b000608940a18059058e1e441ed881d0146124421c84a9022e25544f781cb003604e428486e90d0500fe0078023008e000c0a18135027a07241c7803f00f619dc25b83f9156204840ee880c80f7008c09e813503920e3c01f807b1472054203dc13d008e000c0a181dd02420fe433b403f807e1e243f180a304dd00fe01f8151103e01a201fc14300b210ec163815d05561f9440f878a8047000c3f88023007e015c42e407983ba217201fc00310160a5401f406b90760774419400f8006003c03580ad108501ae038800300ba18e4035823480e3000c02e80f1108620c43b687e70c720bf411a85a902e101ae2d4804c801f00dc007404d818204d201bc2a50209003e0018071001e00042d48003028618e411a809d10b9003e00781dd00d5003e001800f006e223c3d088150ff6028c4aa81c9026900de00186390642212c3ba80370fe1003e007800302e216a40778101009a0cfc5ad4029800605f4145802902e5003e001800f00e3008c65a84d0801f0f64007806b8006219c65a885c80b7045c03581a7032e208404f405782860272028c003028605f404e8ac8806f0bf401b8796807f277c09a40318fe21fec3f1872d0fc900a66778248801f050c2f5812d04e2050c0f785ea800700c40014009808e19dc0878050800700fc004800f00060e9409b81430ac606b4014811f027a014607283da805300fc09b80090286000c00783a5086e05742b1804709c6024c38c81570ce9000e0018009028600fc09b805108f6011c3a780290556015c27a83db01fe06b42d38143042d015e05c8bf080a311ec27188ec807f002401f822d000500fe004803f008e08646888be502b20f6a01fc009000600fc09d8057085206c402880e680af00fc02b8009027604dc01480470006050c0bf807b074a344424f80450ac61094138852f035a061c03083db0332070202bc03f0006002409d8029008e05fc03d8d11084a0114297818700f200ac1ed403f8012000c02b83e3085203841bb81b101ce13cc280803f084d015e004800302fe015c402818f10bd015e00180b308f60164553805b03ed00a60ba8009806202f4004807100ae00a4001817f0416201409b8003147201fc0e4819d0322023e0f1814480ff000c0bf8429026e28e415981c90132064406c8145074a035c0fa4071817a01c2004c029017a0024000805700e216cc03f4071825204dc0a180d28013000401480bd026e002402b800302fe01c452e881c80e3000c0bf8143017e0e942b18191039228e44024009805202f409b816102860024139800305ee05fc0a181a3017e0dec1d281330ac607ac0c8404d81de04045ae4029800202f401480030852050c0be812301ee0132014c057017a00a40388143001201fe00f88c310321ffc40d819480e304dc0a1817d182e048a028c0f709ba13f2014c1370006050c17b817d0516048c10081f9086a04c401481e30c32061c0308c830126023c0cc816e80630354001400f82fe000e007805100ae000c03f8031001e054c0c28129032234343c5400380ae00c4007800300fe01c40a9818502520644686881880ff00c4007814303ca06140be808d0262041a018c00f0062014602381848063003c0188057001e000c03f8153019a06142d087950186050c0ad80d100a20e9203fc0bb108501c605d800e80a3014408f403181761a62007c031001e215403f800f0062215403880e1108d01c60078803006221540c7884d02d6211a007c00f00e201fe03f809b0f22050c3c48295028e0acc04c814a813701fc09b80db0f0d) (ReplayFast.packedGroup 6 0x1c0a1804d001604dc0238ba302c5002e0068001000e00dc00181d500ba00540a18af501d6002c40c82c704c601641e2400b809a058c3ab8174800f0034000800b000e01cc00e8137008e00fc008801306b606dc0e881ad07b6137c21e842e802301cc01e800300ba004401087ea802301cc0ba801d026e011c00f880104fe0da418a8010803f006c039803d0006017452381750006017409b80470fce003c013827f085a0da41b88315063e06040e085090195007602380e50fb1001e00680010016001c05b8073008e000c0a1803f1a221e6c009818d030e237400e812101fe0b1200ec045005a0942009c073026e011c008c1c1005603dc1ed400b80060d34006800102ea002c02e80150fce000c02e80151066000c0ea829500ba00543b6865f002e004c40c832d0d8600440ee883b085a0acc0548729040a1a7c07440178006155c02e4013828e08ec087875707b5002e006800106ee002c0d8815505ee007440280070032207414d85570fd5002e006800106ee011c68880070006050c07584490016048407f80130fc62c0c46c84df147e1ffa009c003000e112446587ea8017000c00380eb08920ddc1a6800b00261f8c46c8a610ffe12dc51f40138006001c22488cb00261f94131801e80270ddc30d8a3f09be0822005c0030892202c46587f0800f0ddc023823b0ce90006000800715ea000c0068007002e002c02e8143018203f41c7801309aa2ac41e2800300360f4a005c04d0286030407e83fb035e0bc403b818b127e002c2e540178002001c00b8003015a03040a180fd071e01342d4802309aa2ac401b806b0569008e01b805c802f001c009c0c1016a042a003c0170026001c000800d0046000c35b880a8047291c01f800300ba1e6c42e88cb013231c417b8226802f00040018013015a001c00b805d148e200200bc013000e005c00c8021948e201200cc00310b9005e0098007193e021c5d0800318e2232c40540138fd61fec3b387e90fc6001c00983d10fcd004e00187f109aa2a343f880870f0e1124176400b830e00aa003c00d0016004c003801900021fac1a680e30006017440288330ee2211c14a8c791472232c6818253181a129400b85590d8e1c9437381bb074225943854019800e002c00183d2801f0ffc3f34007801a004c0058003035e00d400380810fd60004105885d0ee2211c17c4007801a004c01a800b0006001c3f5820b000200d40074007801a00d40d7803f000e0a2c0be85030052061c080803904360902009c00b10ce327c001814302fa2b22007c03b0045002e001834d001a003c09b803f000e006402e800b0026082c0108489005e07740008033004a0ea2019c20b000601740198769179a203421682b30152180c08686ec8067000c02e80410066024415981330132029a019c777109a00cc41240418eda206441d842d056602a42f4810d13ad008610580030f92120c001805d0d861e343c7876100661e2a009c00b007e0084244802f03ba004c000800300ba0d341d480410ed2200c17e4041800e0a54012c0e30566026407d8049018a1002010c00300ba006c00587c9052a120c01f8007044a00843cc82b304a60ecc04c80dd1a06303425b861715fa2ac2010c2950d86017200dc13705120e8c21d804a8017000c02e87e7029a1f8c3b387fb00161e1c36f87e500270aac0094019801a003c01f80070032000401a801b0b660084105802500771b0c3c7876105f10096001802390961dd422388228043230c3f2401b835e0a2c0278083030d003e001800d001e008c056880110621db4421801b10320cb41d480208037000c01180ad07360d3400d81a50149006e001805d05761a643e4848310621db414a863905f2006c41d805102e1008e001805d04621f9a007c003001a019c00c800f0046082c012880b0d861e22011c0230fc500660338018804b00940008031993e066a012c0030286208c3cb832d1a26221c02c83a30bd9008e3f287fb0fd2000c1b1834d004600c404340238c721d9c3f480030fe21e1c00d801f812e1fca00dc42d01921ccc0e28a890a2a0ccc1d081190e4602842fa80f2801f00340078c9f0001006617b801c801f019c1b1800302e20a2c07781010002003c0b380f516b5003e114805a801b006c00c800f001a04dc00f80c102560e3c001805d0992110c21582a502b9007e00d8019001e003409b82ad0006007c1af87c8803f000c0a180c101fa0e3c02680ff01ca05d4023805d003e002c02f8af50f160a8c50f82c108562e9200fc14317462c5200dc019001e030457a800300ba050c00d84828033000c007805d001a00143f3801f18b6000c0028833007e000c00287e7069a04dc0a181471002000c02e80230f1a01040ee883b00322a945588099071e034407f8141162a045409f401982ea200414a876d1062000c02e84b7097213140878b15004a206400c83b30dda15640e58124804b050c60b4023800601740a180a30236236409985631032076c31983150155007e0078003000a20043f382950eda20c402e814310860be40be801b81fa033c1c785a9098e2a3c11a400f806e0034007801b0fc6000c4058c5b0045006e006800f00360a54001801f0046316c42e401f8006008c00f8c710565007e17b801e804704ec023815900c9006e006801b001d007e01f8c83026e)) (q (ReplayFast.packedGroup 3 0x86451b84b702bd0016002800780020a8406181e5165e0b9c583400580020354001800b07a6000c005805d001e120c0038001000a000c00883d500ba030c0f280cd00360e7c1e28d231512089417e80c502fa0aa4171817904990016005800300ba003c2418001000a1e340f2812d0a9d0046061814302ca079a005c0bb0001001e00182bb0016001c02e8ba11085001e005800710ce000c5d0885c8017000c15d800b108620cc000800305761f9c02e86990146187446c8819054e07940a980cd025a17341cf81b901be0036544831500d9002e0058067000e1fac43380310031002e00080bb00e1001e34280018002) (q (ReplayFast.packedGroup 2 0x54c2e6805d07aa005c2fe800d0d01002600080050b06000c1e980050002030c0a3800903ca023415483db087a0572004c3d5000601740518831000a011c32f80010186050c007823b11b22064153815d001210ac2488a371682025435f83150d3d003e001805d0146001400080c311b22064153815d0856) (ReplayFast.packedGroup 1 0x3800101aa000c00583d30006001403a800b0fce002402e8c5b001a01cc084400d8006002c000800500ea1f9c00481e5025a0f1406682a9073e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h73 h84 h94 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4035,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1022 84) u116 116),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨Z597,(R (R Z1470 u30 30) u157 157),Z2378,Z3495⟩,⟨Z772,(R Z1656 u94 94),(R Z2644 u116 116),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,Z2052,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R u121 Z1265 121),(R Z2299 u173 173),Z3294⟩,⟨(R Z674 u142 142),Z1559,Z2412,Z3641⟩,⟨Z795,(R (R Z1788 u36 36) u51 51),(R u101 Z2740 101),Z3958⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4074 u51 51),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1123 u94 94),Z2124,(R u57 Z3116 57)⟩,⟨Z485,(R (R Z1339 u94 94) u122 122),Z2336,Z3327⟩,⟨(R Z702 u94 94),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u1 Z821 1),(R u37 Z1875 37),Z2797,Z3978⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4107 u36 36),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u71 Z1158 71),(R (R Z2191 u44 44) u171 171),Z3166⟩,⟨Z538,Z1392,Z2359,Z3415⟩,⟨(R u71 Z740 71),Z1605,(R u121 Z2519 121),Z3895⟩,⟨(R u84 Z948 84),(R u37 Z1907 37),(R u56 (R u52 Z2860 52) 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4040,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u73 (R u65 Z421 65) 73),Z4133,(R u73 (R u65 Z421 65) 73),(R u73 (R u65 Z421 65) 73)⟩,(R u84 Z1213 84),Z2267,Z3244⟩,⟨(R (R Z621 u5 5) u9 9),(R Z1494 u94 94),Z2382,Z3506⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3943⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4059 u50 50),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1097 u30 30) u150 150),(R Z2061 u120 120),(R u121 Z3036 121)⟩,⟨⟨Z460,(R Z4157 u50 50),Z460,Z460⟩,(R u121 (R u73 Z1277 73) 121),(R u101 Z2311 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z678 u30 30) u142 142),Z1564,Z2424,Z3651⟩,⟨Z799,(R (R Z1817 u67 67) u97 97),Z2753,Z3963⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4082,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1128 u94 94),(R (R Z2142 u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z503,(R (R Z1362 u28 28) u155 155),Z2342,Z3372⟩,⟨(R u7 Z710 7),Z1588,Z2473,Z3754⟩,⟨Z864,(R u37 Z1883 37),(R Z2802 u120 120),Z4001⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4113 u36 36),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1167 71),Z2205,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1423,Z2366,Z3427⟩,⟨(R u71 Z748 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2588 u116 116) u122 122),Z3905⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 Z1911 37),(R u56 Z2869 56),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4044 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1053,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4139,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u84 Z1225 84),Z2276,Z3252⟩,⟨Z629,(R Z1498 u94 94),Z2389,Z3525⟩,⟨Z780,(R (R Z1735 u36 36) u50 50),(R u37 Z2716 37),(R Z3948 u36 36)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4065,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨(R u73 Z469 73),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3317⟩,⟨Z687,Z1569,Z2433,Z3666⟩,⟨Z803,Z1851,(R u56 Z2767 56),(R Z3968 u36 36)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4091 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1137 7),Z2158,(R u121 Z3137 121)⟩,⟨(R Z519 u9 9),(R (R Z1366 u28 28) u155 155),Z2346,Z3382⟩,⟨(R u7 Z719 7),Z1592,Z2483,Z3774⟩,⟨(R (R Z887 u20 20) u50 50),(R u101 Z1891 101),(R u56 Z2815 56),Z4006⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2220,(R Z3205 u122 122)⟩,⟨Z579,(R u84 Z1431 84),Z2370,Z3446⟩,⟨Z758,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2593 u116 116) u122 122),(R Z3915 u36 36)⟩,⟨(R u84 Z1001 84),(R u37 Z1915 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1072 u69 69) u81 81),(R u56 Z2025 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,(R u57 Z1244 57),(R u37 Z2285 37),Z3261⟩,⟨(R u73 Z644 73),Z1555,Z2406,Z3613⟩,⟨Z788,Z1755,(R u101 Z2732 101),Z3952⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1108,(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R u73 Z476 73),Z1328,Z2330,Z3322⟩,⟨Z696,Z1579,Z2444,Z3691⟩,⟨Z809,(R Z1868 u116 116),Z2784,Z3972⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4103 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨Z525,Z1388,Z2351,Z3388⟩,⟨(R u7 Z725 7),Z1598,Z2487,Z3866⟩,⟨Z908,(R u101 Z1901 101),Z2845,Z4010⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4121 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1184,Z2251,(R (R Z3210 u94 94) u122 122)⟩,⟨Z593,(R Z1443 u124 124),Z2374,Z3488⟩,⟨Z768,Z1652,Z2640,Z3925⟩,⟨(R (R u84 Z1018 84) u116 116),(R u101 Z1936 101),(R u57 Z2922 57),(R Z4029 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1023,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,(R Z1203 u20 20),Z2260,(R (R Z3234 u64 64) u191 191)⟩,⟨Z598,(R (R Z1472 u30 30) u157 157),Z2379,Z3500⟩,⟨Z773,Z1657,(R Z2645 u116 116),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,Z2055,(R u57 Z3011 57)⟩,⟨⟨Z456,Z4152,Z456,Z456⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3300⟩,⟨(R (R Z675 u30 30) u142 142),Z1560,Z2414,Z3644⟩,⟨Z796,Z1799,(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4077,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1124 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R Z492 u66 66),(R (R Z1340 u94 94) u122 122),Z2339,Z3328⟩,⟨(R Z703 u94 94),Z1584,Z2463,Z3750⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),Z2798,Z3979⟩⟩,⟨⟨⟨Z334,(R (R Z4108 u36 36) u50 50),Z334,Z334⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z546,Z1393,Z2361,Z3420⟩,⟨(R u71 Z742 71),Z1606,(R u121 Z2525 121),Z3897⟩,⟨(R u84 Z950 84),(R u37 Z1908 37),(R u56 Z2862 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4134 u50 50),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u84 Z1219 84),(R Z2270 u124 124),Z3245⟩,⟨(R (R Z625 u5 5) u9 9),(R Z1495 u94 94),Z2383,Z3519⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u37 Z2706 37),Z3944⟩⟩,⟨⟨⟨Z185,(R Z4060 u51 51),Z185,Z185⟩,(R (R Z1098 u30 30) u150 150),Z2064,(R u121 Z3037 121)⟩,⟨⟨(R Z461 u9 9),(R Z4160 u51 51),(R Z461 u9 9),(R Z461 u9 9)⟩,(R u121 (R u73 Z1280 73) 121),(R u101 Z2313 101),(R Z3313 u124 124)⟩,⟨Z679,Z1565,Z2427,Z3661⟩,⟨Z800,Z1845,(R u56 Z2755 56),Z3964⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4085,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3129⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),Z2343,Z3373⟩,⟨(R u7 Z713 7),Z1589,Z2477,Z3756⟩,⟨Z869,(R u37 Z1885 37),(R Z2803 u120 120),Z4002⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4114,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),Z2217,Z3187⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u84 Z1425 84),Z2367,Z3430⟩,⟨(R u71 Z749 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2589 u116 116) u122 122),Z3907⟩,⟨(R u84 Z997 84),(R u37 Z1912 37),(R u56 (R u52 Z2871 52) 56),(R Z4022 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4045 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u73 (R u65 Z430 65) 73),Z4140,(R u73 (R u65 Z430 65) 73),(R u73 (R u65 Z430 65) 73)⟩,Z1235,(R u37 Z2278 37),Z3258⟩,⟨(R u73 Z631 73),Z1499,Z2392,Z3545⟩,⟨Z782,Z1749,(R u37 Z2719 37),Z3949⟩⟩,⟨⟨⟨Z247,(R Z4067 u36 36),Z247,Z247⟩,(R (R Z1102 u30 30) u150 150),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨(R u73 Z470 73),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3318⟩,⟨Z689,Z1571,Z2434,Z3668⟩,⟨Z804,Z1853,(R u56 Z2768 56),Z3969⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4093 u51 51),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨(R u73 Z520 73),Z1373,Z2347,Z3384⟩,⟨(R u7 Z720 7),Z1594,Z2484,Z3823⟩,⟨(R u84 Z901 84),(R u101 Z1892 101),Z2821,Z4007⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2221,(R (R Z3206 u94 94) u122 122)⟩,⟨Z581,Z1432,Z2371,Z3449⟩,⟨Z759,Z1637,Z2632,Z3918⟩,⟨(R u84 Z1002 84),(R u101 Z1932 101),(R u57 Z2919 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4051,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1075 u69 69) u81 81),(R u56 Z2031 56),Z2999⟩,⟨⟨Z452,Z4146,Z452,Z452⟩,(R u57 Z1248 57),(R u37 Z2290 37),Z3262⟩,⟨Z652,Z1556,Z2408,Z3632⟩,⟨Z790,(R (R Z1760 u66 66) u97 97),(R u101 Z2734 101),Z3953⟩⟩,⟨⟨⟨Z288,Z4071,Z288,Z288⟩,Z1109,(R u121 (R u73 Z2106 73) 121),(R u57 Z3110 57)⟩,⟨Z478,(R (R Z1336 u94 94) u122 122),Z2332,Z3323⟩,⟨(R Z699 u94 94),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u1 Z814 1),(R Z1869 u116 116),Z2786,Z3973⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4104 u36 36),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨Z526,Z1389,Z2353,Z3390⟩,⟨(R u71 Z733 71),Z1600,Z2488,Z3868⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4122 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1191 56),Z2253,Z3211⟩,⟨Z594,Z1447,Z2375,Z3489⟩,⟨Z769,(R Z1653 u94 94),(R Z2641 u116 116),(R Z3927 u50 50)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u101 Z1937 101),(R u57 Z2924 57),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4038 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1028,Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z4131,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u84 Z1209 84),Z2262,(R (R Z3235 u64 64) u191 191)⟩,⟨Z599,Z1487,Z2380,Z3501⟩,⟨Z774,(R Z1658 u94 94),Z2646,Z3941⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z1088,(R Z2058 u120 120),(R u57 Z3012 57)⟩,⟨⟨Z457,(R (R Z4153 u50 50) u51 51),Z457,Z457⟩,(R u121 (R u73 Z1271 73) 121),(R u101 Z2307 101),Z3306⟩,⟨(R (R Z676 u30 30) u142 142),Z1562,Z2418,Z3645⟩,⟨Z797,(R (R Z1813 u67 67) u97 97),(R u101 Z2745 101),Z3961⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4078,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z493,Z1341,Z2340,Z3351⟩,⟨(R Z704 u94 94),Z1585,Z2464,Z3752⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2799,Z3999⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4109 u36 36) u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z547,Z1421,Z2362,Z3424⟩,⟨(R u71 Z745 71),Z1614,(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨(R u84 Z952 84),(R u37 Z1909 37),(R u56 (R u52 Z2865 52) 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R Z4135 u51 51),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u84 Z1220 84),(R Z2274 u124 124),Z3246⟩,⟨(R u73 Z626 73),(R Z1496 u94 94),Z2385,Z3522⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3945⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4063,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1099 u150 150),(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨⟨(R Z462 u9 9),(R Z4161 u51 51),(R Z462 u9 9),(R Z462 u9 9)⟩,Z1288,(R u101 Z2316 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z682,Z1566,Z2430,Z3663⟩,⟨Z801,Z1846,(R u56 Z2757 56),Z3965⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4087,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1132 7),Z2145,(R u121 Z3132 121)⟩,⟨(R Z514 u9 9),(R (R Z1364 u28 28) u155 155),Z2344,Z3375⟩,⟨(R u7 Z714 7),Z1590,Z2480,Z3757⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),Z2806,Z4003⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2218,Z3192⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1426,Z2368,Z3443⟩,⟨(R u71 Z751 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2591 u116 116) u122 122),Z3909⟩,⟨(R u84 Z998 84),(R u37 Z1913 37),(R u56 (R u52 Z2872 52) 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z4141 u50 50),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3259⟩,⟨(R u73 Z632 73),Z1553,Z2401,Z3609⟩,⟨Z785,Z1750,(R Z2722 u181 181),Z3950⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4068,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1105,(R u121 Z2096 121),(R Z3050 u124 124)⟩,⟨(R u73 Z472 73),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3319⟩,⟨Z691,Z1572,Z2435,Z3670⟩,⟨Z805,(R Z1865 u116 116),(R u56 Z2769 56),Z3970⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4099,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R Z2166 u122 122),(R u121 Z3142 121)⟩,⟨(R u73 Z522 73),Z1385,Z2348,Z3385⟩,⟨(R u7 Z722 7),Z1595,Z2485,Z3824⟩,⟨(R u84 Z903 84),(R u101 Z1895 101),(R Z2832 u51 51),Z4008⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4119,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,Z2222,(R (R Z3207 u94 94) u122 122)⟩,⟨Z587,(R u84 Z1434 84),Z2372,Z3469⟩,⟨Z761,Z1639,Z2633,Z3921⟩,⟨(R u84 Z1004 84),(R u101 Z1933 101),(R u57 Z2920 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4053 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R Z2033 u36 36),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z453,(R Z4147 u50 50),Z453,Z453⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3263⟩,⟨Z653,Z1557,Z2409,Z3633⟩,⟨Z791,(R (R Z1761 u66 66) u97 97),(R u101 Z2736 101),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z289,Z4072,Z289,Z289⟩,Z1112,(R u121 (R u73 Z2109 73) 121),(R u57 Z3111 57)⟩,⟨Z479,(R (R Z1337 u94 94) u122 122),Z2333,Z3324⟩,⟨Z700,Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3745⟩,⟨(R u1 Z817 1),(R Z1870 u116 116),Z2788,(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4105 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2170,(R u121 Z3150 121)⟩,⟨Z529,Z1390,Z2356,Z3412⟩,⟨(R u71 Z736 71),Z1603,(R (R Z2511 u50 50) u51 51),Z3870⟩,⟨Z928,Z1905,(R Z2855 u120 120),(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4123 u51 51),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1196,Z2254,Z3226⟩,⟨Z595,(R (R Z1468 u30 30) u157 157),Z2376,Z3491⟩,⟨Z770,(R Z1654 u94 94),(R Z2642 u116 116),(R Z3929 u51 51)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u101 Z1938 101),(R u57 Z2925 57),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4039,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4132,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1210,Z2264,(R (R Z3236 u64 64) u191 191)⟩,⟨Z609,Z1488,Z2381,Z3505⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2700,Z3942⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4058,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1089,(R Z2060 u120 120),(R u57 Z3015 57)⟩,⟨⟨Z459,(R Z4156 u50 50),Z459,Z459⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z677 u30 30) u142 142),Z1563,Z2420,Z3649⟩,⟨Z798,(R (R Z1814 u67 67) u97 97),Z2748,Z3962⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4079 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨Z499,Z1353,Z2341,Z3353⟩,⟨(R u7 Z707 7),Z1586,Z2471,Z3753⟩,⟨(R u1 Z830 1),(R u37 Z1882 37),(R Z2800 u120 120),Z4000⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4112 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z567 u28 28) u140 140),(R u84 Z1422 84),Z2365,Z3425⟩,⟨(R u71 Z746 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2577,Z3903⟩,⟨Z961,(R u37 Z1910 37),(R u56 (R u52 Z2866 52) 56),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u73 (R u65 Z427 65) 73),Z4138,(R u73 (R u65 Z427 65) 73),(R u73 (R u65 Z427 65) 73)⟩,Z1222,(R Z2275 u124 124),Z3247⟩,⟨Z628,(R Z1497 u94 94),Z2388,Z3524⟩,⟨Z779,Z1712,(R u37 Z2712 37),Z3946⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4064,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨⟨(R u73 Z467 73),Z4167,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1296,(R u101 Z2317 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z685,Z1568,Z2432,Z3665⟩,⟨Z802,Z1848,Z2762,Z3966⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4089,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),Z2152,(R u121 Z3136 121)⟩,⟨(R Z515 u9 9),(R (R Z1365 u28 28) u155 155),Z2345,Z3380⟩,⟨(R u7 Z716 7),Z1591,Z2482,Z3773⟩,⟨(R Z885 u20 20),(R u101 Z1889 101),(R u56 Z2808 56),(R Z4005 u36 36)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),Z2219,Z3198⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u84 Z1428 84),Z2369,Z3445⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3911⟩,⟨(R u84 Z999 84),(R u37 Z1914 37),(R u56 Z2875 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1070 u69 69) u81 81),Z2011,(R u121 Z2944 121)⟩,⟨⟨(R u73 Z436 73),(R Z4142 u51 51),(R u73 Z436 73),(R u73 Z436 73)⟩,(R u57 Z1242 57),(R u37 Z2284 37),Z3260⟩,⟨Z635,Z1554,Z2404,Z3610⟩,⟨Z787,Z1752,(R u101 Z2729 101),Z3951⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1106,(R u121 (R u73 Z2100 73) 121),Z3105⟩,⟨(R u73 Z473 73),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2329,Z3321⟩,⟨Z693,Z1574,Z2439,Z3690⟩,⟨Z808,(R Z1867 u116 116),Z2773,Z3971⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨(R u73 Z523 73),Z1386,Z2349,Z3386⟩,⟨(R u7 Z723 7),Z1597,Z2486,Z3854⟩,⟨(R u84 Z905 84),(R u101 Z1896 101),Z2843,Z4009⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4120 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2250,(R (R Z3209 u94 94) u122 122)⟩,⟨Z588,(R u84 Z1437 84),Z2373,Z3472⟩,⟨Z764,Z1642,Z2639,Z3923⟩,⟨(R u84 Z1017 84),(R u101 Z1934 101),(R u57 Z2921 57),(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,Z2048,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z454,(R Z4148 u51 51),Z454,Z454⟩,(R u57 Z1253 57),(R u37 Z2294 37),Z3293⟩,⟨(R (R Z673 u30 30) u142 142),Z1558,Z2411,Z3635⟩,⟨Z794,Z1765,(R u101 Z2738 101),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z293,(R Z4073 u50 50),Z293,Z293⟩,Z1121,Z2117,(R u57 Z3112 57)⟩,⟨Z482,(R Z1338 u122 122),Z2335,Z3325⟩,⟨(R Z701 u94 94),Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),Z2796,(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4106 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2183,Z3158⟩,⟨(R u73 Z535 73),Z1391,Z2358,Z3413⟩,⟨(R u71 Z739 71),Z1604,(R u121 Z2516 121),Z3872⟩,⟨(R (R Z940 u20 20) u51 51),(R u37 Z1906 37),(R Z2856 u120 120),Z4015⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1197 56),Z2256,(R (R Z3232 u64 64) u191 191)⟩,⟨Z596,(R (R Z1469 u30 30) u157 157),Z2377,Z3493⟩,⟨Z771,(R Z1655 u94 94),(R Z2643 u116 116),Z3935⟩,⟨(R (R u84 Z1021 84) u116 116),(R u101 Z1939 101),(R u57 Z2926 57),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
