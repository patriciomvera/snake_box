import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 954875284410613892) (lf 132507192058031)) (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 14295916691) (lf 139105000063196)) (node (node (lf 30238247673875) (lf 14227767363) (lf 30238247673875) (lf 30238247673875)) (lf 12148170915) (lf 6510338079) (lf 3522851)) (node (lf 18144022470681) (lf 12953493677) (lf 7047274537) (lf 3539287))) (node (node (node (lf 11074084997) (lf 16107044871) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 1794253) (lf 958563)) (node (node (lf 82814444134824463330082835) (lf 138550008840236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 188022797254726) (lf 7584096321)) (node (node (lf 31338296188951) (lf 15302516836) (lf 31338296188951) (lf 31338296188951)) (lf 99517749035156) (lf 1013431976714698912) (lf 3375413)) (node (lf 106113677910169) (lf 35738356211743) (lf 7315742763) (lf 3359079))) (node (node (node (lf 1140924421) (lf 123155503644696) (lf 1140924421) (lf 1140924421)) (lf 8486322024707295297670) (lf 14832771277) (lf 2056371)) (node (node (lf 29138736029701) (lf 12214362166) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 1810525) (lf 3522821)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974220161174) (lf 107598678076773038304280644) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 864796144299327662) (lf 62129722466349) (lf 3506547))) (node (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104984289447) (lf 6510223437) (lf 2056315)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 139103322218715) (lf 3424537)) (node (lf 10537361557) (lf 11585104751532957909018) (lf 13208364209916567371814) (lf 3342667)) (node (lf 55528357437477) (lf 811075) (lf 139104396091565) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 1597575) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 5436399685) (lf 62129856946257)) (node (node (lf 5436088337) (lf 98967589650476) (lf 5436088337) (lf 5436088337)) (lf 59926672416781) (lf 46734814781461) (lf 909375)) (node (node (lf 3691192343) (lf 15301640259) (lf 3691192343) (lf 3691192343)) (lf 12282388627) (lf 123160269275294) (lf 3375401)) (node (lf 53328528793625) (lf 16980123821) (lf 7584161833) (lf 3277149))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 1925315) (lf 1007699)) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 1843413) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 16107823216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772698647) (lf 6778806307) (lf 3506485)) (node (lf 123708011454621) (lf 4228341815) (lf 109412288176133265261609002) (lf 3506535))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 15906611405) (lf 1126035161941164210)) (node (node (lf 46731190509573) (lf 116560447045686) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 51133398294557) (lf 3244301)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 107598678076771388835266596) (lf 3522881)) (node (lf 11476983971) (lf 1581121) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 647215) (lf 138548935098396) (lf 647215) (lf 647215)) (lf 1044931881915957412) (lf 7583965201) (lf 1007675)) (node (node (lf 99516339626117) (lf 138550948364346) (lf 99516339626117) (lf 99516339626117)) (lf 8855234388183685070992) (lf 139103322218701) (lf 3244315)) (node (lf 4228128799) (lf 16845889723) (lf 9076870068535266394310) (lf 3342673)) (node (lf 29140078338053) (lf 1859779) (lf 139104127393965) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 1477237857080344584) (lf 132507192107217)) (node (node (lf 14026940553) (lf 11543273516) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 12544308434414017740820) (lf 1024097)) (node (node (lf 100615582834835) (lf 16107724912) (lf 100615582834835) (lf 100615582834835)) (lf 11363716797751741530148) (lf 6510338141) (lf 3506473)) (node (lf 35736342732817) (lf 16980025501) (lf 15638257833) (lf 3514795))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 5436448837) (lf 679987)) (node (node (lf 15944596496403) (lf 116560312827956) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 1794139) (lf 3350935)) (node (node (lf 10805780631) (lf 125358553464916) (lf 10805780631) (lf 10805780631)) (lf 11437233557518980268054) (lf 15504023779) (lf 3473719)) (node (lf 123708011454609) (lf 4228309023) (lf 62129722712109) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 100066027552796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89464347790445215167578120) (lf 647239) (lf 7852564565)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 62125695639569) (lf 53332555767837) (lf 3260687)) (node (lf 1286173) (lf 35737953558553) (lf 128108474179749) (lf 3424585)) (node (lf 24741763391523) (lf 11806208975238511067168) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 1008921229322190992) (lf 16980599003)) (node (node (lf 6641530511650192507012) (lf 13893107776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 139103053652125) (lf 3490077)) (node (lf 6375858207) (lf 12953542813) (lf 9076870068535266164902) (lf 3473749)) (node (lf 95119098552483) (lf 6778691653) (lf 62129856929895) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 745551) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (lf 11611185293) (lf 14832804037) (lf 794689)) (node (node (lf 819742003801809030) (lf 14228774996) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363716797751741415444) (lf 12986944728738600452128) (lf 3440941)) (node (lf 53330676293657) (lf 1135009372759752860) (lf 16175145129) (lf 3424613))) (node (node (node (lf 1237127) (lf 13087473688) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 7315497029) (lf 2023635)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 6107586587) (lf 3457285)) (node (node (lf 720660063086346376) (lf 125359358771296) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 15504007331) (lf 3391803)) (node (lf 2885984291) (lf 106115691372719) (lf 68727060930661) (lf 3359091))) (node (node (node (lf 684626317392527492) (lf 13087506460) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318121824421) (lf 1695943) (lf 2023607)) (node (node (lf 117108525670547) (lf 13087752250) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 51132995575837) (lf 3522835)) (node (lf 51129237020685) (lf 31339638497305) (lf 1062975421309026468) (lf 3195211)) (node (lf 55528357404707) (lf 106115624206496) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 58827831894059) (lf 5704933395) (lf 14020088513050675347548)) (node (node (lf 7822230220957683957892) (lf 126456722931776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 9298167940976408625308) (lf 3178785)) (node (lf 12819095703) (lf 16980074677) (lf 7047274597) (lf 3408215)) (node (lf 125906229436579) (lf 125908377247941) (lf 7449960551) (lf 12080701492))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 1630279) (lf 1080995317913600174)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 981901281160872082) (lf 1007727)) (node (node (lf 1677910035) (lf 14228676692) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 778331) (lf 3211559)) (node (lf 35736342749213) (lf 12953493661) (lf 7584161893) (lf 3359067))) (node (node (node (lf 13221568645) (lf 16107233392) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 1925325) (lf 958547)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 188022797254678) (lf 3162371)) (node (node (lf 31337759301641) (lf 15435874383) (lf 31337759301641) (lf 31337759301641)) (lf 1499191) (lf 1859683) (lf 3391797)) (node (lf 123708011454623) (lf 4362592311) (lf 8255299691) (lf 3408231))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 15906513101) (lf 1859795)) (node (node (lf 46730922074117) (lf 13087719478) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 53332555817045) (lf 3547567)) (node (node (lf 50031738707987) (lf 131956697071716) (lf 50031738707987) (lf 50031738707987)) (lf 1107986125593821334) (lf 107598678076773038304280612) (lf 3375425)) (node (lf 11208532131) (lf 864796144299327646) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 774704907479523460) (lf 125354795368476) (lf 774704907479523460) (lf 774704907479523460)) (lf 128104447402121) (lf 7583965261) (lf 1024123)) (node (node (lf 99516071190661) (lf 125356808634426) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 123709890977949) (lf 3473689)) (node (lf 1302559) (lf 11585104749883086422042) (lf 13208337187768711561254) (lf 3440973)) (node (lf 29139809902597) (lf 1614019) (lf 132507057627309) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1695751) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 4765294601) (lf 7584194641)) (node (node (lf 10805715085) (lf 100067101294636) (lf 10805715085) (lf 10805715085)) (lf 11068532859376786292772) (lf 12544308438262509879364) (lf 778303)) (node (node (lf 2080563219) (lf 15302418532) (lf 2080563219) (lf 2080563219)) (lf 6863008549520194945170) (lf 122610177917086) (lf 3408169)) (node (lf 18143888220177) (lf 16980123805) (lf 132506789404901) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 1925339) (lf 1007667)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 91277957943850287122169894) (lf 1745049) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 16912449615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 30239992635415) (lf 7181492323) (lf 3522869)) (node (lf 106113677861009) (lf 4228341807) (lf 16040960235) (lf 3539303))) (node (node (node (lf 1677860873) (lf 92369446043676) (lf 1677860873) (lf 1677860873)) (lf 31338833174537) (lf 8707854109071898083468) (lf 8389566565)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 68725718605853) (lf 3162383)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 107598678076773038304034852) (lf 3547567)) (node (lf 12013854883) (lf 4362592305) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 94569274638376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044928033423917192) (lf 101553901350691461298487312) (lf 8255266875)) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 139103322218653) (lf 3277083)) (node (lf 2080595991) (lf 9224227823600260169882) (lf 9076870068535266394278) (lf 3375445)) (node (lf 55528894341157) (lf 1613893) (lf 8855504637150434525356) (lf 10469212167)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 1477237857751449608) (lf 132507057856689)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 15906218155) (lf 12544308438262509764628) (lf 1024065)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 11363716797751741530132) (lf 53332690051105) (lf 3522857)) (node (lf 53330676293661) (lf 16979959965) (lf 16175145189) (lf 3228003))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 7315529805) (lf 13651140117477859147826)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 6376104027) (lf 3391749)) (node (node (lf 10268893321) (lf 126458065109076) (lf 10268893321) (lf 10268893321)) (lf 11437260579666835849238) (lf 15772459235) (lf 3506487)) (node (lf 8264866511433774596240) (lf 106115691405495) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826474012186542088) (lf 778319) (lf 7852564533)) (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 53332555702301) (lf 3293455)) (node (lf 51129505521691) (lf 31339772715033) (lf 1062977070778040516) (lf 3457353)) (node (lf 29139809902627) (lf 12953575601) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 1695889) (lf 105564391079976) (lf 1695889) (lf 1695889)) (lf 32438747504683) (lf 1728595) (lf 16980598971)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959873587) (lf 8265136760400524181660) (lf 3522845)) (node (lf 86441664369572614550798358) (lf 16980123835) (lf 9076870067985174806694) (lf 3490133)) (node (lf 99517145063587) (lf 5704818693) (lf 62129856929839) (lf 11543085063)))) (node (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 876623) (lf 1085498367650955440)) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 14832803989) (lf 8389533793)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 12148170917) (lf 15101321425) (lf 3457325)) (node (lf 87046201075363972919820304) (lf 1564735) (lf 1080992019110461608) (lf 3457381))) (node (node (node (lf 1368199) (lf 10201194520) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 7315628109) (lf 2023603)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 135802505322663) (lf 1876069) (lf 3440955)) (node (lf 2886000675) (lf 106115691372703) (lf 62129722662989) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 10469629980) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 1827023) (lf 16577781943)) (node (node (lf 117110136283283) (lf 12482895930) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 68725718556701) (lf 3178773)) (node (lf 10477894764999764770828) (lf 35737953443865) (lf 1062977070777794724) (lf 3244363)) (node (lf 55528894275619) (lf 565315) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 1695903) (lf 13892911144) (lf 1695903) (lf 1695903)) (lf 58827831861283) (lf 745555) (lf 16980599021)) (node (node (lf 7822230220957885309060) (lf 131954281152576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 1826911) (lf 3359011)) (node (lf 14966579351) (lf 12550774941) (lf 57731273498665) (lf 3424599)) (node (lf 99517413531813) (lf 125907840311429) (lf 61030076833839) (lf 12214255623))))) (node (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 843847) (lf 1076488969238724782)) (node (node (lf 5435957257) (lf 131952670539816) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 1744981) (lf 1007711)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 6376087583) (lf 3227943)) (node (lf 53328528793629) (lf 16980123829) (lf 62129454227497) (lf 3391835))) (node (node (node (lf 11074183301) (lf 16912449543) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1794255) (lf 958515)) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 188021991850006) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 15436734566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339772796967) (lf 6913040483) (lf 3424565)) (node (lf 88521223381137) (lf 34638576148527) (lf 7449960491) (lf 3424615))) (node (node (node (lf 1677795333) (lf 126454038577176) (lf 1677795333) (lf 1677795333)) (lf 26940786663461) (lf 14832738501) (lf 1859763)) (node (node (lf 46732801155093) (lf 12214460470) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 53332555816989) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220062870) (lf 107598382910851810972958756) (lf 3408193)) (node (lf 12013838499) (lf 864796144299262110) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (lf 128104447385737) (lf 7584096337) (lf 8389615675)) (node (node (lf 117108257235077) (lf 126456320278586) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607889) (lf 139103053766869) (lf 3490073)) (node (lf 2214846491) (lf 94905178124557991190806554) (lf 13208364209916567142438) (lf 3178833)) (node (lf 55528894308389) (lf 1630403) (lf 139104127590605) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1105999) (lf 1204359) (lf 1204359)) (lf 6641602578041397330052) (lf 7046995977) (lf 7583965233)) (node (node (lf 14026940557) (lf 102266124582956) (lf 14026940557) (lf 14026940557)) (lf 11068532857727317475340) (lf 12544200348022960848916) (lf 1720442135247568958)) (node (node (lf 3691175955) (lf 15435874371) (lf 3691175955) (lf 3691175955)) (lf 1482805) (lf 1843297) (lf 3424553)) (node (lf 35736342732825) (lf 12148121757) (lf 15638257893) (lf 3318163))) (node (node (node (lf 1105927) (lf 94568200896536) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 12080242740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 1843353) (lf 3293443)) (node (node (lf 10330428900450345582600) (lf 16913129596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835947558) (lf 6913024035) (lf 3359031)) (node (lf 123705863905425) (lf 4228341791) (lf 1941613) (lf 3391851))) (node (node (node (lf 2751602697) (lf 94568469331996) (lf 2751602697) (lf 2751602697)) (lf 89462576903014139050622984) (lf 1695823) (lf 8389566549)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 53332555767885) (lf 3211535)) (node (lf 981871590655615122) (lf 31339772813337) (lf 128108474425509) (lf 3375433)) (node (lf 15235080355) (lf 4362592289) (lf 110016824881924623630434348) (lf 3375485))) (node (node (node (lf 1187975) (lf 98967321215016) (lf 1187975) (lf 1187975)) (lf 1044931881915957384) (lf 132506252353741) (lf 8255135803)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 139103053717709) (lf 3326235)) (node (lf 4228112407) (lf 12953542837) (lf 8781695141208057757862) (lf 3391829)) (node (lf 55528357404677) (lf 5704884293) (lf 9298226494919463764140) (lf 10470088732)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 1477237857751433224) (lf 1085498367919587536)) (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 11879686309) (lf 14832804051) (lf 925793)) (node (node (lf 711652314142883974) (lf 16913031292) (lf 711652314142883974) (lf 711652314142883974)) (lf 93091568007182266614972436) (lf 6510321697) (lf 3309867)) (node (lf 35736342700049) (lf 864793395117523100) (lf 132506789388457) (lf 3375461))) (node (node (node (lf 581639) (lf 105563317338136) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 5436448781) (lf 2056439)) (node (node (lf 46730922074131) (lf 125356405981236) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 6241869907) (lf 3416479)) (node (node (lf 10268876937) (lf 131955623329876) (lf 10268876937) (lf 10268876937)) (lf 105015642841255) (lf 15369789603) (lf 3522871)) (node (lf 1335331) (lf 106115691405487) (lf 59930565189677) (lf 3441009))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582280) (lf 909391) (lf 7852433461)) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 68725987057693) (lf 3326223)) (node (lf 51129237069845) (lf 35737953542185) (lf 1062977070778040484) (lf 3490121)) (node (lf 55528088969251) (lf 12953575585) (lf 139104127639781) (lf 3473789))) (node (node (node (lf 1302663) (lf 11274838056) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 696403) (lf 16846250171)) (node (node (lf 7822230220957885309074) (lf 123158187999296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691405347) (lf 9298167940976811344028) (lf 3440927)) (node (lf 12819112095) (lf 12550840493) (lf 1908841) (lf 3539285)) (node (lf 125905424130211) (lf 6778560517) (lf 7584211047) (lf 11543830572)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15435874311) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56627600613411) (lf 12175328519692063703106) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 14295802005) (lf 8389533761)) (node (node (lf 13745439023113) (lf 15034081376) (lf 13745439023113) (lf 13745439023113)) (lf 12148170901) (lf 15101305041) (lf 3522861)) (node (lf 88521357631641) (lf 35738356244535) (lf 1925227) (lf 3506533))) (node (node (node (lf 1630343) (lf 13892780056) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 2056419)) (node (node (lf 29139004497941) (lf 102266795671606) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 16846151899) (lf 3490053)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 855784546461073558) (lf 59930162520101) (lf 3473723)) (node (lf 3422871587) (lf 105015911309487) (lf 62129722662957) (lf 3424627))) (node (node (node (lf 24740957888517) (lf 13892812828) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402149) (lf 1958095) (lf 2023657)) (node (node (lf 86321931657349) (lf 13893058618) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607917) (lf 68725718491165) (lf 3375385)) (node (lf 10478164982626875818004) (lf 1531963) (lf 1892455) (lf 3260747)) (node (lf 29140078370853) (lf 581699) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 679955) (lf 16980599005)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 6510338139) (lf 3391779)) (node (lf 8191210140627843104918) (lf 16980074669) (lf 7584161895) (lf 3473751)) (node (lf 125905692598437) (lf 125908377182341) (lf 7449927727) (lf 12214919222))))) (node (node (node (node (node (lf 1204357) (lf 1105987) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 113263053914246) (lf 1974385)) (node (node (lf 3288604689) (lf 138549740404776) (lf 3288604689) (lf 3288604689)) (lf 59926403964965) (lf 51132995624981) (lf 909407)) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (lf 12282388643) (lf 778271) (lf 3309863)) (node (lf 35736342749209) (lf 12953428125) (lf 7047258153) (lf 3440987))) (node (node (node (lf 13221666949) (lf 16912539772) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1925327) (lf 1007715)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 188022797156374) (lf 3227907)) (node (node (lf 10330428900450345598996) (lf 16107044943) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638441930791) (lf 7181475939) (lf 3473717)) (node (lf 106113677893785) (lf 34638576148511) (lf 7181459499) (lf 3457383))) (node (node (node (lf 2751537157) (lf 131951596797976) (lf 2751537157) (lf 2751537157)) (lf 31338833174565) (lf 15906480325) (lf 1728691)) (node (node (lf 29139004465157) (lf 13893025846) (lf 29139004465157) (lf 29139004465157)) (lf 26941055115281) (lf 68725718605909) (lf 3293449)) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 107598678058756990325784612) (lf 3440961)) (node (lf 15235063971) (lf 860289795624386718) (lf 59930162339885) (lf 3449251))) (node (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (lf 792726454291169416) (lf 6510223377) (lf 1007723)) (node (node (lf 117110136316053) (lf 131953878499386) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 139103322218709) (lf 3522841)) (node (lf 2214846487) (lf 12819325083) (lf 13208364209366475784230) (lf 3211601)) (node (lf 55528088969221) (lf 1728707) (lf 139104127590573) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 1695879) (lf 1335431) (lf 1335431)) (lf 8412526040113757855906) (lf 1477237857751449668) (lf 111225344864161882050265136)) (node (node (lf 11879456905) (lf 105564659515436) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786243596) (lf 12544308438262509879316) (lf 1024113)) (node (node (lf 3691241495) (lf 16107044931) (lf 3691241495) (lf 3691241495)) (lf 11363446580124630417428) (lf 53332690051153) (lf 3457321)) (node (lf 53328528777241) (lf 16980025517) (lf 16175145191) (lf 3375457))) (node (node (node (lf 73735) (lf 98966247473176) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 1679437) (lf 811059)) (node (node (lf 1220629) (lf 13893009460) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 15034122392) (lf 3326211)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579666835947542) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 123708011454617) (lf 4228309039) (lf 62129722712165) (lf 3441003))) (node (node (node (lf 2751668233) (lf 98966515908636) (lf 2751668233) (lf 2751668233)) (lf 89464347826477860678582308) (lf 663631) (lf 8389566517)) (node (node (lf 83418980732527781374738436) (lf 126456051843126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62126769446953) (lf 68725987057749) (lf 3244303)) (node (lf 981886983952629915) (lf 35737953558569) (lf 130307766132901) (lf 3408201)) (node (lf 1351717) (lf 4362477601) (lf 132507057873125) (lf 3391869))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 1044931881915941000) (lf 132506252353681) (lf 16980599019)) (node (node (lf 117110136283269) (lf 12885549120) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 139103053717661) (lf 3440925)) (node (lf 6375596055) (lf 12953542829) (lf 9076843046387410583718) (lf 3424597)) (node (lf 55528894275589) (lf 6778626117) (lf 1957999) (lf 11274616839)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113757855876) (lf 647245) (lf 1085498367919587504)) (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 14295916693) (lf 925761)) (node (node (lf 819738705199775878) (lf 14227767375) (lf 819738705199775878) (lf 819738705199775878)) (lf 11363716796102272647188) (lf 6510223393) (lf 3391789)) (node (lf 53328528744465) (lf 1135012671697289372) (lf 15638241449) (lf 3391845))) (node (node (node (lf 1122439) (lf 10201096216) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 6241755205) (lf 2023651)) (node (node (lf 29139004465171) (lf 126455917625396) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 6241869851) (lf 3449251)) (node (node (lf 10805780617) (lf 138552693194836) (lf 10805780617) (lf 10805780617)) (lf 105015642841239) (lf 15772475619) (lf 3359035)) (node (lf 2617548835) (lf 106115691405471) (lf 68726792478765) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678565896) (lf 1712335) (lf 2023655)) (node (node (lf 99516339626131) (lf 12482797626) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 68725718556749) (lf 3490067)) (node (lf 51129505521677) (lf 35737953542169) (lf 1044961022799544484) (lf 3539273)) (node (lf 29140078338083) (lf 12953460897) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 1433735) (lf 13087604776) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 6107603027) (lf 2072701)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405331) (lf 9298154428528259072156) (lf 3473695)) (node (lf 12819095707) (lf 12550840477) (lf 62129454243941) (lf 3359063)) (node (lf 125905692565667) (lf 55531042021381) (lf 62129856897071) (lf 12080021511)))) (node (node (node (node (lf 10000343173) (lf 15436144742) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 1695949) (lf 1007733)) (node (node (lf 5570256915) (lf 131952938975276) (lf 5570256915) (lf 5570256915)) (lf 3288719399) (lf 990909030104334484) (lf 8389402689)) (node (node (lf 31337759301653) (lf 15301640271) (lf 31337759301653) (lf 31337759301653)) (lf 12148056213) (lf 15101206689) (lf 3522863)) (node (lf 123705863954589) (lf 4362592315) (lf 7449976939) (lf 3539301))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 14027432133) (lf 2056403)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365801) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974220161190) (lf 59930162274341) (lf 3522875)) (node (lf 6644097059) (lf 105015911309471) (lf 68727060930605) (lf 3473779))) (node (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (lf 97318121824393) (lf 1712209) (lf 2015464)) (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 10478164982626875768844) (lf 11585104751532957909034) (lf 13208364209916567371846) (lf 3293515)) (node (lf 24741763391493) (lf 680003) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 14698586323) (lf 16980484317)) (node (node (lf 17044108140563) (lf 1695939) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 794719) (lf 3457315)) (node (lf 1318945) (lf 16980074653) (lf 62129454243881) (lf 3490135)) (node (lf 99517145063557) (lf 1026937276964839618) (lf 132507192090855) (lf 12482723847))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8439087378fb61cda4c3c7db130d1a9e10c83308787051400186a70dd10f061e180790781296e52d8312958b003401c8005006e03e409c4a9b91ba2a6a561c82b03ca210a224c44108921862560c5070a06267255fc48909151be603586cb0f921be255ec5ef0c2d2aee038806f078d2ae62fa85648f67086419644f7883e109427b46d18f661b4255bc1e511352ad61768a2c956713fc4704ab1862a2abe387824e955b0fac2ad44898c5a12242a34aab88ea123a554c5ef0c352a9e0118556954b0eec1dc807e954707ac0ee888095430bb44c249b985be26e254fc45d08ae186a54ec475094913e62e285bf128513d62988568884313e421084f49537200403f4a998406155254bc2ef062d2a5623d84fd09412a4e07e84a4952315f42028a8f881e2a362508a8b842e1d32544c635150f177c3404a858f421f32541c7a10e112a061898989091d29fe05e8a7a8ec31d8420e4a7d8a4a15ec5148a430a8529ee096872306251d7632a875c94f30bb41984a7788ce104a0bac34306820adc0ba4a758c9618ac31786790dce150a539c47507e212444e1854094e315f41f98a6d0ac6157c1128a6f8be22562536c52b0a5a25624b9c351073a0bcc1e8897314ad29ae314848e94d30bb45114a67820a04043644a6583ca298e17683148edb1db420887d10e9d298610c834294bf0d5c18c49ad87e226b252ec31514b718c424749bb8eee1c3e4dd870e93ff193433c89ff091d296631a896a94af04241974a558b2e155a3eac4050ac51e6e24e85568dcf1f543cd46e18f8e1b82361c6c30dcd1b36366806a94a71c8c0964a51880a14942af46bb8d761c3a527c237067d25be32086350022028c4b78343056e0d02386c7c70e1929362c58554949702fc51c4a498c6a197a3adc75b0839291e167835b009e291612b812d0e1e1edc371498b93161db2521c7970e1526b629285408f73149423a8491135a1dac3ed87b88a27144c0934a4187e2160c2a54a3f8196134451d49b5936a151a51ec3f1135128ee1f8848c9473063c51bc04f02591d760628490825f04bc13346ab883a1aac3ae46e58f221b924adc63d0a66256c340496986860cfc07e839b024e1c961e889690dc11ade39287270d6e1aec3e9879b146b19e4313854294670bbc4c24a31943e080c13585550aae111c0118400945f16242328412945b088c1964a2b8aea15042a5852503d6079444e859110d528a62bd8223049d289e111858104a528962c9865e9443139451047778caa031418c42178fb61dda107c20f0012085a511c64f06211b6e0d582df07b11a8e2cb820304d5033e00180cf0d461f2436d4a2188fe127a50fc20307fa155a50ec5ff0c29286e2ff85370ad12866089807e942f0b5403f4a158b9e284e299855294230b9416b807e941f0bbc1884a0d865e0cb40868227044a1b22505c475094502162088085081d282606283130c621242503c66906bd2816313862b0a8e280e4b1831094030ae4158826c93ff1f4c3b7c7c70edd1d661d4832e8de31d6420e46bf8d7e1bc235ac6b50eda1242362c8f70bb223ea1dbc6c50e6e0d821dac3b5076d27f611983bd067927ee349888693f31a6443f49f785c227d613681c304dd27ce1d9834093e3262424849ef85aa09b24f6c6550c9e24da4f5c989062d27a64ea88b10ca222d24f3c69711092796298855293c717642aa49e18b5a277e260868093bb0b6c2f0861c93b70b6c13749d9888e111434049d78d3221024eac6530caa24c24e9c39d07a127464bb8562939f25dc2a349cd8c6e15524e5c6370aad1f563db87d4845f08bc18383429393151c4e3c79b0d761c9c18b49c592c6151a1dbc3b700fd270e3cd87b70ee126f611989bd0772270631d8344937f08bc183833c82eb05d403f49bd87720cf24ddc6bb0e4d1bce36186f28e371edc38d49b985a601fa3cbc7d10f2d26de26d86788e2f1f4438b49b393661c924dac62d092126ce3e3871885b326cc16c82db11f526ce44782e1113d26c616c81fb04cd26be4a887449207240c00b49ad88ea194431949ab9026246403f49a988ea12424d3c7190f331f1c3cc48d991b2200400b49a585c209b24d1c2e10c3526864b887088e6b13ec39a84a30d861e024cfc1270e5b1cb43ed86dc933b01ac20e86cd0f961d624cdc33f068605e408a49998c760c824cbc6570b1a197a3d2c7c70f49265636187349327165c2aa47d98fb61f624c8c2fd0681263e3ef877b8f8e1dea395c6c30e55263609487238e46262e3e886de93131dcc39449878f7218ca36ac2e103420f62358c06b0d621b524c2c1dd0621260e0f583109303068c0d8807e92ff0794188497d85de19e4189897b92aa1f4a3b9c6bf0ee525e617783128f9f1f443e749778f2a1e863ed87a092eb0d3c162822307a20cb44b9c74312e31f6c396496f802e08fc051834292db001c008821092d7166432f49698f8e1d1a4b3c15f02ba017409f813d0d93000c03586a50f961b32030c15f02ba018409f86c90d53000c353c6a90d4d25962a189638e4e25863db879a92bf0bb418947498d861d224aec7d10ed9256e27084e908592566001841d0d4e1f143ad495789ce1a024aac6b70e49254e23782e30c3525463e88722929f238c46f849387e2122a214c429002d123624686230925158611385f70ac125361a48351105d) (q (ReplayFast.packedGroup 6 0x261a244c2f903aa14a42448986966f21ec59b4b3b8fc21d7c2af4b39817e0e444254b3780160054009877e966b19a44c34b3382461292598c0c503ca2b82597c2c916552cb60f08b2b87022282594c2ef06b2242a593c4770986123a3ddc00b0f75021e04381dd156e164c44f40878aea031432a8359010e239c2c9858f11c623941f88525164b151c3cf879d0e561dcc18a86310eb9021e1ac82ef12161c8439b87290dca1c9c35d8b2712c21dcc2ba80c51652013c51b8ae104a604a404388cd1032247c4a1890904320a7c07e81670cb2163c1a183450d9a2504184830707360e2c10e8783164a218a594c35905de242c39386bb0aea013c12b4b2785de15d406283590b261634468890f124e208444f89470cb2013c51b825704a604a404382bd057e086410e80fd02ce0f641a186cd07160e6c184830710ce005c592c66900320d8409f86a48d9707741ac87770e4e1c6c3948ad9051e0a2c02f805d01ff0314177827504e609dc3ad87610d521ac423c813f01fe1b2a591c88b1643196432f491191e2244258fc7770e4628da449c00b11252c7635d8256956f077455b4b1b8e521dcc3ae4b19806200bc0944b178e1e095a58ac1dd15b92c4e3af8726961314942bd85428ed31abc3b44a4b817e13445848a4a96230fc4587c4110a8e2c363cb874e96171e7c2a34b098dbe257451d4b078bea101423a87570f021eac2098411094212942af846307e6140c0818a6c960b1c4c3618afe960717942ea8915915e2452580c1e10a852bfe17e825704aa073c10c8321068602bc07e812895fb0cfc1a181790147028c08a4199833206344304afb918e005400580130f212be62518af7842e1b7257ac343056e070c11f4af38a6216342aa4af1847e004400480f295df13442464aed8ad215bc15c860295d702e40668958931f263c2504ae9898613343b04ae789f6117c2904ae5844615ec5714513821211d43908729042e1b943b9851295c714942b14513959e144c2474ae18b0e0fc44da4adf8b26185a455c00b11552b76027858904ad2b6e13a852d0db12b66163805b051d1ae61f986b895af225444f85df1207002c4814acb80261e0a4b7c479091d245600a801300161e1a488c0150026002c3c6490b8caa031418947158b7a290213ec5871595000e001871504f9241e2c7865e9207004c00a874a91ff25c451648ed945a268412748c3802a004c3c948ab802a004c46c4893802a004c3c24877809e28ba3ddc0150f751ab6064805d07e6011c0ef86ac9073087c41c485984e61b2241cc21b14cd204e39987630949203e09486dd12e21d62404c34f06a220aa3f6c58d0a621f6e2ab8555088f111c20047d184ea281a3e5c1e104ad1f26482891b102a1b223e3c2ed0f7a0c4c3e2c9510e5d1f0e29986488f83191c24f47bf9096079443147bd85da0cba2b8c2ed065915b62b686370ae11eee00987ae8f6f00344b740179046005a3d6c8170f591e9e41387a68f271fa43c947918ffa1e423c6c8050f191e1e3fc87868f5f204c48147858fda1e123c1c81b0f051dfe3f8877e8e971fd43a5442d901e10b21f2c03d07c9101e22c84068e83203c3a0442d901210b200ac0150859002e005842c8027004c21640179222005a3d6c907002d1e9e48a80168f2720e400b47919186005a3c6c8ed002d1e1e45580168f0b216400b47839216005a3bfc877002d1d2e44980168e8323fc00b43e587ca005a1f3c3e7002d0f8e1f1801687d30fa400b46af8e821aba376c7410dd910763c6841c80d71e3403540038f1a000a363c78d0d8d14be3e2852e8e0b1f1438246f18f961bc2352c7cb0d491b063e486c085571d2c15541c18e960702050c74b014100763a5801c8e271d2c389471d8e961c7237fc7c70dfd1d463e387508dfb1f4437e46fb8fa21bea37ac7d10de91b4e3e886d28d5b1f4435647398fa21ce2365c7910d951ace3c886b28ec71e443bf47558f221d5236bc7b70dad1ae63db86b88ebf1edc3d347538f6e1d4a37bc7db0ded1b663ed86d88c671efc319471f8f8218ca380c7c30c651bfe3de86328dfb1eec31945a98f5e16a237dc7ad0b5114be3c9852e89771e1c25d46f78f0612ea37ac785097510f63b1843c883b1d7c20e42ab8e3e0aaa0e0c70103811b6637d81c08daf1bfc0e046d38dfa07020b9c6f502e51b3e37b817281431b6405046cb8dae0282035c6d300d51b06365806a8d7b1b3c035401d8d82007235cc6b900391ace35e801c8d5b1acc00e40038d5a000a357c6af000529c61f68a7092df004c4b74a678062299a3dcc6510f71291e2c48a469463002c51849b58ca226d2504c655141129b61f08a6c94e7194453946b78c961ada515c6531455281630f8a048913188c2444a418ca229024adc3e912b5274e1a489d295ab192c4c14ad38c9e2a5a568c64f12f127f618289fc8eb30bcc3ac422d806608b2114c033045108ae019822a8a5f0f842974051805e0142235c44f08d5264632c899088030f8c2004059806e0162238c45708e1045601c8114823300e408c423f807608fa11ec03b0479090601d824089070f9c24143ff87c60ffa301c45d0c05142e22d850a8a13116c284440787ca101a302c45d0c09045e01c8116959f11d4566c10909451b46368806a8d4b1a940014acb87e21042564c22304a51cfe3a5873e958f) (ReplayFast.packedGroup 6 0xc2c5af88e68617238431181cb88ca2acc54840ab914a193c47486710c4a188c40086570a6216342b786490432072c5cc830b117a02ac1a68109097e1cd41984a4b832625d446e83f91156229432788e90cde292c24c868092eb064c452864f11d212a451088e1149625d42a98af18b262b9e34a88e692eb288446e86430a6625d424f4a4b91ba17542f288aa832712a40c947c18c4a188c11184051705064e47081930f82235419083850c7623a45128a4a8f83064c1908303060223641fe87c10d3e23a2567c5310add2b3634f88e0957310141d18b928327064c4748a6f89520c6a525c69b11cd0c6e34888e08327081c1c284a911aa23841c8885303260c6a3e0c6450f8219fc2ac497589da22aa240c62315662b321cbc59513c50c6e0fc820b11b2120410088710636223431288d5072e292c53786590cae22f447283a312e929be324854d0cbd292e524867d0aa2127a50bc98906250ace48a8355166d072615981c89413194c0f7831493e7295c5c08ace84ff0d2406585f28393072413f496985c6285a0bdc575017e2ea44a5817b110e16442cb89490a7e2512304c0450d9117ce1d187c68a7f0fc43288525080a29cc4d4876b0ee21e843a9855f0c12103a1dcc95112ba28220bdc243149612142ba8151023614fc4a2858d129205ec37287550ee61d8c5c288fd0be622ec2028a9d01fa0424469865905fa2e944c8834307722bc22f9c04f017e0d6432a8a3702fe11d42028aab082612842608ae682f714fc4a2804f0b1a25245d4894b017e15d4394817b06b21a5c47e85f3025203f408488d30cb22ca447486ad860a27ca2f9c6551256244c41286df12ba1b7410b86c3017e11d42028aab135210dc54e84c907e6040c53685f282f71c4429f8945009e16344a48ba9129602fc2ba88bb02f623f41ad818d059e095410c822311a6196417e896882f722ec29f8945009e16344a48ba9129615d4495882502f61b0c583417b8e221ea40278ba9129602fc2ba817b165e04a432c810911a505ee29f89450b1a25242028475009e2ea44a58a4b017e15d44958913104a0d4c469865d0702228455c80fd024a12940bf87790efa1ab43a9841308be05ec31085f50abd05ee23a80fd094a1de44ae80bf02362aac21b84c1099214840bd8115012e29b45374ab985fa0d0c10c8ab88a7f2ea44a580bf0aea24ac48988250ca20fc42cd88bb164a1e7429f87750d862e1447e8b2d148216f45954b2f809e04a4597810915fe234a29fc3f10ca202fc246849115c2132431681e70a7d2c9605f87731351166e328835903ca2c94317862d13e20c522b0c55d0b350e8616782230dba1b8c4b887a10d76158412a804914ce0cc41998b9507421b3229fc54103aa14fa5d4c5750b1e16642c98949110e2514292865107e202fc5d58b25175223f45c2898b13512c9632881e516492ea63288ba911752eae328835906b622ec47e8ba9965a2e9e2a389c3135129be2b1855f043a29ba525ca4b127d2bd657a8990974b0bf43b689910686070c1dc823e94972e8432e84d1017e15d44b5858f0b26221c4a489450a4a28ec1f8865114961dc41ac835b12c222ec47e8b2d0a8d2e8e2cc8ba18d2a252a5cfc223145a159450cc75f0e6108ee552833f068208ec50c4b9d85fa0d0a5cdc47b08fa25621b2c27506c9141625284a708fa1aa42824b99860e0c241f145058eb6141435e4b97820e040c364410b933a1d6c28086a90216282a5cac2f505ee1a9247fc1e1145229f4384862511fd2e4e2c08b930c5e18b45168b8109412e4e111834f0ac61eac3d489950ec628b431884a08be7101402787570f021eac2088413153a158c2af83f307da11a40818107043a17ca5c8c98503ba1c9c35d8a26971f17145804b8d8cae15bc2b48b8b857208f25c4c491131604a25c3c5410c5a122a5c2c35b017e063451b4b8390260cc25c0c7630e652dfe44c838710c12df6427838711111db617e832087bb0f741ef83db11521db43ae4b7b8ea61dc25bcc35306b622fa5bbc13d030205725bac47909210a8e15482a3049d0e9e1798105074d2dce3168562936b1d6c29486a88f631e5c4ae83f703ce26d22e5c5cb083b10743d84b7188ee122a5b7c821121e26725b6c861071a22625b5c383070221323c8c3030f210d960b6816b06c903a629480e896d32c6459f899c96cf247c484881913392d96025812c96c7085c2524839865a20e419745bb832a1af22d7c2a706610e9e1d3832e8a7f16ec2d7853f0ec21abc23c80b509212d8649680150016004c3d347bb92321eea37cc6710cde20f400586f896bf17643404b5d8cde19c44884acb96b22b2a5adc2c704ad2d5e07e8a608bd317842f48b5696b317642f28b57925200540058013002d2b2e4a189210bbe00540058aca96ab22e42ec88b48f1317843c44b53913e176444d4b5190ce17644314b4f85de242a5a6c2c9059e223a5a5c3b1075e1b325a4c3890eee077444640e983aa150a06bc0d701d22362461c049032a04b237cc83d0cde19c446146ab8df2123c21b86aa8be71a9435486cd0be61d6a5a3c899040e24e25a2c385072221525a1c38f072221323c4c5e712850f9e1f383e90c9110de247843709211aae355878909bd2d0623b814109921be437b4b3f87be0f6c24846f988ee12cc247419b8df2066a59ec3df07c2))) (q (ReplayFast.packedGroup 6 0x1de43be87970ea61d7c2a384110492158a55cc0871565072e25588df08ea120404388e10b2e16642c888e311ce23941f881ca81f7021c55c40f581ea001c07d448189022cba596c0c50a26242a548c3310e5a04a2240cb21117a0e14452808711c22acc202838b10a6120406580bd11be12ac41944818156120441984ab11be22ae26881de89030bb41a6810906260c2c25341df88ea123c25080d792ba1de2043c1df11c6035c32f8657010e15e447240d781ae077c47184a911be15d4256883307e22cb445588e50b2221c42408a90965b12a446f81df11c60fc425688330aea035c1c4888d0b7a239c1c28599114a120443840878cae23940ef88e30952237c23a808701ae02ac3ff88d711b622ac1f885ad0d020e24260888d129e171c59641df8952237c06b8389111a2e0c2ba85930b2e239c43882c903be0e144528389111a07740278359162e2d225c1c4a911be265c472840501ae0e144528475164222f425682ed10660d34084890b094a0c2e3b18728810f12a446f80d7070a0e2c4528853019629242568833061621c41ac8b49010e1ca40bf86e5146d0c2e2ba85970b32164447188e70a7e2392043c5750952237c06b8385114a0e2c42980cb071222340ee804f16921ca439386e50d7604a412b81090592021a072c2c915b9035e18580e501ae2cbe4728a1f8cae197a06bc0d70b5a22ac4718a1f11a922ae2bc88aa948b03143e348019386122a072c4a911be11d42ba88d5148a23942c6859111c621c425683f1106612041ad88a501ca0e3c429888d03c22002522c0d70952237c2ba85ad11aa22ac4718a1f8bb2287a46cc70f15b922ae2028475015614941f88a730a821e543ce82170eaa1294208811d03bd166e3cf871315b9035e06b830b8952237a06bc0d711aa29141854481818a166a185c30b11c602ac46e8475095a20cc1f888d90d021904338866f115610bc24084910eba02bc19088a489030fc423a857501561ffc46b88db0eea1b0c59688e50b221204438885306b60392596c77112c21d4c3b587a1042e149420285410942157c042859f0bfa2b0246cc57511c6130427588d910a61dd405f86c309022e1447288710a7e166447349df88662672185c48508ea197c185863513bd2ca64c581269637261c39040e587220e4c452888d03d60392522c0d711aa291434086350cbe073c47184ad08ea20cc1f8880110a60e44452835701c9200623a80ab100202fc2484a45839e121406b88e311aa1304275885308ea0c2c40088d988ea1214055894e900315d405587750ee21b0c4b0848111ca14941f885468903164443884ad170a20ca185c0ab0cbe196432b84ad117a2394419894f021210145b1876a81af12a406b88de8327292434040d791ba256c242848111ce164c2aa85530052035a072cb1b0eed035e32f8635165102ae055819310e20c2c072883311b2035c522885311be193432888e911c60e141c788d510022232594c9d908012366452865511be2ca4072883301562cb446f864d0caa194447488a511c6164c2ec831f139a197a072c30b01562cbc452865511be039406a88d8965f0c2c05580e301a62362596c19310e2013c18580ab015e189452288a50c9e194c1ac88e911c6164c2ec8b2d11b203644298b2f039e083418783890e522354372818d02592cbe52288a50ca6238c055849d0ab52cb61fe80250ab5291618580ab01b603bc46c430b86162914474864b11c6164c595c68f11cd291659588df0caa229452288e7001200440558391070a03cc46a86a1095a2382595ca451653239c2548ab98d2a2382522c30b0aea064c43880ab015e164c47186530ca2229446f80ed01ce214c419804f071e0e1444688d503c20d6c0c682c514890c2e055830b10662ae459480e701c22294327865311d2238c29a8b2b11ce17641ca81f70aa92cae55c84809653002446f86550ca222944718b258a6a07e43ed4ab9861620cc25588df0c9a19544748a91870a22923e0c4a315ee049a185c19310e2197c32c8657117a23941a981090f81064e0c985970b32238c473864b0ca623a445283850901064e18588e30ca2064c46f4a4b8d32238250fc69711cd0c2e32f86370616237c326865511d222941008397070a239c240c69711a90c2e32f8659117a18dc05580af095212742558a1f11c2155c419820103ea042424088a511b21e041a680d90d86214c0e8c18f024d02ae05588df0caa194445288e303a225d443841d18156237c32688e90caa229432888e3070a23540e8830b1642265c45e88e5069e2acc55c4a47880a2e4a1d0c7630f510c2e05588df0c9a23a432a88a50ca2238c1c288d503a223842c9830a83a307440efc4ad1065074605588df0caa229432888e30c9a23a44ba88710722214c1c7888d070a235431087ff11ae236c05f818d06b6292c2ba858d0b2623944738b85148e073c0ef81d10eda0e8445e4a4b8caa229432688e90722214c1c288d5031a02fc3128b21117a042409386dd12e20e8c52b49758402165c190863b0cbd2006162835b10020e8c45e8b210d2e164c4734801970a063439247358e8e0f4223fc35b059e2b72185c6a111cd02ae05588e30327192c47484a911c2194c45283850d322352055c8010326229432788e912ea0fac1fe8a4b08fe139433884a9095620cc20380ab11ca) (q (ReplayFast.packedGroup 6 0x11c45fbc09117ed2fce61b88488c2316ac308860517e601c45e1ca01178609a2049c6170c36110c0498470986f0d34469495385c230dc134826d00420164038895308de18142d5861c986f0b845f9851f08de0f6415b8241001201644fa4c3592ee157a619c69b0d3a23d2618c8f906a2233a369c2f30a4a089413a81d90ac61b4c3d14c2f894a30b63b1871e8b5317c413b85a8985711d426d80bf13fd30a6465835111e9309e464835111e5309609184a69847120c3244c218ec61e724e3c5bd03d6271c5fc4c1f817e14fa60ec40502122ecc2af4b878cf21f4c3b78799170d306e0f58316935b19444d64c19871220b260bc3a10abd305601c803b0685304e469835111f930461d084a4981f09a4010826c981b2dcc2524c0b91660d5c47a4bfd97fa22c2604c8b706ae23e2603c20304dd301634c88ca93c708044f14c03870a252a600c8c9069a22c25ffc8b3069a232a5fec35711e52fee34a88d097f314942bb854297ef09b44fa8240929b25344184bef91f60d5c45c4bed97da2fbc45f4bed86ae2fb25fac8d1069a22e25f9c61d0c360ae42d5860497e31a5447a4bef914e0d3441a4bed929a228a5f5c6d10dd626740a2866b06c104b6060804502592fa65f3887306ae20aa5f3c35506b220d25f1cbe310e60d244374be386aa0d2c45f4bcb89b62aaa1f2c30707c92f2649f8ac78d1e24f2540c69511f5084e00380110425023e134808f04d5270606580bd107d224e42e8892936b2d7c2608870867b270419e48e985de19945638a2291b7077443748718caa2a02178c1e505e202cc18a4345892218b42a042df8a4e26d2169c2df05a62a9403f8113068908ee32d823a8bff0c4431785468ad7076c35445378b16279218dc1e50a95087e1708268821717fc29b856a81572dcc2504087821622f446d831b069a22941a888d5043e21c404388e90d22120447088e50952237c0558b2b81ae2f4a537c321003e016218dc08711d20c6c5e44a698802108c158431b810e23a453488a506361dac0558a6f11bd0c6e10f8871010e23a45e5821712e22cac10f88710902239408588bd063600fc46d826d043204241988631080a1292595c21f10e2021c59588e894d3087c438808711d22cac18d803f043e21c45f1826d043229a25f1c08711d2087c5e5887094d3042c45e82ed063600fc10f887111b6021c474826f039e29a4390897102120cc218dc08711d22f2404388e90636087c43888db021622f425488df021226344528be3090204a447286dd17cb085c5e94b2b85c22caa5e1c02100b102ae5f1808711d202ac55584db17852f8e46d80bf1785263608482ed018a26344854af98312140457c812a965f1014253421f810e23a45f188e5043e163c595421f97c62cba10dc21f04361b2221fc2dd0bba154c2aa861d041210fc2004be3821622f446d8be186a62f7e111858117bb04242028bdb094a18c431683311432158a5edc7810efa26543af83310c5e158a5eccb950d992f5e31884a497ab16cc0ea895897a704242028a9c97a309544d08332979f04a45e6c0b501861a925e5c59916552c362a08b0d081d2f1610c8bbd839e09a25dbc7a312ba122a46dc8db10652eae1f983ed14d92dee1f88a8e959b1a242b248db895a236a559c75f0ee1042e055865916422f2c4b58a250b1e21c447188e5021620cc25584ad17562acc46f410b821623545908bcb0b1e239432c8a2511c625ac4388575009e2edc47084a911be10141f88bc508222dec5e6410b810e23a408588df09522b32085c08711d2042c41984ad1599042e32c810b114a2f2c51288e316420fc42c788e50a4a15d40558bbd0eea1e7c5e68547015e073c3b64bbd8216229432c8bcb12d621c41ad8b21009e15d43618b05170a0b145de4bcb91ce021c34788e8929f0d5c05e818d14a6297a085c10b11be12a446dcbb711c1042e04388e902162caa46bc6590fff165c32f410b890a196404388e901561ffc46b88db179620cc25688e108ea133c51288e3129e1dac3b882170f421d4c4b0810b120e2392085c3f10af2149420289ad0a8e2a54042855f0ac6170c2d981ef03b60aa40854bcb97962c825e6c0ab13512f2e2cc859310e2238c598c35916612f2634988d4966307943bb87290e4e1dcc4b08b30978f27c418c4bc5818a02fc4528bc38706214a5e0c01f004a09aa5dfc023005209aa5dec853071a22325ddc0af0ed926ee10c856488ff26ec23f4bb98afa10142094a518bea29425d5ca2511c612ac5d54bb7810e1a444744bb58ac62ece1d084a6976314d42ab85550bca10024cfc99f0f792ebe2028564975b2bcc573cae70aa529861758a6097570fc446f4ba988ea12825ccc40f0abe2e4e3d0874c970712845a4c62d0abd2cb632c896a963f1e842af4b09858a0f42578c0c5163d0ac62c98553087e187430a82b10c09292e05e8a3881f70794584408781f623540438a4a95d7130c2668aea95cf00a42004ab3880a11d455c8ab309412ae62bc8525169125fe1768b2c8903195c2c8865e83970bb44bf40fb839620cc240808711c202ac1c2838b07122294429888d017a03ec47385990b2621c4551835906321c8c51c41cb810e23840e588e315e212020e5c481010e23840e588e50b1e2b9a0e5c4ab11be0fc40e5887108ea12042ba80ab080a149455c84a11693) (ReplayFast.packedGroup 6 0x3ea275c1a909d6148262fc6951239264e29a81f51325317617683490621316e0b6812698b31934325893098af1a4c47a4c558e46049a629c699127d266e32c899a859f21fc167893c98a30bb452b4c4f950223d2626c6911291312e3488bc8989316242c38942988f013453b4c458d2a2212621c3a906593106062848e8f63030c3d84c3f816a25ba221c61b0886185a61ec69111a530ee1778b6a8f230c043c84c37832e012409543b782760eda618c4ad1061309e2e283f1170d29764ae8a5c92f717140f5897a984b173c2aa497b8cca193c569897b0cf1307e1d188cc9837078c0e986a88bb7176c2e78b6098271a5c4a547358e1a1cd23e5c5870f95178e2bd85e296270b2c53345e38a4a088c5328b130ac5174e2f185d316c12fe626880cb08ea21c25ecc05702712c1e2be8b068d572cfc35547518cae1d42158c5db05612e9632c8ba497230d2c5c84a47869e291a522c34d148917ce1a485f292ff0d344bf40fb8ca603ea178c65305e1072e1a581ca94cb194c5324bc186ae2d3a5d8c45908ba15b2538c57d17811aae22986aa87b70f6c53844898ca2122241cc35310712e1e3268b8697230bb45c84043805e010a5cdc3db1825297632a8a5c868b19441a2447f86ae11fa4cfc34d133d086e019821a948b19545224b9780622e5a560c45315812d063368b40971f15dc60f4af186b22bc25bec009176125fe32a897e87bf0f7c5cd453f8afa14fa5b7c92716dd05d660a817485e30d641784b6b8c9e306a223c8d7088d29462bb8a50931b0d344c641cb8ca6072a1b2c2f906c92d663258b8e94cb0d2c532427f8caa09fa461c35b11852b6e17c8ada8f6f001c3db49ad8af226b208fc11b023d29362988a4c95af175c56b45378bb214da2f4cb6b16f9175e2eb85e896a717545ac47898f122d4a481c8951205010e024804317b11c0652b89950e012fde292865108ea10141f8856315672acc2484bdf8c6e1f6a534c20b14d2154a351c0550d460ab613782ad04812f6e4c38794978310143ca879d042e2a343aa84a50be2103c2318b9a975b1e8421a4b7386962f7a5a4c10903a12cce1988bdb0e6212943af8b728dcf1b9c33c46c9809a011c3644aed8ca60fd40f7854695c70e041084625880a049c36e86df042e2544252862306250c6629285790a850c3e187862506312a362be840514df085c3d08b490949277e1f8849093370ecc182833e92eb0e2444b47d5982a266a3a8c5310ad22bb421185ab1759101e01e8406811f023c02c826a877b0c1411983bd067d1c6632981eb0b7a2fe2378c46711460d4c4364467869a0d64437411f822e253423384811862111c61d811f0d2a30a208fc57d14a2101408f84a9184d047e32883f1023d111e2cb87ff040225d431b86f10aae155424e84468de3002400f8bc1004e09bc2ab82ad0a620902308c523043215ba233c8d106a223ea21ac57915c50c9610b84a085c715e429287d484b3119c20a41618652158a08bcbf70b32184415e82e305b62cb44a6865f090218ec12c8a6f12d2058c08b821902c2073c0f981ff04020c9442288351062210c20283290af2149421a89d7095220fc3288bb5153910d61f88327987a20fa192c481186230ec19288bf11160c9c1f88c2709521d42193c481186230ec2928579080a1bc42af85f9064e171c2a2879f0f3a1c743aa828f086a103a378c7a30f521e5c3aa87630a8e10443118b32864f166432f88bf118223142408c31187615e420280330c6a090c2f785fd064e08a437881bb0e320a2c2d685c50c2a234c340851d0ea31a6461446f18ea21dec042841115823092193c7030e0e1bc4035850308f62a3404243258a4a15e4202803306a204241138225064a0c9c47588ef0f1a025c5e18c27095230a427f84a7183a1e043bc877d0bf21cfc3cb87530d2223f41bc8b45010e19a41b081411826151404289df081d304e1f783f512b12f0e292857907e219445e98bb59842151a537c8050ffa0d443f4425991e220f41a888c6822f16645fb8b2d129a197c31d84810c220b8c08b8161039e080412c8843108a20d42bc8525080a158c3d187970d322104254883f07830fc4328854684b330c42028c3b0af214940be8563184e1ea42548763185213fc2538109033f1a6445f417d880a0fc432885790a4a2f0a0b0ca6f04d5045e2cc8bf7165a253432f863b0c6e120430882d50482096400880090642045c0578c37186210145da84af01e6309c1c88377033e058423a8c13078219340be84fb09421de44ae89a907d60fc42ab8c3a976b1014254849d1852155c27f869911ee22fc2bc852502122ed261bc835186e30f625489d6986f20d4079839117db1a4c4244bc3823e158a55ec34302f20cfa08fc7a30f5225743b189a9023e2a72308c4810b322fdc5e184a90c22117c2368abd11ae289431b8c37129b2fb44a68834986f08044ba8557004e1002308c61d0c22186a55ec599178612a45fb8b21186e309c6188abd187723dc1a888cc957b0fc432884050af214945868b990b5a2af261bc83f1086211461b865107e210142bc85250bde2c342d68616987315e42928b0c986f20fc421884507e210142bc852517312f0e2cc8b2d17852fde2cc82e109022cb44a98bc39786185c30d844308e201c45fb4bc38c22187461b807105722f0a61bc6050846)))) (q (q (ReplayFast.packedGroup 6 0x191411b856f181e0f92494c9630a912496276842c924308cc03f491d977a0c421f2c30907c910b6009800b002a1eb21fec00b04190fe61fe83f9085a004c00a83e2923308e43ea48ff928a2cc449b48f1807200ec19e48dd935a270c03d48c7925e01ec49c469d8d3a24f223fc1dd08fd22be2768910912b161c2bc888291272a8c55b886a80e701cc4dc42d380e60b4a11dc073047521ee0398968801701cc005401380e6004a00ac073002921760398aa482eb01cc0ba483d80e62842405c07312b51d060398980876b01cc1da407f80e601fa30ac965062117b634c88728bd71a4c46940958122025413645d78b22163444044f78dca04a227acb21119505360a6894289d7163c590445b86e2021a22cc697128d115e34b8942884f1a5c49a44258eea107e395890a829f290c2a3414d966224d2053c789114217744a5407b87e21d72039c073029a107c03985d708b224b40538481124a01cc22b845b107a01ec4908695123a13ac42e8b8f0952246208cc7970e3101ee27b80a708b224b4212807b0b2e1ffc46b8993149218dc31d863902321a0454c8553070a0e2c3a08499029e03d4056441f89ee237422c892d014e01cc3038427083e0e242f588d7118e0e141d488af0c2a20f422684f489ef11641b9892c88b31a3c039444d82122912053c0a710f50f5620284a0829b1a5c47840a7814e053447840a788b222bc2128427083e17b430a883d09ee24641ea88c70212113405f804f17c204a449286df014e257449085d38ca228f227bc4a909ed0f561ea8615107913de2e9891c87ab01cc62f845907aa22ba226c459115e174c48e8615107a0d6c4788353118e0f56254804f089a029c49084f702fe12a448c83f10ca21094213841f0352224c05f89a90eea1b0c1ea444d89522464039880b089a249458386c309ee05fc44a44f788ae116c2908385070613da44ac4a912321094213841f0352224c05f83d5824a03f41ea89908c2b174c256891c88b301cc22c8359107a175e2568c5e8ba71a5403944f5923212a462f4459829a23c4039868f125a1164177845d86e6021a22cc41f084a109c0a688f100e61a3c496845b08ae1a5448e84eb112612b441e80bd0952246423a8655009e21c453d84c108b1053634b8072814f163427a40738bae24740a6892908ba115c053807311e218542c789250bae2474202859910f6174c490861905ba22540f085250aea013c25489190ca22c422f6c3831125175e348892d0bae24a422e8457014e01cc47886150b3221ec41e804f0ba624841b988dd084a109c20f8385071622bc449865306b20bbc0c78a7e8baf24a422e8457014e18542c789250b3221ec2e989210956246403ec6510bad01ce053892908ae117403985990c2901ce1e4887b0d2624b403988af00fa25ca2ebc3f108ea13fc2028ab9094101f62e98921095212b448c8b31107901ce053892900fa01cc22b845d0c320e3c17345d3814e24a422b845d0b261852241c1dd061d11660bf85208567088c199429189fe2cba140c2250d4909c61798c42814f0a044948425084e029c4908acb0bb608f4463859309ea2494348891d095a2f8441e423d8b262c82053c281048609c42d68929084a01f403d8427083e14ec14888950bda08f42ba858f08b2196405382fd06f20e1433d83c5067e08fc00881cd0386192419084970905029e32c89250a4a07841218425084e107c457865301f61e543cf872b0e26174c04380a7076623c416282b304ae1a64027891d029b12b441e40a7860a19cc212807d00f60dac1bf814d014e004411f83468ba719a451982ef130e0d6441e84ab08ea246222cc58f118e249444a85d308b20e1416288f08ba722bc329834b05da280a22cc8c7112a0e14478834f11fd08f629d8427083e17b444a81e1048616b403e807308ae117430d82bd05ce2c84463823d124a11641c288ae88b3194c1a58a7c847b116403e845d0cae15a45d8853904790a461408929084a175c148458b8a4a10144e889ac852f0d2c55a4291884a174c2d6829708ae1174348891d0c36163c4928291115e0e042c542918cc6192c22b845b01f607943cc87d30cf21a4c26088f10a4212a40bf8c6512322bc441e4281925221ec14082db18c10a0643d88950b5a24a4212842708ae11742cc8a9f125a2b2c4d188f10902249414888dd0502269c4574a9f884e107c33b8a9e89eb116422e865709e92a7e54f85ec843f1654100821e953f319c2c549a7883e10942138391112616645968a9f118e0af4149883d095a25ce34c891c852706344b942918b5a0dcc1bc88f1115e0a0632981eb165a231c62e872712c20c62138c929084a01f421382710522175c56b8acb050207242d6829310f62dcc5d889a696e721ec2d6858f134f269c49248ff874623fa4d3c37306f223c445780fb134e31a2149c5990b5a115c22e89a311e22a7c59682bd118e0de4457865303d631744d9828a852324a4213841f125a318c14882930bda109c0e48b730b1531a616281dd05152dce633887b0d2224744cd836d095a231c4578b7310792a861a58aa098cf16541708a9e8b171a4c4784291925224942c58427083e17b4148858f153d162e21385dd0b1607245d84c65884a109c20f81af034e247426a889298c701f421382930501318622b845d0b32186a501c1e51406) (q (ReplayFast.packedGroup 6 0x197c31b863512ca238433484f110c2032c18989b50e4224e4292898689e3166449786550726226427889390a4a07ac4bc44f196be17642788992978f2a642004965927a166432f8635119623d41a482ed125e195423a837f10c2032c18989b50e5224e4376c7730ba50f1629283c48d47165c351419f8956067a249c1450dda2ba20cfc19f0d32269a0cfc19f0d3223ca0cfc6990bda067c4b288a7168a1344240847511f2101453f84470ef223dc4ae86510925259627f896510aa06742028a09890223e24b2c65505da0dfc46a8669189e11d430385990966197c47c86370c6a101453f87790dfa149447b86c515322d7c4b28552845706dc11549f1819a0fdc4f88a08976703341fb8a0913121232504c0cd14112dd632a80b916e9067e056819e846308c42b74bb1872221425cfcc57127d2e4e3f187e101571d8c3af8581080a02aa2a2c5450c42152a58fc9130cc62cf2575c65306351076219841c92df195405c896e956b0e441c98888948f101c3f645cd844609c20f3c1e715d5107620e85cc8bdb12ac2f6492589ca24924d1c22305c517b62f680ad1346232c43f88f5125e21841d1840708ea2ad4459834f07461a5c349893d127e12cc49d8a47080a16043438b9f05e60de44704acd82aa122a55ac87f11960d3c49786550196257c5088721127225c43f68ab51275268e2f680ad0d3222fc43988f310aa101c4d186210ca223dc3f688f9044610142c08a7f0742158a4d1c47509a21a5434888fb11fa12cc47c8223080a160453f87790efa2a7c4ae875f11ee1b1424585630b260fac2918552920f032c4af45ed895602b42f688f50fba232c43f834f07461a5c49e84b31276291c20285810d0e2e7c1768391116512ce32b8906887710ec25982de8bdb02b42f68be30d32229c1c889a68bdb17b434c89a7015a1a6445f89a30722229a4d1c8f3134623e45668b1e9347195c4d147ed8cae16343f64b8f8cae241c3a84b8b87262262308c2f30cd209c430886fc96e715bc2b481c317152d8e0e78546959b088c202858114fe1df43af8acc963f101455a8b8114fd1fb62988b8d0ade00240e187ec96230cb4197810d04352bae1fb854695af0fc444d4abf841607e43bf4ab387460e7c45e49fd81fa2d8a4edc1eb061d273e287840e937f02bc2e949b98b32276a43dc59910f609b24c9ca990802154a4bcc2ef15ad1856329862b0c4e1852490ca830ac922be17e865913220cfc07e88ab84321ad617184051765190e3298a0e8c671a5443344298d2a227a1dfc4e5115d0abe292857b16b1098e4bc88d482eb2e4c208414b88fa026425240ad957e26e432c84ab055e24ec47a892f029608bc0568b9d043205d4214876c82eb073c10089390ca214942bc83f1139e0b8a056cabf0cb20abc4dc893b095624bc4598655015a02bc0ba40ad89560abc4978655157e19644dc893b11ea052c0568861019605d60ba865e834b11d41f88ab314a105d623a8597029224e43d183f10d69052e20284ab125e205c07e8111022604cc54e877d0ebe05240a5887b1385052e4fa826d04de1eb410c820305c624e20a4c5970b3224e4528893c815b12ac157892f0caa11d440b89b91276196455f81a50296001c184899306860d0409c82190466098c12d807f077e052447080ad0cd20bbc32187db127214941e282e282972afc32c822f09560abc497865508ea26e449d87ad0296015447081750cd20bbc2cb8599127224f42928a51078b1d7c31942af8cb22afc34c896b189d067632a80cb115505d609c81a502ea067415783c491e31a5449a47038d2a22e20ffc695002d052e0d2830513fa052c1df8c1500fd07ce0f981ff0f5910a606980e30f590dee352870304510726071832082970c140d289bf11e20cf41e28341033a052c31a813906d60dec02a84290391069602b81a502710f16478892106790abe1828335078a0abc1364abf93722afc43988f511f2196425588f309fe313c23a840509422bac54fc651153d2afe34c87dd157e1a64255892f08ea26e449d840510fe160432c838f11321a5c49e8a251272194429283f103c22ae42a384a10f2a1a1c58f48018a4a0fc44008546957f26e455f88a711de23ac401887311ea23e432c84ab11e613fc23a8c4f080a160432a84a10ef228ec575ca2511ed2afe4dc869911661f74255892f0caa11d443f83550cb224ec55f80870cd20bbc4e18a25127207942928ad79636283a55fc87f095624bc23a83550cb20dfc43080cb142224e434b8aa5944a24f254fc3f11571296e32a895112ba296a540c4d101962aaa06ec0dd0f0d29fe27f8ba894fb00c401a8a9c949b07543544445888a290a51dc3f10f2e25740f2854714762b84293852915d528ee1f8879712ba2afc51d4a438a6e17642008029149928f634c89c2942319540f283f1178d274634c88b2937326e44e888f48fbb1a4c49f45ff8fca1f7439587970bfd274632d890713871a5c49e49b98cb61a644d149a78d2223f24d1c90715011d462c68750932704c40bac1a502e908e629c82389233004448c405188220214028401391420e1c434400b801600540094981846e0b4a4b9c23705a609b2104c2090ab106860d581a100fd25a634a884692cb13c4200401380261e4a4b1c00b002600543c1495b8b1a2b3a11cc2390add24b634b88d087cb) (ReplayFast.packedGroup 6 0xdfc4144a1786fe213a4e1c697117118460dc84c3895a0dde34b88468437086c4eb869313862124443848511fe0ddc4698a4717c225221bbc485047a23fa161c04f0eee2bc439383cf1639086e4eb869308ea270c424892b12262094443817d090a22ec0278407142e234c1d18be10212252432b858f148e2514328858707e22e2405f80b5018621a410d812b0dba1b7c4b8861106ee021a10dc187032a086c5e882c3098629342dd44c384361b342618252942f2c8450b85931289285e1f88587009e19642758b21129205ec434838d080a228420882c5160a1d5a506c42305610f76027890d0b020f724fecbe1119927ee4fd84ad105d27ee32c84ad1322211407e86668b77061c2dd49e38dc21c3457f4921880e1d4201ac04f04a900be01a802f0066248412a49c58c3618742e886048f931bb43ce41238246104200ec05d03da011400e8b0a82fb0f243e4817d06ae046c1ad886d022e1a5c5f7417d87921f241ad83510a22046c5908575138a045c24088d70d2e0bf432c811b128e250c202865107e214940be821906862bf407e876d153a073c5da49c587921f241ad83510a22271417e8b3913ce11d432c84b3144a220c440840502fa174c10c876b13fa0d0a4e2c7c90236271408b89d78d26304a4e2c35b13f525fe1f885250e721e5c4bf835e90131a0429086710a151f2634b81b90f9212b440449c3895a06e2404c809022e211a3e4c3c9095a19644238117096628945f4882b108a210c417866705fa03f43e449af8a820d14317862d159a0d82156c2ad177d25fe4d682870a8d20264048830918f18d431b85950bb2230c4ec8bc6918716542ec880b0aa520e63d08525086a29844c340dd81a203723eec62109211f6623a83d4872f176440583968f9326443c5c343056e086411f83f703862eea333ca25108610142d2ca9f15390fde2bc8bf68743101454e83a10ac90bde1008abe8597196c52741b9890a0f2434c8693037224fa160c2c105961b344b386a50dde1dbc61f4289905e1a541ad88b9022e21b20dcc28903721a642d286e905ee30a41ad86590f1621fa17bc0bf031a199c3ec88cb0c3e1a5c240893d127625ac2cc863713c624e423a81090ca2149409387c10dba1b7c37086e50d0a141c4b8895d0e8e1c7c199849107a20bdc17a822707ee0b2c3e447d98cb21e2e4b589c28dd30e7c35fc379010d199e43f80bf031a187c16283d10e8e1b8451b461f871e22622d2c69903720e4443044c38e121c2c4b887b10985145654e8af70251144608f886e899b09ec37d44c3972a20e2249c61f14d50ad615a8604837305144e84147873e0de44194145828e23d44d3819f028e23d426f88f3106a03140a281b90a2223ec35f84d110aa0dfc46a83a9169e22fc3948b2d0dca169443941b9833e051c47a883511e6144447d81b910e62cb44bf88be888b0dfc42a41b9828e067c47a84df11e6195441a80c5037221541bf88d505de0c5439486e50ee6111428a8a36837f031455541b9818a134433386df147105160cf814711ea137c41a88f3018a200c47588ef0926144447d86bf09a21334261885506fe235433482ef169e1c8439489710e6e1b9450383610b4a06e44398b2d117e29141968101074e0a940a28beb0dd2065c0df46bf91f6073c32a80c514b61b7c2d288730b322cb445f895f0e521dcc24683f107d623dc362855a8b4b0774447839314722152288c14717e1137e41a830d0d2a2fa408b8bee8927051c4798655033e20d447a80c511d623bc3bb87210e521cdc3ec86e50ee62c9c26f851509a21444093885506fe235433482ef140e0d8434685a502d6027424944df833e20d43bb87290ee61116062835d8caa2aaa0a3c1470d321f72144c19f13ad056e3af86e2828f051c34c892e828f067c34c88410d2e24f40a3839306fa0664470839f02b621fc596844d119506fe09686a882b721045e087290dca03141ab8a36828f210434b893d061a226426f886103320e541ae8673028e0e8c4658b2d10fe07745784147818a0d5c32a878b10fe2cb446582ed148a257c390895512e21d1c19683d10582031432a895f0e4e258439487730d7e1b94082810105da2054482891b14f604b40258a670da2075c11281bf0dd624ec2228939118e0fc423b8549028e0a240ad444596be111429b478b86ae0b140ee83d1135e297a26fc841018a0d5c40a8905123619540a8837f11c22f04334839f05de1c84394895512e21cdc37287730e8e281c1b0827504e6137c4658a45074e1e2c0ca8a670da20fcc37589b50eb91e2e1ab89d3025a2c4a26fc677127a205448d8b2d10fe0b1446183d1030e1ac4368878b0dd626d426f848e936b11dc23c814489bf10dc25b84de93272e2c43046ab8e56298a351c591046e09a2333c95114b918a631486670d5517b632a80b9142e2dd2181c9c518b908c62c885390461067e0cf8303173d13c600486a2860712ac0cf892f11ea02b446583a3102a241448d85ed080e11d427888b306f2238433482f30722218418189390ca20fc4240893b080a15e429287b91326058620285790a4a1bf461787a302c10c0e2cb8201171e2df435187ad01a70c0c069832093271bf4087cc2f01921cbc3a7810f010a28324b2c9710c2113c60cf892f08ea17b447a80ad1196195417683490d2e120449e893b0b32))) (q (q (ReplayFast.packedGroup 6 0x6e404e8599165a101c256865102fa1214618884507460bb432b8475037a032c414837f0726021c416866903d606444bc87210a4625c43d9856e837b1944126895e834b06e40c3809d021e166459684ad018605f41f881a5018a0ee43d187790e9e2f4c53e83f10af21494460840514e61f642af8085081e17e42fe8433158106961f885790a4a19444188303080a07ac41685e105b6277430b845f0bde2e62087c175018605f41f8861107721de40878bd31259043e06183f102fa18441dc8779018a19643ec86850459030e32881b9030e02740be810f02ea12b45968245105e22a43fb88a30746042423a81bd109e0dfc043866905e61d640d289f30e5e14a428185070e7225741b085d30136030c1e14245965a12b42408845119e0e440848865037b063405f8b290ba505d604e848108b1043e0c3810f013a05d4596817d037a228c0848bd30f021de44ca895d0eb2174c04380bf142d06f61f88579013a2cb4292865102fa25ac31a838f08ea0de40438ab30cd2069446287fb11822ec4445818d017e007453983f70ba61ee42d68775037a1a043a486f309820f445bb82c0834b0bcc3804175848a05f42bc8175034a04245e98781132a0de43ac8086834b19444688bb1017e0692122c6590cbe15d4292840502ea051c3428683182e1f620bac40508ea0fc432888b902ea29440d2811d1821051e23a83f10cb21494328822d043602bc3ca8b630ed9043e29286510372061c04e817d048a12b43f38837107620bc4188379071e051c1c884750af20fc42028087105a20a433482f312fe043c3dc4245965a130a0c3c1870d2625120c3c09d13ae1a4c0c384811291061e0dc809d048a11d425688490ca205f4286852504fe234c1d182ed030e1c0213fc4ad1092091406284750cb201ec116876b042e1a143ec4245895a21242cc88bb0cbe1204590863b1292234c5e98bc30ef2073c4ae89bf064108e61d1844c845b11d432885d30ed6086e2028217152620e20c3c2ed074627cc17680c50212295c13f872f12ba18a20a7c2ed121502760dc8485043602740a78183830608e204ec09d043605f44408187045a21b40628245049b1bb4394424597821ddc043837d112508b604e821b029e0e444258187110205f41f88651031a02fc4d487750d86049c07e810910de196417e84eb0686220c0cac21907ed061e04e81b9095a20aa0a7c09d13cd02d6292822c813b06e410d80b5029e031432a830d02fa1214598804f013a08e4122808705de29ec0c688630726053c0be81b9043602d4062804f0caa2cc404e8485061a08e4122808705de29ec0c683cf0cd20e7c5a787210e6e0d7c1b087270d7606540c3891f1032224c44d82c3049a09cc13a82770b0216ec36887050a5e1bac11689b50e0109161bf886306fa224c4a7409d809e031432a830d090a091449083dd052a021c1778669169e0e7c53d87210e521c9c39b86e50d760d8458c81290d2e027449389470b020b0c1e78255183608842dd429586fe0df414a886708fe213214ac04f0caa253c0ee8697113d09162428697029902d60a781b9043605f424280b5048a08e44e14245890a060c122424f8bca240a122c39106f20e3c04382450d2e219a122c39f031a2e1437086970e8e2c2444f40b5829e0a540dc821b02fa121405a89e9116a0914043839f0cd222b43fb88a90c0e19dc1588ab5049e213a158c39f0cd20fc42c3804f02fa06e428682c503c21f2c384870b0e221c344ae87970eaa1d1c570854b082a0f442448bcd0b8e06543b3846a849f0fc42c3804f0792054405f8b85072a1b7436f86e305061cdc4ae87970ea612445a089af082a18c420e85a106bd09161f885870ce60dfc42780bf170a1b7c4ae8797091a27841a240b586f2021c1cf80b5049e0bcc1cf8245009e2d0c16287cb0e1225c452b40b5816a093e1c8838f10c6226c0c68b85058a1c9205ac6070b0e14341c8838f049e214442b87eb109a196405a4295829e086c0be81b9052a270c22b821b02fa1a5c1bc8087048a0e4443342458746063405f8b850dba1b7c370897112ba1e5c3a3827115c209141e8429588ae270c4968c490a1a1ba432c86971042243c05a889f071a219c127c0bf170a262c2e940b587e2194402782c503c21f2c4f18b050e161d1c3ab87750f3e1ec41e884151352151c2a58195086611ac05a85290ed105d645c8a51080a05d20a7c1b9095a12140dc821b0c22053c186824f0473164c2ec880b080e15542a980290802108c274846d05622a2430e8a47052a08e4106424f907620dc3f3821b0caa05f424288431586161c1f885ff140a064439487270ee61aec4b0831b0a8e148c317862d0a4a211432b858f080e17b424589f10ade15a421d82190bde093c1e5868c83230c3c50789c1146e021a0a7c1b9095a18440dc821b090a20bc0a781838b261764590880b148e29a42aa414f8372086c308882f06f220cc1c88829071e20b41628147107620dc0be83c9108619442c383f10cce20c40f0814f108a195c2c7840708ea0bcc3a283d102fe06440c182e70b5a152c3ca879f12e21c74588805d051d0b9e17384e909c2147450e800a85cf1a0431e86f90ad211b430088090c3a01bc17347458e8625943a2414f8a4a0b140f0814f1451199e421882f0cb213ac4fd82fd108a199c07e878a946f) (ReplayFast.packedGroup 6 0x27642f289e4873b23841ce88ca891f07340088c22879f11dc247417189a205720b6c17102d905a60b48c5a81af174c06b87d8879b0cf4183823e82db05a40b687c0873f03140a78397821231521abc4750f810d462288ba8868b0be43e8428985120b0c2a38bd50a810c9e1f98410859b2b9c2aa42c585de2c6c5684289898e2dc20e3c00d000a1e4a0dcc32d065e089c1128a66833318bc2a440a38cb20bf457e8079056e028c4c8418d82121f1a0c3cb970a09043e0dc81870332043c1cb8327080e071c1a28a3d06b62cb44e8869911960b140848b5f031a13bc43041c7837206640878397064e0d141448351010e0b3434c88b305de071c49c88cb0726194c52b88990e5e07ac4a88c5c859b19641664351947a2cb41bf89d1038f1a6446581c710c10a2608d83c906ae0a2460543458952061a0e3c109031906e60cc8447064e0e5c0cc81870952043c08d81c7022e2cb42598379010e1a6449c88cb12760bcc08485250af210140dc41c7873e061e0e38199021e0e5c1e4809d079e0d1434b8187079906360c680bd133d0d161e4809d11620c9c5fe89e912620d1442f837f010e0bbc34b82cb14ae1cbc4a88a0f03d60e4c44b4345817a1a5c16581090be5071e0cc8447038d0b364b58a3c853b046c25741c78332043c1cb83270902027449889330a4a15e42028379010e1a5c165835105e604240dcca570e621ccc3af87630abe1a1c5974199872e0c9c0e38199010e06e404e82cc8373101c1e4829d013a06e41e78a3d06b61a641a2435b8b26195c29b8a1b09320fe43388b5e868b17642c982c50d02064424c8a12858b18f43378671141a10b214ec1b9053a164c590838f07221a64430889911960b14149429d947a06e629784a9030506660cc89f9013a21f433984e716be279a0ccc37903720d141ad804f06fe0df40cc86991166218414e8898868b19cc1bf84e712ae2d7c1ad853b0cee013c34b88b916a2029c0c6829d817a07742b441c7821e0e5c19381c7010e027414e82cd90fa12a44fc429d89860d14027829d0d3222cc49c81e50ca60b344a782c513250f3e0a288b0853b130c04e83450cd212a414e42cd83ca161c58b858a853b013c4588931122e240417781e50b0e162c39087290e4e1cdc37286bb06be095c129829d059a0f3c0dd812d172e04aa2c5c1e50c8514be25486970799130e29789f906b6013c1c881990d3224e4261861e8a5f12a4297454b90a22f84432452f813a21f4498835b009e0e3c44b84c3031a0e4442f44c3858a1cd43e543cd813a24d20e3c1c706f212a41bf8199068a1a6443f88b31272218402781e5074702f42b4439f895228f20e3c379013a21f42a588b0821f0e5c193839f0746021c08781c7013a0f3446b8c050ce6139c5af892c879b235c46441c7864e0e5c1cf8087021e19cc1d183790372071c1e688cb0d4223442c985d916be197c24ac499084f18dc2a943cd864e0e5c1cf808706f2043c25481b8838f043c1bc81b90ce6196418284a9147a164c2ec8b5f06fa13b42728499092a156c2a984c3038e0ff20dcc09d079222c40a28183084d043e1d1810f013a1a6434b82cb095206e446542cb91922cb449a41b9965a1a6449e410f86f202741e68699021e14bc2c582cb06fe013c2a581b9017a15a41be8ab68a9724c40f2854a8b171a641bc852f013a0f340878aa30a960dfc2c584a910fd162e0278569017a06e22b4ca53061d152e43e89e9009e0dfc4a7885e8a5f0274288c8b1095222ca165c37d10d506e62548860821f0e6c08d83c906ae06e43748305068a0a2445982cb181212a40878bfc89e317242db8760898719d43e1446b8d821d94235448981de036c3d6447f91962f8449d44598a56157a21dc10912e2085c21d41b987920d440dc4457817a1f1a1cbc69318a612a41cb443b97ae295a20ec2170a090e5e04e839687cb14cc61243e1843225c42b843dd8bea15f42af402980520f8a1e8c2ef010d0c9e1e4838d064d0f2e0e587c5052d0e5e3498936864f0274193438d895a067a1bbc0e304160c821a2c35b06ae21b2173c65105cd007605d801c85bf15e416f431b8cb625ca181c20309e10a562d88294848b196c12242e78b0e28ea00ec3f500390b7e328880085b7041c57c42c387c20b7a160c65314050ac62bc858a852b19ac2d441e78ca2079a13fc6551501093632d8980848b0c1c48c42398c760f92118c655188106e65bc851081bf06ac5ec40dd81be03720d2c657046106462738924814f14ec053417d8cee312a0bac5d90bb5030e17e8790813b06e4242809d018605d40be8187918e25aa0bec0c3132e061c0be809d02ea2cb40878239119d05f60dc80c3095a043c4cb884482eb05d4087c0c3013a06e4242855d034a043c1cb85d91186080c4058190821f06e4256810f17da091417683a302fa295c5c08bd2848b02740d28b2d0bd5069608781b9095a0ddc11c809d0186235c496410f8aba027406185970a7606e4242810f0c0e111c0c38b551186202c54c8191941a10020c3c09d0186111c34988ba821f027406184471385030e04e817d0372061c061810f12821a5c4a184ad165a210c4668c1f02122f4c3c089950f7a1d6435f88b4821f120404e40c3830e02740be80c3021e2cb40d28191018a06f406285d30eea1cac5e08777010e07ac1be888a8323)) (q (ReplayFast.packedGroup 6 0x874110859f08c2061a05ac311061e0bbc05e844511a90296202858104460bb418887210e4e25c43d086bb145a0cc42b18a2707620ebc086852d0d910186292857b186a03ea013c0a5072a23ec05a80d501b223dc05288f5004e02bc40188ef11d6125c2558835038a045c08f88a710e6196459082fd01da036c2c3804f0b1e2bf442a878d11f208640e6818f036a149420282e30c921eac3d187a90cc21b0c39f86f30eaa1d8c0928411188e104c54a80fd02060fd41f78b9b06822e5c2fd839b06d2235413c835f0df618c42da84a10a1e018206cc593144a18dc3cd40b5814a23d405a80d901aa127414d89a681b302940cf80a5095d02d6052839501ee12ac41a88fb165a21cc0278587014a23d41918027015e200c47788eb02b6229c0f28193061e06240c781970e521c9c42a86e50d76258406c81290c22094c3c6829f036a1af45cb8705016a2bb20adc0f711f62cb443984ab106a196405288f5015e2c8417e80ed0b1e2bf442a88f9043228e40ad82e281ef029447a80af117e05b4453838d106a0efc08488f301da21545a486dd042e03dc4398481052223e207bc38d106a22fc47d8be101ed05b6329816d11f222fc05288f5015e0e3441a895f080a04243908217042905b605780a502da194c45f88f5004e067c41a814512be1ca420386e516920694333885482db22fc47d887301d603de25988f8814b12b405240eb94ca1c9c4b086bb0b0e079432985250bc6289c2058546814b03ac47b80af11f620d425488f3014a071408f88a70cb213ac17e816c814b12a447980eb11ee02bc47d80a5063a0efc32c84eb02d9029625488f3106a03ac47b88a7166221cc01380f7014a02bc0de88bf0cb212040b6cafd032a23e2044c405009e07942bc85250ad20c3c39087290e4e1e8437287550d76157c09484110826041c1f78089054611aa075c0eb094503d610b810908761a2c25340eb91f61434057880311de121423a80eb088e12b408b8b2d114e20d407a88bf0caa04240a882ed131a257c1cb844d00961c840b689710b5e066a075c48511f6101c2c98873071a2c8441a88bf0fda0972013c8fb004a009c07588f70b26155c31b8a24861723ec2238b2d114e22fc0a780ef86162f4a075c8fb015e03ac45380ef11e6116459683be88b303ac45380ef11e60e3447d8009015e126c1df40eb81d623d4251845911fa03ac47a801f004a02bc47d84ad106a2cc42e988730ee212044dc896111f2223c2e289ac88b303ac47a8027004a02bc47d829b08b2229c26f88bf0952156c47945f18ca627222adc4ad038a06f226fc8fb095a2cb441a88731662128e25488f288b30094013829b001223ec1c680ef11e61164596849b89d6028a22cc0af077f0e3441a811f117e0fc432884750212174c5c4876b009e085c4398bd3141103ae28680eb01de0e561c684ae81d714340cf869111fa229c0128027053614340758855114e194c05788fb106a07140c78193117e0e54391895e81d703ac0a24395917e229c47d81c5106a02bc5a48854853723ec47b86c50b26156a0c9c8fb165a21cc0f28192823f047c5bc887284bb2f8447c421589fe129a109c1dd05da0d2c1118aaf144507de2f8845883e30bbc4c141c5822e2fa20c9c04f0ad103c631e863f0cde2d741df85e5093e03542ac40e1911e2d3458a40a385fa19640518afc81ab064c07888f701aa21cc18f88a7015e073c255883517d20c3c39487270dca1aec070885514721a0a0c9c8fb01e223dc0fb88fd0936064c337867107f214da0c9c49b0c7a19bc3388a0d122103c606a831f004a14ec107821301e212a40cf40f181e20e4c34f40d5863e229c06a81f1095602bc0e78011038607140c9830f0e4e258444781f511ee101c0d288f90e32128c34141938956253432c87d481ab0c7c45380250f1a03540c984df0d05064e34f80af063e229c0e7830f0e4225c4012878d01aa20d410a829b06fa2354177819311f62cb445f83a914ad064e12e868503250976057831f114e073c18787290dca036442a80d5106a029412e84a90cba2bf447a8b49117d085618f80250f1a036410a83950ce6126c34e88fa8937176424d8680894720d418f88a70ca623ec01281cf0f1a06d40578b2d117e298c390872912e2085c37282ed015e200c47788eb09fe042462884a30662049c09482a7076211f40cb86088d3f23f40fbc6910d05038601281cf01c2036441a878d15ba07dc5a6469d89522fc234bc7190d2725dc528468589ce2fc2341c4a911e919d634788fc8cd7192c2e286650cf21f5c379871d15b2259c13982bf0515199e06c878c8cb7161c5ac42ad80460ab2321c8f7111e0784439462985fa30541f3461f8402165413741ad835a06840cf461183ca095a300c7810f562e0a152cbad0e9906ee32786531289000e2d081bb054a000a2ffc5c50be707ac18c44b58c96171433282f30af21494197872f0e721e5c3e786fd06be0d842a08679013e12d413b827517350e5e1cb895e8ad707bc2b5450b8212267a25ec4bd0a1517b610e86d88bd7130428245e1817e19345e545db85e614ba2e4c1eb148116ee17682ef117916de21685d1127916a65a98acb0ba2250a162c6650589162e45b844d119d028e051823e8a931a7c34e452f945a2864572450585de21c2277c1eb03ba24e446b887e8987) (ReplayFast.packedGroup 6 0x194c1ac8845095624cc06589eb147d0e564c48ad286f3043c1bc88f885cb043c47c83731899014e4a082e500a60b6c45b834b047a233a1bfc055180d0b9608788f905ca21941bcc38b18990d8e177836285cb25041728053910616540298a2485cb0b6c45b83791266164c59082e5119d0de616d88b70b262c8446782ed09562114027818f017a043c47c82db116e0c9453d81dd0c9e22741c48948864b013c1d142e585da2fe216dc2a7070a2524172832512760b6c256884486d3136c6134325870a313216dc36d11ca0e144a4838310ca0b6c467833711061a4449d8109009e0c94254880f017e24ca19bc59900a625aa192c11b06a6045c441431d8f921c52185c68f12910bc634a894685cb1a3c4a342db85b624ec17282e7895224ca172c2e5021e21941c188f885cb0b6c49d84ad108a043c05f847511f20db41c2838111ca252444e866509b60b944ff85bf128d0b6e16d8933054e0db41c18385070223944328949113a199426882e50d36251a172c659144a2c844a08575184d0b6e16d8385054d0b6e32c894905b61a6c4b5894685b72524441810f11f20db41c1838111ca219444e82db0956211216dc69b031e135433286591246243440e8947144a2c844a085750c9617140f082d10cf218b429485270f9a1f4c3358799016215145cd84fd02821bda153c10f11f1024e09b8a010125014e31c8607103e1964087802705c20a9c49d82db00a60b9402b813707b20ed4348822b12920aec4e28605084611c2172c607021e009c170805900e2024434889c512910b6e17089f504da090450082b701260f62029c009003e008c0298055181e12bc120849f05720b6c30d42a7895a254a151c64b0b72160c2a0429f91fa1a3c0134279831e0e8a0cac7970f9e28d20b4c475142101ae08480c505da1dac3ba8971042e1cac3618c5106622a7418a8129024e05a4153808300d61014383819484970bbc59a420f83ba0b2418b89b3051d073632582a3055d06ae0e6868d0c5a263a05bc66906c2281c09e813f10b100ae12e829f095600ac49889970b2628942568637125e283416685d904c502361c28262805700ac458838504f100ae43e802b11920d2c17680b70b1e023449940b785da0d2c0468a1f12650236202852e8057196443e858704f212cc2568933125e101427f808d071224cc2fc892f09fe149443e81e50a7627544088901122e225c01583730716237c42f866905de0bc406380b703561a04338866f0f7610bc107834504ea087436b873c841f25641ef84c502821bfc25d41ab880a14942c381e50a76275440889170b5a17442ef829105821eec10e824b09622e6c587408d8a4a0734334837311bd00ae29d830d041e225c49784ff126610144ea887d1022245c2f785f905ce01b40d582e507b211241b9867f071619f41ff88df0c32217c2798091011a12c417880af016e04e401580fd066e04441f38215036a2e6c55c42f185de1014292858703ca0c5c0e2872104ea17b2173c2db05ce0b5c33f861885cf26ac08983bb079a0d0216dc44108e10b4632d82a38b8a1b9a075c34b01d50a7e255893485371a444a540ab89fe1cc4055873284bb0974255827885230b8c4bb831884f312b449782638d2224da12ec48109560b2c49a893306460b842cc84ad125e13fc202837311be19a4115838505e617bc458868d0fca1f8c3f0872b0ec61d7c2508b2f0c4618b42b3821906522472115c4430126186c1ec8abb08e1073659d868c838b194c0f585f1062e0fbc1fa872107be0c920deca850cf106962dd8310832f042422b4195849208aa0c9c64708e62a4c1a141898bee08842b2417985a2095208fc695004d04565f3826281f719944c340db8096065c095402791f6036c1c68835165a009c45388bf05da23ec06d811b023e042407d88f3095e1954062811502f228942ad88f682f323f423a86570cc623e42028c2f0a4a0c2c47b411591e6009c45380db11f625ac46381bd11ed03ee0848027114e036c254848111ea23e427f8405094e1e0436189950eb2235434888fd06fe215407bc0bd1691009e47d80db0b32009c1c6896b088e2c842408835022e266447b88bf11f2073c0848405178623cc25488f5042a1e044ca875911aa0de44d340db81f60e3441a88fb01b6164c47b865d01ee23e44398027080a2f8445f876d02e603f408a84a90b4a23ca08ac0f701b6197407d887311f20e3441a8be1117e009c3b6817311f6164c47b88f5022a13fc457411591ea0e342c98179022a25b41c789a682e70bf457a415b8a0204f4253877b02e503ee47d80db0b2623dc32e80f711f221cc40188ef11d6229c32981e502b620d40e28b3117c223cc45f84a911ea035407d81878c620c4207dc1e5009e05b410e822101aa0bc420286530a4a160416d81870abe03ec3ca879d042e086c3aa8a950b462e6c20840fb880a079432985250b0203ec57685470b3e1aa45cd86bd152a2a2c62341878f461ea43cb87550ec62bb46238b97094905b62c082e31506094a0adc40503ca160440188ef11d612ac25688f311ea11d41f88a9f05ce0b7c250874f139d036e07b88f901b621ca07bc4b311f503b6329898281b72c8406cc8bf071a2f8441a40358b0200d206ac5250ca6013c20285810e421ca439382170f421d544b084350abe311c209831915da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c34883850f4d00b6061807700ea01b40078005001a12a425689ab0f26042408784750f1a00b40f6877e805b003c0068005095a1e4c036807700ea12a44d5847501862034016805303b21e1c1a68655018a01ac03d878300761ffc2cb8bd317be1e040e786aa80a70b9c411403b903600ec02941bf8aba06fa15ac55d056905ce2ae81728147157405142ad8aba0ab2259c4c300a511fe2ae847e894715742a5435b86b6014a24dc55d1389125e351805286071574181448196e6014a239ca4700a511663a8805288af290c029444d8966014a126c24d00a509161228052888b157444a42398472014a18dc31b00a511062eb8052886b2794029410b8216014a213c53700a5109624080528817157450643ff971a014a11dc23b00a50f9e2ae8ba4879f2bcc02943cd8aba1eda11ac23500a50efe29c8052846f08dc02943bd8b1a014a1ddc65700a50e8e2c88052847f157411f42418aba09021bcc57300a50d1e2b78052866f14c402942db8aba18120e3c58f00a503ae4cb8052807b00f417382db0fe100f601e80eb01862034016800f000a003441184ad0952071c3d782db0fe207643fc834d018a195403585d310361794347882685b7003c01e84ad038e003400284a90f5e043c4028475018604240f6c353009e0d1c40d83f1166219443fc8337171100f60078005001a1eb40f682da807700f401d865712b507b6075800f000a00340f687ac868f030c191803d04862f843f6881e83db177c348882681d7003c002800d03da1eb407582db8d2a208a0f6c2db0fe203ac41184a901862034016800f000a00343d78475095a071c0ec87f9069a031432a806b0ba61d7440d83eb0ffe165c21341d9821e20140618109007600dc403880d005a120422389b100a6206c3fa8bc307e216f40f681d914e226b216dc00f000a003416d80eb1046108c03b860307460de440f800f0b1a206c1a381c7009e030c1a98657007a00ec2b986450486001400683bb09521ebc084865107e22cc423a8b890ff202bc57183208777003c002800d06150de60078378874703ac41180770846180c01e803b001e15b40298379868e071c5f080c2868f003c002800d095a0c2e34a87ac81d703ac17383050fe10b9e0078005001a0b9c16d43058aea00f401d85810b0e207c40d8657159d03ae061807700ea01b4087880505ce1fc407589ab0966014c5f084ab0fd103ae07584b3103d03ae0878805084601dc2ae8605068e1fe432a80eb018a0c2c3f440eb85ce1fc4061834b044603ac1828adf10350d1e087855d100a0d1c1bc881b144a18dc506437985ce1fc4061822307ed0d1e0878805001a003c002830b038e0cde05f83830f090c2e087880505ce1fc406182230aba00340078005095a1eb42028a7f0efa2a7c3af881b0ac6148c506430581860bb415e82dd0fea077455842e78b3200ec01b89a4854f131c1e740dd834e00dc007803901ba04e20c1c04f1591030e3fe865901850356007800d000a0b6a061c00f000a00340c187ad0616003c006800501aa1ebc06187f90caa060c3d682e7054e1ff434a8823165a0e245908a25096615d440d889300a614941f885470f2a11d412541838ffa060c3208c1483070cdc41180d505ce1ff4007800d000a1ebc2568b2d0c52071c0c187f1060a1fe219bc00f001a001406a87af054e1ff433480c3095a1fe40e380c5068e1fc41ac8336868f120446b8053045a206a19bc00f001a00143d78607007a20340168b31009e206c3a88053160e1cac5a740d581aa12a440b40d5801e001400680d506171a643c640d5801e1ff425581c705ce0a9c403880d005a030c3fc82ef0d2a208c2598389165a289402987f50fe2206c449835901aa03b2173c7fd00ee01d4036882701861fe4173830b1356003c002800d09521a443d642e78d220b9a185c00f038e2c8434788230b3228943f883059662206a173c4ad102d030e3fe800501863052153c7fd00ee01d4036803b001e001401c800d15360c14153834707660b6e087878c854f19643fe40ff83ee2b02029c0ff00a612b449d41bf8576181207fc337108a014c49d82db116e207c07f89490c9e0c2c441810f11f20b9c43282a712660de426d88e5037e1dd43b7872b0fa6242c0a787770c56233c33c86590766235c1de89410e8216e40f582d907b10b9e08788f900a624ec1b888e505ce0de61858883108a0cdc16d88b7018a2d3c394877306f2174c4a0437985b6235c1d188ce837f0b6c0df88b686170de44a380ff06150de642282a712660b6c45b8b31009e25042c98b21131a233a153c053095224ea07fc2a700a624ec173884505b622dc0628655066e248c486881d06f2220c027837311ca11d417786690a0a2d3c53d87210e520e2c39b8773071221944d48437113a13240c5815307e603fc1b14379908a0b6c1bc88cf06e623941d1c3a90b150de642282db116e031419b88d706e6250447285d305de109219bc84500a624ec16d88b718120d341ac88cf1106196425488d7022e24cc4a08947018a0fc434789490cbe174c3b8896107120b6c45b889d0b7a28aa178c1a1026226f2172c1dd13d5014e17882db116e014c19b888303ca0b9447282ef06f2219432983a306221ca43b986e5149628fc42284ab12650e8e17288e505b622dc1bc886505de014c19b888303ca) (q (ReplayFast.packedGroup 6 0x13c044893d0b72192c482891b000e006410288990592152447a836d0706021c43083e90e161c4438b8797032a1b9456c828b051e03a40ac815704e62e5c09243e9809e046c3e5825106a608643ea88ca87af101c32282fd06020f5c0e3832887c71a3c04443d7884a0ffa1dac3b501d50f2e24e8320876b111c43f847f0cb20dde5128329958e0226044831f821e23d2044c93f01120e14459431b83c21c52178c59b148106ae17e837683230d1405b410b80760f6204ec11306790226044892f013a022449f88f5125e042c49c865506e6021c17783890716226443081eb019627ac2e9410b91ea1174497810b098223d432a82ef032221040628389071619fc44c886103560c5c3948773155506ae0e781dd079e21fc17885971399064649781ab01d60bbc2608655102a246c0c8831702320e2444c41ab81960e2c430419188ea19a417786550e421ca410b89870ee61f64245896f0a062eaa08cc0eb039e0774277887f0ffe165c1818bde821723d432a8815120a0dcc04382ef02161a045af8389071616b449e889910c2032c08c83bd0b2e21fc0ee82c9041e0c5c02f805b0e421c9c10b871b051609cc13b8ac10fb104661b980870d0217542f2842d071621845af893d0cd20bbc32a8b2111960ea4075865f080a17d42be8639035613ec25f813b06c21cec4aa877b0f4a241c54e83290ac9042e47a8373010e18d4338866f085a0e24217838b1132218417786550ffe21fc0ee80cb062e1ca43aa87210f42085c40a890501d628942c08405127a1f640fb8189158201342348bb8811324fc08788f5021606441c48899023212ac420831b0ffe21fc18f83b50c7a19c421683f90bca0e2c2a9886101120ef21dac04f03ba0e2c5af8861127a02f41648589162e120a18dc10f11ea042c0c88119095621041c4889906e6021c177830d102a241448d86350cb20eec1c58b5f11962ffc430893d0752042420280bd0afa31442858b33101e1cbc0c58225008a1ce405b4119927212ac08788f5063621fc212838911320dcc043830d108204645ff86590716022443041198ca607c4390872712e2258438c893d165a0464465431b821e23d4085819106e6021c1c4889905de0c6c18f82c10b5a1a041c5863510c212ac0448840863f0d64182431b821e23d41c4889906e6021c2558841009e0d6432981f10e4e1aec3e582c90617113449e411982121d62085c10f11ea19bc1c4838b1132218408c86810baa174449c831b10fe0c2c1dd84ab108202f41ac804f02150c2e43f89390ac20c2c27a431b8cde046434085d51272108c21585b7021e23d41c488990d2e1092185c10f11ea0f2c0a4c3a908b9046608788f5071222641c58861023218dc32c83bb02920c1625588408293101446582ed0b3a0c3440a8905123602f45ff847f021221fc312818b029224e432981eb0af2149407687c717ba00742f88721075e08941f7841c829317542cb84990aa5046608788f5071222641c588610956210405e80890232109443f804f021624e42ea83bd093210d2085c1eb061e1c9c35d85870c22094c1648219127a071c085411986b2109443f4089817a0c34178893901120d645ff865f10fe2cb40a4893d02321e8a044c1eb061e1c9c4b08719127a02244b5887e8113205448d808885e302f43ff887f06b20774241804f0b021c9c35d825705922a92174cb75019a0b0a173c405153a30844d6424d8ca617ca0f6c0fd095612a4423893d020e042408181ed11a215d432e85970746250c11d88670a4a1ab44738405124e208448784ff05a6093410b87a1152a0f542b1855f0c6208642fc833d068600ec17e808111721af45b780bd0ad60fbc2f8424d880a0b4c334818f0a4a249c410890f0e421d343c7804b0d7a09342fc855f03561ea41cd8763068226441ea82eb1172188c05e856b062d0b4e33483ab0bfa06aa126c24d0a3211845b7847b152a050437a8778849b13142698b6e8097012c53b423b87160a6a0f6c109164223420e8c2170f4230320d6c4ab108d0686015884682fb252c254817c800b001417840dd800a06b2014c00500510356002887a81870014126407f800a068203bc005063501ce002807280eb0014169406d800a08ea029c00507c500f600283e88077001442e4039800a20f201bc005076900b6002807e802f0d2c4af400f817a0742006c4db0c9a032c00683170e5225543b987d3092619e2006c62b0c6227fa002c00f000a003401687ad002e1a540294017801e00340028037002e12ac3c94017801e00340028039002e1dfc0618be1089900e6007800d000a00b4185403781aa07b4007800d000a12ec3c9806d00ee01d44d5877f005a1eb4061803700720c1401e834b0f0e03741b6838507021e1404387a70e961344332803b184e0ba41eb8783144a164c09c831f17bd07b6061800f000a003417682f30f0e07661b68086807b01b403b80751356003c002800d005a1eb40ec81a707ae1e14268803b17f21e1a01dc02d00da00f4238800f000a00343d6830506da0e141c080870f4e1d2c3328c2705ce00ec002800f001a1e0c03b85930c3a186c2e782da83b3003c002800d005a1eb40ec806d00ee01d44d5800f001a001401b803908ea04e4057802d0f5a0c344388ac5099e07b225dc11b005a12ba173c69b002d07b61c587a683b3) (ReplayFast.packedGroup 6 0x22432681551196241c39487730196136c0a34155819603b4001887f0cb228940b4893881db000c43f80930506022406488b306960d641aa88cb108223d432c8329144a24e425581e5125e2dfc1b780cb11c20e542e940e394ea038a001c0ed000504d65bf88f481db03b4049828316fe067a076c0ed02aa04d4596893c826b24e40018135095624ba0aac8d701d904be03f8233025e26f2076c00302aa12ac49780ed12720c2c09ac0c91166032c04484db0b720fc42c1848d170e1dc43138961054503b609a80ec82ab232c0448155127204d45634155819222cc17680890006198c255892f0196039a001c1950652000c49c8135812607f42ee8595139a2892001c0c9116604d4430808902aa238433280930506241440a864b02c2232c17983a902ca24bc0a284db120e11e45d9872112aa25c439b87d30ae20d7c00180e882cb12ac0cb884082c32cb41944155821e23d41b78092826b024c087838711e9024e04980ad819222ca04dc64f0bfd024e04d8093119622641f1893d09de12ac49780890cb2289449c85c5001a218423a83f10c9e246c40a8663015a0dc447082ef026a109443f858715d6309c3ca879f0f3a131c26b824b0e561dcc1748c3a826b14945ed83188137226404983291196210459084ef0cb2022432785750b2616640e3893910fe0abc2e283590f2a185416086310435024e44c809b01260ca208cc1a707b1024e049819f0231024e044809310fe0d2c08c82ed095624bc23a8145026a21820a2c0cb09b621c2049c119073616640a2834911ea0b8436a86db07b2024c0164145823212ac497847505da02240aa887109b605120aac119095624bc065814590c212ac0a2813587520dc44704119873602243278841069a04642c98135021e23d41d482e111c20f641b8817f10c202f41cb413590820d3417680890c9e21fc0ee8aa10e421c9c4b886bb10fe21040278a2707760cdc20381090d4e0d1a08cc93905da21041a6808915aa1c9c4b085c503d6181c044864f06320c2a01ec535007903b625580cf880e116204dc89901360ca41a5887f069a21041a488f506460224303859905c2097425580cf01da24e451280eb0c6e102c16685ad0b9e003443081a706e20f640df822a81db0d2447a834d108212ac067847505da022432785c5001a21841b888e10cca058422640cf83d6046449c409b821e2264176809b0ae2033c39389610112193c47a80ed127217140f58319042103b6076887f05da28b407540ed85da0cbc2b8821901fa022433b859717921ffc21282e10c6e09b42058a57108212ac09a80df026e0b3423883d90b9e06fc30d40cf84320224327867701da288c4c28939039e21fc2cb810f11ea09a41708bc881370c7c04d88e10e5e25441f182ed0112193c189837110c2241c05e802b1081026e044889905da193c39789510626261443f8a2303ae07a40e780ed127225c43a187330dca1f3c39c891b120a2054332835f06c20a1c13b8285013619e435784b702aa1d841e184d702c605ac0b280cf13a623d40398ac70b2a04ac01f826e81d3193c4db40e787e21ee2071c6b7062d0326064830b011230cc0748841019203ac49c83bb095624bc32f857501120db41c18381010e21840c9889881930324180801101d22104071887f03e60c84073893d0b3204d44fb819e81cf03a442080c906020044071887f03e60c8407380af001205cc29a81cc82e724bc04489390b7214942bb8a72828f02243268aaa81c70224064868f01d22104044893d0b0212ac49780e31196196451289390cc6051a071c93d0012022440a89051236121407189390b262c92071c64d044610142c0852513462a7c15883f707e21e8c2e1814b12ba1e5c0f38288819303a442080890192034c3d680e303921db4175863b05fe232c043866507c624f42268a2512d612ac49c887f125e316423a83c513450326044868f019224e40748841011224f4226840502e6171444c81fb07020dd4102887f11ea021c3d6828b11960e741a785da82e703a4420893d089a10142bc85250112192c0e7854305221e5410b87a10abe17bc14788cb0cb22cb40b984ab01fa2a74497428f81d2210449e844d0646088c43f8599033e0db4170822a8193073c074884101122054482891b0a7608041058b4710fe1eb4075828b1196088c1bb8637033e198c1b68383010e218417983a90d1e24f401585930956102c326847509b60b342d6867913fe1f343eb80c90e6e2b6c38e8ad9016d0a2e32c811102e509161a985cc84230f8c18541cd8b2e1f6a074c0e90539064e332836881d3046c0448677076a24e4074819310fe043c47a836d0702021c44c81cd0422232c32c896b179108460448815123604241d484b4839b21fc0cac1170651064e07483b51272046c23f804f063e196417e84050af21494044864b06da0e0404388990cca17140f082af039a0a445878795098208641f5821703262bf424f40e981d205661dd865e81d30f5c20383bb01120ed449c864b023615d40e383a3127a21fc2dc804f01d20efc12288cb02120d4c0ac889905921f2c384870b0e1a25c410b87970f6a2c04317862d0662129410c83790bde07842a284090c1d0566141837516da0e0404388f5059e0a4a074c87f127a0ed449c808909120c840748211070230ca074c321039e))) (q (q (ReplayFast.packedGroup 6 0x6d43398087039e198431a86410c7a0a3c017c65514661c9c35d82ef0e422cf439b8971081617341ca802f0faa2342017c58105de0b2456e85f5005e095c4148831009a011c19f839b016d0e5607a8bf90c650dee0878673010e0bbc05681cf004e2d340918191871a20d2007c00f0321029600780a480d7003c03540b7801e02da0c2c00f03090de600784f086ef003c4ac4375801e11aa0dcc00f03710b0e00782c28087003c0214355801e2e6a1a8c00f15d10d3e00783de8693003c5cb419b801e066a197c00f16950ca600786ca864b003c4ce431f801e172a188c00f16d10c2e0078760860b003c35842ff801e1b32175c00f0eb50ba600786bc85cb003c53642d1801e0f6a167c00f14cd0a4e2028a7e841b001c008820c85132cfc23a8437158109e617983a904460d4c4764255815a153c52441238caa03141ac88d9062d02b613c80ad021e022431e867b0aaa048c07888f2824702b432a863d0cf615542c985750ab20fac1e782790ce6021c177810f0ce219bc3308289166e21cc3f78875110a10bc1c583890bea212c43580cb02ca20ac12a874f019619544d4876b0eea1cac2028a6f02460c4a144c0ad0c7a19ec2aa85930ab20fac3398087021e0a24149838d07160a8e31980f485270a4c47d8be7106a21541dc83930e160382149c38b071220a4426886706b20ee40ee82c90e162b72144c65507d60bbc065828905261dd43958313062e04541ac81dd18310a4e065865513510a2617780cb0caa0e3407a828907120b94214428995de03d212ac00f05de25444ae831716ea1d740f481d70c5a11dc4ac82770b621bea056c6350ffe043c04486710c7a0a2405683850ce6021c08786710cde18f44888873117e009c1c685e5106a15541e78b790aea088c2e68731009e1aec12a838f16990a2614480eb021e0224338866f0c7a1db433d838507220f342ac838d12220fec0794289821e0224338863d015b22c458188a710da0e2c2ac85550b260ef442783eb0aea22e434a80f5105e013c05f8475080a10443a6874f0f4225743ee83dc811329240878593028e022405683850e05034e0878910815b19bc33883f9061a09e406980ac84f318d43ff40d3861a164c2cb814701a631140a3838904f20e2c3194279809e0d6413c81dd085103c6078811b10fa164c49a838b10be27044ba815586b20b240ee88d9090503c618680d3107e164c076c1651269034e338866f07f202b42c984ab108e032634a8146815b19c4337863d0aa6155c2f285e7002b00541fe40698c5e0cac2b14067821e223a032c20101a5003e0328659118a0eec151891708a6115422887d9001e1df443c875f0b02088c2b2400f801e22b41518917084a111c05640658546245c00788ad0836106420b806900ce019407880ed01920a4a078c2a3122e197c075857502aa247a064c2a3122e0a2449580c901e220ea151c28912560a763488146852721e42238b6682ab114c228844f02a90a3e1de865e8513043c477800f070a22b20e2c00f038906163258288814b0d2c052406b869a01aa0adc18502b50a2e1ac832481c30d6407042878c960b4212ec34d072d060e2c08182849300cc1bd422b86b2292a07bc34d01ed06262bf8188842316f42e44205869a0e7a0f8c65303e107ee1a68c50829f0d340a740dd80e203720d9c50d036507ce28684ae839b143423841c98a1a14220d8c50d0841000e2908002835f06c400141a38346000a0d4c4e30005067e2708002832f06bc00141958a36000a0c9c51d0005061e28f800282e711bc001416b88da000a0b4c4e9000505862738002828f12a400140938352000a007c00f0776197c0a38879001e03ac48f81e50ca6024c41d835908a611440e389271662245c254800310ee1d343ab82170e56061c250415588ea2dea0a3c425001f003c0b08155123d003e0b0891f001e20ec1ac8879022e249c34a80030952051a0b0c00f012620ec1ac834d10f2235c462409382c2024a0b2c4ad0d2a000a0b0c45308a212b40018135125612ac48b819d0716216a0aac4ab028f03b448b41358d2203d2078c4ad01da000c48f8a2501e102b6076891e801f02b400780f5895a000a007c691001d02b600780ad0d22000a078c69b124d02b641d800f0c9e114c22884a9122e043c06287d911de077c3c084db0e56216c568845a8127043c477400f801e245c049887908a603b448f8597015a20ec59088c506a20bb420f878081db1154228844f0a4a15e41f88b98815b003c48b809310f2114c1a887810e56245c32a85970ffe235c1818637118a1f6c17681cf0621024e32a845308aa114422783510f021df439587530ebe16042098565015a09243178310801f24ac254800308a21a540498927095620ec0648879165a23141c5810901ea216c36e800e8193114c228844f009e1604209874d042e1e84250862d015b114422a855e8127043c08f8002811319c433783f901e1000e10883e3127a02242c98093000621fc2558841164211fa044c093000621fc04488cb17c20c12044c09309562104001887f009e196449c80c911660794292857b0112192c076891b102a198c08788f5080a05b458780ad043a0fbc1fa88e105de283c16087210b660f7c10d40ad800621fc10c82231336232a049c329015a024c141810f026902b6056892f01da) (ReplayFast.packedGroup 6 0x346016825b00ae00ec19e4025937a01fc32c813912d6009204ec6911289009601680250cb208bc04e80df0432034206fc343173a0c2407c40d180da02bc32c86950ffe01d204ec0d103fd00b601680f480ef1bfc14a4075813a24d2016c695005a01dc10c806d11ae01d41cd803b07a6015c06f826f015e1664015809d87ee250a03ac02d00ea19641a0402d80ee08cc016407782c201cc1e9809c805b044c19c86db005901d603b807504ce04bc19a83d8818728fc43440758c7601d41308b2080ef18ec085825f00e901b60618497018601dc02b8265047201b20b7c0cb063901de1d1807682c3099c085c12f00ae042a0aecc1b05d10556451838310a1045611b899a81e301240bc40dd846a27ba060c16f05520dd202ac201001201541bf81ab04d60b54120409f82c21a02041c09f021e23cc060808281a704fc0a08376819f027c060c68f1269027e01b808b821e23ca01bc44d0c0e022c015839b018223241d488df006e0f641b98263032d00de04586070056030446483a911be0dbc44b809f10fa160401b82bd04260dcc49b40c18116027c303802b07361964060803905ae044c1a0833d060e08fa060c0370116027c43e823d1262079418689e90cb2181c015839b07b2065c06e807f0d2224dc0988341067a190410c82b9052216b430c86810892073204fc60700560e6c17085990db61b541ec80f5005a04dc5008443039a186a045c09f0182022c43e40c1873600dc30382e107b205fc165883f0752237c1b8837310be27b44e0825c813f022c43e80cf10be0dc446f8669006e0bbc42f8117107e181c4088901059610140fd810908761cbc39987210e721d8c1c5838706be0d8425384a5126e225c13a809f0972141c56880c10785033e045887d022e20fc01b860713820b2c20281fb02121ccc3b184a50c461f1a056c173030e042a045c83f009e00dc1ac808b10be0dc41c5838711be24dc4f68897172228cc4648727047a258404d8930811720fc01b89c1009e160401b8359061a24042028be1119208f449889e903ca1494587830f02da15a41fa8729044208740c5834909ed00de3038811120222c422680370aea16642c9887d1262149404588df0cd20e041c28383112e24dc42f81e10cb6171414387950f3e258426584dd0f421c7456c840505c6157c11086890bf21a1c0158325107e04f408381810d9d023611182f306a6060c4d0832c81170db44584037916200dc1b688de806f22c459088c90c0e02341cd802b107e042401b844d05e6022c43e82e1022e185c30d87590b5a117c39787390cd220441c0838507060d841af8897126e217c09f814104ea09dc223840512623164292857906aa2c32046c0371162022c43e82e107b2186c1c28263030d022e4588b211192113404680ac81070e1449b403791622c84464844d0c0e00dc041887d06da237c1d4802b011502b607a808b97c220fa041cb211192181c17083d9070a0db40bf893711be0ea4015883f022e04243ac87330dca04ac348803f034606bc500802c806f17bc4588b2111921134303839b037e00ac2d5883f02122f8443e82e1022e187422381f3080a24c40b985250af200dc2af88df0f5626543ac40638cca25f2026c0b102b900a605e8154802b195417783130e4225c41d3851314ae08144c683a50106066a001c6350ffe043c00a8003070a21ca001c10f011200a40138607019e043c056801500520e3441a804f004e16241038b4d041619bc33880d30ce6021c12a81cf0c6a19042fa8279117e19f41c886951642154401787090e9a09445dc821908be2af422584bd00c6022c001402f880a18d432087a1151a2d5c2b24029870a00560878089002a22c447980f1149100560878635002a00bc43988a70cbe02b408780270caa19cc337867101a609541de855100520a641c9844b10aa117c065838d022a20d4394804f0eaa2ee2014c66f0ce2034c0878029004d00be1c4801480531a540b440158ce6021c05681cf0c6a19041068015111221b452485750b260ef445c82c9005220bc38180f4805317d408d804f04f2228c3ea8405043215945418250802b19bc33880ad002a083408782550c7a01340148553005e0dec439402f877a164c2ba80890ce6021c05681cf0cc218d4320863d071600bc0e140b78fce20dc0528830805f1954177802f04ae032c18b80b70e41095e1518828816f085c05b8847052603d205bc2ef0caa2cf43d085f50d2a195407a87e7014a10144dd80b6805f031432a82ef06b20c5439386bb0e521b943908971009e094c10c821d005e095a0e1c3bd0b2615d432a82ef110a212c2fa80cb062e1c8410b87a1067e08645d7404d8caa043c339808705de02b410681cf0c6a19040e1804d10e60e2c42580cb062e1c8410b833f81d62894442816510561f545e9886e809b02b40e186550112043c339808705de073c31a8641009a223c1c5884d01960c5c390872912e21b9412b8359144a20b4147c42901e9095e42680cb04ae20b4027812901fa0d0c44585cd08e50136056866f0ce20054106804d06f5095e1778a25072901361c58673010e02b40e1865505de073c33086350c8201341ac834b144a02dc07a8bfb0c66134419f80cb073600ec18b80810e421ca439b8217167a1dcc53e848d07e6003a05bc7d5106101361c580ad0386)) (q (ReplayFast.packedGroup 6 0x1e0411989950eb2229201dc03b01d61a54040403b8d2a00ec040c8b50d1e081a01dc6950a2208340b2882f0afa17d408788a711521fdc2028475011e21b40278be1114619641b988a50cd200ec1ea8601027a0b4c3be83ad0ea61d7c5dc84110aca0f740fb843108d20fcc10e80190c5e0c9417f86a5179a050c050403b82ca20bc047886d17c2228c32c810f114e0dcc452804f080a15f42fa88a90fee140c28380ff003215943d587a30f521d545dc8411086211a41f583f30f4a02040b2882f02061fdc17280fd0cd219642fa88a907360eac1a08325007619141848307052a16b43c3820900cd020608182e50cd217d4305860d00760aac13981d080770c942668348803303f44548219043a08841a1833d06120c1c01d8787010200641a440ff809e10142be85f514de2a741d0874d0efa08845dc84110ebe10c423480fe811f10140b2882f0afa17d445487f711ae165c3ff88a30c6e2f4c08487790efa1dec1d0895d0ea61d7c3ef8219044a089c11883dd03ee28c404788a50c42189c0fa83a90f0e1a3404b850303a60b4404242358d2222ea0ffc33303fe0cc2119c10f114e1de44ae8231117617841b8884e8463043c1b988a6845f0fd41a4422b85ba019a114c4ed150d081e1038147116211d429d89e901ea20bc45d822913be14fc3b8842512c221b418d81d0845302fc1c5884e84270dbc033420d8d1e22ea103c10f114d08161be806680871b0c4ca8c37008507fe5ca832e8087088c19882b305ea0ebc1d8832f00862f3a0e9c50705122f3417f4197832e074c0f1c68f10d1074e1e48b44832f065c43141d18712019a0cbc84f084a0bbc33481970a4a194c52887a30dfa11d40d7c14710bd065e3038632831b23dc4a281898716218a028c7530ebe0142053c47908ee0dda028c0a700a21b1c38341878cd20d841a280d282bb05741c588f282bb051c1c5811e820b0fcc1bb40f1887210cc20a40a78abe158c154822880cf019c4508691014d019e03381890716065c082886b01e2224c053884d0293063c145410581e2226c0cb842507160dcc426818d11190406395814e81e3029c0cb838b109a063c078859716460e144448109017a05244cf40f18312061c1c5884d10d6222c0808197017a000c0538891009e08ac36e86e312e21aec3a980f107760cdc2598105113e16242328a2f082a100c1f584810aad04160018b5f08ae126421340f1809e0bb41a9853b0b02088c14b8a27152200d415081cf03a6078c16780f104b21e24556410185da065c05e8353014e22443f98575077a164c111889f009e08ac54886dd0dc6041408089710d760a5c51380f1006a0a840ae4187814e08f421440a7814e03ac0a38897030e228403380a7084a21ac0cb889b166206261c28888814f061c4508067032e1fcc0a3889708ea029c1b9888d03121a041c2838b098222244268231018a1954177806b10e22c8c1ac886b0b2e063444d4189830e22840338373111a051c44b81970006226c56b85250af20e2c1c2884d111202f40c6889305de17c2053c5ad028e225c23a8067032e07445918575014e226c2928a7311ba02fc44483831099029e0cb81d11116019c0c388a10cb20dcc4468b230aea051c44b8475080a1ffc05381af10d612c41c2804f11120e2c062865505de0d6442685050a2a29ec48584d9020e062c39087290f421b943b981f703120c420e8c5ad028e225c0cb810917c22f4c173886b0f02226c223872b029e22220d7c5d5049d06ae035807a830f1a3c44f818710d616640d58425028e225c0cb8bd3164506ae0338147112e065c08d81170f021de4395895d0bc221341b8888d169e17a20c3c89f032e061c44d8593047a2c8c0d1c24317c2051c2394187913e019c0cb8187111211340d581a3111619641c1836d028e213444688970cca02fc11641ab832e2f845914187830e065a0d1c19717c2071a0c3cb31030d065e0ff81d1032e06ac41681a3021e223c0d784290407060c07541af912e080c445886b1136194421481af0899080e268838b109907fe0e881ab112e20b40d1886b0cb2197c0ff81c7085107fe32c8405085229fc5128a9f1135074607a882c832f065c41641c38b021014111847509161dac3b882170f4207443a98a950ac6043420784110a5a14ac230804706ed06be23a889b15ae2edc4d141ab895620b20d1c1a30b320a3a0d1c42501ea065c0878b23111e12ac2148373080a225c23a8183111a29fc44d82f30cd21d8c29286510e3d065e09a88a0831b02f432981970cb2222c1d4834d0319065e05e896b113e10a429f8187828e225a0c1c5d9144a164c31b840b059905e602e805b05e6003a0b0c57906d105060f585f0827b10142fa868d0fc61f843b1875f094218b41ee41398c3618742d581be82670f640498398825f0b8c3d487630f461e5c3d5872b0af2101429281eb05de194c1268aed062e171c2da814b06161abc13a81c080e7194c0394111828204f419240d58d2221a2039c2ef138d01b61f785c7161900b6336847b185d009613f80f4800b009409980050226044401680f500e601b410181f503fd01b60128113000a04cc039806d01ea12ac07e802d039e03e44788405153a3084085407380e6035419c83d8821714942bc83c081f31a544a140df928603463478944804b0344255802501e9) (ReplayFast.packedGroup 6 0x252c27f80e9110a0d2c0e040e98fb21092053c0a70a7a03a20e2c0f5038a250c012876b042e0a4c07541c591f6001444281e50a7603d40658655147e1dd43958a97010e0dbc0338373129613e40064025821e23ec0e2894b027a009442341c589b6032c1ae40a78ede1f4c3b581db03de195433282ef01d2261c2d985c3014d060608788fb027a250c3ba872b0caa02f41b98087152e07ac0e8413d817a0e24033813d0eea1cac0a788d111ae22140abc359090504f61c480670006195405e89a915560fb426086810b5a117418682ef02ae221421288d7080a23445fa83a90279055e17784c90caa02f4487882106b2013c0ee8985065229ec39382bf058e06040ab871b16de09dc14641ad82da07ac32985c512960dcc043838b10ce07143958a97019602f40d681ba838b05b40f581c5110a074c0dd84ab028e052442341d38f3e1dd40658ae0838b1e7c3c08425021606ec0a384ff03da2cba0e0c389130a019a073c07f07b101e631a80790712019c339883300c220c41d48003108618f41c2882f0ca607ac4b5882b016e2a841a58407038e1c841f0834680c3005c030844d12d10186087883500f20e24033801701ce2c8411e88430a4a15d441587e7106e0dcc20284ff071620cc41483850cd220bc32982ef036611ec097821d00da00042da85f900c10006000834e80db118403640018002031c0e241b3985a12820c3c47b069e0874097410d871e019a073c96b00f3211c34a801680bb01c403c81b2802f005c0878834802f051c41f81d31086000c1c5838506e60e24414882f1066019c4e08655002e1a04260816903822aac2998775059a1cac2cb8a9703ba20aa00bc1d310860dcc4198385105e0bbc0a3883f0caa0e2c41489c10712019c07388470b5a17942ea800b0962005c41888d710560774107831700be01743908955030d005e32a8475021a1c843b58a97002e12440e7882b07d6165c4e587fe821b03ac202857d05de195423a87e7042e1e84252810d05a212443ba87710ede1cac3a98a97081e07a42318187842e1cdc3f3883701d61f64040868b030d074e0e8814701ce211c41f8385105e0e2c0f5882913820c72073c10f106a0e14417837310660bbc334838b105211340a3883f1382060c07388428383067c0e0414185de05020e0c169001506ee01b89348347043c47b416d821e009a0a1c38100cd04f623a81091026295a095c13d110e04ac469413d8506046c443810f11fa19640a3804f0286251409e81e10d2a21a44a5818f089a05b410c828b00320bf43ea8afd12da0c820a1c695110e252c11e88d317c20eec512413d80ce12ac424804f104a25142c381e10256234c32c838300320d640dd8695129611341b884050a4a05b40438b0f043a19a40f882ef07ea0fbc39082c1043616d41a7412b97c211345d0411985c204944248485174613fc00984050fb21de43be87970ebe04ac4a2896b088e0c0c31b801908160674200809110d2285430d81bf023104ae1718bc502150496242811b03e5004e590859912960014424801310d205ec0648936802704940a883830026006459085970b32251434b894a824b0e8c59040ff83fa019a05dc5ef012b186c2218091839a02540388091015f27d4120408f809e21ba040c52b052900ee17983a9140d006601d88b9089a0064288803b1172023c2cc886d010222d405d81e1015d02ee04088b507e2194405d882f007622e4047859910da013c2928579080a2c3a057c03b1172043c4538067017620bc047859910da020445a80af017e0dbc4528be10cd2228c32c822c815f043c2f488a6809b0a9413e4019817620bc01d88b9011e1664436804f010222d42928579021e229c45487f709fe2f8420288a30cb201341ea8a95042a18c423e80fd020e006435682e3114a1eac3d482d30eaa012c208830505fe0fd41f7830b0d4a09ec0ea81c0809b02ec01d88b9021e229c417808f0b3221b45f088a303e6121432c8405009e020445a85250af222a43fb87810ef21df437987970ea61d7c025841105c6157c1fa83ef0432087415485f91336229405782dd0072184c0338163157a0abc17f83250c8222ec0ae86a50d02213c0a184c1031e0132057c10f114e02ec417803b1172023c2cc886d17c2228c04088b50efa1d7c17184050a4a15e42af85ef0cb2006402787530826117c20883eb0ef21e5c3c086c303e618642d685170256049412380af0632192c45d85d10bbe288448a40bb807622e4047859910da020445a80f5095601f4458408f810222d42928579007622e408788a7011e20bc07a84ab116213fc20283f108ea29fc547877d153e117c3af886d0abe0b84554408f807622e408788a71642228c04088b50af2046c0478be110da0b8408b814717ba22c410c8bbd1785023e01d88b9021e229c59088a3010222d4292857909fe2f840848c1d10da1ad42f782e10432186c22180950399020601d88b9021e229c45487f70b2608f44518081011e1094170840501fe20bc08b8109042a1e04361899501b61d640438371109e063c5a4812b017600fc136821903fd03fe040803b01fe22e2047c081007622e4047882f01ff12ac22681830469023e01d88b9047a046c436808111462f8420381f306b608d2040c03b117208f445180f5028e20bc45881a3021221b408b842517a6)))) (q (q (ReplayFast.packedGroup 6 0x1b439581ed0001006e303810f004e001400d8849089a07440f083850032194c05b865900c101461c288d280572c841c2817a8037181c08780270036113400c810d0b0e090c29d800506da021c0158659070a0bf448984ff080a0b4c028876d07ce038407e88ab0fa9014620282fd0cb2161c027824301462bf40da821905c61ad43d487550822311c117402b8c0e043c013801b089a006400283850295006e303810f004e07945988037089a006c01c8149005500e6303810f0282009a015c607021e009c0e888688037149459883590ca607942c3804f048604ac0ae81490fd6215c27f840500da2c3c1fa845d080a149432982ef0cd20b040d985b5030d0016303816d000a164c30384ab0376113411e865f030603d431b840b059a173c00d802b0072058c09a888711a620944898b610b02088c27f840509621f643be87530ebe311c2b285630bfa17e43108305064a0d441f681c2805700142c9865f0c6e12ac226840b059a18d431c80f5030608f401581cd00e201bc07381c9078e0dc41b381b1097e1a440ba402b800a164c226823d01ea197c31b840b003612ac16685cf00ce18d431d81830c0e06ec09c861b02fe069c2f781bf056a0354015801906da021c3488669110e234c11183a909fe2e4c346402b861a032c04d836b027605c4377876f04fd006e17080910272186c03f81371401001630380050646006c2cc810f004e0b84015842501ea039c03f82e1015e04e402b81cd084606fc221402b803603d41708599000a0c8c01583d9026e037450080948057006c07a82e10b32001419182bb012a056200dc01b01ea02740288087003604c407a80050c0e02ac00c810d089a1114348888703820ea401540ab803603d40028691110e06b42264051803604c407a80050c0e0dc410984ab03760db400c8aa3013a0144443884b0b8a0032028c1cb0e521dcc34880c2803712ac0028131089a03d430381bb0036220411184050156014403ec3850031014627f834b033a09c422d88628037181c09881bb089a03d422283850032074c22284ff080a06dc0ce8aa30282212a002c0f5089a046c303807d0226021c0988005119a19a42928579095606ec32883f108ea13fc20281b70fb2035c0d9801b0efa0be40284005800a07bc4408691088a221c0db838503a22a8c00c41318c0e05b2089c60702da0dcc61e865907661ab4089803902620f6203ec1890cb2233403e84ab119107b62fc8600831307b400c81890c0e05b40f7c4ab006d06262028a7f03122a7c04e4189880a181c08784ff14fe009c0ce8a9f031107b6255865f010615d4303810f004e04340e083850139076e247823e83ab164c2cc888083a707940db41c593fa210a0e0c1e1036f042c3ce87550f2a085c1f8840508ea1f6407a840f0a1e0b7a0d6c9a30f561cac0e540af815e09b20d5c65308ea06aa0d0c2ef0e6e261c2d38362827304e41ec417d804622120adc59507c9052e4698be1109104fe2518828809b101423a83f10a4a122c3b582170f42086c4c38a9d05c60cac41840478b0e0fc411189a3080a0ac41fb87a3009a2a7c2e1814b12ba1e5c0238184821b050c086413d8d1e01a2086c10f021904ce3478886822b19441f88ba6821b009c086867481f70a0c09940e1850625b2060c28301c102c6141864280cf10fc033409b85060e62042c5e700cd01d64a5869100d324d40b6866308ea01a4468865916420bf42ba80f5108e0e0c1c0886700ce1784615876b09f2085c075840500922d5c252406982da24d407a884703b2008c442835302121d64397895d0bc20e0c4334049880a085c3d087d90d0e1592016c04916b5008e0b683c9005a008c42381c110ce03a445c8c03005a193401181c110ce136c42383c901d222e400288d1084a111c4a18475080a14941f8857909161dac1b682170f42021c252806901f5008e01188b900ea111c4a14075804622e4016838310ce109405f8485104214ec32885250136252c26d80b108ea2aac03a80d7080a0fc42bc876b0ee229cc10b87a10ea6170c252855f010a030420740b18536026e01183851171008e04d80231285026e016813f004a235c3ba810111a1008e0118087005a04fc06283f106e6252c26d848d0eea1dc43958961029e0dbc468806701360452011c02d027e031424283c9121e2084058806705b2008c4a183f1014e252c0c085d2814f195433284db091a1dd43b7872b0fa6029c54b40238ffe165c0fe863704de2f7c0118a54816304fc01680c50caa2084058894b09b625ec4a1802511ae01ac46840b1805a04fc062813d084a02c44a1413f805a031418683c91042219c1b88087027e23445fa801482830e1c033413f86e2021c01688d7084a0e1c4a18067016314941f88579028100b6016808703760dcc0be402d837606844688005108e07b4121842511ae2c840a38405128615d410a84ff0a4a1ad416987790efa1e5c3a9875f0096157c2fc802d11720e1414d402d8a4a1014334890f10420bbc3298aed185e00b423e8249036e0c642a381ad0872019c1928387075a056c43340a185f604fc058847d01421e0425241a1838a219c0dd83a903420a744a58385117207ec39680f7028d07160dd83c9053a05744a541c18716252c09a884681d323ec0e288d101ea09fc17686550ed61dd410b872b0d22) (q (ReplayFast.packedGroup 6 0xdc512863700cd00de00d810d003200e40098607021e009c115802d0002198c4318475185605142d6801d00c1006e303810f004e00b40218819003600dc02b401b805a001401f8b21089a071400d4043805a12140008663144a03ac31b840b059a16b40218c2b007d010e02180eb0b0208f4000864d018a00dc02e886f0fde01ac4c6840d13510176303810f004e08f41868061018a03ac5128637081600b424282cd0b9e18d431c80010cc619dc03840438c0e043c013802d090a0004331867700860c34062803700ba289411e80eb0c6e18e431a840b059a16b42e7806100da01c6170806f10a22bec1b880930352021c2dd80fb02722b441cd81950e420edc25f406d80da01be077814e80db031432687fb10a2236c0478afb08ea10141b881a50a2a12c44ff80870e52040c26b82c50eaa0c9c1724061800a045c378405d808600dc303810f004e00b440c805790c60dc404380151642233200ac0c5069a005201bc0c50c0e043c013802d00021934331803710321784615877500d616b439588cd003a0b840ab8880806f00042428663144a03ac31b80368087010c01fc607021e009c0168019089a2c84002803f070604fa01fc607021e009c01f838310c500fe223803e808700b432f8637089a12140008663008600dc00d40438002197c31b8b21089a12143318005038a00de20582cd0b5a30aa016c0010c9a181c0878027000a15d42c98599038e00dc44088191212013c021802d0032071432c838305fa101443184db017e17840ef876b0d0e01245ab8a6e805b19340628359154600362b487770e521c9c37287730d7604a41538253005a059c110830503360de400640438b32164c01b8881009e24242ba80010c9a181c0878027021a08ac00980390032084c43180c506b2021c26d814514b6242c53d806308ee1d3c390817f01e20c7c39b83d90b420e6c5034037838e16642ba80010c0e043c01383f1006e2cc406288750fde010c01c82131096029c0434043818a14941f881eb0b8a17c431888dc806f0fc40e385990aea00043318607021e009c00c810d0b8a26b43ce875506d200dc01fc383109500de0278405082100ae0a38036803b02b430e40138c0e043c013810d04260f4400c4001803a0004303810f004e00140a381bb007e00ac0098043002e113405f805710de2cac2e94057889a181c0878027000a045c0e8805702161e7c39589db00f9015e0f5807c8087212444388d3017e174c3b5821717a61092009c02b0c0e043c01380130cb200fc303810f004e00040a381bb003a001400b844d06e602fc0438669045900ae01f8607021e009c00081470376007400280430cb200ac030884880572cc40158018808700742c3803f0c0e043c0138001028e06ec0028043002e113459880bf0a4a006408681e10229010e0028056807f181c08780270002051c0dd803f0085015e0a5844c807f181c087802700020074002803f002e2cc403e403f800a21244348b31007d010e2268607021e009c02180570027004c443405780861964303810f004e00040a381bb003a001400b896b06e6212c04383830cd20064062822c8087181c08780270002007402180050002005c303810f004e051c0dd801d070a0e2c00c88510fd606aa021c607028e06ec0028849104a234c43481ab007f0e0c00c401d8002181c0878027000a113400e823d028e06ec0c188490296234c4438bd3088e1e040808018803b0004303810f004e11344a2838b10c6006c2c080051086013c0a381bb038a02fc23a840500560dcc00c89e9010e0d6417786690a2a14145a78a7b020e136426481530e42062c0d08b670442012200dc607021e009c2268005108622040ea811705c22cb40a388cd037604245e98405017e1e0428a86c3007e049c13680af02fe0adc1ec40018c0e043c01380050002006c0dd801d0406210c1c58863031e02fc0218881022e2cb4466810909fe0d5a021c001003600741018607021e009c0028843071601b4431401d8c0e043c013801b037600042268005109225144128913047a234c08484ff0232282c443878106a6010a00dc607021e009c000844d000a006c4248945104a244c2c98a25047a18dc469840b0212052c2028887042a045c22382e101221e0400c81390d8626543de817f01b6049c53c832f025a02cc140401b8002017400d8607021e009c1c58005003a074403785d916a2015c421406f804e1a041c2800300f20064025818c803b000402e801b0c0e043c013844d000a139424c85a9003a2894421818d00db074402bc3850032012e0ee8148803b18dc32c865d0aa6071200dc88103aa28940448b5f0bb21252000c01b0002015c0378607021e009c01b805d089a1114202807106e60574043884b080a13fc16986690fde21d429281d1070a006432980bd03d60bbc03681b3003a2a5c23e847b0e421ca4395812f0e6e085c3aa86010492085402585f906ca0c92038c109042a1e04361838b109603dc03e405d8c0e043c013844d000a16641708a59165a0e2c11480910272017424d406f8c0e043c013844d0a4a000400d88870b320b8459684ff11a615e405d8c1c80af0494000c01b0c0e043c0138005109220ac2268117165a20c427f8525000a0e2c41481d10fce0dcc1c28087003219a41798579080a194c0f881b30da6) (ReplayFast.packedGroup 6 0x43c242800100be022401940618102018414e807c80c300640408663001e1714023865300f2043c0138067010e01ac1f88aeb0f2a1e7c3cc872b0fa630ec03086790172033424384c70586092a040c10f004e001403b407b8d2201de000894a80df012c019405f800203a403e405b81021e940fb405980022342024c00b01d200ca005c1e50b0a16e4005402b83d605ba00bc0171091004e0878002801f00044a180d10346003c009869500f5003e0e880371086004c212807b001e16b41e4802b116a242440c8075080a051c49889e908ea0dcc471800505de024c3348041062e07a40eb86af009a140c02b80490615015e26c805f07da10dc231876f0879013623a81df0366132426c82e48083101404984750e421ca44aa824b0ee60204296804d135210dc082402f880a024c1778475121621c4390872909921364125877305ca0fcc4d4401380b222040e8800112860b2401b8843005622d4551814706e624c400988e2801f00dc01588b506e6238c177802f0cde1a04260800503a200044a189091032210c05e8041126227a40148881084a11d4555840503be21c43b587750e6e085c39586f3153a0c5c09081e90d16057c02d800e808300bc337800112861a5404f402f805e015c498402f80de258c020837311c619a4466802b116a00141778655019610bc484881900022c844a1857500b205a401b81d10d02210c23a8029088217d4202802f01261c843b583171556075c0f484c906ee01261728076808301bc4b181d106e6238c1d48669005622d400282ef019610bc4848819010a023c39087290e6e281c1b08179068a09dc069804903d201041f986b2810b00ac45a834d006e210a037c0590ce2067c340402b8002037c015838511ed016600080f880af0004064894280570f240d140098c3609bc0b980588007000c04580c9004d000e02b88f7005621cc00488a70caa009c14f8037106a2fa4062806f08ea000a037c1dd01221c3c04a40038006081404288d50bd61a0202bc191005621cc0048b31114d00ae02b802b11ee002445388030356064202bc8bf0322196401588f70012229c01380c50a7e0e8c32f402b806e20d40158009114e235c03788be8057165c0ac4009805600240c8810d004e23dc21280b100ae02fc18e4057804e2d1433a402b801203aa008c5bd135a1e743aa83f10afa101429f8099023a1042004c009021a004422388f68023009c2de802a801321cc06c82fd0cb20e3424280270002047c347865f11fa15845a280570642028c0088009012d015e00186590cbe0bf42a7820b03f2153434086290c92067c054899106860adc02b40998b7a0b9a04bc15101e500161c58004812b043c05a409382060282048c10f018101562ca8054811f19544834089829a05f203fc975011501f60dd808a80f70004011407980022082019c001108d00c6018803314f21fea03ac0bd018a0574002402580020e2c0028181004901c61a989710b9a0762036c383000901ae0008c4880cf0dc400240618c96135c2e1867880bb0424464405786760cd40ed404d817e2d02024c35f06c209cc08840218c8a00845534047800205f2021c0010d1e05f201fc03f000205f41c28132807f043c439403985ee0c8201bc037090a000407a838d00721a541c2807480730e3407a8037021e000400c816501d208ec002403789560004076402d8282001200ac4750a09002e32784db0196038a002c00110ce1a540d780f51052002c434810f10aa0014425800110ce07441c283730592006404381dd00270bbc0914005802a109400288630002219c0cb88530026084c00088670b7a051c42f802b8d2626b2002c00110ce001434a801d8b2e10943ff8b210c6e051c52a87db00120ab2002c005002b043c42a4005840200642cb87eb07920014043865f0cb2214400980f5028e20a400a885e80270004319400b80021a3c4334005821e2154000886706e6078a000c0010d22004c002800b028e20fa005c013000a007441588370fce00043318607021e009c242864d089a10142c0802b1086164c512823d0c6e20c4033840b04460b342d685cf001612c401683eb07da0fcc2ab81cf014a006410581f90f26025c1c182e51052158c26d81bc805b088c2c0847500921934390876b1542122c00c84db070620a2015c581080a11d432688370fce0fc42928047153e20c454e8659045a086c02680990ed61e5426b81e7030900762268607021e009c009800500021a440a381bb08ea007441482e10706006404983d907360dc4043803914b2045c2cc84050272117c056816b032a064c0158843144a18dc31c82cd0b9e002c25f813b02ee23a41e381cf056e09a2015c64d07e2171461c401d8c0e043c013801300020014348814703760b8408b85990cc6007400c810d084a111c0b08842803b136c065814513fe0bb42d6801d1061004e00086910025006e1e585568027181c0878027005600043318607021e009c016801b0026171401b8b21089a15e44d683690f2a2f940aa40378b8a0fc432680c503d600dc03d86310c5a24a45b5403783d617143ba87710e5625840cc8b6a8027006c1f8853b0c0e043c01380010c9a19dc002810d002600e400c8213018a021c2e9876b0eea085c58f872b14fa2b4c5a780a7022e1efa00dc02d090a181c08780270036))) (q (q (ReplayFast.packedGroup 5 0x21bc3f78875011e0bb439087290e4e25c439b86e500f60dcc04383a9037205e40f480450d7100be0348027003200b4007800d0bea009401e8005079201d400e81cf061e1c844b88031008e19541b9802f010d011e02e807e807b00640238359007a07743858951028e1ddc49b40478032221c00e8043039e234c5f9814713da24dc08480c500fe1c84531402d801a003c00a8069001e011c016802703a2009449b817b110e2c840a5404780de0072012c68f001900563478016801b01a4007801900020f2402388471042243c2c08359009e00540ee814700fa19540628025001a01da00ac0190002211c023835903a201dc013807d018a00b426d8213002a021a013c147001f1a540408001108e003c013800481030744007407f951a01a203dc18b16c901e606381e9152d012e15c82da804f05f402588b88047009c011403d83ba0392001c03d000500860108002804b0094001401d803a000a039c15b000500e601c80028037006c001406f81fe000a02ac05500050196032800280d303ac00140638c3e000a02fc7db0005012610f80028087235c001402b8aae000a013c5950005004610080038022004c0e88002801f1a44005c69500ed000e00580770d2a000a005c691000700440a38003001601fc49b400b8006051c0674003821e000c008800f0016043400c8037004e005c1ac80c5008e00ac29f84248057043400c835903a2221a013c0430022043400c810f00060004005800f06b20124016400b806e00440878003005a004408780030426003c043805f004e00ac00c800b166200ca013c027010d01860a1801880bf003c328802709b600ac00c80cb00c616e4023402b80220432013c00f0022005c0138b4f0e521dcc05f85d2804f043400c4011804e1a3c013800f0022161416481e10486017c030802b003200dc00b81470106013c18d879f0e26094410c806911a6196417e8afd0faa03843b64069805600640878385000500ae02f802a80c3017c01380110592003c0f085bd00c200dc00b814706a60bc4041406180be0064015c14700be004401588ff00d100ae02f8011004e018401480688023009c347805f028e003c013802b007e017c2128037002e0044041402b804e1a3c015805f028d00ae0138019001e00ac49b8887042210943ca87a100dd00ae013800f00c200dc4e08073084a00ac43e4073801e043c001802706e601cc043406f801e2944013406b869a01a601b801680c3043c002800280bf1a54013c00100be009c030814700d1009e087802700be019e1c2807680c301ec0878027070a017e030801900be011c03e803700de051a02fc0610032) (ReplayFast.packedGroup 3 0x1cc02482e100c6003c0048007003e008401c400f809601a2006c06906a6088c043824507521cbc398808d0e721aec01d82850069000e0348005007e0194008817d00460154001802b00be014c180801a800b00dc007800d002a01a4016800d0afa17d400780190792009401e800500ea00a40138147008621f43f7887506e61954043840508ea0bbc33480410126016c18b807903ae0134354850305d6170402b402780d200b400c83c9001e00342fa8025007a01d40028027005e01ac2338c010ff6230400e8655039e0dcc0438041152d00be0348027001a0064016800f0bea009401e800500520f2403a802f10fa)) (q (ReplayFast.packedGroup 2 0x1434883850015000e01b8003000a0144034800900060014186800d04461a5400b806106a60b2401a80710e110036002803f0022007434a80098006019c00240038d1e00dc001400780da0012001c003000a0164019800706da0032003c1430009000e003868f0005001e3478691000a05f401f80110046) (ReplayFast.packedGroup 1 0x4c01b80010012005c002800b01060e140008003000e05ec590400b8012051a000c009000a00040a3813c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h43 h60 h63 h64 h92 h94 h100 h107 h108 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R Z1760 u100 100),Z2839⟩,⟨⟨Z334,Z3993,Z334,Z334⟩,(R Z1073 u69 69),(R u121 Z2100 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R u121 Z1270 121),(R u43 Z2389 43),Z3486⟩,⟨Z759,(R u94 Z1537 94),(R u36 Z2657 36),Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3931,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u101 Z1891 101),(R u57 Z2916 57)⟩,⟨⟨Z410,Z4015,Z410,Z410⟩,(R u7 Z1137 7),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u64 Z3284 64)⟩,⟨⟨Z552,Z4121,Z552,Z552⟩,(R (R Z1338 u92 92) u122 122),(R Z2485 u128 128),Z3563⟩,⟨Z790,Z1559,(R u37 Z2710 37),Z3784⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3953,(R u36 Z154 36),(R u36 Z154 36)⟩,Z969,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨Z454,Z4036,Z454,Z454⟩,Z1184,Z2329,Z3338⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R Z1390 u92 92),Z2562,Z3613⟩,⟨Z833,(R Z1601 u127 127),Z2769,Z3840⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3973,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1003,(R u36 Z2022 36),Z3105⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,Z1226,Z2358,Z3434⟩,⟨(R u94 Z684 94),(R Z1470 u30 30),(R Z2616 u59 59),Z3670⟩,⟨Z877,(R u37 (R u1 Z1678 1) 37),Z2794,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,(R u36 Z1819 36),Z2862⟩,⟨⟨(R u7 Z343 7),Z3999,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1092,Z2126,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u43 Z503 43),Z4091,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u121 Z1277 121),(R (R Z2433 u107 107) u127 127),Z3508⟩,⟨Z765,(R u94 Z1541 94),(R u36 Z2666 36),Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,(R u101 Z1899 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z428 65),Z4020,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1148 7),(R u124 (R u108 Z2261 108) 124),Z3322⟩,⟨⟨(R Z570 u44 44),Z4125,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1349,(R u57 Z2497 57),Z3569⟩,⟨Z800,(R u63 Z1566 63),Z2722,Z3791⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z973,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z458,Z4041,Z458,Z458⟩,Z1195,Z2336,Z3375⟩,⟨⟨Z626,Z4160,Z626,Z626⟩,Z1395,Z2566,Z3619⟩,⟨(R u65 Z849 65),Z1606,Z2773,Z3866⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3978,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1018 u92 92),(R u36 Z2030 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z483,Z4063,Z483,Z483⟩,Z1231,Z2369,Z3445⟩,⟨(R u7 Z713 7),(R u94 Z1477 94),Z2641,Z3696⟩,⟨Z881,(R u101 (R u65 Z1704 65) 101),Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z913,(R (R u36 Z1842 36) u44 44),Z2888⟩,⟨⟨(R u71 Z367 71),Z4003,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,(R Z2141 u44 44),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z522,Z4096,Z522,Z522⟩,(R Z1310 u30 30),(R u64 Z2438 64),Z3514⟩,⟨Z772,(R u94 Z1545 94),(R u124 Z2682 124),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z441,Z4025,Z441,Z441⟩,(R u71 Z1165 71),Z2276,Z3328⟩,⟨⟨(R u108 Z579 108),Z4134,(R u108 Z579 108),(R u108 Z579 108)⟩,(R Z1365 u59 59),(R u121 Z2516 121),Z3577⟩,⟨Z804,(R u63 Z1572 63),Z2757,Z3816⟩⟩,⟨⟨⟨Z162,Z3963,Z162,Z162⟩,Z993,(R u37 (R u7 Z1971 7) 37),(R u57 Z2954 57)⟩,⟨⟨Z467,Z4046,Z467,Z467⟩,Z1201,Z2342,Z3386⟩,⟨Z652,Z1400,Z2583,Z3654⟩,⟨Z865,(R Z1627 u30 30),Z2781,Z3875⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R Z2059 u100 100),(R u121 Z3137 121)⟩,⟨⟨Z487,Z4069,Z487,Z487⟩,(R u57 Z1245 57),Z2375,Z3456⟩,⟨(R u7 Z725 7),(R u94 Z1529 94),Z2645,Z3712⟩,⟨Z891,(R u36 Z1726 36),Z2807,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z917,(R u37 Z1879 37),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1119 94),(R u108 Z2154 108),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z544 u107 107),Z4115,(R Z544 u107 107),(R Z544 u107 107)⟩,(R Z1314 u30 30),(R Z2457 u44 44),Z3530⟩,⟨Z777,(R u94 Z1551 94),(R u124 Z2691 124),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z450,Z4030,Z450,Z450⟩,(R u71 Z1174 71),(R u37 Z2294 37),Z3334⟩,⟨⟨(R Z593 u92 92),Z4147,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1384,(R u121 Z2529 121),Z3591⟩,⟨(R u1 Z817 1),Z1584,Z2764,Z3833⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3967,(R Z189 u100 100),(R Z189 u100 100)⟩,Z997,(R u101 (R u71 Z1997 71) 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,Z1219,Z2347,Z3410⟩,⟨Z670,Z1408,(R Z2592 u122 122),Z3663⟩,⟨Z871,(R (R Z1657 u92 92) u128 128),Z2790,Z3880⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1038,(R u57 Z2074 57),(R Z3183 u30 30)⟩,⟨⟨Z491,Z4074,Z491,Z491⟩,(R u57 Z1253 57),Z2381,Z3469⟩,⟨(R u71 Z748 71),(R u94 Z1533 94),(R u36 Z2650 36),Z3718⟩,⟨Z899,Z1755,(R u63 Z2817 63),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1765,(R Z2856 u127 127)⟩,⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,(R Z2112 u107 107),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R u43 Z497 43),Z4086,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1271 121),(R u63 (R u43 Z2394 43) 63),Z3500⟩,⟨Z761,(R u94 Z1538 94),(R u36 Z2659 36),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3932,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u101 Z1892 101),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z415 65),Z4017,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3317⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1341,Z2488,Z3564⟩,⟨Z794,(R u63 Z1560 63),(R u37 Z2714 37),Z3786⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,Z970,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,Z1187,Z2330,Z3339⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R Z1391 u92 92),Z2563,Z3614⟩,⟨(R u65 Z840 65),(R Z1602 u127 127),Z2770,Z3841⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3974,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1006,(R u36 Z2023 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z480,Z4059,Z480,Z480⟩,Z1227,Z2359,Z3436⟩,⟨Z705,(R Z1472 u30 30),(R Z2618 u59 59),Z3674⟩,⟨Z878,(R u101 (R u65 Z1692 65) 101),Z2795,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,(R u36 Z1822 36),(R u64 Z2873 64)⟩,⟨⟨(R u71 Z362 71),Z4000,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1098 u30 30),(R Z2138 u44 44),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u43 Z506 43),Z4092,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1282,(R (R Z2434 u107 107) u127 127),Z3509⟩,⟨Z769,(R u94 Z1542 94),Z2674,Z3749⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,Z940,(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z430 65),Z4021,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1151,(R u124 (R u108 Z2265 108) 124),Z3324⟩,⟨⟨(R Z571 u44 44),Z4128,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1355,(R u57 Z2499 57),Z3570⟩,⟨Z801,(R u63 Z1568 63),(R u101 Z2729 101),Z3792⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3960,(R u36 Z159 36),(R u36 Z159 36)⟩,Z978,Z1957,(R u57 Z2951 57)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1196,Z2339,Z3382⟩,⟨⟨Z628,Z4163,Z628,Z628⟩,Z1396,Z2567,Z3620⟩,⟨(R u65 Z851 65),(R u64 Z1615 64),Z2776,Z3868⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3980,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u92 92),Z2035,(R u57 Z3123 57)⟩,⟨⟨Z484,Z4065,Z484,Z484⟩,Z1235,Z2371,Z3446⟩,⟨(R u7 Z716 7),Z1499,Z2642,Z3707⟩,⟨Z882,Z1712,Z2802,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,Z914,(R (R u36 Z1843 36) u44 44),Z2898⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1111 94),(R Z2143 u44 44),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,(R Z1311 u30 30),Z2439,Z3515⟩,⟨Z774,(R u94 Z1546 94),(R u124 Z2684 124),Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u37 Z1908 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3330⟩,⟨⟨(R u108 Z581 108),Z4135,(R u108 Z581 108),(R u108 Z581 108)⟩,(R Z1366 u59 59),(R u121 Z2519 121),Z3578⟩,⟨Z806,Z1580,Z2758,Z3823⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,Z994,(R u37 (R u7 Z1973 7) 37),(R u57 Z2955 57)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,Z1213,Z2344,Z3388⟩,⟨Z656,Z1402,(R Z2588 u122 122),Z3656⟩,⟨Z866,(R u94 Z1634 94),Z2783,Z3876⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3984,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1025,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R u57 Z1248 57),Z2377,Z3458⟩,⟨Z728,(R u94 Z1530 94),Z2646,Z3713⟩,⟨Z892,(R u36 Z1727 36),Z2810,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R u37 Z1880 37),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4011,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u94 Z1120 94),(R u108 Z2156 108),(R u64 Z3278 64)⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,(R u94 Z1319 94),(R u108 Z2466 108),Z3531⟩,⟨Z782,Z1553,(R Z2696 u100 100),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨Z451,Z4032,Z451,Z451⟩,(R u71 Z1175 71),Z2299,Z3335⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,Z1385,Z2541,Z3593⟩,⟨(R u1 Z823 1),Z1585,Z2765,Z3835⟩⟩,⟨⟨⟨Z261,Z3969,Z261,Z261⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z476,Z4054,Z476,Z476⟩,Z1221,Z2348,Z3412⟩,⟨(R Z673 u30 30),Z1411,(R Z2593 u122 122),Z3665⟩,⟨Z873,(R u37 (R u1 Z1666 1) 37),Z2791,Z3881⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3989,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1041,(R u57 (R u43 Z2076 43) 57),(R u94 Z3193 94)⟩,⟨⟨Z492,Z4075,Z492,Z492⟩,(R u57 Z1254 57),Z2382,Z3477⟩,⟨(R u71 Z749 71),(R u94 Z1534 94),Z2651,Z3719⟩,⟨Z901,Z1757,Z2819,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u43 (R u36 Z1773 36) 43),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z341 7),Z3995,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,Z2117,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R u121 Z1274 121),(R u43 Z2395 43),Z3501⟩,⟨Z762,(R u94 Z1539 94),Z2660,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 Z1895 101),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z421 65),Z4018,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3319⟩,⟨⟨(R Z568 u44 44),Z4123,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1343,(R u57 Z2490 57),Z3566⟩,⟨Z795,Z1564,(R u37 Z2716 37),Z3787⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3955,(R u36 Z156 36),(R u36 Z156 36)⟩,Z971,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z456,Z4039,Z456,Z456⟩,Z1193,Z2333,Z3341⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1392 u92 92),Z2564,Z3615⟩,⟨(R u65 Z845 65),(R Z1603 u127 127),Z2771,Z3854⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3975,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1012,(R u36 Z2028 36),(R u57 Z3112 57)⟩,⟨⟨Z481,Z4060,Z481,Z481⟩,Z1228,Z2361,Z3437⟩,⟨(R u7 Z707 7),Z1473,(R Z2619 u59 59),Z3689⟩,⟨Z879,(R u101 (R u65 Z1698 65) 101),Z2796,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z911,(R u36 Z1834 36),(R u64 Z2879 64)⟩,⟨⟨(R u71 Z364 71),Z4001,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1101 u30 30),(R Z2139 u44 44),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u43 Z509 43),Z4093,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1288,Z2435,Z3510⟩,⟨Z770,(R u94 Z1543 94),(R u124 Z2675 124),Z3756⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z436,Z4023,Z436,Z436⟩,(R u71 Z1161 71),(R u124 (R u108 Z2268 108) 124),Z3325⟩,⟨⟨(R Z572 u44 44),Z4129,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1363 u59 59),(R u57 Z2503 57),Z3572⟩,⟨Z802,(R u63 Z1569 63),Z2753,Z3803⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3961,(R u36 Z160 36),(R u36 Z160 36)⟩,Z991,Z1958,(R u57 Z2952 57)⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,Z1199,Z2340,Z3384⟩,⟨(R Z647 u69 69),Z1397,Z2571,Z3652⟩,⟨(R u65 Z853 65),(R u64 Z1616 64),Z2777,Z3873⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3981,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u92 92),Z2051,(R u57 Z3124 57)⟩,⟨⟨Z485,Z4066,Z485,Z485⟩,(R u57 Z1239 57),Z2372,Z3449⟩,⟨(R u7 Z722 7),(R u94 Z1527 94),Z2643,Z3708⟩,⟨Z883,(R u36 Z1723 36),Z2804,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z915,(R (R u36 Z1844 36) u44 44),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1113 94),(R u108 Z2144 108),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z541 u107 107),Z4100,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1312,(R u64 Z2451 64),Z3524⟩,⟨Z775,(R u94 Z1547 94),Z2686,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R u37 Z1909 37),(R u121 Z2935 121)⟩,⟨⟨Z444,Z4028,Z444,Z444⟩,(R u71 Z1171 71),(R u37 Z2281 37),Z3331⟩,⟨⟨(R u108 Z587 108),Z4136,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1378,(R u121 Z2523 121),Z3579⟩,⟨Z811,Z1581,Z2760,Z3828⟩⟩,⟨⟨⟨Z181,Z3965,Z181,Z181⟩,Z995,(R u37 (R u7 Z1974 7) 37),(R u57 Z2956 57)⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,Z1215,Z2345,Z3390⟩,⟨Z659,Z1405,(R Z2589 u122 122),Z3658⟩,⟨Z868,(R u94 Z1635 94),Z2784,Z3877⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3985,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u57 (R u43 Z2067 43) 57),(R u121 Z3149 121)⟩,⟨⟨Z489,Z4072,Z489,Z489⟩,(R u57 Z1250 57),Z2378,Z3463⟩,⟨(R u71 Z739 71),(R u94 Z1531 94),Z2647,Z3715⟩,⟨Z894,(R u36 Z1728 36),(R u63 Z2811 63),Z3902⟩⟩⟩,⟨⟨⟨⟨Z61,Z3929,Z61,Z61⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4012,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R u108 Z2158 108),(R u64 Z3279 64)⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,(R u94 Z1320 94),(R u108 Z2472 108),Z3534⟩,⟨Z785,Z1554,Z2700,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z1931,(R u121 Z2939 121)⟩,⟨⟨Z452,Z4034,Z452,Z452⟩,Z1182,(R u101 Z2316 101),Z3336⟩,⟨⟨Z602,Z4149,Z602,Z602⟩,(R Z1388 u92 92),Z2548,Z3594⟩,⟨(R u1 Z825 1),Z1590,Z2766,Z3837⟩⟩,⟨⟨⟨Z264,Z3970,Z264,Z264⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,Z1223,Z2349,Z3432⟩,⟨(R Z675 u30 30),Z1447,Z2594,Z3666⟩,⟨Z875,(R u37 (R u1 Z1672 1) 37),Z2792,Z3882⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3990,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u57 (R u43 Z2080 43) 57),(R u94 Z3194 94)⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,(R u121 Z1265 121),(R u43 Z2383 43),Z3479⟩,⟨Z754,(R u94 Z1535 94),(R u36 Z2653 36),Z3721⟩,⟨Z903,Z1758,(R u63 Z2824 63),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R (R Z1813 u100 100) u107 107),Z2859⟩,⟨⟨(R u7 Z342 7),Z3997,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1083,Z2124,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u43 Z500 43),Z4090,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1276 121),(R u63 (R u43 Z2401 43) 63),Z3505⟩,⟨Z764,(R u94 Z1540 94),(R u36 Z2663 36),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z424 65),Z4019,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3321⟩,⟨⟨(R Z569 u44 44),Z4124,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1346,(R u57 Z2493 57),Z3568⟩,⟨Z796,Z1565,(R u37 Z2719 37),Z3789⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3956,(R u36 Z157 36),(R u36 Z157 36)⟩,Z972,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z457,Z4040,Z457,Z457⟩,Z1194,Z2335,Z3357⟩,⟨⟨(R Z625 u5 5),Z4158,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1393,Z2565,Z3616⟩,⟨(R u65 Z847 65),(R Z1605 u127 127),Z2772,Z3861⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3976,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1017 u92 92),(R u36 Z2029 36),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z482,Z4061,Z482,Z482⟩,Z1229,Z2367,Z3439⟩,⟨(R u7 Z710 7),(R u94 Z1476 94),(R Z2620 u59 59),Z3690⟩,⟨Z880,(R u101 (R u65 Z1703 65) 101),Z2797,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z912,(R (R u36 Z1839 36) u44 44),Z2882⟩,⟨⟨(R u71 Z366 71),Z4002,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1102 u30 30),(R Z2140 u44 44),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u43 Z512 43),Z4095,(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1309 u30 30),Z2437,Z3512⟩,⟨Z771,(R u94 Z1544 94),(R u124 Z2678 124),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,Z1905,(R u57 Z2927 57)⟩,⟨⟨Z440,Z4024,Z440,Z440⟩,(R u71 Z1163 71),(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3327⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,(R Z1364 u59 59),Z2511,Z3574⟩,⟨Z803,(R u63 Z1571 63),Z2754,Z3805⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3962,(R u36 Z161 36),(R u36 Z161 36)⟩,Z992,(R u37 (R u7 Z1962 7) 37),(R u57 Z2953 57)⟩,⟨⟨Z462,Z4045,Z462,Z462⟩,Z1200,Z2341,Z3385⟩,⟨(R Z649 u69 69),Z1399,Z2580,Z3653⟩,⟨Z864,(R u64 Z1626 64),Z2780,Z3874⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3982,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1022 u92 92),Z2057,(R u121 Z3136 121)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,(R u57 Z1242 57),Z2374,Z3454⟩,⟨(R u7 Z723 7),(R u94 Z1528 94),Z2644,Z3710⟩,⟨Z884,(R u36 Z1724 36),Z2806,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z916,(R u37 Z1873 37),(R Z2907 u128 128)⟩,⟨⟨Z387,Z4008,Z387,Z387⟩,(R u94 Z1117 94),(R u108 Z2147 108),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R Z543 u107 107),Z4114,(R Z543 u107 107),(R Z543 u107 107)⟩,(R Z1313 u30 30),(R u64 Z2455 64),Z3528⟩,⟨Z776,(R u94 Z1550 94),(R u124 Z2688 124),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z446,Z4029,Z446,Z446⟩,(R u71 Z1172 71),(R u37 Z2285 37),Z3333⟩,⟨⟨(R u108 Z590 108),Z4138,(R u108 Z590 108),(R u108 Z590 108)⟩,Z1379,(R u121 Z2525 121),Z3589⟩,⟨(R u1 Z814 1),Z1582,Z2762,Z3830⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,Z996,(R u101 (R u71 Z1988 71) 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1217,Z2346,Z3408⟩,⟨Z667,Z1406,(R Z2591 u122 122),Z3660⟩,⟨Z869,(R u94 Z1646 94),Z2788,Z3879⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3986,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u57 Z2070 57),Z3158⟩,⟨⟨Z490,Z4073,Z490,Z490⟩,(R u57 Z1251 57),Z2380,Z3464⟩,⟨(R u71 Z745 71),(R u94 Z1532 94),Z2648,Z3716⟩,⟨Z897,Z1732,Z2813,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u101 Z1889 101),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z405 1),Z4013,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1135 7),(R Z2168 u122 122),(R u64 Z3280 64)⟩,⟨⟨Z549,Z4120,Z549,Z549⟩,(R u94 Z1331 94),(R u108 Z2479 108),Z3543⟩,⟨Z788,(R u63 Z1557 63),(R u37 Z2703 37),Z3783⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z966,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,Z1183,Z2325,Z3337⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R Z1389 u92 92),Z2560,Z3596⟩,⟨(R u1 Z827 1),Z1591,Z2768,Z3839⟩⟩,⟨⟨⟨Z267,Z3971,Z267,Z267⟩,Z1002,Z2011,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,Z1225,Z2353,Z3433⟩,⟨(R Z678 u30 30),(R Z1469 u30 30),(R Z2615 u59 59),Z3668⟩,⟨Z876,(R u37 (R u1 Z1677 1) 37),Z2793,Z3883⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3992,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R u94 Z3204 94)⟩,⟨⟨Z494,Z4084,Z494,Z494⟩,(R u121 Z1268 121),(R u63 (R u43 Z2388 43) 63),Z3483⟩,⟨Z758,(R u94 Z1536 94),Z2654,Z3722⟩,⟨Z904,(R Z1759 u100 100),Z2833,Z3907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
