import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 12986944728738332016672)) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (lf 3691372583) (lf 1044953874094915720) (lf 7315693645)) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 8043744303020015894674) (lf 13946306040904549089338)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730989123407757334) (lf 14832853203) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 4362592289) (lf 15369789603)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (lf 89464347826477860678565896) (lf 1053962173398220994) (lf 7449960495)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416605737) (lf 121510330671253) (lf 14093884494345342271550)) (node (node (lf 990879889489084564) (lf 105565599039546) (lf 990879889489084564) (lf 990879889489084564)) (lf 31339638497305) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 73735) (lf 3277149) (lf 73735) (lf 73735)) (lf 55528894275589) (lf 680003) (lf 130307766132901)) (node (node (lf 10805715081) (lf 12080021511) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 15906480269) (lf 1657385143260282928)) (node (node (lf 118207768879251) (lf 13087604776) (lf 118207768879251) (lf 118207768879251)) (lf 797232803100295312) (lf 999917878962176198) (lf 141304224555201)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 3959857181) (lf 9298167940976408625308) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 3424613) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 15369543813) (lf 7047258153)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 130303739125901) (lf 15101206733) (lf 1040503)) (node (node (lf 84628054252200188107210772) (lf 13892943916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 29140480991253) (lf 14564384921) (lf 3514795)) (node (node (lf 35736342700049) (lf 2064579) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956063) (lf 140202699579551) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 141302345375905)) (node (node (lf 253969) (lf 3539313) (lf 253969) (lf 253969)) (lf 100617059360931) (lf 745551) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 46734814781461) (lf 17181941980)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752183446) (lf 14698569883) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 4362477601) (lf 57731139264549)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 6241755205) (lf 8523735147)) (node (node (lf 30238247673875) (lf 116558702215196) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 990910679573102740) (lf 140754603065534)) (node (node (lf 1302559) (lf 13893058618) (lf 1302559) (lf 1302559)) (lf 4228341787) (lf 123709890928797) (lf 3408169))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (lf 99517145063587) (lf 1728707) (lf 1062975421309026468)) (node (node (lf 14027071633) (lf 12482723847) (lf 14027071633) (lf 14027071633)) (lf 129205167055019) (lf 647239) (lf 974947)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 999917328870719638) (lf 3187075)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (lf 4362444829) (lf 53332690034719) (lf 3424565))) (node (node (node (lf 11342520453) (lf 3359079) (lf 11342520453) (lf 11342520453)) (lf 8412526040113757855906) (lf 1630279) (lf 1908905)) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (lf 130303739076749) (lf 1728595) (lf 974903)) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482916) (lf 14564368537) (lf 3227913)) (node (node (lf 87045020344130017658339344) (lf 14228774996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216705583) (lf 9371950412022486253726) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 9445746397715736690848)) (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 26940786663461) (lf 1679555) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 16912678936) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 12544200349672429731860) (lf 69827243663455)) (node (node (lf 85837127537679366701088780) (lf 12214460470) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953558581) (lf 53332555816989) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (lf 55528357404707) (lf 141300197744801) (lf 57731139018789)) (node (node (lf 5435957257) (lf 10200743943) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 100344827939109294114897932) (lf 7449976913)) (node (node (lf 47832447000599) (lf 16912711708) (lf 47832447000599) (lf 47832447000599)) (lf 91880723694654925561987088) (lf 103367511432038939215151174) (lf 17249067261)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 12752216234) (lf 139103053717709) (lf 3522857))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 55531042021381) (lf 13208400242012188328006)) (node (node (lf 1543675923) (lf 1105987) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 1695943) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 139649252048936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 53332287348761) (lf 3260675)) (node (node (lf 35736342749209) (lf 14228676692) (lf 35736342749209) (lf 35736342749209)) (lf 1423172670111186972) (lf 69825364451415) (lf 3359031))) (node (node (node (lf 11342651529) (lf 3506535) (lf 11342651529) (lf 11342651529)) (lf 1368103) (lf 13356277897) (lf 16040960235)) (node (node (lf 46732801155093) (lf 17046757502) (lf 46732801155093) (lf 46732801155093)) (lf 1062944631225090188) (lf 6107619411) (lf 2097384)) (node (node (lf 972865490711134344) (lf 102266661453876) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148048020) (lf 15101272217) (lf 3211535)) (node (node (lf 123705863954589) (lf 15034081376) (lf 123705863954589) (lf 123705863954589)) (lf 96111964126363120197550110) (lf 53332690018385) (lf 3326271)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 139653278580836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582308) (lf 1925327) (lf 1135037413930401964)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719405) (lf 121510330785989) (lf 14093884496544902529118)) (node (node (lf 121506572230805) (lf 123157516910646) (lf 121506572230805) (lf 121506572230805)) (lf 35737953558553) (lf 12839366271999406604316) (lf 3178785))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 140750441808032) (lf 13134550210374361710628)) (node (node (lf 9731940489) (lf 11274616839) (lf 9731940489) (lf 9731940489)) (lf 58827831894059) (lf 14832738501) (lf 7315529777)) (node (node (lf 84023517438318590189256710) (lf 100066832859176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 119311441748119) (lf 17249067201)) (node (node (lf 10805829787) (lf 13087801408) (lf 10805829787) (lf 10805829787)) (lf 4362559541) (lf 9298167940976811344076) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 15369609413) (lf 1908841)) (node (node (lf 10403111059) (lf 1695879) (lf 10403111059) (lf 10403111059)) (lf 97318390292645) (lf 6510223437) (lf 679987)) (node (node (lf 31338296188951) (lf 105564659515436) (lf 31338296188951) (lf 31338296188951)) (lf 1482805) (lf 119311441764505) (lf 3350935)) (node (node (lf 35736342732825) (lf 15033983072) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 140202833862875) (lf 3506487))) (node (node (node (lf 9887797121270329483268) (lf 3457387) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239724216359) (lf 15638077577) (lf 15772442795)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 14295916691) (lf 17181769944)) (node (node (lf 50029859676187) (lf 12080242740) (lf 50029859676187) (lf 50029859676187)) (lf 93694038668630720082395158) (lf 6241869907) (lf 3326223)) (node (node (lf 106113677893785) (lf 2064591) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 53332287299617) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 125358553464916) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 12986944727638820388896)) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (lf 88858040197222780681601030) (lf 1044953874766020744) (lf 7315693613)) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (lf 91277957943850287122169894) (lf 1744981) (lf 141304224653533)) (node (node (lf 120409073885339) (lf 125356405981236) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730988573316399126) (lf 14832853147) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (lf 15235080355) (lf 35738356228145) (lf 15772442787)) (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 97318121824421) (lf 1679437) (lf 1040495)) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 990910679573217476) (lf 141304358887615)) (node (node (lf 990879889489084556) (lf 12482797626) (lf 990879889489084556) (lf 990879889489084556)) (lf 35737953443865) (lf 121510733455517) (lf 3309861))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (lf 88253503491431971867082756) (lf 811075) (lf 1062977070778040516)) (node (node (lf 11879456905) (lf 12080701492) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 8707854109071898083468) (lf 1657385142991847472)) (node (node (lf 100615985504407) (lf 11274936360) (lf 100615985504407) (lf 100615985504407)) (lf 864788446912544912) (lf 999917878962176150) (lf 17248821441)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (lf 3959791645) (lf 1826911) (lf 3244337))) (node (node (node (lf 9731907717) (lf 3457381) (lf 9731907717) (lf 9731907717)) (lf 125905692565637) (lf 117111747289221) (lf 1908965)) (node (node (lf 46730922074131) (lf 15033171975) (lf 46730922074131) (lf 46730922074131)) (lf 97318390243469) (lf 14027432081) (lf 8523800663)) (node (node (lf 84628054252196339615170568) (lf 116559775957036) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825639445) (lf 15101272277) (lf 3547567)) (node (node (lf 53328528744465) (lf 17046683715) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 125358687682646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866551) (lf 9445746397716005191888)) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 783718705347707014) (lf 876623) (lf 139104127639725)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 48933972254741) (lf 16980476124)) (node (node (lf 981886983952621714) (lf 105565330604086) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282282134) (lf 999920078253867162) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 29139809902627) (lf 35737953509409) (lf 59930162520101)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 792726454291169416) (lf 7315497029) (lf 69826438324271)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 4362477609) (lf 1761367) (lf 140754602934462)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 139103322218701) (lf 3424553))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (lf 125905424130211) (lf 1859779) (lf 1062977070777794724)) (node (node (lf 14027202705) (lf 12483354682) (lf 14027202705) (lf 14027202705)) (lf 129205167022243) (lf 778319) (lf 974931)) (node (node (lf 118209782210711) (lf 123156577386536) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 1777753) (lf 3195139)) (node (node (lf 14966841503) (lf 1695811) (lf 14966841503) (lf 14966841503)) (lf 3557138461) (lf 69825498701911) (lf 3473717))) (node (node (node (lf 92919001391241) (lf 3408231) (lf 92919001391241) (lf 92919001391241)) (lf 8412490009117514285188) (lf 12027664488512300269574) (lf 1925227)) (node (node (lf 46731190542357) (lf 2064391) (lf 46731190542357) (lf 46731190542357)) (lf 792728653582860428) (lf 5839167571) (lf 7986667575)) (node (node (lf 7969714099905612644488) (lf 16912842796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482900) (lf 14564368537) (lf 3195149)) (node (node (lf 87046201075363972919820304) (lf 14362001487) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216705567) (lf 1843297) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 16913268832) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 1859683)) (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 22542605918217) (lf 1794253) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 139648178307096) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 12544182333624451366932) (lf 69827243663423)) (node (node (lf 88521223397525) (lf 13893025846) (lf 88521223397525) (lf 88521223397525)) (lf 31339772813353) (lf 53332555767885) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 55528894275619) (lf 106115624206496) (lf 59930162274341)) (node (node (lf 3288604689) (lf 10201653272) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957384) (lf 14027432133) (lf 7449976881)) (node (node (lf 47832446984211) (lf 139648446742556) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 103367511432038939215151126) (lf 141304359002337)) (node (node (lf 6375596055) (lf 16912957498) (lf 6375596055) (lf 6375596055)) (lf 12752216218) (lf 121510330736797) (lf 3195179))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 99517413531813) (lf 11953868503918561476612) (lf 13208400242012188327974)) (node (node (lf 10134659219) (lf 1597575) (lf 10134659219) (lf 10134659219)) (lf 3020251173) (lf 1827023) (lf 1007667)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 53332287332377) (lf 3285391)) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 69825364418591) (lf 3408183))) (node (node (node (lf 6198790635083801870468) (lf 3539303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 25841275035683) (lf 15637995657) (lf 15906726115)) (node (node (lf 46731190509573) (lf 85772107743256) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693858444) (lf 5839151123) (lf 2097368)) (node (node (lf 972865490711117960) (lf 105565196386356) (lf 972865490711117960) (lf 972865490711117960)) (lf 1499191) (lf 1777817) (lf 3244303)) (node (node (lf 106113677910169) (lf 15301640271) (lf 106113677910169) (lf 106113677910169)) (lf 96114251527134608856825886) (lf 53332690018337) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3457357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 17047715966) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 876643)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 89464347790445215167578120) (lf 1794243) (lf 1957999)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622121) (lf 121510330785941) (lf 14093884496544902529086)) (node (node (lf 88521223348365) (lf 125356540198966) (lf 88521223348365) (lf 88521223348365)) (lf 31339772715033) (lf 12839352759550854397980) (lf 3359011))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 1597507) (lf 13134568224772871192612)) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (lf 10994520702001000833058) (lf 15906480325) (lf 7047094321)) (node (node (lf 84023517546408279781031942) (lf 102265856147496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 122610110881943) (lf 141304358772929)) (node (node (lf 10805829783) (lf 12885549120) (lf 10805829783) (lf 10805829783)) (lf 4362559533) (lf 8265136760400524181660) (lf 3391789))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229469349) (lf 13758931077) (lf 860261)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 97318390292621) (lf 5436448785) (lf 13651140118577370775602)) (node (node (lf 48930482233367) (lf 11543273516) (lf 48930482233367) (lf 48930482233367)) (lf 3825639475) (lf 15101272279) (lf 3416479)) (node (node (lf 53328528777241) (lf 15301640259) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 140202833862871) (lf 3522871))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 3154452519) (lf 1044953874766020804) (lf 1071986469458690218)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 7449485359) (lf 14698602707) (lf 8523833451)) (node (node (lf 10404368998033204142098) (lf 13893009460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730989123407855654) (lf 8255168603) (lf 3162391)) (node (node (lf 123705863938201) (lf 17046683727) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 12986944728738600517712) (lf 3473729))))) (node (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 16913170516) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 123710025212121)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 1044953874766004360) (lf 7315497005)) (node (node (lf 86321931657349) (lf 10201194520) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 51132995625029) (lf 140754468831452)) (node (node (lf 102815008776339) (lf 16912908340) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 14967070931) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (lf 15235113123) (lf 35738356162593) (lf 1053967672365564066)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 92919941079177) (lf 5436448837) (lf 909359)) (node (node (lf 1237015) (lf 10469629980) (lf 1237015) (lf 1237015)) (lf 4362477613) (lf 990910679573217428) (lf 141304358756543)) (node (node (lf 990878240020267148) (lf 13087752250) (lf 990878240020267148) (lf 990878240020267148)) (lf 1531963) (lf 139103053766813) (lf 3227943))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (lf 88255274378863047984037892) (lf 1614019) (lf 1062977070778040484)) (node (node (lf 14026940553) (lf 12214255623) (lf 14026940553) (lf 14026940553)) (lf 129205167038635) (lf 1695823) (lf 1657384043480219696)) (node (node (lf 118209782161559) (lf 13892911144) (lf 118209782161559) (lf 118209782161559)) (lf 864788446912512144) (lf 972895731106496662) (lf 1157564759124213952)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (lf 4362510381) (lf 53332690034775) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3506533) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 125908377182341) (lf 15638241449)) (node (node (lf 46732801122323) (lf 15033491552) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577765) (lf 15101206673) (lf 8523800631)) (node (node (lf 84628054252200188107210760) (lf 117659287601196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3557072917) (lf 15101272277) (lf 3178761)) (node (node (lf 53330676293657) (lf 17047249022) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 16913186902) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866543) (lf 8302034753247350751392)) (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (lf 819750800901554310) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 51132995510293) (lf 140754468831452)) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 1810525) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (lf 55528088969251) (lf 11806208975238511067168) (lf 55531981545509)) (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 5167947789) (lf 131407344681134)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (lf 3288670225) (lf 47834326425623) (lf 1153061708313116862)) (node (node (lf 4228128799) (lf 117660227125306) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 123709890863261) (lf 3457321))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 99517413499043) (lf 1613893) (lf 6644359207)) (node (node (lf 7674638256168252833928) (lf 12885426183) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 909391) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 125355600674856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 53332287348821) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 1695939) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1423172670513840156) (lf 53332690001951) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3424615) (lf 10268844169) (lf 10268844169)) (lf 8412526037914533249156) (lf 963883583311200390) (lf 7449960547)) (node (node (lf 29138736029701) (lf 2064519) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693907620) (lf 6107603027) (lf 17248887001)) (node (node (lf 972865490711134356) (lf 139649520484396) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148048020) (lf 1843417) (lf 3260685)) (node (node (lf 88521357631641) (lf 14362992726) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672815) (lf 53332690051153) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 139653010145376) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 827491)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339370061863) (lf 1925325) (lf 1135037413930598604)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 12544200348022960848916) (lf 69827243532351)) (node (node (lf 88521223397517) (lf 116560447045686) (lf 88521223397517) (lf 88521223397517)) (lf 31339772813337) (lf 53332555767837) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 140750441922736) (lf 13134568226422340206660)) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (lf 1044931881915941000) (lf 14832771277) (lf 7449944113)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 103367511405016791359471638) (lf 141304359002305)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 12550750362) (lf 139103053717661) (lf 3244331))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 22541129293829) (lf 22541129293829)) (lf 95119098552453) (lf 11953940561512599404548) (lf 13208400238713250562086)) (node (node (lf 10403094675) (lf 1695751) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 1958095) (lf 811091)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 14564384981) (lf 3293443)) (node (node (lf 53330676293663) (lf 14362894422) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3424567))) (node (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 14564237449) (lf 15906726059)) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 14430150867) (lf 1900760)) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (lf 31339772698647) (lf 1794139) (lf 3260687)) (node (node (lf 123705863954585) (lf 15302516836) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 53332689952801) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 4362592313) (lf 811043)) (node (node (lf 1695889) (lf 3195259) (lf 1695889) (lf 1695889)) (lf 89464347826474012186542088) (lf 1925315) (lf 909419)) (node (node (lf 7822230220957885309074) (lf 102265050841116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3288719401) (lf 117112149942421) (lf 14093884496544902398014)) (node (node (lf 121506840682645) (lf 16912924726) (lf 121506840682645) (lf 121506840682645)) (lf 35737953542185) (lf 139103322218715) (lf 3522851))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 565315) (lf 13134568226422339960868)) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 15906611405) (lf 1657385143260479568)) (node (node (lf 87421443301523) (lf 105564391079976) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 118211661586583) (lf 17249050849)) (node (node (lf 12819112095) (lf 13893107776) (lf 12819112095) (lf 12819112095)) (lf 4362559517) (lf 9298167940976811344028) (lf 3457327))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905424130181) (lf 15369674949) (lf 7047258153)) (node (node (lf 945840594210685075) (lf 14228185172) (lf 945840594210685075) (lf 945840594210685075)) (lf 130304007577771) (lf 6510223377) (lf 1859795)) (node (node (lf 48930482233353) (lf 13087637548) (lf 48930482233353) (lf 48930482233353)) (lf 31339638579221) (lf 1777879) (lf 3449251)) (node (node (lf 53328528777233) (lf 15302418532) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956087) (lf 140202833862815) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 3691323431) (lf 972891882010476680) (lf 1941613)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 14430134419) (lf 8523833435)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407855638) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 106113677893777) (lf 17047347326) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372719) (lf 12986944728738600517664) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773784) (lf 139652204838996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911309487) (lf 123709890961569)) (node (node (lf 918820095555379332) (lf 3506545) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059377319) (lf 647245) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 13892780056) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 51132995624981) (lf 17181941996)) (node (node (lf 120409073868947) (lf 139650057355316) (lf 120409073868947) (lf 120409073868947)) (lf 12752183462) (lf 14967070875) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 1017906985415508131) (lf 4362543153) (lf 1876069)) (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 128104447402149) (lf 6241787981) (lf 8523735087)) (node (node (lf 17044108140563) (lf 13892812828) (lf 17044108140563) (lf 17044108140563)) (lf 3288702993) (lf 972894631594852500) (lf 140754603065566)) (node (node (lf 990879889489035404) (lf 12482895930) (lf 990879889489035404) (lf 990879889489035404)) (lf 4228341803) (lf 139103322218709) (lf 3375401))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (lf 95119098552483) (lf 1630403) (lf 1044961022799544484)) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 663631) (lf 1007735)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 999917878962077846) (lf 3162371)) (node (node (lf 12819095703) (lf 16913006656) (lf 12819095703) (lf 12819095703)) (lf 4362510365) (lf 69825498701915) (lf 3391797))) (node (node (node (lf 10268778629) (lf 3539301) (lf 10268778629) (lf 10268778629)) (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 15638241449)) (node (node (lf 15944596496389) (lf 15301640199) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577741) (lf 1008921229322190992) (lf 974935)) (node (node (lf 84628054252200188107194376) (lf 123156845821996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 1777877) (lf 3211529)) (node (node (lf 53330676293649) (lf 14227767375) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705591) (lf 9371954918370892693662) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 9445746397716005191840)) (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 1384489) (lf 1695949) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 12544200349672429731908) (lf 2089087)) (node (node (lf 6241394717) (lf 13087719478) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 53332555817045) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (lf 29140078338083) (lf 141300197744817) (lf 59930430971973)) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 7315628109) (lf 139654017433774)) (node (node (lf 47830836387863) (lf 125354795368476) (lf 47830836387863) (lf 47830836387863)) (lf 4362477585) (lf 52232641372183) (lf 140203706269886)) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 139103322218653) (lf 3506473))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (lf 125905692565667) (lf 55531042086981) (lf 7986864167)) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 1712335) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 16912810024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 48934106603545) (lf 3252619)) (node (node (lf 1318945) (lf 14227767363) (lf 1318945) (lf 1318945)) (lf 1423169371576303644) (lf 69825498701855) (lf 3522869))) (node (node (node (lf 11342585993) (lf 3457383) (lf 11342585993) (lf 11342585993)) (lf 8412526040113757855876) (lf 15637995717) (lf 109412288176133265261609002)) (node (node (lf 46730922074117) (lf 17046683655) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693907596) (lf 5704933395) (lf 17181769944)) (node (node (lf 972861642219094152) (lf 100067638165556) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148048020) (lf 15101272217) (lf 3162383)) (node (node (lf 106113677910173) (lf 15033172047) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672799) (lf 53332690051105) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 16913301604) (lf 6644097059) (lf 6644097059)) (lf 9371810785588483047582) (lf 7181475939)) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (lf 57727112224777) (lf 1794255) (lf 1067481769849749676)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 12544200349672429617172) (lf 69826438225983)) (node (node (lf 121506840682651) (lf 117659958689846) (lf 121506840682651) (lf 121506840682651)) (lf 35737953558569) (lf 53332555702301) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 140750441922720) (lf 13134568226422340206628)) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 15906513101) (lf 7449747505)) (node (node (lf 84022336846697872777953286) (lf 98967321215016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 122610110882003) (lf 17249067233)) (node (node (lf 86441664369572614550798358) (lf 12885450816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466155389082) (lf 139103053652125) (lf 3260715))) (node (node (node (lf 22541666164741) (lf 3490145) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 14295867589) (lf 13208400242012188098598)) (node (node (lf 14161191059) (lf 1105999) (lf 14161191059) (lf 14161191059)) (lf 90673421184014633310388236) (lf 1712209) (lf 811059)) (node (node (lf 31337759301653) (lf 102266124582956) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 14564384981) (lf 3326211)) (node (node (lf 18143888220177) (lf 15033172035) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 3473719))) (node (node (node (lf 9887652997286160605188) (lf 3391851) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 2751782947) (lf 15637979273) (lf 16040943787)) (node (node (lf 46732801122309) (lf 94568200896536) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 14698586323) (lf 17181769944)) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (lf 34638307680279) (lf 6376104027) (lf 3293455)) (node (node (lf 88521223381137) (lf 2064463) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405487) (lf 53332555800657) (lf 3408193)))) (node (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (lf 15235063971) (lf 4362592305) (lf 15772459235)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 89464347826477860678582280) (lf 1925339) (lf 8523735147)) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362477615) (lf 121510599237781) (lf 14093884496544365527102)) (node (node (lf 720662262378037388) (lf 139650191573046) (lf 720662262378037388) (lf 720662262378037388)) (lf 35737953542169) (lf 123709890977949) (lf 3178789))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 581699) (lf 130307497681093)) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (lf 10994736881380318609451) (lf 14832738445) (lf 1657385143260479536)) (node (node (lf 100615582834835) (lf 11274838056) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 122609976533143) (lf 17249050817)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 3959857197) (lf 9298167940976811278492) (lf 3178801))) (node (node (node (lf 84122371432581) (lf 3391845) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499013) (lf 14295801989) (lf 860201)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 12396644407632502292496) (lf 1851602)) (node (node (lf 84626873552489231146975240) (lf 11543371820) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3557187621) (lf 14564384921) (lf 3482023)) (node (node (lf 53330676293661) (lf 2064451) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 122610245099679) (lf 3506491))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (lf 3691307043) (lf 1044949476048404616) (lf 7315742821)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 14698569875) (lf 8523833403)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 93696104703966975552176150) (lf 14967087323) (lf 3227927)) (node (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 12986944728738600452128) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28761c8839911f1 0x287e2c885c50bf9 0x165e26c85970c05 0xf6c29986d906f9) (w 0x194a510c1350b9a 0xdea511c2810d4a 0x9f41cb86530dae 0x127624e801a944b)) (q (w 0x6a513c21d059a 0x2a2514c24904b2 0xda20f8c1ff03e2 0x226c3df41ff84a6) (w 0x22843e347bf8ede 0x28ae0c183b48f8f 0x20523e4c75d0f91 0x1c246874d112e))) (q (q (w 0x2082517c44f145b 0x28ce3fb8a319142 0x218a51ac7630ffd 0x28e63e58a37910a) (w 0x1d36003874f0e99 0x2543a5889f0ee1 0x22643fc474f800e 0x28f610f86249477)) (q (w 0x28fe005801504d5 0x6c14580d30715 0x290e45287d09483 0x22944344a458fea) (w 0x194c524c85d148f 0x185411b827d0c6e 0x13fc36f4a4b8dd2 0x293e2b586f2949b)))) (q (q (q (w 0xdaa413c761104d 0x28cc2884a5181be 0x294e110828c9467 0x1d6604a87590ef1) (w 0x1f41794779901e 0x194c36b837e94ab 0x4541b74a578dd2 0x1dbc44d876494b3)) (q (w 0x1b6a52dc09500ba 0x814054488b9116 0x297e41387cc94bb 0x1502530c8a10f09) (w 0x1d8c3e74a6389ea 0x299645287f48f9f 0x20ba533c4f70dbd 0x29ae4548a699132))) (q (q (w 0x22643ea4a6d8a66 0x1c2a537c8a90fab 0x1d8c4574a718b6a 0x29d62e585fc94e7) (w 0x53253bc6a30d7d 0x22a253cc1c101b2 0x10b253dc86d1132 0x22944514a7d8746)) (q (w 0x17f2540c85d14ff 0x1912541c59503be 0x1d8c3ed4a858cca 0x21b644c886c8fb7) (w 0x1c72543ca7b0ca5 0x228a3ffc7ff14e6 0x40c1b548a394ca 0x29ce53f887c94cb))))) (q (q (q (q (w 0x1512544c6bf0e32 0x22844284a8b89ea 0x215e42c8856951b 0x16d43844a8f8ffa) (w 0x2a4e2d485249523 0xe1c1c581c7029d 0x1dc444f8812952b 0x1e0a54bc095091a)) (q (w 0x5843e8c7d1114a 0x2a6e452887c9533 0xdfa54eca430f4d 0x213a54fc1251532) (w 0x2a8e38c8aa194fe 0x1dee401889b0ef5 0x5ba552c5730df1 0x1cfc4c24aa7821e))) (q (q (w 0x2a9a555c9731553 0x21ec3db4aa78ae6 0x2ab633186f88f6f 0x232e4d288cb0035) (w 0x2a2430c89910c1 0x1be24d2c8dd13d2 0x1cf437c4aaf8e7e 0x6a558c56d0df3)) (q (w 0x227c3d949d193a2 0x2ace33186f48f67 0xdaa55ac68f0e0d 0x2a344104ab781f6) (w 0x1eea55cc603151b 0x227c3c747bb9142 0x2aee2b98ab28f1f 0x1bd255ec4eb0a25)))) (q (q (q (w 0x1d744294abf8ae6 0x120425984668ebb 0x19a437a4ac18906 0xda2562c5731587) (w 0x228442f4ac78492 0x2a2565c87f1593 0x1d8c3ca4acd866e 0x2b3e2b98aae8f2b)) (q (w 0x2b4626784d10905 0x2a2569c75f0f95 0x2b5e1838ad5837a 0x2b6614383fd0719) (w 0x218e43188851049 0x18e256dc3f90151 0x120251cc3671472 0x6c56ec445088e))) (q (q (w 0x2b86200872895bf 0x139a571c6f9138d 0x2b96241848108ae 0x191a573c7cf06cd) (w 0x1cfc3784ae988ba 0x23fc576c91115d7 0x159c37a4aef8cd2 0x2422579c66915e3)) (q (w 0x18241044af595e2 0x2b965728ac08c13 0x1204241845909cd 0x15c437c4af795a2) (w 0x165455c851695f3 0x1bd42a5856d121a 0x104c1c44ab99212 0x1e4e450879295f7)))))) (q (q (q (q (q (w 0x24d457ec24d06d1 0x2c06347864495ff 0x2bfa581c73f0de5 0x1d6c43f86c50d06) (w 0x185400d863910be 0x198c0b7894d01f6 0x22ec4a086590ae6 0x2c1618680a895ff)) (q (w 0x242a583c3c512d5 0x152c2ae851309d6 0x2c2e39886ee9613 0xe22586ca5f0a25) (w 0x2a6c4344b0f87ea 0xacc10d82b490d3 0x100c20280a89537 0x2bb63348aec9623))) (q (q (w 0x2c4e1e283b912ad 0x19a458ac56d0de9 0xda407f8a28962f 0x4240b54a2986d6) (w 0x2b8c4e14b198ad2 0x2c6e3348aa495c7 0x2a258ec40b0711 0x6f45824b1f8666)) (q (w 0x1c72582c3b3076a 0xfdc56d4b218b96 0x2c8e35186c295b7 0x1492592c2c70761) (w 0x2c9e08485b509ea 0xed2594c3d30765 0x103c0544b2b8586 0xeec4d94b2d881a)))) (q (q (q (w 0x2cc63988708965f 0x180c2e5858d1226 0x242c3ad88510c02 0x2c242ae890d1042) (w 0x19a437a854b0ada 0x2c1417081a29667 0x1a4c2508183076a 0x24242da870b0d16)) (q (w 0x244447e88f71666 0xf1c47983b9078a 0x241c459890311f2 0x2ae451488f29667) (w 0x22cc48186690a06 0x28a63348b3315ea 0x123255cc4070761 0x8c51448139026))) (q (q (w 0x2c405680ab003e 0x2baa514c053158a 0x1cd43834af58cd2 0x2cd635186bc9667) (w 0xaca59bc45d0c85 0x28a45774b398622 0x1c2a514c053158a 0x6743628aef8cfa)) (q (w 0x1d6c43f83c7122a 0x253430a863910be 0x5c437a86590cc6 0x24f23adc57302de) (w 0x1d6e2b9875b1606 0x1d6c49b8aff0de9 0x14400e894f0ae6 0x2c405780210046))))) (q (q (q (q (w 0x14c51488f5024a 0xb0455c405380aa 0x5f420483b280ab 0x217e02a80a90eb7) (w 0x28a637283e706f9 0x208a304c1bb0c11 0x1b4c38e48239132 0x1b1c38f4ab98d9a)) (q (w 0x1b84329471f8e42 0x13ac29947218c2a 0x7142c385e495ff 0x2bc056842c9677) (w 0x81c04c820c967b 0x1a8c32f8a24840f 0x1b12106c6e507ba 0x1d2a512c32f09ba))) (q (q (w 0x185431b4b3f913e 0x1a8c2e5871e9683 0x1d24408848c9687 0x204444d88028e93) (w 0xc24054481188aa 0x4342934b45818e 0x2d2627b8522968f 0x2d2e0df80c70151)) (q (w 0x1fbe3ba887b0fdd 0x3545a6c5830311 0x9a4006826e969f 0x9be1fa83b284d3) (w 0xa62415c8a51055 0xdea5a8c65d04fa 0xe2a5a9c6e904fa 0x7d452e4b55828a)))) (q (q (q (w 0x297616282f083eb 0x1e2a5abca3b0f0d 0x2141794b5990b2 0x12343a9881696b7) (w 0x205e14283868ea7 0x2d7622d80310985 0x144a5afc6930e19 0x8a41b34b6181e2)) (q (w 0x2d960a2838896c7 0x1bca5b3c73f0e19 0x198c3224b698ae2 0x2db62b68aac96d7) (w 0xe1a5b7c5610de5 0x19943784b7187a6 0x2dd639e8b6896e7 0x1bca5bbc5730de5))) (q (q (w 0x1b542894b798aba 0x1a0c31b4b7b8c72 0x5825bfc61516fb 0xa825c0c55303ca) (w 0x19645a04b8380a2 0x2e1e2f78160970b 0x20825c4cac90f51 0x22143c4482194c2)) (q (w 0x2e2e0b38a618f5a 0xe2a40ac8150919 0x28ec3d54b8d8292 0x2e3e39e8a149477) (w 0x1e2c14f87610f5d 0x1e2e54786028ec3 0xda2547c3d30711 0x22643d54b9184b6))))))) (q (q (q (q (q (q (w 0xe2c069836a8f57 0x2e5633186429727 0x144435c86d50c6d 0x76c07585950c06) (w 0xe2c1888388972f 0x290600a80d31482 0x1eb25ccc73d0de5 0x15b4379475f8ebe)) (q (w 0x2e7604282f09737 0xdaa5cfc11506d5 0x18543284ba1821e 0x2e962b385229747) (w 0x27223b8c7710129 0x15943794ba7873e 0x1d8e3b1878c9753 0x1bca3c3c8990f0d))) (q (q (w 0x180a3c6c5650e86 0x1efc04a4bab83b6 0xcd405447bf8662 0x5f41d74bad867a) (w 0xdf25d8c3f9175f 0x2a525d9c1310dd6 0x9c414f4bb5850a 0x2ee62ad86f2976f)) (q (w 0x14423d6cad30f59 0xe2a569c3670db2 0xd1c1b34bbb84e2 0x1d3a5dfc23b177b) (w 0x14425e0c12d0252 0x18745164bc38da2 0x1a74516461d8c36 0x19a40388480978b)))) (q (q (q (w 0x214c3014bc78ae6 0xe241888ad49793 0x16d42924ad58716 0x2f361a3837e9797) (w 0x19745a88b890c6d 0x19841504bcf8c2a 0x1d143794bd18476 0x2f562b3811a97a7)) (q (w 0x1e9a40cc8190919 0x1bac4cf4bd7948e 0x1ba44cf4bd9941e 0x151c27d85e497b7) (w 0x1d744174bdd8a8a 0x76c299875d8bfa 0x1c4242482f8262 0x1da25efc5730cd2))) (q (q (w 0x1c41594769912e 0x3c407a81e897c3 0x2f9617b837a97c7 0x1a402c8971009) (w 0x69a3a3c89b0e8e 0xbaa5f3c07d03ee 0x19125f4c2470586 0x19dc1664beb84ba)) (q (w 0x2fbe2e1854297db 0x124c2de4bf1824a 0x13ac29a45bd8b82 0x170636585108a6b) (w 0x2a25f9c14502e1 0x2b32208c4110826 0x8d44a64413867e 0x113423d4bf5847e))))) (q (q (q (q (w 0xffc1fe80a897ef 0x2fde2348bf697f3 0x150a5fdc4eb0a21 0x142431c4bfd8282) (w 0x95417845098daa 0x1eb414c4bff8106 0x111423347ad86ce 0x300603e819e88cf)) (q (w 0x26bc4da85cb1359 0x30162c183b29807 0x25a2603c34716a5 0x12d42734c098476) (w 0x1dd643d87749817 0xfcc3f7c7ef0129 0x303e028816a981b 0x1232608c7491005))) (q (q (w 0x26420c448d9022 0x95c32548118136 0x1dbc44d87989827 0x2a5a0f4c09503d2) (w 0x243a60ac5d30ba2 0xec260bc8f50476 0x1b7433d4c19858a 0x307633887269837)) (q (w 0xe16025804d0709 0x2e0c0b94c1f8152 0x151a5c1c0df06ca 0x15fc3954c21828a) (w 0x30960a583889847 0x222a613c2c30761 0x1b5c1b3488b914a 0x31c56b4c298c6e)))) (q (q (q (w 0x1d2e3a5800695af 0x30ae06a8037023d 0xcb43f7c7ef07e1 0xc7438c86bf036a) (w 0x1df2616c71b0d7e 0x25259fc007167e 0x4c429947758eea 0x176c3074c2f89d6)) (q (w 0x1854329473b8e76 0x29e2619c6a31863 0x134c59d4a798096 0x2d3e0cc8b4e9677) (w 0x11b25f6c30f17d9 0x134c2f3446d888e 0x178e26985e28bcf 0x18922f4c4d30bd1))) (q (q (w 0x112c51e46258896 0x1abe26a86ae947b 0x1792280c4490a01 0x13414645e589a6) (w 0x1ab626a86ac851b 0x294a145c04d0515 0x12c0a64a538616 0x5460258150829b)) (q (w 0x139a0a7c04b029d 0x12403944e7899e 0x2d2e2698b4a80e7 0x1cba5a2c4d51689) (w 0x133c6054c358816 0x4e602181389817 0x137a09dc0430275 0x11c23544df898e)))))) (q (q (q (q (q (w 0x16e020805a88d7 0x114a02ec04100b9 0x132c2ea4453887a 0x175e26585d68bab) (w 0x4da22ac43d08a9 0x11414141378086 0x28a61a78a288507 0x2972304c0c90c11)) (q (w 0x1ba45114a5d8d16 0x30be2a78c2e9447 0x292a52dc04114b5 0x2b745604a4b8cba) (w 0x1876221861c9583 0x2c22510c6eb1441 0x10c5e04b098ae6 0x290600b8a409783))) (q (q (w 0x2e0a56ecadd15c9 0x154c5cb4ae586c6 0x1d5e3ab80069707 0x1a3a8c751000d) (w 0x1dcc04a40078eaa 0x1dbe3b780948eab 0x6da04ac7770129 0x1e6c10c41b78f2e)) (q (w 0x8663ce82188ee7 0x12c2181c7bd0605 0x20ec2be44b19036 0x1e5e41b857c8eef) (w 0x19ba2bec8390af9 0x21e4337479b90ee 0x19be43a866e8f3b 0x1b6a3dec88d0db5)))) (q (q (q (w 0x225436d481b911e 0x20e644986da906f 0x1c0236dc8910db5 0x22943b94701913a) (w 0x1e5e45287968ee7 0x21ba337c8a50cdd 0x2214441483b910a 0xc0e442830290df)) (q (w 0x1e72258c8850961 0x2164419479d910a 0x6de42c81b69067 0x1f723bbc8590eed) (w 0x22843cd47dd9142 0x1ef645087bc8f37 0x1ec240dc8991035 0x200410c47b19002))) (q (q (w 0x200644d88088433 0x1dba404c89b1089 0x227c3b5476f9136 0x1f8644f87e08ed7) (w 0x204a3a5c89f0e95 0x227c3804813913e 0x203644b880c8e03 0x1e823bfc8970efd)) (q (w 0x225c3d247a1912e 0x1db643d876c8f4b 0x1a3a8c87b0ea1 0x213404a4007909a) (w 0x1fa63f987e8812b 0x1d5a3f8c7f30fe1 0x112c00d47578fe6 0x1116222801a8897))))) (q (q (q (q (w 0x6a248c4910035 0x10ec00d44498892 0x111e223801a8877 0x6a24dc49b0035) (w 0x257400d47f3939a 0x21364a0801a908b 0x6a42cc9e50035 0x248c00d487593ba)) (q (w 0x21e64ea801a90ef 0x6a43dc9770035 0x263c00d48839372 0x2236481801a910b) (w 0x6a447c9e10035 0x5c250401b93b2 0x3e00784a0802f 0x128200cc0190941))) (q (q (w 0x10fc23544a191a6 0x23643f9446b8992 0x11b6268846c8fe7 0x10ea448c04d14a5) (w 0x13c223443b91a2 0x128646c84a0888f 0x2132422c8bf1089 0x23c442c484d9176)) (q (w 0x21d6474887490b3 0x21e243bc8b710ed 0x23744e8487991c2 0x21ee461887a9127) (w 0x2212441c8cf1105 0x22cc4464885918e 0x223e476888e911b 0x30ba00dc8e50035)))) (q (q (q (w 0x4452048958dd6 0x226657b8adc912f 0xb0c16280171105 0x26f4162800f137a) (w 0x227600b88929137 0x27a416182c5001e 0x22860c3849a913f 0xdf2452c34706f5)) (q (w 0x8ec49748b7868e 0x160c1da48bf922a 0x23665d780a891a7 0x61406e48dd95b6) (w 0x237209ec4f9027a 0x3320c2c335067a 0x102c1d848dd80c2 0x5f420483ae9207))) (q (q (w 0x228645083b29247 0x25061a5834d0e99 0x1f4a4aec61f0dbd 0x139406649778f8e) (w 0x26e660c8016931f 0x119401d869505e5 0x274619c8432939b 0x275619d8333183d)) (q (w 0x275c4f788e30e9d 0x2776508823313b3 0x5424f0c07d05d5 0x1d3a4f2c1c101b2) (w 0xdea520c943127e 0x2641a04a538dca 0x1066183841915bb 0x255a5cbc73f0e11)))))))) (q (q (q (q (q (q (q (w 0x24725d7c3bd0792 0x2ebe5d789170776 0x307e1cb839911e9 0x2f22617c23716fd) (w 0x8dc5e74bc98f0e 0x30e63418a4a986f 0x2f0261dca4316a5 0x135c2424c3d84ea)) (q (w 0x30fe28b8603089a 0x310639f873d1385 0x31044e387431425 0x2e5c4d94c438de6) (w 0x2e5c4984c459342 0x311e62283c3123e 0x227261ec2791879 0x30f4529489d8032))) (q (q (w 0x31264eb89ef142a 0x10f461e85c106f5 0x16543018517098e 0x58402b80591892) (w 0x21da2e0c0eb02ce 0x1fd2624c019002e 0xcac61dc42d1876 0x1c2439e892d03ca)) (q (w 0xd3c1ea83bd1262 0x291c1064c4b983e 0x313621687f51486 0x26d4627c3dd0656) (w 0x26cc0ec87090e62 0x312e60f8c4b123a 0x312c47e83bd11e5 0x31462ae8c029897)))) (q (q (q (w 0x10b2629c55d1419 0x315e0f28c558656 0x2d4a62cc3bb12ce 0x254a62dc3d5069e) (w 0x8a41b44c5d8776 0x5c00c884498bf 0x1fd45218c5a98c3 0xf54384873d18b2)) (q (w 0xeec47b4c63983e 0x7946264c6398c6 0x1cf439889af136a 0x26d2626c3210e12) (w 0x23f462683dd1662 0x313660f8c6312ae 0x1c6a631c4d9152d 0x1b9437f8c658d46))) (q (q (w 0x315c50a4c6787aa 0x1f543fa88a918ce 0x1cf462d83d51486 0x3fc1b54c578e62) (w 0x260457e801b18b7 0x307c62b870898cf 0x2bf462d888c98af 0x20c08881a698d3)) (q (w 0x315c47c8c6918d7 0x26d40f28c4e98af 0x1c2439e8731135e 0x312c62b8c4f91fa) (w 0x223a625cc1f189a 0x31ac1b580ff15fa 0x31341de8930989b 0x315e2b68a12989b))))) (q (q (q (q (w 0x25aa634c55d0ddd 0x26cc4c28c4d0776 0xee46274c4b9896 0xee44d94c4d983e) (w 0x23fa625cc4b189a 0x29bc38d4c4d972e 0x1b9413c86a706f6 0xf443f08770989f)) (q (w 0x31ae2c9860287a3 0x2d4c3ea88a918c9 0x2724636c6e50dfe 0xe6c1a7873f0e62) (w 0x5c007888298df 0x2de44e04c718032 0x31be637870898e7 0x6400b800f10f5))) (q (q (w 0x1cfc39889c898eb 0xf9c63cc70918ef 0x13bc2884c6f98de 0x31f61df895898f7) (w 0x1702630c00f18c1 0x154c2f5839b03b6 0x1cee2ad873a8b83 0x313263fc0570539)) (q (w 0x2f02626cc4b18de 0xe6c0b3816100b2 0x173c26e8a9698df 0x171c454871b0d3e) (w 0x165c2fe86030faa 0x1e0c40f884f0b82 0xe6c62785530dca 0x59a2e0c59503b6)))) (q (q (q (w 0x2a5a640c05903c6 0xeaa641c5c70b9e 0x1ee43c882bd02f6 0xd9a15ec0950eea) (w 0x3134622479192ee 0x173c1e84c459896 0x17044548c810e3a 0x1f6452187d516b2)) (q (w 0x1bfc62785530dca 0xf461a7839b07ce 0x27dc4ef88eb16a6 0x286c1f3834f0736) (w 0x271c3a18a130e72 0x32162ae86f4989b 0x1a1426c86c50cb2 0x172c34f8a0d1906))) (q (q (w 0x22a4640871d0e36 0x1f643ea886f16b2 0x27dc4ef88eb0fae 0x1b946268b530646) (w 0x313c3a18a130aa6 0x1ce450d83e70dfe 0x29444e3834f0736 0x17bc63d46859556)) (q (w 0x171c34f8c6f057a 0x1c6c11582390b9e 0x22a41b38c810e3a 0x1f745188b590b82) (w 0x1f6452187d50f8e 0x313c2a986e50fa6 0xd3c1cd83e70dfe 0xe6c5a942bd81e2)))))) (q (q (q (q (q (w 0x31361f3834f0b83 0x23ac62683bf0579 0xaf650d89f713be 0x1ce43a18a130d0a) (w 0x314c3794685938e 0x277c47583d11766 0x1c3c1a7839b13ee 0x106421b43d187ce)) (q (w 0xdcc1e882d10872 0x284c4d9870f138e 0x87c36f43d19736 0x62c2c483690833) (w 0x68c08880ff111e 0x2f44b58c47034e 0x10dc5888405067a 0x286c47689f90872))) (q (q (w 0x271c4c28a5107a2 0x22bc3ed8b5287a3 0x15b430785c30e3a 0x1bfc372834f0736) (w 0xaf4509460f87ce 0x2ab215ec70f0c1e 0x2e1c288460f8aba 0x13ac0988b87912a)) (q (w 0x8ec50b860f141a 0x28c45ac883306ce 0xe6c3e987d90f8e 0x1704623c55301e2) (w 0x9f430a86548b83 0x313e33086e9189b 0x11ac2ae8aad142e 0x2d646408755101a)))) (q (q (q (w 0xd9c3e287cd148e 0x3c41cd89f711d6 0x285a637c52b0aa6 0x31be637823b0c1e) (w 0x20ac5ac8827170d 0x13ac2a987c50f9a 0x9f41bf4b878262 0x28343758131190f)) (q (w 0x17041f283e318de 0x28141a7839b188e 0x1e621f1c9b31222 0x6bc0f585d51012) (w 0x58444a857700b2 0x2d64419851102c6 0xe6c3e987d91462 0x321c09884eb0a9e))) (q (q (w 0x283437581310782 0x286c1f18a130e76 0x1a141e880f1057a 0x24444d9839b069e) (w 0x312c6228a05138e 0xaf63708c6483d7 0x204a1e8c6e31641 0x225c44643e38d3e)) (q (w 0xda4126836b04be 0x198c487868311ee 0x21bc35f855d0dea 0x1a8c32f82bd1156) (w 0x1cc447f832b1226 0x86c1b443e58e7e 0xe2c2e0c3110516 0x20cc57f81250712))))) (q (q (q (q (w 0x172c38e85d5915a 0xf9448586e30a9a 0x243448986ff07ae 0x1cfc39e873111fe) (w 0x23e438488fb11fa 0x1cfc1dc88fe87cb 0x163c2c988188d0b 0x202633186f08e77)) (q (w 0x23f41f286850e11 0x1a1653f82bc87cb 0x31162168b218fea 0x267c0f286ff07ae) (w 0xcac398873d1332 0x9841b44c478746 0x31be23086429897 0x24b4633811106d5))) (q (q (w 0x10b41de81e51302 0x31661d1873d18b2 0x1bfc1eb871b1146 0x1cc44c386e10d46) (w 0x198c64248a38656 0x321e37f82bc98cf 0x2854644ca511701 0x9c41c58125190e)) (q (w 0x29fc3c387ab0532 0x1cf462c87f50ff2 0x228c1d1832b0e62 0x2b245778b849917) (w 0x286413882990f52 0x322c1e983d7070e 0x19641d1832b0e62 0x54006811a970b)))) (q (q (q (w 0x1bd462f8b84991b 0x228e451855d18ce 0x1b8c2e587ff18b1 0x261c4bf86ff07ae) (w 0x1ffe398873d1302 0x32225c2cb931529 0x2e4e14c87af16b2 0x322a62cc6ff07a1)) (q (w 0x197c5c94c898cbe 0xe1c50a812504e2 0x32241e983d70712 0x1ffc1d187310e7a) (w 0xc441454b938656 0x322e1c4838b1913 0x228c3ff8c5f1725 0x1ffe1f2832b188e))) (q (q (w 0x154c07585950a21 0x2e4e07f88829147 0x99444181491915 0x215c4434c4784a2) (w 0x52c2f28540991f 0x2b2457786368297 0x220a648c615114e 0xe241c381490436)) (q (w 0xdc6488c8707a6 0x1cfc1b4836b0452 0x2b2c35f4c9198ee 0x325634186371927) (w 0x32444e24c97846e 0x324639f865f18ce 0x27042e585d50e31 0x1bfc37086a31922))))))) (q (q (q (q (q (q (w 0x310463b8aab0aa6 0x7ac1f287ff1316 0x2df44ab45d58e7e 0x232c3c28afd1592) (w 0x1ffe09281491702 0xc445bec21b0515 0x1ffc648c3890716 0xdac11480df006e)) (q (w 0x319c4d8861506d2 0x1cf44d783a30cbe 0x2eba3ffc73f1342 0x98413288cb01fe) (w 0x26841b4836b04a2 0x20ac3c14c998e7e 0x154c5c085331937 0x28ec14c4c9d89d6))) (q (q (w 0xe2c1e98271085a 0x37c64e81250712 0xe8c1b4836b0452 0x28c44514a3b83ca) (w 0xcac3308a3a993f 0x328642b85fc9477 0x1b8c51d8c991361 0x26d43ff89ad1806)) (q (w 0x26244d08971135e 0x1cfc0f583e50baa 0x22122eac7310e7a 0x264c00c800f002e) (w 0x7940ec892c8fff 0x3266069814e9477 0x328e1c3838b038e 0x18da652c6710d59)))) (q (q (q (w 0x25ec63a4ca7846e 0x1bfc1eb83d098eb 0x32ae34086c49953 0x32b6346868718e9) (w 0x32be11b88630c6d 0x18da2eac5d50e11 0x32ce30a8cb18cba 0x2f4265ac68f0e15)) (q (w 0x2c8a5c5c3a11716 0x1134591c48509ae 0x209c51b886f16f6 0xe841b387cd0f96) (w 0x14411d855d0cc2 0xcac0f285531716 0xf843aa4cb781e2 0x173c09d4cb987be))) (q (q (w 0x29fc3c3871d1702 0x32e421687f50ff2 0xd344a087510f02 0x32dc36686d30696) (w 0xe845c5805700b2 0x268c464832b01e2 0x14ac2a981e5134e 0x32de65a89b08ea3)) (q (w 0x1f2a3a8cb130ea2 0xd9c3288cbb9076 0x32f6406894108d6 0x32fe15e86d306cd) (w 0x1fd43fb8a7f0f8e 0x1b8465e8cb9085a 0x15c02c86150d46 0x198c4d8823b1716))))) (q (q (q (q (w 0xe8429587510cb2 0x268c464832b01e2 0x1d462a981e5134e 0x25043a682770f59) (w 0x1fd453f871e9983 0x1d5421686a71987 0x15c02c8cc11972 0xe8411d86611716)) (q (w 0x4bc65b81e50656 0x26b43718c9d0256 0x154c58987511806 0x268c4d389af136a) (w 0x3c41d083b91192 0x31f23a8c7310e7a 0x32de39f8c7d996a 0x2a5a591c55d1645))) (q (q (w 0xfa41f586170b1e 0x1b8c62c888b0a22 0x113c59189c109d6 0x2f445bd8051089a) (w 0x1d7c51b886f1902 0x1f2c53f8b59104e 0x19841b387c50f9a 0xe8465b89c50476)) (q (w 0x26ec4db88cd01e2 0x1bfc62085530e7e 0x320a591c34918ee 0x32de31b87190cfe) (w 0x185435186e104f6 0x28dc6408b7b089e 0x1f2c53f8b59104e 0xd9c3d687c50f9a)))) (q (q (q (w 0x196433189c50476 0x233407883a11646 0x154c39f89bb136e 0xd2463b86ff1882) (w 0x1a8c3708cbc9647 0x18643a74cc18c2a 0x14cc44583eb0256 0x13ac37185cb18b2)) (q (w 0x2dec2288c851382 0x20ac53f8827146e 0xd9c3e287cd0f96 0x32d44e2823b0cc2) (w 0x26dc46680f10742 0x1bfc62085531376 0xcb418e834918ee 0x1cfc591832312b2))) (q (q (w 0x52e0a58544998b 0x185435186e1196d 0x209c51b8b7b089e 0x1f143e687cb14fe) (w 0x198c4e2823b06ce 0xc741968cc50cb2 0x154c37f83491646 0x23344db89bb1342)) (q (w 0xe843a88c4118ee 0x1d46384873f01e2 0x2c8e021804102c5 0x3122604c2351811) (w 0x26f46384c49801e 0x32de092838e98e3 0x2dfe4aa8b7f1335 0x2eb21f2c75107c9)))))) (q (q (q (q (q (w 0xffe21c843707fe 0x2d823a8c1d302c1 0x1f3c41383670db2 0x331631c886710ca) (w 0xf960f583e50ba9 0x1fd42eaca7f190d 0x7941eb832b085a 0x26fc5008a070746)) (q (w 0x331e39f873d0e62 0x1c22608cc1108a5 0x331e4d58909198e 0x331a44ec00f1139) (w 0x1a1c38543e587ca 0x33261e9842c998f 0xd12665ca730d7d 0x2a22666c0a30132))) (q (q (w 0x1c72544c65f0d46 0x19fc35f4ccf87d6 0x17d438f4cd18d3e 0x163c2884cd38d86) (w 0x185c31b4cd589da 0x1adc38f4cd78cfe 0x135c3004cd98c02 0x1a8c370871899b7)) (q (w 0x1f2c51b8b4099bb 0x2d0611d866106ce 0xfa42c9866d152d 0x144441b871907d6) (w 0x13ac3718c590b96 0x2832336ccd50dfe 0x33863368cdf98ce 0x29fc5ac88271902)))) (q (q (q (w 0x23ac3e287cd0f9e 0x3c41d089f713be 0x47a671c5530692 0x68c06a817f001e) (w 0x5fe1738bad034e 0x354672c00d023d 0x69c0d182cf859e 0xff45fc807d05d6)) (q (w 0x1a44344817f0866 0xf044b582291262 0x285c67183bf06ce 0x23b44fc867d1682) (w 0x26141a480f10742 0x2814488899d1366 0x205402b8cc082ff 0x320466a866d17a2))) (q (q (w 0x29fc5ac88270ebe 0x1f143e687cb0f9e 0x2d041b386810cfe 0x277c475823b0cc2) (w 0xd2407883a113ee 0x2d063a18a130aa6 0x1ef266fc5cb19bd 0x1914506861309d6)) (q (w 0x339e453866318ce 0x1b846738cdf0e31 0x338c1b382290d46 0xe840bf8b41142e) (w 0xd244888a0501e2 0x284c4d986ff130a 0x330440a417f8e86 0x2dec66b844f08a2))))) (q (q (q (q (w 0x209c51b866d19aa 0x1f343e587cf14fe 0x8ec33083670f8a 0xe844fb89df11d6) (w 0x284c2a9834901e2 0x29fc4138ce08cdb 0x23ac3e287cd0f9e 0xd2407889f713be)) (q (w 0x1a241674b418aa6 0xbcc17581a70346 0x24c41fe8bf900fa 0xd9c1e082290866) (w 0x25ac3368a171682 0x5fc18b8323065a 0x23b44fc87431426 0x281407883a1133a))) (q (q (w 0x26cc4c283491222 0xb3e1dc89c682ff 0x5fe4c289b302fe 0x5fc50d8739059d) (w 0x25aa0bfc9851366 0x23b44fc83bf07fe 0x26cc4c2817f059e 0x494547417f933a)) (q (w 0x20ac53f8aff190e 0x223a336c5cb0dc6 0x9941288b4181fe 0x25aa660c36906d6) (w 0x223c31b824d0d06 0xdac45380371592 0xf4c0a48c8706d2 0x337e30a83870716)))) (q (q (q (w 0x1a0426e83e91905 0x18dc3618c870e32 0x2b2443e88ab19ae 0x194c4358a471076) (w 0x1b8430a8cdf04e2 0x27dc4ef88eb0d46 0x337e3a18a130dfe 0xdac10d80371681)) (q (w 0x228c4988ce186d2 0x2e14275866d103e 0x154c4768cdf141a 0x317c48887431426) (w 0x213c2fe4cdf8cc2 0x319c50685cb0cda 0x330449881db0b2a 0x284c2a98cdf142e))) (q (q (w 0x2d02660c9110e86 0x24c45a0c25f049a 0xef41b4836b12d6 0x338e4e38cdf8776) (w 0x215c5c14cc19982 0x229c4568a311592 0x198407f8931190e 0x9341e98a17111e)) (q (w 0x284c114826104be 0x1d0c1b4836b0866 0xc8c195896b138e 0x2e0e4888cc1062e) (w 0x2e0c50d873919c5 0xd541ab8a2c9707 0x335c3de844f08a2 0x2174453851319aa))))))))) (q (q (q (q (q (q (q (q (w 0x172c3368719103e 0x1a8c370861509d6 0x277c475855d141a 0x1bfc2a5865913ee) (w 0x1b0a336cc5f18ae 0x198c50b4c57991e 0x1bcc378866d191f 0x540a7466d94a2)) (q (w 0x2e2414d4cc18516 0x286c20084368537 0x338c5028b830cda 0xf944ce89b302fe) (w 0xf5c643417f83d6 0x6400b884c83d7 0x3fc42643e5801e 0x2e0e34088148cdb))) (q (q (w 0xdc07f8afd1099 0xda41b58935122a 0x338e1dd83bd1713 0x97c3364ce7926e) (w 0xdc2336c36906d6 0x33ae0888ce984be 0x19b649a8afd0cd9 0x339a676c81b1151)) (q (w 0x1c2439f893d0772 0x25141f24ce79276 0x5fc673894e87cb 0x18f4227881282ff) (w 0x1a9c38d4ce799ae 0x33c637f83e919df 0x1b1435f84d907c5 0x1bfc2e78cce87c7)))) (q (q (q (w 0x13342658718999f 0x144c254845499e7 0x200c3a584ef0a22 0x4ea67ac76f0ee2) (w 0x2cfe27584ef167e 0x13b42c785c70f2d 0x33de2e5813a8f2f 0x33e627685770a21)) (q (w 0x33ee0e881b302c1 0x33f64b68cb51431 0x33fe220843d0a25 0x1662680c3d30579) (w 0x144a681c7531082 0x17ea254c5110952 0xa82682c4d90b26 0x1802683c0570052))) (q (q (w 0x1f9a684c4c70996 0x18cc35f47e7800e 0xc7417f83010532 0x112422586de9a17) (w 0x129c25285169a1b 0x131c26686c29a1f 0x10c02081649a23 0x34562c785fc9a27)) (q (w 0x1d343b886a11029 0x44444646a18e96 0x12a46814d1781fe 0x1dc2681ccf90a22) (w 0xf8e36283e309ba 0x346602c81e102cd 0x346e07f81111195 0x34761f783ed0ee1))))) (q (q (q (q (w 0x347e191832b12b1 0xe22690c3d30e51 0x75c0b34d23824a 0x4945dd41d780b2) (w 0x22764f4889c9a4b 0x223a693c5c30e39 0x27e400c800f002e 0x13bc07185129a53)) (q (w 0x19fc31988190eae 0x1a044094d2b8d02 0xa7a673ccd719ce 0xf2696c2a10422) (w 0x8f41504d2f8106 0x18842254d3180ae 0xdec61e837c9a67 0x34d634e8650987b))) (q (q (w 0x2a5a69bc21b070d 0x239e4f989db11ce 0x276e5918cff152d 0x34e626384cd0d79) (w 0x143a683cd0708a9 0x6a69dc441087a 0x34f649680ff0222 0x2eb269fc4010711)) (q (w 0x1c6a6a0c433184a 0x8f45bd4d4387ce 0x2dee5648a3108a2 0x203454b85d308d5) (w 0x18643a64d45902a 0x13bc3de4d47902a 0x18643de435786ae 0x3fc4494d4986aa)))) (q (q (q (w 0x15c0b14d4b8222 0x6ac0d985fc9a9b 0x10e419e8b108357 0x13bc28941b3886e) (w 0xd3c1f38c6c9a9f 0x35465fc843698db 0xdac01b824d1725 0x1ce43784d5386d2)) (q (w 0x31645378bb29aab 0x2fea537c3e7069e 0xe8c4c54d578a9e 0x3fc1b74d598736) (w 0x357639b8b6c9ab7 0x221255ec54f1579 0x21126afc91b0222 0x9446b0c91718b6))) (q (q (w 0x17ea6b1c26104ca 0x29cc3614aa39546 0x359e3a18b6c9acb 0x2c526b4c8330fb1) (w 0x172c38c4d6b8cc6 0x9346a54d6d8dc6 0x346a6b7c36b06d2 0x35c61b4836b049a)) (q (w 0x214a68dcd1b06d5 0x34841bd4d738f0e 0x1ba413e86530d36 0x29cc35e4d218736) (w 0x154c3ae889494e7 0x35d636e85268ebb 0x1d2a6bbc45d0c8e 0x2f3a6bcc35106a6)))))) (q (q (q (q (q (w 0x35ee11b83230d06 0x35f6097812b0e9d 0x35fe27884f31459 0x59a6c0c6d30e35) (w 0x1f5a073c05701ce 0x355c6294d839076 0x361e334894e9b0b 0x4c46294d898736)) (q (w 0x20a43b181db02c2 0x28c46c24c538aa6 0x83c6be4d8b90a2 0xc44329828b0d4a) (w 0x4941c4838b04e2 0x291c3b1816101ce 0x3614373881f1052 0x157450b8a0d0c2a))) (q (q (w 0x23ac30184dd0cc6 0x154c32c89f713be 0x1654334894f1b16 0x244406f8a1303b6) (w 0x173413d8a969b1b 0x13742fe8a1f0ca6 0x18dc301844f0d62 0x28dc429863919ae)) (q (w 0x207c4128823148e 0x18546c28c5f0dce 0x198c2ae8a17141a 0x277c47583a1130a) (w 0x154c075865913ee 0x20526c7c59503b6 0xd9c66b8941143e 0xdb250fc4d90476)))) (q (q (q (w 0x49450f89851922 0x1d8c51b816101ce 0x361441488250f9e 0x198c2ae8a17141a) (w 0x363c6c68d8b0c06 0x277c4758669129e 0x3ac32c815313ee 0x284c2ca81db0aa6)) (q (w 0x3ac6298d84943f 0x26746c3839b0b2a 0x11aa50fca13143e 0x4c409687798ef2) (w 0x288c32a816103ae 0x207c4148a470ec6 0x21c2629c27d0dd2 0x11a42e186551942))) (q (q (w 0x1ba430a85450a86 0x1b645068a9f04fa 0x314c4518d5709d2 0x253c30a86e904fa) (w 0x19644fb88eb0cd2 0x165450f8d890aa6 0x323c0758a1303b6 0x5845f885fc953f)) (q (w 0x1bca650cb5910ae 0x9dc5e24d85943e 0x339a5e2c6550ca2 0x11ac405874b045a) (w 0x1854228844f178a 0x1a0433f8a2c978b 0x18e431a823d045a 0x32844388865178a))))) (q (q (q (q (w 0x13b427784eb141a 0x277c47584e90d96 0x362630a855313ee 0x18d414986b10ca5) (w 0x19526c5c6150c72 0x113423e84691776 0x135c02886151b16 0x81c58e817e9b17)) (q (w 0x362c3708a1b0e72 0x6342de81531b0a 0x207c523828f0a06 0x180c0b38825146e) (w 0x20a43b18161024a 0x3624451882310a6 0x76c2a9859501d6 0x2a7c4ce8663142e))) (q (q (w 0x361c32c8a13143e 0x194c14a86c2840f 0x213c42a8a4710de 0x2f1254fc6590c06) (w 0x228c66a8d5709de 0x291c5188ac90a2e 0x154c075884f10a2 0x9ec3bc4bc58b2a)) (q (w 0x8626c2c6530ca2 0xaf43ab827b05fa 0x1b4427788191906 0x22a44518cd70db2) (w 0x21b45188ac916f6 0x172c6c2887310d6 0x2f142fe85c70b9e 0x1b8454f84d909ba)))) (q (q (q (w 0x1ce462f8a1b0d46 0xe8c4c289c70de6 0x1854334894f0742 0x19644fb89df11d6) (w 0x16540ed855301d6 0x323c1038a1f1426 0x86611d8cc4840f 0x287e235880d1029)) (q (w 0x81a54fc27116e1 0x2c341b34b7b9736 0x86436b86d5161b 0x267210cc3a10476) (w 0x834329842d153e 0x1e1c5218a470ff2 0x1b84351832b0f06 0x323e41d87fa978b))) (q (q (w 0x9c4662c42d0ca6 0x36261c4838b07a6 0x3312647cc8f0859 0x3316370827d07ba) (w 0x46a6c5c44d08f9 0x36361b4836b006e 0x5842a78a0d0292 0x54c5e28d89024a)) (q (w 0x1b840758503031a 0x18543518cc5133a 0x2f161d181d90656 0x2f146c7c3c71309) (w 0x271c50d8663142e 0x19645bd87430e6e 0xf741be4207840e 0x81c6c3437d868e))))))) (q (q (q (q (q (q (w 0x2dee6b98600840f 0x22525e2c2210599 0x361e5d98d699ad2 0x223a6c8c1810765) (w 0x2c326c9cd91184e 0xd9a586c0210046 0xa45b04d958482 0x1e143e38a3106ce)) (q (w 0x2c360768b0d02ce 0x11aa5e2c30b1789 0xc4c3944d979016 0x155c53143138622) (w 0x354e6a9895894c7 0x337e66f83b91309 0x4826ccc86f0ff5 0x4860b8816f03ee))) (q (q (w 0x149a6cdc25b06e1 0x159c2934d9d88ba 0x93c131849c9b3f 0x368e39886f29b43) (w 0x14a26d2c5670de5 0x29840b24da78ace 0x32241c44a618542 0x36a639887289913)) (q (w 0x1bc26d5c6631361 0x1a8c6624dad8e62 0x2e92662c65f0656 0x76c0b04ba588ba) (w 0x36c65118bc09b5f 0x1a8c1bf8d830ca5 0x5826d9c65f04fa 0x1afa64dc5331936)))) (q (q (q (w 0xdc3254db59b32 0x1cf45cd4db788ca 0x36ee44587c49b73 0x2ea210cc0f10431) (w 0x218c2874dbd8e7a 0x30da6dfc63510c7 0xc543564dc18642 0x37162b286f69b87)) (q (w 0x2efa6e3c73d149d 0x23f26e4c0f1170e 0x58a6e5c9ab0ad6 0xf326e6c37f0fa2) (w 0x1acc31b47e78fce 0x374639f8b789b9f 0x37c078836b12e1 0x7f419f84389ba7))) (q (q (w 0x7bc56684349bab 0x2b366ea8d5117f2 0x47608e800b0245 0x25c2091c6691275) (w 0x18dc114823b06d2 0x375e3688d6c9aa3 0x1ab26ecc69b0e4d 0x15cc5814ddb8806)) (q (w 0x225e44b811a9bbb 0x35446efc67d0e0d 0x16346ab8825146e 0x26b432c8dd30e12) (w 0x377430a89ab11fa 0x26c4575873f1ba2 0x37862c687089ba7 0x198c6e94de39aae))))) (q (q (q (q (w 0x374e575812315d6 0x2c0a434c8690ca1 0x374e6e98de58ace 0x23f253ec1e514f9) (w 0x2b246a84de796ee 0x1fda6f5c87f1bd3 0x1ca41e98a7d1bd2 0x1afc34d86a3136a)) (q (w 0x198c4d886151bd6 0x26841958db9135e 0x377c3788de71ba6 0x37a62ae8ca09bcf) (w 0x1bc26f6ca310a21 0x379e6f38def8cb2 0x1afa6f8c5a10e11 0x1d5c4034df38d06))) (q (q (w 0x291445b480788aa 0x21a43614df5885a 0x37e633486f09bef 0xf426f3cde71276) (w 0x32ca6fdc5330da2 0x1b5431d4cb38476 0x2ecc36c85328c77 0x2d0a6fec1310aa2)) (q (w 0x1b8c1ee827d150e 0x17e43614a878d46 0x28d44378dff885a 0x1a8c5a188af1156) (w 0x194c13883869c03 0x1b8c702c83b1c07 0x318a703c6a30c2a 0x117c5a34c6389ba)))) (q (q (q (w 0x21f45238e02968f 0x1bec37e8c630d86 0xf7c70388ab1ada 0x262470083d307c2) (w 0x1854351832b150e 0x198c33489b11276 0x268c4d389ad0dc6 0x19644da89af1192)) (q (w 0x380622f8522950f 0x380e36786c71c05 0x5144d5855311f9 0x381e2a5854714c6) (w 0x194433186151361 0x1c62704c65908d2 0x382470385c31c06 0x1b8432c8a4714fe))) (q (q (w 0x26bc1e983dd1312 0x22a438c4e03936a 0x318c6c286fd10da 0xcac3618cd109ba) (w 0x19a44d8893b0c2a 0x269c70385c30cc6 0x14ac32c88c91346 0x1bf438c4e0b8dc2)) (q (w 0x33442f88c631c1b 0x22a430a832b1bee 0x19a443689b11276 0x382c2348e090cc6) (w 0x268c4d38e0310fa 0xf7c1f086591192 0x26bc1ee89890dc2 0x380e4da86a3136a)))))) (q (q (q (q (q (w 0xcac21685f91bed 0x26c449d8a350c2a 0x3824331866910e6 0x37fa705c65908d2) (w 0x24ec51a886f0656 0x1c7c33488af1156 0x1b847058e070b86 0x14926ffc6590d46)) (q (w 0x37fc4d74e078b42 0x1bd45438e03136a 0x26846f387310a96 0x5ba543cdb91ba6) (w 0x37fe0868527005e 0x17e4523887d0d85 0xcac13e8cc50ca6 0x19a44d8893b0c2a))) (q (q (w 0x1a8c37286590cc6 0x152c37a8a871312 0x379c39889b5135e 0x2a1e6dc8dd31342) (w 0x1f6c41d820d1275 0x26c445788ab0cca 0xf743678615057a 0x14418b82aa9c07)) (q (w 0x383e36982bc9c17 0x21b43ed88a916a6 0x24ec13e865310e6 0x19643518e030cd2) (w 0x26841ee86e50dea 0x379c39889b51ba6 0x38463408a969c07 0xf3a709c10706d5)))) (q (q (q (w 0x362a70ac7710fc2 0x8ec5e8863900a2 0x1b8430a89711c12 0x135c34189571ae2) (w 0x247435186c30d7e 0x20ec437842d03be 0x22ac51a87b11592 0xcac32c88af114e)) (q (w 0x17d46478d849ae3 0x10b2647c32b09ba 0x291c51a8d8503ce 0x323c361887d1112) (w 0x23244d386e10c2a 0x173c2e5832b0cb2 0x323e4da89af0e3e 0x323a6c5c6fd152d))) (q (q (w 0x26d44d78d710d46 0x379c3988db90dea 0x1bd46d58dd31342 0x1c7c37d8c82991f) (w 0x148a6b8c6a3057a 0x323c0914dab89ea 0x109436141238dea 0x22ac42b886f0c02)) (q (w 0x315c3004425915a 0x315e26e81e7065e 0x1bec37e8e111aa1 0x109443f87191592) (w 0x23244d189a70d86 0x1cc44da83df07c2 0x26846f38c570656 0x10966dc89af1ba6))))) (q (q (q (q (w 0x1bf438c8e051155 0x19fc5444c578dc2 0x109462b8c630df6 0x26bc46489a3134e) (w 0x380c4c48659150e 0x48c1ef83e107a6 0x1a8c33189b10c2a 0x24ec19589b50dc2)) (q (w 0x1cc46dc86f50cd2 0x10966e989a11bce 0x21f46fb8cd118c5 0x36144068a4708d6) (w 0x18541ef83e11972 0x315e19586e10d46 0x37ac406867f1705 0x13746fb86c308d6))) (q (q (w 0x10942e585c718ae 0x185435186e10656 0x198c33489b11276 0x269c37a86590246) (w 0x26d44d788c91346 0x374c4d08de70e62 0xc7c21641239b72 0x1cc4628442587be)) (q (w 0x2e0e6f381231b72 0x9c412b87211361 0x592390c2b3056a 0x1442b988fd1a46) (w 0x262449d89570e42 0xf7418b832b064a 0x291c38f86c307a6 0x21bc3b1884f14fe)))) (q (q (q (w 0x1c86300885b10aa 0x1c82298c4eb0a61 0x1bec6c547218d46 0x2d0c6b683df18a3) (w 0x29fc57f812f0d46 0x23244d189a71056 0x15cc47e84d909ba 0x26b437185671356)) (q (w 0x1bec54b4c578aba 0x1a8c5a18d6d07c2 0x186c5dd8652991f 0x2624092812f152e) (w 0x20cc41d889515fe 0x1a8c64788ad1156 0x1b8c46489a3134e 0x213c21285fd0b1e))) (q (q (w 0x26b44d58c570fea 0x15cc2ae856711fa 0x1c8639084dd09b2 0x1c7a5ddca8d0a1d) (w 0xf7c353831f1aca 0x7942b988fc9aa3 0x26d44d78b830e42 0x36e46e989a10e62)) (q (w 0x379c09186ed150e 0x10b46cc86c08e43 0x109463186009707 0x20d44158a35109e) (w 0x318c3fa84249acb 0x23244d189a718ae 0x37ae5478b429b17 0x362c300884f14fe)))))))) (q (q (q (q (q (q (q (w 0x2bfc44a81251312 0x23244d189a71aca 0xe22464c6e303ca 0x4944c486bb1992) (w 0x215c57f88950c02 0x22bc4568a351066 0x1a8c46486fb1ada 0x300c4d581e50dc6)) (q (w 0x15742b388fd135a 0x1cc44da89af0ae6 0x36e46e989a11bce 0x23263908123150e) (w 0x23f44d581e51a29 0x315c42785730ace 0xe244c449a38b8e 0xf4409283d307ba))) (q (q (w 0x1bf44158a7f0a66 0x13c627886e30b8e 0x17ec0f2858f1b95 0x113432149a78c02) (w 0x13c42ae89ac9993 0x171c4d189a7109e 0x268439889b5135e 0x48c5438db91ba6)) (q (w 0x1ad421644f19bce 0x216c53f8a350e3e 0x1fd421646b5909e 0x1ad430086bb18ae) (w 0x23241f085cf03aa 0x2a1c091872109e2 0x374c4d08db9135e 0x48e6f38731136a)))) (q (q (q (w 0x97c57e8ab71195 0x157423644f186d2 0x494536871e8e43 0x23261c3838b07a6) (w 0x228c465ca8d0bf9 0xa1468d891d0b2a 0x24ec4c489711192 0xe8c1cc839f09d6)) (q (w 0x26b460189ab03ca 0x15cc2ae856711fa 0x374c4d08db9135e 0x26d437086a30246) (w 0x1bd42a58de70e62 0x13c464b89569347 0xe7430a88fd12e2 0x24ec4d8832b0746))) (q (q (w 0x374c4d086690cc6 0x1cc44da86a30246 0x48e4d186591bce 0x151c5ee81cb1849) (w 0x20cc4548dfa89e3 0x17ea4d1c7d90faa 0x2a5c1f18c63095e 0x79c353869f0dfa)) (q (w 0x10b438f83d103aa 0x1fe442988811152 0x26b62da8aee934f 0x29a442788a919b1) (w 0x1bec38d4a6d9056 0x1942543c6b718c6 0x1b0a546c2bd0d9e 0x34c0a64c038bea))))) (q (q (q (q (w 0x315e2a285410392 0x10d254cca99116d 0x1ce43794c97975a 0x35961cd8dc89a37) (w 0x30ca091c1231365 0x1a8c5d14c338cb6 0x4da5d1c65b0dc2 0x29ec32b40d181a2)) (q (w 0x37262ae8ac29b17 0x18da6e5cded10a1 0x1a7c54b4dd38cb6 0xd343a54de78d4e) (w 0x198411d82989bdb 0x380e26b847a9bf7 0x325a702cbc902cd 0x325e0fe81ef17f2))) (q (q (w 0x2a5a704c1bb0711 0x293a708c5cd0b8a 0x1cdc5b44e178e72 0x386e08485289c33) (w 0x332e15e86a31995 0x387607180ef0e95 0x18d270fc7370ded 0x2a4a710c8a71592)) (q (w 0x15fc2f24e23822a 0x2a2c62b81c90a4a 0x389627a855714c6 0x2a8638e8aa10bf9) (w 0x387a713cd790ee1 0x71c3954e1f8ada 0x15042a384fd029a 0x11a42a245db8bb6)))) (q (q (q (w 0xdfc32a8e29824a 0x532715ca43148e 0xa4c0b1414d8392 0x9e413a874e8527) (w 0x1b14437878884eb 0x38b60f1832d02ca 0x1bca717c7430ded 0x1cdc6fc4e318e6e)) (q (w 0x1d0c10084389c67 0x10dc5a5872a9c6b 0xcfc19b87391622 0x19a42b68e2e9697) (w 0x13d42ab85249c6f 0x38ee33482b49c73 0x296a71ec7391bf1 0x1d8c0b14e3f8046))) (q (q (w 0x9f436b86529c83 0x2b43004e4396a6 0x376c3934e458162 0x2d126edc57f1846) (w 0x100421b84351c12 0x7f40f780a8968b 0x391e119874c9c13 0x392617d82f70ca5)) (q (w 0x392e0b981bb02dd 0x114a726c14302e1 0x12ac229c7471006 0xe360a1838c8957) (w 0x17f26a3c6171a8d 0x144a727c5910b8e 0x39463198d2b09da 0x394e28986d50c69)))))) (q (q (q (q (q (w 0x8ec1a680e106cd 0xa4e149837e81c3 0x5c00784a11a19 0x5c00781189cab) (w 0x13fc06a858a9caf 0x396e00c8e549cb3 0x46a72ec25106d1 0x5438485a10b4a)) (q (w 0xc441134e5f801a 0x349c2c54e61861a 0x17ea693c4e90da2 0x249c6244bbb9776) (w 0x31261e389c6924f 0x398e07a80e91211 0xac615680c30561 0x251c4a5854d1291))) (q (q (w 0xe741c9898a9ccb 0x24f41c889389ccf 0xe8447f4e699cce 0xe7c47a4e6b873a) (w 0x5c2735ce6b127a 0x1caa736c16d0056 0x15a42944e6f8bb2 0x7040a745698212)) (q (w 0x318c35b866e9ce3 0x39ce03782b48cdf 0x1c415a4e758cd2 0x152c5614e778cd2) (w 0x39ee19289549cf3 0x265273eca1d12dd 0x51c1c44e7f95e6 0x25cc1ca88fe9d03)))) (q (q (q (w 0x24342a6890a9d07 0x153c5044e859212 0x15444ff4e878aa6 0x3a167428e871402) (w 0x26fc47f854f1381 0x38be2a58e851c5e 0x3a2630a865b0ca5 0x15444e04e8b94f6)) (q (w 0x152c37b8aaf1882 0xd3c1f38382955f 0x22a46eb85328707 0x3a24438886d1066) (w 0x20ba6ebc5cb0d46 0x134c393482f8b2a 0x3a040544e8d89aa 0xa1c208887b1d1f))) (q (q (w 0x1341cf8e7d050a 0x2bec0a388828823 0x220a208c2850822 0x39f2748c87b073e) (w 0x3a0c4c54e7d873e 0x10440544e939cfa 0x10467498287009a 0x3a564bd839f1379)) (q (w 0x39d439c83690822 0xc5c15a8069055a 0x15b43a244118cd2 0xe7c1b489869d2f) (w 0x3a3c42c4e999392 0x267c142828717f2 0x3a641b48987072a 0x39d46fc841113fa))))) (q (q (q (q (w 0xad403482ad009a 0x3a3a208c669062e 0xa1c4478e8f97f2 0x26141ca899d050a) (w 0xda474cc04d13f2 0xab473a866915d6 0x19a418b82b500d2 0x27041cf897e9d37)) (q (w 0x185467682bc9d3b 0xd244df89c509d6 0x1bc274fc6e3073e 0x271a74bc6f51d2e) (w 0x184c3de4ea1873e 0x2d0c74f88a70c8e 0xd244df8c4109d6 0x3a7e37186ff073e))) (q (q (w 0x180430d86bb0ca5 0x1d6442b883b0e76 0x1a8c45688ab1542 0xf44215832f063e) (w 0x25f44c089730b96 0x3a7c4ba88c112f2 0x48c74e86ff0dc6 0xe241e984091b92)) (q (w 0x2a474881a9028e 0x3a4c74a8285050e 0x39e4034804d04e2 0x11d43878e9715e6) (w 0x104437886f50ada 0xc5c73a82ad056a 0x10461b486691d36 0x242a5d3cba7130d)))) (q (q (q (w 0x1b846194e919b92 0x3a6e347864a9d2f 0x3a8e208842711fd 0x1044751873f1221) (w 0x3a8e50e88fa8823 0x104633484110de1 0x2d0a6e5cdcb0bf9 0xe2c13886a31d16)) (q (w 0x29b65368533024a 0x10ac37184eb0b96 0x24342a5890b0846 0x1cf437a8dc911fe) (w 0x37e433489110e7e 0x23fa745caf31212 0x23dc488873f064a 0x3a962088df904ae))) (q (q (w 0x3a2e7528e8b121d 0x2874192825311ed 0x374a752c73f11fe 0x173c38e4dd38c2a) (w 0x1b9468e87711d4f 0x23ec75289109d53 0x3a2e2088df91d16 0x19a42138d5511fd)) (q (w 0x24c2213ce8b1226 0x28c444788a318b6 0x2614416824904b2 0x13ac2e58395112a) (w 0x28345028a13133a 0x2e4c1b54e8b9436 0x2e4e749824904b2 0x26fa752cc9f1059))))))) (q (q (q (q (q (q (w 0x1341594eab873e 0x3fc48f4ead8092 0xc341664eaf86d6 0x39ea759c6791d63) (w 0x31045094e7b8732 0x2e4c417891e9d6b 0x31dc4c585cb0dc6 0x3a2a5c9c4eb0e7e)) (q (w 0x2702745c9c70e72 0x3ad4745873f1726 0x157473d8b938a06 0x37e4213854b0ada) (w 0x19a437a841104a6 0x3a2e39f8a049cf7 0x37e45798eb7937e 0xe6473f4eb99cf6))) (q (q (w 0x39ee2138e7b1d72 0x1cfc73fc3951339 0x109c73d8df91d26 0x39ec6fc8e7d1556) (w 0x37244bf4e7b884e 0x13ac53689829cfb 0x25fc12b85cb0dc6 0x261c4c089530a96)) (q (w 0x10ac19286f51b92 0x2aac398873d0846 0x2bcc4be8669130a 0x10ae6e48e9c8847) (w 0x35b437f826f0245 0x172c57f8a691152 0x154c0a480d9141a 0x2b246e94a6d824a)))) (q (q (q (w 0x3ae6744868310d6 0x97412a8a1712d6 0x9c410d8a6d111e 0x1b8411483870712) (w 0x95c4b54a6d8d46 0x20ec74483bf142e 0x321c15988ab04e2 0xfd45fc812300de)) (q (w 0x1b843518a6d07a6 0x3ad44fc86691d5a 0x2bcc75b873f0e86 0x1b8c15288c89d77) (w 0x271475c8958854b 0x3ae6114825d04aa 0x21b409288a91bd5 0x1a8c3718e891bae))) (q (q (w 0x1bfc6c881229d7b 0x22a44518d6d123e 0x2bfc4168a691462 0x1b8c2e58389024a) (w 0x336c23f4ebf89d6 0x2af457f844d02b2 0x22b4518883310ae 0x3afc1e98b43114e)) (q (w 0x2a6c1388eb91106 0x1c8435182a50566 0x3a742e586e309d6 0x1bd46e48c41155e) (w 0x19a47568ebb138e 0xe7c5798eb701e2 0x271c39c8a1a82b3 0x5661cf815918ee))))) (q (q (q (q (w 0x108a152ce090865 0x109c208831702b2 0x25a2211ce7b1bf2 0x3af2213c9c5064a) (w 0x286c50b8a0d04e2 0x1ce439f8b851d6a 0xc944b14aaf8836 0x9c44644abd937e)) (q (w 0x1b9c2e58ebd0d46 0x25ac398896c970b 0x3ae663b89c699b7 0x2e1275dccdb064a) (w 0xc944b24ebd89d6 0xc944b34ebf9382 0x1d1475f8ebd1882 0x109c55e8ebb0e1e))) (q (q (w 0x37e418b8ead155e 0x1044129825b15e6 0x1bd42b6854b1b92 0x104633484231cf6) (w 0x28c457f81571aad 0x17f442788511056 0x4445da888e82af 0x55a211c8ed01fe)) (q (w 0x9246af4e7b8b2a 0x246c62d836906d6 0x3afe12c83709d77 0x153c1cc8e7b1d75) (w 0x3b0637185cb03ca 0x172c371854f1cf5 0x21d407f892e9cf7 0x96c73d8ebd1d87)))) (q (q (q (w 0xda41b5824904b2 0x7947608e7b8a9e 0x3fc1e489329d83 0x964129885912da) (w 0x3b161b4836b0492 0xf244b34ec19d82 0xdac12482531a7a 0x3b04561856d06d2)) (q (w 0x3b1e236847e9d83 0xda401b82491ac1 0x25aa764c1ff06d6 0xf244984ecb83fe) (w 0x37241b584231d9b 0x3b2c33486f10e62 0x3b043788731133a 0x24aa760c3990cd2))) (q (q (w 0x21e44b28c5b0792 0xda401b824904a6 0x3b066e48ec106d6 0x18da765cbed0e5d) (w 0x196c64a4ecf9596 0x8a412d8a030c2a 0xda412989630d46 0x1bc45028731140e)) (q (w 0x1044760866915e6 0x3256575899c8823 0x20ba760c49f0b75 0x2e4c1b4482f89d6) (w 0x2b0c7178eb70ada 0x37243348af30de2 0x44475f4b938822 0x3b460ff89669c5f)))))) (q (q (q (q (w 0x316c7178ac70035 0x92412c88589da7 0x27246d689c69dab 0x3b665758a1a9daf) (w 0x108c1b54edb9aaa 0x46c0088aae8847 0xdac5c882590846 0x1bc45798dc906d2)) (q (w 0x2bac37a856d0a96 0x220a211c6691726 0x92412c81db1d5e 0x26fc4e183691cf6) (w 0x10446e484231382 0x2e4c37a856d15e6 0x355450d44238cd2 0x1bc42118c771dae))) (q (q (w 0x2442208c6690822 0x108e33486f10e62 0x16546e54aaf8822 0x23fc2758b9383be) (w 0x2bcc57589091d0a 0x37c5638d1711e6 0x2ac448685cb06d6 0x19a455789131222)) (q (w 0x10466e484111216 0xad2557c4b709cd 0x3a0a6e5c06904ba 0x1044576ca1d15da) (w 0x319c6f5890a9cf7 0x39ec57f88fb024a 0x172c371882b14fe 0x242421189131216)))) (q (q (w 0x17ac6338af31d0a 0x11543bd81369bd7 0x143c0d580f701ca 0x18743de41378a22) (w 0xd7607b80e506ba 0x23da3bdc67d0d81 0x184c1e2864704ae 0x2c24226835b0f7a)) (q (w 0x2bfc09b858f06ba 0x35b445388ad1066 0x1b8c31388b1120a 0x3a1468284eb0dea) (w 0x2bcc48488f90bd6 0x2874633890b0b96 0x1a8c2088aeb11fe 0x4de33484231226))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1008895386771816544),(41,12645524643845),(42,102816619552941),(45,1188963496839159812),(46,1188972292932182020),(57,756688309946753156),(74,14942214005766452543494),(104,10256632915856673923093),(112,93091014604860054724354067),(115,693273020434064477219677478917),(142,954862087519273109),(144,4381525415372725074774249677324420),(145,1523770),(155,58492928460268417092971120470889275416),(156,10256777031044749778962),(157,10256777044239291965458),(158,7859155235952030548115),(165,628941247846624910751009652919),(166,1004402782663532690),(167,963857191877664914),(168,963870386419851410),(171,19608080564319599263883722048095387673),(172,5213032408601013645906365844463641),(191,8117522257819062239384),(194,510089633756252594936701231238),(213,12986944727638819987479),(217,77380661222661496774066310),(219,129660762420795607546544150),(235,693273020434064475570141560849),(244,1582186419313723367543556622385158),(245,210015244263483),(248,8301962670360853979270),(250,8301962670360853946502),(255,12148121769),(259,1135035204906491929),(262,13209264942483874701353),(268,257522056795314166893839196185),(308,1026919682631073957),(311,106115422937242),(314,12961311734122568021084135179107221508),(321,10846928735012546469922),(325,95668787273890),(326,100067236438178),(329,3456996641631095966555654758990648349246537748),(333,107900466539568310081847304),(338,62266801009146552286158982),(344,1044928033423917201),(350,210015244730430),(359,138551350485045),(385,128452426897000134244384806),(393,140754602549415),(427,126035018231857714397929491),(446,767561212105432901075004203030),(449,93696437024585678579875862),(450,12752183431),(454,855784545655709849),(488,14093884496543493054526),(497,4103509997918718048664726944687801635594027014),(498,1053962173263708200),(511,77378853383189980524052614),(520,99517144956985),(521,7600927850414539522182),(524,14094213283),(529,140199075184664),(530,11806488200064675471392),(531,1026926279700283441),(533,7084360465151898886169),(541,89070240825411),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(553,207996898736464502577602543620),(554,1459221259950268420),(563,1026937276964839556),(565,21878194247),(566,14362927238),(582,262473514794756239832709087236),(584,923326993851793540),(589,986377388634980484),(590,1058434982672908420),(592,128657491853447),(596,12544182333624451440660),(597,269896318552372745580908167172),(600,128452353245149422426816524),(623,1513262256791060496),(627,123159329734800),(632,628941247772833425907936321686),(640,981902380739747986),(644,107598235323379625314517013),(664,103367511432038939215175750),(666,103367511405016791560798230),(692,990909029164490905),(702,128150638308093626264731674),(715,12986944725439058542621),(734,1135030266232471708),(736,105015508533415),(746,227057674469435),(747,12913288357382577635358),(749,633902377437122862257838407832),(753,1008928926708973726),(754,1144037465621479582),(755,1144037465621446814),(756,1144036915530088606),(772,9482567811772752035991),(775,17181745367),(782,29924234800717893378031620),(786,128658163130530),(797,13134568224771864559652),(822,815243902067245096),(823,309054435377801703133631406930606695633339586823045126),(834,227057674960958),(848,151100326310065394000640701755082638671876),(854,16040935598),(855,17047609518),(858,874024055004490868137346400288),(877,15643388478538002350130),(892,139103792013528),(896,14499708363115835637818),(911,1720444884026638398),(912,14564253830),(925,123314344747336099095494722),(931,14351864145614343290884),(932,14352044320389790793794),(933,14499438098204019703812),(934,14647012050793696116740),(935,1582191371073917402547305542893572),(936,693275741697817784297118154772),(937,14794766178158820032578),(938,14610172612439680614406),(939,15089733908562725355524),(940,15089787958356128956422),(941,102816619421853),(942,240188780772717486579109855257),(943,3481897),(944,84930876002923001273434120),(945,3547417),(948,3252489),(949,3219725),(950,3285261),(951,14351918195407746891782),(952,14462598659850004201478),(953,124825206662251983023669283),(954,14794640053176776130566),(955,129661795582611912733114394),(956,25994783133570890270375942),(957,1657454962382864432),(959,3252503),(963,3449113),(965,11843246595068828188704),(966,15101239489),(967,3219739),(968,11474127044566887727124),(969,3416349),(970,3547421),(971,124826276897697671475273754),(973,126035018195834416413818922),(974,128452869835063674763231274),(976,3252517),(978,3252519),(981,3449129),(982,2109509264084285687177835008262164),(984,3547433),(985,3219755),(987,3285291),(989,3416365),(990,15385134061506068627506),(991,1582186420220897410657437207363590),(995,3416373),(996,3449141),(999,3547445),(1000,2547993),(1002,3449143),(1005,3547447),(1006,3416379),(1008,3219773),(1011,1338797507697086627684096847953924),(1012,3350845),(1015,1582186424452580546205703156662278),(1016,3350847),(1017,113810326306948),(1023,1053962173263822902),(1024,3187015),(1026,3252549),(1027,247610979993596671374374518788),(1028,2097381),(1030,3252551),(1032,1144019321196298385),(1033,14499618272979467206722),(1034,14610298737421724516418),(1035,104465886945443),(1036,15053020595190753755202),(1037,15532708014095745040434),(1040,2793753),(1041,3449173),(1043,3514709),(1045,3383639),(1047,2393564522011522253559765085167641),(1049,3514711),(1051,15938536383717355175986),(1052,15790962431127678763058),(1053,3481959),(1058,774708206148550700),(1062,756693807639068712),(1067,3514721),(1068,1144003375592931454),(1071,62266579616690819971547270),(1072,3449189),(1073,13171389648178554486852),(1076,13614228611633798463558),(1078,3449191),(1079,3481969),(1082,1026909785281298532),(1083,729668911339962396),(1084,963859390498111574),(1085,810737003167514676),(1089,864780198695960640),(1090,819744202422255670),(1093,15237560108916392214578),(1094,729666712316706840),(1095,138549337931908),(1096,12215214247),(1097,954852191243370580),(1098,12617996332616766644249),(1099,64079820704596833462296708),(1100,574471886044236157014057746564),(1101,65893984305373307922112576),(1102,1053962173800874068),(1103,65894279507321682803384404),(1104,8080529691029193932932),(1105,12544222866021097381913),(1106,93696104730989123407880230),(1115,93696104730989123407880214),(1119,8412471988114417819676),(1124,3712091991949047133647127209238610),(1125,12581116359116990382112),(1129,121510733242538),(1132,510088727061874371515798126726),(1134,62870636635070970534658181),(1139,564532698138107373520033136656),(1153,140200283398314),(1169,842273747042033821),(1171,1053962173263609884),(1184,14647012061241271173124),(1198,15772459218),(1211,2548021),(1223,8301827554674377588872),(1233,6308143859172538758806029157777430),(1234,954858789118541908),(1235,314292913920654473074605373602376503587357789203595270),(1238,139102516387949),(1244,65894058146394448495747219),(1254,5111746640441433558170332390588549),(1256,869299193298362528),(1258,62266690297157462326059166),(1260,554626153516774707917492453380),(1261,254443782487278882599412736104065745586019662980874256),(1262,37887541377321827859103476480848560132),(1264,6494033130150792765585),(1266,117659959255191),(1294,810731500172943415),(1295,32039855021073394857205826),(1296,6937351636592926365221033232228383),(1297,1612345847780401199),(1298,13577290084191100739601),(1299,52594619603403980974112900),(1300,11437553315291949621270),(1301,120409073991837),(1302,2150158270771006118228631549427716),(1303,144296506903552030783294527340900364894212),(1304,3416405),(1305,11843224074871466770452),(1306,3547457),(1307,3481957),(1308,2109620692288900960889202582781972),(1309,1008892082800304153),(1310,128658163130533),(1311,1026915284316102803),(1312,3407558715987607596069618431606788),(1313,3383607),(1314,2629943),(1315,3383655),(1316,2941285),(1317,4058770140504885927977),(1318,15168397459),(1319,17181614233),(1320,1482773),(1321,93696436772382450179784742),(1322,8707655931444088512657),(1323,886458763938104511956177436694),(1324,117110136406173),(1325,23575750763100529028571140),(1326,9335110950025413558412),(1327,2793781),(1328,17281748935912820717339926705188552712),(1329,122060220833990),(1330,14295670931),(1331,15168397525),(1332,3449175),(1333,3137879),(1334,41874596842750884289296278642582265881),(1335,38386973832960382882734105),(1336,139104060350621),(1337,1724939137671037008),(1338,106390158035981836896362528),(1339,1657394489109315632),(1340,100065961246871),(1341,3137895),(1342,96717644530288697490612249),(1343,3383679),(1344,3137893),(1345,106389051217824416216391709),(1346,1062975421308805284),(1347,34894767849224809768431743950386645346544374759430),(1348,38387896309802597393760297),(1349,972895731307823254),(1350,945894393560890519292442361918),(1351,12282150975),(1352,140754468642973),(1353,8302007727800892760212),(1354,7896030713549163741318),(1355,2150158270771006118235229424582662),(1356,19607897943394122334570776875350802452),(1357,1044931881915932808),(1358,2548009),(1359,12281438247),(1360,2576168112700238546999185020272672),(1361,2576168112700718175857000131002448),(1362,17181769881),(1363,959366236701114504),(1364,141300197654580),(1365,141299324289076),(1366,17181745368),(1367,130307161989264),(1368,16980443361),(1369,1876184),(1370,140754468774061),(1371,12147957907),(1372,1720444882952634419),(1373,1876121),(1374,954868685662224433),(1375,1900697),(1376,70126110225840184721735812),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,3416421),(1381,3023205),(1382,77378853383189980255592582),(1383,139103791751321),(1384,127557846032520),(1385,6896781864114308599321605406228500),(1386,7600882805620897611910),(1387,927846538478362758),(1388,869295345141883030),(1389,7600927858112328761478),(1390,797232803100295327),(1391,70125667260751747770007684),(1392,1153061708312879287),(1393,1044953873691443264),(1394,6004128081140543686442366439596053),(1395,15975132598552018321428),(1396,1044961022799683748),(1397,16980443329),(1398,6641589058439173562392),(1399,16980344941),(1400,1900757),(1401,1745065),(1402,16980123817),(1403,70126147155359328183124104),(1404,139103792013465),(1405,140200014766230),(1406,12148121763),(1407,103367511432038939215175702),(1408,9335097462319832473764),(1409,16980312257),(1410,7600900820019675529350),(1411,138550008356917),(1413,140204712984792),(1414,1785062519713071088108514704564229),(1415,106115422937238),(1416,9408767325230800699526),(1417,102266124640309),(1418,1900769),(1419,1843369),(1420,7859033637662579933320),(1421,17181253785),(1422,140200283398294),(1423,62266210636771150550663302),(1424,176480140083262),(1425,10330573028832560971783),(1426,104466155430051),(1427,9335025397028340605081),(1428,12550619199),(1429,102815948365978),(1430,9408767324131020636294),(1431,138550947881005),(1432,17114833116),(1433,140204713017537),(1434,1657394489109315664),(1435,1062977070778040533),(1436,8560149534498828394632),(1437,139653010940059),(1438,11806208975238510813193),(1439,1724210334306181784301373176725508),(1440,9297974259800998125717),(1441,1720444883154165822),(1442,9445881515048862933126),(1443,972894631594500229),(1444,990912329042010308),(1445,9408767325229861380230),(1446,995382389537726610),(1447,121506639339669),(1448,89464237146017267181756452),(1449,11437260579666835947561),(1450,118209782268057),(1451,2629913),(1452,3514649),(1453,8707786537483153735837),(1454,8707854109071897698437),(1455,1153060607593390253),(1456,102761941677051505598177305),(1457,11363937474133482684436),(1458,118210252169369),(1459,139104060408001),(1460,17181712537),(1461,129757741858980),(1462,17181745377),(1463,17181630617),(1464,12282282047),(1465,17181745321),(1466,16980385945),(1467,2097305),(1468,2097367),(1469,10367507070271575687200),(1470,95668787273893),(1471,107602810480749305265569828),(1472,693275741587177865995402526740),(1473,272379452591685075323450687520),(1474,55313042175280901553578066),(1475,765076263939606970228950638612),(1476,815243894483910684),(1477,2048741263435771121737145893683208),(1478,118209782268051),(1479,1157564759190519904),(1480,15369412777),(1481,240188780625134525141582323732),(1482,129757741859012),(1483,16980345025),(1484,16980386008),(1485,2097377),(1486,8707786535833684967581),(1487,14295670941),(1488,14295670937),(1489,196821105025094),(1490,125908847075538),(1491,9371810779537410039833),(1492,17181712597),(1493,106389051208817216625811481),(1494,7600927850414807957638),(1495,102266125385793),(1496,869297543829512349),(1497,93694961032856553415655449),(1498,64684283618911595967692934),(1499,89466672332408328712167432),(1500,17181712599),(1501,240188780772721990180549558340),(1502,11363446581224343371796),(1503,93091014604861155041419284),(1504,1582191373794443236556237485244420),(1505,12544339963460102823956),(1506,128654404575399),(1507,108864805871769),(1508,10367507069172064059424),(1509,9335025395928627650708),(1510,93696104703966975753502742),(1511,32644723624129695970566180),(1512,89464237146016167670128648),(1513,1144052858851360960),(1514,8006589573104699326596),(1515,2941225),(1516,1144031965311123575),(1517,139650191573111),(1518,628941247772833425907936116886),(1519,114362364010649),(1520,1044931881915957401),(1521,713079154663467799570886598672),(1522,767558489956262898957153607727),(1523,8117346601489669456017),(1524,6899875012220888047756),(1525,8707908163813707686021),(1526,131403183644834),(1527,972895731106103391),(1528,972895731105652759),(1529,7969961814378463568008),(1530,1026913077574344741),(1531,1044953874764980293),(1532,7600927858112060326022),(1533,12544200349672563974164),(1534,8191327264458147045523),(1535,8707642418996274503813),(1536,6383294111765882896529),(1537,111225234156669794110537761),(1538,121510733267131),(1539,11437260579666835972137),(1540,1026915276597567525),(1541,123160135082128),(1542,2555776748051376657561661292544006),(1543,7969714099905612644361),(1544,262470492258846274375257702404),(1545,8707908163811694452905),(1546,21103644603738431038246131263311314950),(1547,8412471985915394564120),(1548,129205368479917),(1549,1071986469458567338),(1550,1153061708246114526),(1551,756688304644497463),(1552,8191327264457341984921),(1553,1153061707172241598),(1554,118210252169375),(1555,104466155413667),(1556,7221300422609028972431230869209108),(1557,7822230225905888985237),(1558,285879952189649324631164436841216453757681493283774470),(1559,1603338648726904873),(1560,13208400242012188352550),(1561,1612358493506674726),(1562,1148548761762881719),(1563,32644723624129695970598953),(1564,495451488039313449),(1565,160950945523586524215081508896),(1566,3456776132010745021351053678364112711363723268),(1567,479174069520556074732245631325751803641876),(1568,141304223498304),(1569,14496301120),(1570,38387896071086525825548320),(1571,567041524839882434775293927488),(1572,138551350435869),(1573,15369412781),(1574,108203214755540597872189481),(1575,1612344196633911337),(1576,2576170576490284032236265043787782),(1577,31149413417770502959747519600333800067133905993734),(1578,11806208975238511009824),(1579,65289927305006456155340949),(1580,14093884482798926413883),(1581,12147990675),(1582,810742495289237556),(1583,1482789),(1584,8634058124478226202668),(1585,2150175605558518093897894350536710),(1586,1720444884832141374),(1587,1876183),(1588,17181769943),(1589,106389051190801168849281056),(1590,571989592027619369),(1591,1062977070778040453),(1592,1053962173263904832),(1593,140750373961792),(1594,1053962173263806516),(1595,141304223744064),(1596,139102985896000),(1597,12544200349672429223955),(1598,76473007690308529708032053),(1599,732891937394475107832152924165),(1600,693275741697817789794676277265),(1601,21103644608692609047026881621257224198),(1602,1900759),(1603,210015244238907),(1604,824251101994041494),(1605,100616589557910),(1606,954852741670437013),(1607,4259615212480459937954338887014253862236323846),(1608,100616589582486),(1609,1607845547359404080),(1610,127556302323766),(1611,633887566915092320453106311302),(1612,963857191877664917),(1613,19608019702233996458672799008914849812),(1614,19608080564318087995829644182501376020),(1615,15385021453372368330777),(1616,583960435153454624953173952919534204821524),(1617,963870936712544405),(1618,16040960174),(1619,107598382910851810972770345),(1620,14093884482798926438459),(1621,13577272068142183063600),(1622,9335119980317432512564),(1623,103064911087296951567622185),(1624,13134568224772870971428),(1625,1603340847750225961),(1626,139103590645933),(1627,104465886920727),(1628,119688341966159519812812806),(1629,2941237),(1630,36264825269981265361741495143346520082626266578948),(1631,945879281987893105158389006356),(1632,64683951573016868994351255),(1633,1445725306757038142),(1634,38387010627367689165021216),(1635,139103993372892),(1636,1062977070778040389),(1637,4686022493257373040688),(1638,105564995911839),(1639,14093884494344469569567),(1640,13577375654233758277680),(1641,7748791630851305666718559866585121),(1642,12544222869320035377172),(1643,1603340298196131876),(1644,7748752016769568874162902570246176),(1645,141298787926060),(1646,210015244730462),(1647,16911966267),(1648,138550613172381),(1649,815243895893352488),(1650,7822230224806176006290),(1651,7971868418978875625020946746196004),(1652,99517413359749),(1653,99517413433477),(1654,14130755464493819117618),(1655,14093884496544902135855),(1656,1720444884563222575),(1657,1720444884832141391),(1658,31058024950335131328802304425309513900166809174020),(1659,688333048816540419273290604562),(1660,12544213862120780636180),(1661,693275137234948523123475161108),(1662,9372085521104912547884),(1663,1531272257522393108),(1664,210019539738746),(1665,462801633230767017603034371854347733794836),(1666,12986944728738332057677),(1667,53839737680053527868115015603807658009),(1668,1585320401054588960),(1669,7464659626082869524201589289902121),(1670,89070240841860),(1671,12544182333624384331796),(1672,202317119479856),(1673,10330573028833030774791),(1674,106389051217826065685323808),(1675,6678451024144356253720),(1676,693273020766173429488393814033),(1677,17114529985),(1678,118479416146543790589607942),(1679,105564659392553),(1680,59489240992254490302756073288677793817),(1681,12752183319),(1682,12281241623),(1683,945852689014476863081846300734),(1684,138554170360012),(1685,31058125321384038766863754439154514044222273798148),(1686,89464347826477860678557704),(1687,59243748473242993550229637),(1688,732891939054749633958316810245),(1689,1031449119036588164),(1690,13208400240362920886342),(1691,104465886912675),(1692,202317388120143),(1693,1531274456747122755),(1694,8264956585624875040796),(1695,140200686051478),(1696,532376483693722668607133188230),(1697,115457101795695841518247991),(1698,172881056593832654705548042119690953293830),(1699,2048768509300306193827614299308036),(1700,126035018231859363464044579),(1701,7822234727856383107156),(1702,693273020434064473370916978693),(1703,12544182333623511449619),(1704,4685941420765888389167),(1705,864790644794064940),(1706,17114661057),(1707,12544200349122673451028),(1708,864791187838803993),(1709,99516809453715),(1710,17114636513),(1711,55012803243485373355442204),(1712,6678496062888065990684),(1713,1031423831543480348),(1714,250093207596888775321025060889),(1715,15369773249),(1716,11474298200046774444057),(1717,1876193),(1718,14093884496544365551703),(1719,954862638415978580),(1720,63473212904933341172349257895842545670),(1721,2892057),(1722,1022435876964696212),(1723,8560320693277451124884),(1724,14499438109751106387972),(1725,454894352381354025),(1726,14456936645532034035208933836733857796),(1727,2150150844642001512495152994762756),(1728,14093884494345342009395),(1729,2941239),(1730,487303957775044284740388646570213633032198),(1731,232759024658453856363122933785),(1732,30409133057207596911991481603058958368),(1733,14130737445697665679398),(1734,954862637275086994),(1735,138550545227805),(1736,104466155282579),(1737,9298014799894762725508),(1738,93091014604860055328292869),(1739,26307379271),(1740,3023169),(1741,125906229469332),(1742,1031443076219551892),(1743,117112082825364),(1744,8671001134076987064454),(1745,17114833112),(1746,2097365),(1747,120960574849172),(1748,140204713033918),(1749,990910679707459780),(1750,17114833128),(1751,693275741697817783197606526996),(1752,487301631382598363339197726829412815601668),(1753,314472436905979291651161792534),(1754,1445715960774066224),(1755,8707908163812835106949),(1756,2072801),(1757,11400637341584805478450),(1758,16980386005),(1759,2190757759251544686370865824809028),(1760,32644723664662642842509353),(1761,16040935615),(1762,140753059455189),(1763,139103322153113),(1764,1761449),(1765,1044961019443880069),(1766,19607897928538539447156311339269521416),(1767,107598493591316253230112804),(1768,16980304065),(1769,195720318328868),(1770,1153027618821611665),(1771,314472437016844421822566154262),(1772,140754602934383),(1773,9445881512301963206849),(1774,16980123801),(1775,17181941869),(1776,17181941853),(1777,102768140539667759325454356),(1778,16980287681),(1779,2576140869556192473976841217114118),(1780,71284212511995035139190429599918137364),(1781,124830040245188127682404376),(1782,118779396986073866154590212),(1783,2097257),(1784,140754468692181),(1785,13577299091390623776813),(1786,2393485284176420696551640000626710),(1787,35667370430756019440762928),(1788,2097321),(1789,89464237146016167670128678),(1790,56830784658965454775324308222159282201),(1791,7969952822022146015365),(1792,990910679573217413),(1793,1044953874094915665),(1794,1967621539120760303886273182072840),(1795,9335038908376978964628),(1796,7600927848764735201414),(1797,761199607496974345),(1798,14093884494345342271579),(1799,210015244238899),(1800,17614238573116594006839822204813836294),(1801,12147990681),(1802,1582171565847120350799612606545926),(1803,140202028310681),(1804,17114603673),(1805,8117540287062857719961),(1806,118780098020886115820675078),(1807,17114661089),(1808,14130692406402655993924),(1809,8302007727800892956829),(1810,76775054655265005635027096),(1811,1582191373794627758042918418432004),(1812,972895731105456151),(1813,562182363670514569638821297914471053148198),(1814,147019264441402253304234450243742190411784),(1815,99517144998021),(1816,17114603736),(1817,17114603689),(1818,123708011577501),(1819,15101075625),(1820,120960709206164),(1821,96768365985928),(1822,17114341545),(1823,23576599340355015929888777),(1824,130869466852455905547681800),(1825,7261870196599025378279780038139945),(1826,12986944728738331500553),(1827,982954919004746136508650536964),(1828,13208400238713250390063),(1829,972864940955304072),(1830,7969817686545936883848),(1831,106390158035981287140098077),(1832,31058125321383706399000244610833897980857164021764),(1833,7221379650771543236786418746949652),(1834,1053962173398220962),(1835,579421832443704357601647198357),(1836,999920078253367443),(1837,128657491869900),(1838,15369412771),(1839,9445872496852478394517),(1840,1017918530891579555),(1841,954846687443263509),(1842,8265105231901643972648),(1843,864791187838902313),(1844,864791195288018997),(1845,864783497632882741),(1846,972865490711134341),(1847,1153061707440677054),(1848,963855542610223250),(1849,1044931881915941009),(1850,96768365985937),(1851,96768365985945),(1852,1384537),(1853,761191903734980632),(1854,98967388602420),(1855,1135007165481132057),(1856,104465886863507),(1858,1008923978503487577),(1859,1008923970248548377),(1860,1612353545167478822),(1861,141301472829524),(1862,17181958351),(1863,62266800977620253570891910),(1864,92918933798936),(1865,7084369478402896764953),(1866,932350688062021657),(1867,196821105025062),(1868,5111645119383282737956356543160345),(1869,9335097462317819207844),(1870,7896071253637961555993),(1871,192333344028364859537989526486776469632856545407967257),(1872,1135012663039270937),(1873,6715425574330449731608),(1874,12654903330463354691609),(1875,115457101795695840645857311),(1876,65139919988403118505392991128179048454),(1877,7822284224564619026457),(1878,127555161366663),(1880,1053947327709274274),(1881,1022422130317680802),(1882,141302277341248),(1883,141301471936576),(1884,141300130103360),(1885,819754649325584412),(1886,55313042175280901553578069),(1887,99517144924293),(1888,8670978642470283870364),(1889,68915450169053607925415964),(1890,1144013822496849985),(1891,8560253134883852976262),(1892,99517144072220),(1893,9408839381174296338594),(1894,138548934615085),(1895,13614183572338788548644),(1896,1008905833675489324),(1897,1008905833675989088),(1898,9371761233896812986494),(1900,139653547565182),(1901,15570837630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331c1da868f0599 0x23cc1adc1810e16 0x11521aec58d0b2a 0xd74288850f01ee) (w 0x23241438285111a 0x1bf409187491006 0x1a8c09b86ff0df6 0x23fc50e8d0511f6)) (q (w 0x207c427891115d6 0x242474284eb1bd6 0x17ac480890515e6 0x1b8c313841111f2) (w 0x244c633890b0b96 0x28763348dcb0846 0x1a1c44684ff002d 0x191c322845908c2))) (q (q (w 0x11fa584c9070dbe 0x1a3c31f83430196 0x323c1ef8b428c7f 0x207c26e84d914fe) (w 0x22341ae850f1776 0x18fc325844d08c2 0xaa418282851612 0x11b435188c90546)) (q (w 0x240445988b1120a 0x242c27585cb0dc6 0x24440918aeb11fe 0x242433486ff0dfa) (w 0x17ac6338af31d0a 0x215c09b891086bb 0x35b445388ad1462 0xd74633890b0d46)))) (q (q (q (w 0x23ec2118913143a 0xf7c67741379cf6 0x854141435d8dc2 0x1ef44538d6c8507) (w 0x104457688fa943b 0x242c7428ebc95db 0x2bcc48485eb1b92 0x2eee37188c89613)) (q (w 0x4dc5768b09121d 0x243209bc4231226 0x4de3348137162a 0x108e4c1839f1389) (w 0xcfc05481c104dd 0xe241c38287054a 0x2bac5094aed87ea 0x26041cf89c31613))) (q (q (w 0x4dc2088669162e 0x323e755897c962b 0x39d2677c0d91ce1 0x261474c8deb82b2) (w 0x9ba738c66915d6 0x39ee1fa838919de 0x2a4536833f1ce9 0x1343348aeb13f2)) (q (w 0x28141fa8387050e 0x2c5409b8e7b184a 0xfd43348aeb15e6 0x2bcc5024a6d8246) (w 0x3a0e6e48878984b 0xce44c283bf12d5 0x261274cc66915d6 0x1a415a8eab82b2))))) (q (q (q (q (w 0x3aac1564eaf8cd2 0x3abc3348aeb1ce2 0x19a45758a6d1d32 0x29b66fc81370822) (w 0x220c74f8147151d 0xa14054806908ea 0xab473a82b5050e 0x2bcc1cf89c702b2)) (q (w 0x19a437a8ead1d2a 0x260a0a3cdc91d3a 0x9c423a8e891d36 0x108a23ac2ad056a) (w 0x11d412b84239d7a 0x20ec1dd86a312a6 0x25cc4c28ca91156 0x1bd474e86e3028e))) (q (q (w 0x51e2a986691b92 0x16342ca835b1231 0x372c42b887b0bfa 0x260c4568287050a) (w 0x1a8c75e8d6d1192 0x19a44b9898503ca 0x13ac2e586e30aa6 0x3a021adcdc91d3a)) (q (w 0x1a444184758812 0xad414382850152 0xe7c0ac82ad1cea 0x19a47568e9506b6) (w 0x222a0a3c1470246 0x18fc32541598c2a 0x28c45b0844d0c8e 0x229c14382a30552)))) (q (q (q (w 0x11b43518d6d1192 0x1b8c1cf88cf0aa6 0x108c74e84eb0b96 0xe7c4e38dc91d3a) (w 0x323c0a385530cd2 0x2c546fc8a6d15e6 0x3af2151c411026e 0x2bcc5368c8f0aa6)) (q (w 0xd6e2088137162a 0x108e034846108fd 0x1c2c00b863f1499 0xa1c142887b198e) (w 0x108c23f84590716 0x18fc15488c88c7f 0x1804092858d09ae 0x20cc42b8aff0bfa))) (q (q (w 0x11b43518d6d115a 0x13ac4c2835b1306 0x19a429586e30b96 0x323c0a385531d2a) (w 0x7944618df915e6 0x104453682a312e6 0x29b42158137162a 0x26120a3c1370822)) (q (w 0x51c749866915d6 0x3252151c1370822 0x3a4c15183950cd2 0x51e09b8411028e) (w 0x172c57f8ea51261 0x27e4506812515da 0xfd4575838911da 0xeca151c5eb1d0e)))))) (q (q (q (q (q (w 0x2d82154c38919de 0x11fc453844d1462 0x17ac743846d1686 0x32c74e839f119e) (w 0x101c054806f1bd6 0x1bc415483d30812 0x19a41518e95119e 0xe7c36886c70822)) (q (w 0x51c37f81231b92 0x325474942a3826e 0xaa609b84110cd2 0xd6e4df8aeb1409) (w 0x10ae3348e371611 0x10ac4e1856d15c5 0xaa4579835b0546 0x4dc334839f072a))) (q (q (w 0xb3449180a88547 0x23246638287050a 0x217c75e86a31306 0x15442e5897b1186) (w 0x2ac44c08dc912fe 0xaa63348af312fa 0x32b41adc2cd1455 0x3af44c1868f198e)) (q (w 0x37244bf85511536 0x2bcc4be8ab11302 0x3b1a215c70b0cd2 0x68c06a811f0072) (w 0x32c06380bd034e 0xaa404d806f0856 0x55c2c685951232 0x2bac4be897303ca)))) (q (q (q (w 0x48c36886c715e6 0x15442e588c30dfe 0x2ac44c08dc912fe 0x10443348147130a) (w 0x3a4a0a3c1370546 0xa8c4c2814715d6 0x51e09b84110cd2 0x271a0abc4111309)) (q (w 0x55c1cf8df90e72 0x55e0a38a1b026e 0x2bac3788731174d 0x104409b814702ae) (w 0x95415a41378cd2 0x55e19d8061028f 0xa8e15682b10685 0xaa6025804d0715))) (q (q (w 0x178a1a1cea11309 0x104639487270396 0x3b02215c8690d79 0x19c4383463f892a) (w 0x1cac39383150d5a 0x10d42018e088d8f 0x44476148698872 0x292432848c9925e)) (q (w 0x293673f89109493 0x29b67498ea311fd 0x2a3e1c581c7070d 0x1522571c1810349) (w 0x2ed22a4c4fd0292 0xe8449c4b09802a 0xe6c49b4b15872a 0x382258acb1512de))))) (q (q (q (q (w 0x2ed621a8437066e 0x32560a981371629 0x374a654c73f1599 0x4da6e5c23f0d06) (w 0x1bfc0914deb82a6 0x251c75e89489ce3 0x1bcc2a585670aba 0x54c735894f0e7e)) (q (w 0x2bac4a74e758742 0x39ac73a894d0cc6 0x1bca73ac3a102a6 0x39d449b83a31556) (w 0x260a73fcdeb192a 0x2aac37886631d7a 0x159c2ae897d12fe 0x24dc1d18e7f0a96))) (q (q (w 0x325664a8deb1cea 0x1c2438385a51959 0x39fe67783889ceb 0x3a061438407070d) (w 0x2cd254ac2a91529 0x3a1e3418dcb1596 0x1c1a728c2331ca1 0xc6435f4e938d0e)) (q (w 0x171c50f4e958d06 0x3a543bc4e998b96 0x137452388811746 0x372c743885d10c2) (w 0x1afa3bcc6a30cb6 0x29cc38f4e9595de 0x3a761fa838694e7 0x39ca74fc68f05e5)))) (q (q (q (w 0x2d343854e73867e 0x228475883b49d43 0x61c00a800b093e 0x22862e58d86830f) (w 0x16160e585850bc9 0x33426181970311 0xb416c82df0766 0x1ee03d800b0076)) (q (w 0x316c5638e2f10b1 0x3a8e3fc842c85b3 0x68c15a8c2b034d 0x139c05f80cb0192) (w 0x2a205fc47f096e 0x1a4037885908ea 0x286c2c6870b017e 0x2d842888933089a))) (q (q (w 0x140c33483591146 0x17ac275854f01e2 0x23c42958b0913fa 0x18e205fce8102a6) (w 0x8c50c86d70cb6 0x296c12b8229161a 0xc5c18f896d056a 0x154c147842d078a)) (q (w 0x2ac02881e513f6 0xe241e984090152 0x5840b38125025e 0x209451a8763146e) (w 0x13ac23680bf1052 0x23c44fe85530a56 0x54c09b80f11d02 0x283a05fc1e50cd2))))))) (q (q (q (q (q (q (w 0x19a44e480bf190a 0x3b6205fc6691db2 0xee44e444758cd2 0x2fe05f812308ea) (w 0x1c2c19982dd11b1 0x9c42c682ad0562 0x290c518837f1aae 0xf4c3c187850452)) (q (w 0x2e1c54c8b8106ce 0x372450786eb0262 0x286c499812312da 0x7941e383b9078a) (w 0x54c09b86691392 0x23c44fe855301e2 0x11d405f899f068e 0x11d635c866e817f))) (q (q (w 0x27f400c801710b1 0x1ac0a881708cdf 0x9ac1b748d98132 0x2d5e5ab81609857) (w 0x3a9609885511b5d 0x12aa755c68b0e0d 0x38431c863701da 0x1f4c3e38ac9177e)) (q (w 0x9b41a3820f06fe 0x8a447789e3130e 0x12ae4a8839b1432 0x5ba756c2c50769) (w 0x3abe092805101be 0xdfa758c0d302e1 0x1e461a380f10f22 0x389e02c80571c4d)))) (q (q (q (w 0x3b0632f832b0531 0x203c40c846b1a69 0x3b1e110828a9a6b 0x13b427787571a69) (w 0x263e03e898e9a6b 0x33f61e28cfd1435 0x19be4fe800f0cdd 0x1c82236c04f08d9)) (q (w 0x3f409e4721809e 0x31864b08c60827b 0x352a68bc1071a2d 0x1bf43cb4d4b822a) (w 0xe0e37283828f2f 0x3462211c6670845 0xe4c5df4d198746 0x2c260098b08977f))) (q (q (w 0x2b52070c3a101c1 0x22e45204ad58552 0x3b5e147817e9483 0x35fa59fc043167d) (w 0x1ce40d94d7f8882 0x114e21e84529db3 0x3a62747c0111d1d 0xe543c84e998996)) (q (w 0x226656888988f23 0x30ea641c4cb1905 0x132c60a4c3b872e 0x2a263708a88982b) (w 0x36ca6bec0431af9 0xe446fa4db38dca 0x390e3748e429beb 0x9d26fec6eb1bf9))))) (q (q (q (q (w 0x132c7084275808a 0x2a661ca8a989c23 0x379a631c4c718c5 0x127c6ed4de7899a) (w 0x20be2a9882e9bb7 0x389a693c6cb1a4d 0xd44e64e278082 0x27363308d0a806b)) (q (w 0x30f2685c6e71bad 0x13343504c3d8736 0x35162658d448d43 0x340a149c39b0525) (w 0x13747164d038996 0x11d626384749baf 0x30b267accff19e9 0xe6c6294c2d99e6))) (q (q (w 0x269e2e589a698a7 0x2cfa0c3c011030d 0x10fc74c4b3f8882 0x33161cb8cc49c5b) (w 0xd2417c6eb105d 0x96c623403588c6 0x311e21f8d4484b7 0x375a681ccff1a05)) (q (w 0x153475e4d4580b2 0x2a1e2638a869baf 0x190a629c65f18a5 0x1b743214e999aea) (w 0x3af60c1858a8c87 0x195276ec1830349 0x1ba413e8bbf1976 0x1b941be4cbb8c2a)))) (q (q (q (w 0x3b7e3ed886686fb 0xaba65dc65d1975 0x1f441c04ee18182 0x2ae45a94ee382ca) (w 0x93412f888e9dcb 0x2b1c717888e9dcf 0x8ac3a64ee998b6 0xf744cd4eeb8472)) (q (w 0x1e0409d4eed9432 0x18bc15047818eea 0x2bfc28781550c66 0x2ff2317c4eb1aae) (w 0x19d41d8463389fa 0x3bbe0c183b297fb 0x2212778c2c105d5 0x2b4a779c0ff049a))) (q (q (w 0x1640b24ef59462 0xc0438c4ef783c6 0x20c1794ef98e3a 0x3bf60c181a29df7) (w 0x194277fc2cb0769 0x1cfc4ce4f019c5a 0x1b7c2ae85009e07 0x267468d85031cbe)) (q (w 0x41c781818d1abe 0x3c0e3518c929cbf 0x8a472f899f16fe 0x25543418323043e) (w 0x19841b481111de6 0x39744cd8ebb1272 0x63462d836b1abe 0x397e1fd83b096ff)))))) (q (q (q (q (q (w 0x2dfe5bf8b9f1329 0x331c385868d0ffd 0x1c6435885fa9d77 0x320a358c6fd0b8e) (w 0x31ea779c32d063a 0x3c42884f0581c6 0x365472883669e0f 0x60c5954e5181e2)) (q (w 0x16842d887fe9e13 0x272439b89c29e17 0x1c1c25e87089e1b 0x149a788c7311e1f) (w 0x148a789c45f0226 0x2d4a78ac4570b66 0x18f476fc3471dbe 0x261450b899d0726))) (q (q (w 0x197c32d894c9e2f 0x3c6e31186de9e33 0x3c767848f150032 0x296278fc6910031) (w 0x27840544a59849a 0x248c54a84070436 0x248e1618013002a 0x3c86349868b0031)) (q (w 0x3c8e78485b50e16 0x398418a82e90cf5 0xed40e1885f082e 0x6456d8b2d0c46) (w 0x4c784808500fa 0x79448842e98586 0x3c9e1a38bb29e4b 0x10b278fc6891e3d)))) (q (q (q (w 0x155c78e4f259e4a 0xcac4a54f2989ea 0x240c1fa87449e57 0x2f3c50b4f2d949e) (w 0x24da5e7c94f133a 0xcac4a74f2f8656 0x3c7c1784bcf979e 0x14640d34f31849e)) (q (w 0x11b423e85198a3a 0x3cce05480c30196 0x4c1758e6115ae 0xba41da81c31e52) (w 0x3c7436e82c30762 0x11b423e4f358ace 0x2b5c1838f329e6f 0x29b45e74f338ace))) (q (q (w 0x16a42b48a6d938e 0x19f456d8aaf10be 0x185409884aa8ad3 0x283c48986eb04fa) (w 0x29ca255c99f1432 0x284c50685cb0d46 0x29b2255c94f0956 0x279458c84ab07f6)) (q (w 0x12ae11483d30a06 0x263c2558f2d1245 0x11b424086590ad2 0x29647918f3709ae) (w 0x2bcc0068f091e62 0xbbc33e8f350452 0x3ca41da81c31e66 0xec417485190026))))) (q (q (q (q (w 0x12ae2b38f1d0586 0x285c5a18a811965 0xf4c5098a1b130a 0x15a60628568931f) (w 0x2832539c5a90c19 0x17a4539867d131e 0xbbc28c84ab0ad2 0x2bcc79a82291e66)) (q (w 0xed40e182e91e62 0x3ca478e82c30762 0x4c7848a591e46 0x3c8c579894f0ace) (w 0x102c0368a6c8a33 0x3c8c28c8b2d07f6 0x2bcc7848f3114b2 0xbbc33e8f350452))) (q (q (w 0x3ca41da81c31e66 0x3c741d882e90026 0x12ae25582c30ace 0x248c28ccf17129d) (w 0x8a41e9874503f6 0x3c247988f190cfa 0x65c0c98529089a 0x3ccc17784ab0862)) (q (w 0x3cd479483b50386 0x3c741d882e915e6 0x296479182c30ace 0x102c28c45698026) (w 0x8a41e98f230ad2 0x3c247988f190cfa 0x14a42268a5915e6 0xbbc25581970326)))) (q (q (q (w 0x4c79481c31e66 0xed41d88f3505d2 0x1bcc16185671e3a 0x16cc26144ab8ace) (w 0x2fa419d8b1e8a33 0xba461345698026 0x9c4309822685d3 0x301a113c2990c6e)) (q (w 0x10b22f4cb51153a 0x248e3fc888119a6 0x1aba4c7c7470ec9 0x6433d87070e46) (w 0xc1c10f8f090b6e 0xba417782f10762 0x17a2391c70b0586 0x240c1d8899d07a6))) (q (q (w 0xc5c18486af14db 0xe741ee85e88613 0x156c2d6860c8bd3 0x30546418a0d1426) (w 0x2ac06580190946 0xec442f867b15ae 0x1c7c13d86fb0b86 0x291c53f8e89057a)) (q (w 0x1a8c4ef88eb043e 0x286c2f4899d0dc2 0x6144e3839d14da 0x9344c28247129e) (w 0x4c7848f31142e 0xbc411482ef062e 0x2b4a065c2e90586 0x3c942fc857315ca)))))))) (q (q (q (q (q (q (q (w 0x130c2c685ad1426 0x26141ce842d039e 0x19ec00c44c389ae 0x1b0c22684c28c1b) (w 0x207c42e887d0c72 0x32c3d387c50fea 0x185433084ab140a 0xe745368a1b0d46)) (q (w 0x91c4a78185138e 0x3cc450b824d130a 0x183411482ef062e 0xb0c17482f1043e) (w 0x26745b880131e12 0xc245368a1b0bd2 0x26144a789c7073a 0xc5c0c28723142e))) (q (q (w 0x8a410d824d048e 0xba479882f105de 0x32e0098f090586 0x91e3d48ac91965) (w 0x22045368a771435 0xe74123822710c2 0x89e33082c30476 0x91e36b86c906f5)) (q (w 0x285c11383691309 0xed2113c9c7062e 0x89c4a7856902fa 0x3c8433e818505ca) (w 0xb0c1748f310196 0x2dda0c2c0131e12 0x3c0c65942278e8a 0x29b450d82e58cc2)))) (q (q (q (w 0x19f44e3832b073a 0x2fa44a78f31142e 0xbac12689850452 0x3c8416182e9030a) (w 0x32ca184cf090196 0x3c45df87cb146e 0x32ca261c99d1222 0x7e421983d31dbe)) (q (w 0x26741c9867d0986 0x9344c283091d3a 0x2fa4175894f0436 0x3c845028a17030a) (w 0xb0c1748f310196 0x25ba0c2c4ab1e12 0xba67338973072e 0x1c6a184c6e312fd))) (q (q (w 0x335c3a944c3914e 0xe0436683788ad3 0xe0654e8b5086f3 0x17a621685f90d89) (w 0x183650180f1121d 0x582391cf031ba5 0x3a040544a6d8362 0x13646b84a73951e)) (q (w 0xfec50d8b351503 0x277c4fb88eb07a6 0xa9659282a4955f 0xc9c71a8a13155e) (w 0x6144b58013062e 0x37245064aaf93f2 0x21f453f8b4315cb 0x2a1258cc6a30d7e))))) (q (q (q (q (w 0x1a0c50b8a858496 0xf4c58c4b1f8cfa 0x12ec34c8a1317fa 0x2dcc32386450e86) (w 0x372c50b824b0cca 0x2c7c35f887f1592 0x1a8c563898512d6 0x375456d8bb49633)) (q (w 0x2b6c5fe8698964b 0x191c73984590c8a 0x196432d8a170496 0xa92323c9f90026) (w 0x199473942a58026 0x2b246e58a170496 0x19941584699914e 0x194c50b82710496))) (q (q (w 0x13643678a471d0e 0x2abc6b8871b10fa 0xa941e98adb0d32 0x2c6418b83270632) (w 0x284c50d86a30c8e 0x1ba459287430e72 0x2bb4563899d130a 0x277c4fb88eb0026)) (q (w 0x27e40c2896b163e 0x92c33282a2854b 0x372c32d8c928547 0x27e40c28b068563) (w 0x271a323cac7130a 0x320a152c647054a 0x1c7c5118a130df6 0x2ac71a86a3057a)))) (q (q (q (w 0x2b6c2098a1b133a 0xf144e38e5f07ea 0x645238a7f0946 0xf4c0c1817d10ba) (w 0xec41da8dcb0cb6 0x18841128623142e 0x23ac00982a50c26 0x27e40c2896b13be)) (q (w 0xac2152cac7130a 0xf144b642b18d06 0x140429b86f28c8f 0x188c33886df0e4e) (w 0x2abe3988df88d33 0x25b258ccac7130e 0xa9458c83c5155e 0x27f439887269633))) (q (q (w 0x6258fc4d509a6 0x1c1c38485a50d32 0x543988f111522 0x61458c4699963e) (w 0x1a5a58cc2a5163e 0x8841638b718546 0x60c2d283b50e16 0xac2163c1850032)) (q (w 0x37242804bcf864a 0x3b8260ac01515e6 0x47c0d3820b15ae 0x3400a866917be) (w 0x2bc25efc41b0026 0x5f45ef85230dda 0x87c11283b1076a 0x12dc60a86df0446)))))) (q (q (q (q (q (w 0x1cf438584c10976 0x2b1c2498f0f0b6e 0x1b7c24f8c1497bf 0x106c5ef82c70c46) (w 0x305618a86ae97bf 0x1cf4649c5af0e11 0x2dc61428b7099a7 0x27b46eb8af313d1)) (q (w 0x2dc434789f51b92 0x2dc62478499014e 0x105c61383c512c1 0x1c3c20d8b711cbf) (w 0x2b1c4bd80a7014a 0x2dc65ef8cd313e2 0x2f7e6eb8dc913d9 0x397a542c6211509))) (q (q (w 0x27c44f489f517be 0x106c05280a712f6 0x30541d84bdf8e1e 0xb1c31182cb0cf6) (w 0x16d42db8a8517be 0x334c5638b710e16 0x3af2542c70f0836 0x2a1458c4b718b4a)) (q (w 0x1cfc5924a85854a 0x3c40988e409633 0x4dc0288867157a 0xac42a5856711fe) (w 0x11ec5e3847f1b96 0x1a3425d84b7138a 0x1a8c4ac85b70e16 0x2bcc2804bdf8cd2)))) (q (q (q (w 0xb1c24f86230dbe 0x5423689c117be 0x262c5638973030a 0x2a025efc0131632) (w 0x3a1c1938a8194fe 0x374c32d82b110ba 0x19f43438229138a 0x105c33d82f51cc2)) (q (w 0xec40be83d3182a 0x233431182cb076a 0x1a8c38789b71376 0x1de41f78d708597) (w 0x2174193831914fe 0x1a344e28dcb0562 0xb1c25185b70e16 0x262c5ef852b0596))) (q (q (w 0x26ec466818512b2 0x270c5638973136e 0x4c58c86a319a6 0x217418c8a80858f) (w 0x196c6e582b11d0e 0xa8c05583d3138a 0xa147408a73102e 0x334c4e186a3058e)) (q (w 0x26ec466818512b2 0x4c58c8973136e 0x1a644e44285958e 0xa160098b19050a) (w 0xce41da81970871 0x1c245b986970586 0x12644de873f0e0e 0xa945428285091e))))) (q (q (q (q (w 0x16d478389e8832f 0x11d435e42858b1a 0x4a41bf42a38d7e 0x34c3f942a586a6) (w 0xf7452942c78716 0x2b42165c391068e 0x1004396462380e2 0x1cb61c98c068d33)) (q (w 0x11ec568845f00e5 0x134404e84cf0ace 0x8ec1c9829c8ef3 0x294e57889e8902f) (w 0x1a6626984d50d31 0x1fce126825f0fe5 0xde2539c2551df5 0x79c3ac4a8184fa))) (q (q (w 0x16c3b48754950b 0x2f7e05681d51633 0xb345a7821d06dd 0x29424c83b10766) (w 0xee44d44c15814e 0x25ec70989269c83 0x123c4b083c50792 0x397e4de84970932)) (q (w 0xbe23d802f00e5 0x27c2730ce8d13f9 0x249c66988a91246 0x1cb41e389f90faa) (w 0x1264247865f0d46 0xf741ce832b092e 0x2062746ce611ccf 0x36643614edf8d02)))) (q (q (q (w 0x1a3c65989f49b33 0xe1a770c7070cfa 0x48c1d88efb9d8e 0xa3c05383d307ae) (w 0x248a781ce8d1326 0x27c442e886114fe 0xf1c4938cd31dc2 0x3c0c4fc83c512c2)) (q (w 0x1264247865f0d46 0x3b861ce832b092e 0x3b844fe8c351c81 0x134c26a8e8d1326) (w 0x30d65cd89f089ab 0x2ecc3ea88a91685 0x39ec0914e41868e 0x2c3a746c9ed18b2))) (q (q (w 0x29c0528e9d1982 0x27a47288cb29dc3 0x1bcc331856713ea 0x272c46a84c515d6) (w 0xd244fc84d5137a 0x28c45648ee11352 0x3a3445788a70f9e 0x26f41478e411326)) (q (w 0x15440a98e6109aa 0x26a64f68b9b13e2 0x241a720cdd713e9 0x15744d48e8d96ee) (w 0x118403949a98de6 0xe1a568c47b15a2 0x29c05283891982 0x3b8614781530a56))))))) (q (q (q (q (q (q (w 0x3b8230cc6190ee5 0x27b23b9c9a907a6 0x1bcc3b98ee18aba 0x27a40788dcc8ee7) (w 0xd1c2a5856704fa 0x264c3728ee10262 0x2ef411a83cc9b9b 0x172c078882f170e)) (q (w 0x15742b389ed13d2 0x373402c8d1d0fc2 0x264c1f388d5098a 0x1f842b689f08fc3) (w 0x398426a86f30ee6 0x3a3226ace8d1352 0x27a226ac4d50742 0x159c3b9c6631c82))) (q (q (w 0x241a3f0c6f30de2 0x1a644de83a30ae6 0x3b8437987e113fa 0x41c1b847e18de6) (w 0x264c1cd8e8c9353 0x27b23f0cc350fc2 0x1dce2ae85670ee6 0x1bcc3788b9b13e2)) (q (w 0x10e234cc69913fa 0x27e41a08709033a 0xda462d836b0fe6 0x123c2e5882f124e) (w 0x125c053809d0932 0x27a44f68e61051e 0x25ec37985670aba 0x241c34c899309aa)))) (q (q (q (w 0x2ea461ac9f116ee 0x18546298d569753 0x182c4fa81cf0b1a 0x134c2b68b6d0c22) (w 0x264c46a84c5099e 0x2ee44f6854f0d32 0x2ea44f480eb186a 0xda2305cb77120e)) (q (w 0x38d462d83410fe6 0x123c61a860b124e 0x125c053809d0932 0x135626a897b051e) (w 0x1dcc4fe86c713f1 0x1bc45cd89f109a6 0x290c4158dfc8c17 0x241c34cca7d0fea))) (q (q (w 0x39842e583dd0ae6 0xcac3f0860b1326 0x2de44f684d5137a 0x13563798b9b13e2) (w 0x27e2305c10b06e1 0x1dce26a86c78e7e 0x248a163c28b058d 0x3a2443687e19152)) (q (w 0x9f43518c4b13ea 0xe5c1ee86e50cbe 0x1dcc4de832b1326 0x1cc44fe873d13e2) (w 0x2e4a5b6c4d513f2 0x249c5d4c4eb0b96 0x3fc4f489ed1d0a 0x37c081854901f6))))) (q (q (q (q (w 0x2db41b4836b0fe6 0x1cf439889f113fa 0x1264269848f13f2 0x26f426a84d1092e) (w 0x2d3c38545498ee6 0x86c1c38415076a 0xdac01b826b043a 0x1a5c05380a506d2)) (q (w 0x30da3f9c499091e 0x1a0c3f98993072e 0x26f4195828f13ea 0x1cc42a489610ee6) (w 0x1b3c66547f389aa 0x1c2c0f2867d198a 0x48c72f8c15120e 0x105c1cb83dd18da))) (q (q (w 0xcac05380a51326 0x27c42a48773137a 0x135439889fd0e7a 0x99416345498cbe) (w 0x15241b48e5d06d6 0x27e414780a70fe6 0x1cfc1e389bc814f 0x249c053897b09aa)) (q (w 0xb1e24784970932 0x3082247c5711565 0x126626884d30ac2 0x5ca163c2c713f1) (w 0x26b44f4454980ce 0x25ec6eb82e50ee7 0x26f419582c7014e 0x27c433189f50e7e)))) (q (q (q (w 0x27e437a84d50e7a 0x258639889f88fe7 0x13543f989ad93fa 0x2db67228a968fe7) (w 0x13523f9c5730fe5 0x1cfc4de4c1592c2 0x214c2fe89f903ca 0x27a42758f071046)) (q (w 0x30544fe85cb0ace 0x241c053897b09aa 0x27e2610c54b0fe6 0x308461ac9f10e7a) (w 0x198c5684c2189aa 0x2742678ad19842 0x30863f9828f09a2 0x1ec4518862f0ee5))) (q (q (w 0x213c42d88511056 0x79437185cb0bfa 0x26f44fe85510656 0x1cf439f873113e2) (w 0x135461089f513f2 0x1fcc48383a1058e 0xb92317c0a712f6 0x135439f89bd0656)) (q (w 0x25ec60a89fd0c5e 0x27d2317c9f9014e 0x274267862f15a2 0x18be3f9828f09a2) (w 0x379a3b9cc3509a9 0x29fc3c3871f1a32 0xf4c53e87f50ff2 0x3274092812f0712)))))) (q (q (q (q (q (w 0x27e439f89bd0656 0x27a4078858f0b26 0xe8426a89cb11aa 0x154431780a712f6) (w 0x172c37187f3120e 0x1bb43bc8ad18ee6 0x1de63f984d5051e 0x133c331802f15ed)) (q (w 0xbe2f584d1013a 0x29fc57bc6d119b9 0x113431c885d170a 0x1ca5c2c6150b96) (w 0x2e1479b85290226 0x27d4330823b15a2 0x2742678779005e 0xb1c053897b051e))) (q (q (w 0x1dcc2a8862f0b1a 0x26b44f687f3120e 0xa1474a402f89aa 0x28c4437865f0d46) (w 0x13a45c087850f12 0x15742a3814b024a 0x125c20d832b0e8a 0x25844fe80f1058e)) (q (w 0x1354053897b0742 0x298c4f485530bd6 0x126448384d109a6 0x1b1c4de402f805e) (w 0x135461a84d5005e 0x26f473389fc805f 0x264c4fc873f0e62 0x1354053897b005e)))) (q (q (q (w 0x2760fc8432805f 0x1b12053c27d1865 0x20c0d2428589b6 0xbc6cd8944858f) (w 0x12660178944892f 0x1e00387a30485 0x296a121cdc90931 0x7fc34b44cf8042)) (q (w 0x1bf450f8ba289a3 0x2c7c4fc44d38df6 0x136e3408c8289ab 0x1c1a317c6690931) (w 0x18bc57546c78e7e 0x2b246e5477393f2 0x1e8e6cc842c8ef3 0x188a121c24313d9))) (q (q (w 0x188e24c86690ae6 0xf7444a8a6b1685 0x163438547f38b96 0x2d0c45688570bfa) (w 0x15340f285cb13f2 0x26f41218623120e 0x25ea4a2c4d50ee6 0x326464d849701e2)) (q (w 0x375c1c489f5024a 0x172c29580a507a6 0x153427581e5026e 0x241c3f989930932) (w 0x1dcc4de82430c46 0xa0c32940a589aa 0x1e9437d861b0f3a 0x4bc2c7875518c6))))) (q (q (q (q (w 0x18042fe80b70d76 0x20ec21684250a66 0x19f451a883310ae 0x251445788ad1156) (w 0x15343f980a51686 0x272c46a84c509d6 0x4dc35185cb005e 0x188c48381e50932)) (q (w 0x1dcc4de84d50486 0xbe24c866914a6 0x27e2052c5cb1345 0xbc4f8862f1562) (w 0xbc37084d4805f 0x16842d88926805f 0x168c69442438b6a 0xa0e50289310b66))) (q (q (w 0x125e2fe84a70c01 0x12664b18cb51405 0x26744ca85b51235 0x131627a8ba4894f) (w 0x48a26ac3c71255 0x1a6c6da46238772 0x1dce52f83668c5f 0xe223d2c4fb1d79)) (q (w 0x113451c47f38862 0x1b3471c852301be 0x23562ab84f50d92 0x2e02483c6e31419) (w 0x19ba4a2c0f1073e 0x1a2c34989330306 0x1c24385873119b6 0x3c442db893292c3)))) (q (q (q (w 0x26e40078d0c92f7 0x25b24c9c02f1832 0x264c66d8bed0e52 0xec44b08c0512f6) (w 0xf1c1dc81230766 0x48c1c28c27078a 0x1f3c5b149618772 0x3c1c337882914ba)) (q (w 0x1b342c6897b0b4a 0x3c437089330d96 0x268e1e0812292f7 0x1a2c48b49ad923e) (w 0x1c1c669859d124e 0x39524dec7091e1e 0x24c24e5c02f180a 0x118c29449e99892))) (q (q (w 0xb3c09149ed8226 0x27c658389c6859f 0x62a4facb3b0a85 0x62e0cf81a70b06) (w 0x262a4fcc68b0cdd 0xbc0f849fd8dd2 0x2a601780a883e3 0x217a50fc02f15b5)) (q (w 0xbc582485f805e 0x7d601781f49473 0x2b52529c02f17b9 0xbc5884ab1805e) (w 0x2b560178b2c95a3 0x2fe256bc02f15ad 0xbc00c4adb805e 0x275601789d48033))))))))) (q (q (q (q (q (q (q (q (w 0x26e2582c02f1759 0xbc00b49b9805e 0x3e017800e802f 0x35021ffc02f07fd) (w 0xbc76c4b11805e 0x6ce01781b2963f 0x13c2596c02f1c11 0xbc5a544f1805e)) (q (w 0x2d8e0178c969697 0x3a3a566c02f1599 0xbc5764b85805e 0x2eb60178e5a95db) (w 0x32a25eec02f1cad 0xbc5da4bf9805e 0x12ae01784aa976b 0x32a0c2c02f0309))) (q (q (w 0xbc43440cb805e 0x30560178f1e90d3 0x104a610c02f1e41 0xbc5924413805e) (w 0x11743218ba4805f 0x5360a685408c87 0x24d2592c58d0bfd 0x265a604cbf51812)) (q (w 0x1b9c5064c338dce 0x30ce3748c32986b 0x282a624c4f707c9 0x1b9c4a44c538dce) (w 0x12840078d0c992f 0x16c46384ca9802e 0x3466374899a998b 0x26726a0c6e91271)))) (q (q (q (w 0x1b9c4ff4d998dd2 0x281c3988a049b37 0x24cc2da88d49b6b 0x8ec37383c7141e) (w 0x286c50c83a118ee 0xa0a6e6c6e112a2 0xb3c46a840b1832 0x1b9c11d8a0d160e)) (q (w 0x253c1a18a17078e 0x37343988739138e 0x36d457886590cc6 0xd9a1a1c6e106b2) (w 0x33f43fb823b0f8e 0x1f41e9897b14fa 0x25b4091885f12c2 0xcac1e289330772))) (q (q (w 0x286c1d08c77078e 0x1b8436688f112a2 0x3bea46ac55301e2 0x2c1c205890300aa) (w 0x1cc439c89c7059e 0x284a1a1c34311aa 0x286a46ac7310e6e 0x25ee46a8961971e)) (q (w 0x283a1a1c6e10686 0xd0c5ed4b8f8dce 0x1cc46cc4cfd8dc2 0xd0e1a18cfd1b9b) (w 0x33f63a187391429 0x25ea704caf30685 0x2b9205fc6e1017e 0xd0c05f87310dce))))) (q (q (q (q (w 0x2fe3708e091b6a 0xf921a1ccfd1e19 0x227267ec5a50d16 0x1c243458e098b4a) (w 0x28542d789329c6b 0x395605f8da49c83 0x3c4288823b0ee5 0x1b346cd8c53192e)) (q (w 0x1bcc2a5855d0d96 0x19a405f87090b1a 0x2fc3788e551012 0x1dce33489508d9b) (w 0xe8409b855d192d 0x2fc37981530d9a 0x1bcc2ae8c348d9b 0xffa05fc6cd017e))) (q (q (w 0x211c2eb46cd96c6 0x2d165a28ae0908f 0x2d8e025804f0a89 0x24ea629c1371cd5) (w 0x32d44ac493b8772 0x27b62d989ec992f 0x366e2d8868d0e09 0x128400b80190889)) (q (w 0x3c00c801a9cab 0x13f436f4e57802e 0x16c42d0866e9cb7 0x13d42aa8f149cbf) (w 0x399e2d287089cc3 0x6940dd80bb0415 0x90c1414e8d8342 0x1a1c32442438a06)))) (q (q (q (w 0x2bb40268e9c8c93 0x16942db87fe809b 0x26fc1dc89aa95db 0x3a5639a8b449d1f) (w 0x26b41e383b91239 0x26b63998726923b 0x2e3a76cc6e11225 0xaa442f4b8f8dc2)) (q (w 0x16d477dcbe71dc3 0x24ac4b281230212 0x27041e383c50772 0x26d40fb885e9e07) (w 0xf141dc893312da 0x3b6437089c9078e 0x11cc0278171017e 0x15840a286f509e2))) (q (q (w 0x3b6605f8ed9171e 0x1c1c2d2868b1951 0x23f40c287091e1e 0xf141dc88f311ee) (w 0x1b8c4854ca9878e 0x2ee45cc85711226 0x2ee676c80bf0e7a 0x223a784c0bf1221)) (q (w 0x5140b68e6d01f2 0x1b8c0fd8185141a 0x286c16789e913e2 0x3b645dc8f090ae2) (w 0x244c37288fa83f7 0x1b9437189969773 0x1b845ed4bd997b2 0x7dc0b941fb83f6)))))) (q (q (q (q (q (w 0x39b603680a897b7 0x242a5edc06d17b5 0x15cc6d14ed98dce 0x30d405f8ed91e1b) (w 0x3c562b08da2986b 0x30d405f87311952 0x3c5e04d82089953 0x51478ecb1d059d)) (q (w 0x32a66548c351e12 0x23fc0a28f151e39 0x7ec05f8c351952 0x31a63348c68986b) (w 0x3c22654c5b51c35 0x1bac485855d1b46 0x183a70dc0bf11f6 0x193c35f4dcd9b9a))) (q (q (w 0x21843d888811bf6 0x19f431b832b10ce 0x1cc458587070cb2 0x346411d86c91b32) (w 0x386c2b089fd1b9a 0x35040fd8e691866 0x1a2c72b41fb986a 0x33f449a464f92ce)) (q (w 0x1a2c5d649fd922a 0x5c00c887499fb 0x7dc0544d19801e 0x366600b888c9a83) (w 0x30d40fd8dc91865 0x2c0612b8b0083f7 0x286a619c1051a5d 0x1b8c5044907920e)))) (q (q (q (w 0x1b8450d4c35942a 0x7ee0fd87390e7e 0x2ddc05f8b791db1 0x7cc05440bf83f6) (w 0x14fc39741fb8406 0x2bee0a18afa9a5f 0x1b124c9c4a11325 0x373633e868f1a3e)) (q (w 0x366600780191b31 0x1fe2db807f034d 0x37270dc0f51725 0xc244c34ed98302) (w 0x45c6864309817e 0x1b8c4ff4f098206 0x27d406e4f15940e 0x21624fac4fd0292))) (q (q (w 0x67a78ec24d04be 0x4144474f1f8302 0x1a7c39d4f2181f2 0x31645358afe9e47) (w 0x3c7c6864c598b96 0x1024054805f0172 0x24ee49d89368173 0x17f278fc2cf1309)) (q (w 0x31744b84f2983aa 0x2c1c4c24b139626 0x31760418892960f 0x10c023853511bd) (w 0x3cb62e585308a6b 0x3cc62ca80f517f5 0x3cce38f85cb1419 0xdac07d810b1a19))))) (q (q (q (q (w 0x6a79cc2a91e6b 0xc2c1454f3b84be 0x67a79ec38f0762 0x68279fc18b0386) (w 0xf2448c4f418b4a 0xec27a2c9531e87 0x2a27a3c38f0442 0x300600881811802)) (q (w 0x3cf2736c0491cd9 0x16dc3374f3d9e8e 0x3d260f6819e9e8f 0x7a27a5c4210bf9) (w 0x2f9c05440b5816a 0xc2e1858ec683d3 0x3d361d88ec7870e 0x18e2261c7bd0985))) (q (q (w 0x1c44329486390c6 0x1aa46414f4f8d9e 0x35021aec71b06ba 0x96444941ed83da) (w 0x3e400d4d418492 0x13544bf4f51820a 0xef41dc891889ab 0x6f478b84149ea7)) (q (w 0x3c5e53d871e882b 0x303a68ac5c71a29 0x6fc0b54c0f839e 0x149c2bf84710bca) (w 0x2a2c27a85430a4a 0x304558416b828a 0x6fe0a2816f02da 0x2a473683690241)))) (q (q (q (w 0x34144821b0812 0x322c1c58389002a 0x1b7a090c1450552 0xe2c1548d0d0446) (w 0x3d22111c14509ea 0x16141d9428982fa 0x1616055885e88e3 0xed42c4c5890a01)) (q (w 0x6c42994f498dbe 0x33162d08cc49eab 0x2a40fb80b902e5 0x1d6c02a82a91e9a) (w 0xaa468640b9830a 0x5142784f57830a 0xee47978c4489e3 0x1bfc1eb8171039e))) (q (q (w 0x484278812308e6 0x2a2622c6f5028a 0x1d6c7a6840717b6 0x25a27acc2a917b7) (w 0x25944b18dd70cc6 0x41407c83c51eae 0x260a7acc6f51eb2 0x3d6e4bf8dd70cc6)) (q (w 0x1bd47ac8f5d92fa 0x48c1dc8f5c9eb3 0x3d866eb892e9ebf 0x15342758e1b0cc6) (w 0xf1c4944e1b8b96 0x3d7426a8e1b1ec7 0x311437a8f5f1eb2 0x311641d8ba289ab))))))) (q (q (q (q (q (q (w 0x7ac33188ab1306 0x484278812308d2 0xe744be8f5b0dea 0x13562b986f509aa) (w 0x198c4558c451299 0x13c4091846903d6 0x253270dc6f50242 0x386c4a486631bae)) (q (w 0x15cc26a89470dea 0x386e41388ac89ab 0x5ac6ff80fd0445 0x2f6a0b5c14509ea) (w 0x2eea111c2a90212 0x9dc01185f91afe 0x2f4431c86c304e2 0x2b24437842d1bf6))) (q (q (w 0x19fc3408a350f62 0xb9445788a71156 0x185419586a31686 0x22d449288bf07a6) (w 0xe741e38f4d125e 0x196478182230b96 0x22fe3118abf0cc6 0x2d3422f8b2b0889)) (q (w 0xe2c3858f37027e 0x1b0c138867d09ae 0x20ec4378e890d7e 0x10245a18e6d1156) (w 0x3d344a983d3080e 0x25fc46186590792 0x198c4c186a31e5e 0x2cae1118919157e)))) (q (q (q (w 0x29fc7448a9f1685 0x3d4a5a6c6a3148e 0x1bfc544867d14e2 0x3cbc2e58b2b0246) (w 0x15cc0b588bf12fe 0x2c9438548bf89aa 0x2452544c67d0d72 0x15cc1118b25878e)) (q (w 0x135445f89371276 0x88e26a8a4f0e8a 0x27046eb86631389 0x15cc4df86f50242) (w 0x2fbc66e44d58446 0x21b43de88a909d2 0x13c42348ba310d6 0x287245fc615028a))) (q (q (w 0x185445f89c109d6 0x1bd43518663138a 0x268437f83490ae6 0x88c4b989bf09aa) (w 0x19ec5a78d7489ab 0x16c4638889b076a 0x1c2c35784090b42 0x256422680551e9a)) (q (w 0x374c6e586390cfa 0x24f411d8b4d10ba 0x29c448e46af8c2a 0x229c5648dd30cfa) (w 0x1abc4d086ff19ba 0x24f433189c50476 0x172c37a865912e6 0x15cc26a816b1382))))) (q (q (q (q (w 0x293a0b5c2270446 0x8747a442238e8a 0x48400a8369043e 0xef449541219e72) (w 0x11cc20a8170844f 0x1bd40a284f10712 0x13567b0892888e7 0x1352278c54d1505)) (q (w 0x198c2398227077a 0x384c37a81210246 0x2702113c57302d6 0x11cc26ac9c51bae) (w 0x48411389bf0cc6 0x5ac37a8e131742 0x6147a8416b8ae6 0xf144d789670172))) (q (q (w 0x26041e3892d0772 0x2e60b589c30ae6 0x24b409083bd135d 0x15cc05c8e131742) (w 0x5ba05cc16b1386 0x2f2a0b5c13f01f2 0x1240b742278212 0x1174333848088e7)) (q (w 0x22fe3518bce8d5f 0x14ca50ec1990769 0x2b0c05c4a8395ee 0x4fc0b740b98ae6) (w 0x1b3c66e4af781f6 0x2cae5238a7f0ca6 0x1bd25a6c2631865 0x6143234b4f8cb2)))) (q (q (q (w 0x2eee42c83b9136a 0xee44da4bcb820a 0x7dc32388f110be 0x191c5e581728c8f) (w 0xf1c499416b82d6 0x27242b9816b1797 0x384c0b5c0b9130e 0x113430a8862979f)) (q (w 0x13ac3318f371432 0x6fc1148609141e 0x2d3c1b6816f02e6 0x16542b986f30dea) (w 0x6fe05c8a151266 0xe240b881210829 0x32bc2884415828a 0x28644b686150d06))) (q (q (w 0x42c42c866315fa 0x25445a781bf01be 0x24cc2ca8af70dea 0x2f3c20a8a0f09d6) (w 0x281c2b98a1502d6 0x1054507854d0172 0x2854503816b179e 0x25b20b5c5730172)) (q (w 0xee46e589b510be 0xcac5e887a91592 0xe7447886631432 0x15cc028806d0dea) (w 0x2f2c05c89511392 0x5ac05c89c9130e 0x4841de89b482d7 0x27240b58e131266)))))) (q (q (q (q (q (w 0x1bd2090c0b90ae6 0x2e4090828f0ee6 0xbd405441218ae6 0x261c323817282d7) (w 0x4242b980b91392 0x11dc65441bf8242 0x2afc2b981bf17a6 0x261c4e48bcb0242)) (q (w 0x2e60908ba10172 0x26220dfc4fd1db1 0x221217ac3dd07ae 0x944426441584ca) (w 0x29fc772447784ca 0x114431c46479486 0x2626320870690c7 0x105a57bc1831e81))) (q (q (w 0x5040df4b4f837a 0x17f405a85fa9797 0x10561288414816b 0x3152542c1d51509) (w 0x29445c94bcf83be 0x14442778eea9727 0x220a5edc0f515a6 0xec407d810b043a)) (q (w 0x1c7a5f7c36b06d2 0x3e45e54c338d46 0x315605886029797 0x11c2163c105058d) (w 0x142c31c44719676 0x218e11e8862995f 0x35d6560803b0901 0x3c026bfca851031)))) (q (q (q (w 0x13c2388c6fb0e22 0x36041bd44f18b96 0x14346a386389bff 0x8ec5df80e501ee) (w 0x30c613e8c308a1b 0x98c76cc08314b9 0x1c2c4428ee595da 0x3c0634781851796)) (q (w 0x28c43318cc90a1d 0x19ec34d871f114e 0x2bb4275861f058a 0x3c0438589970b1a) (w 0x255434783b90246 0x316c20a467b878a 0x25ba20ac10706e2 0x19ee4ce84150cf6))) (q (q (w 0x25bc78083c512a9 0x32d2664c2f5082a 0x22141e289551dca 0x3443be874b041e) (w 0x2bfc28880e501ee 0x213c428882b1462 0xf844c688c51e96 0x13ac17a83d31b22)) (q (w 0x16347778eba81a3 0x25bc664899701a2 0xbd41e98153082a 0x83e709896e81a3) (w 0x2e433d80d11339 0x17f40e7854881a3 0x7543b84415820a 0x1bf435381e719ce))))) (q (q (q (q (w 0x2b2438e871f085a 0x216c4288a7f146a 0xb145764549909e 0x3e40c083b50342) (w 0x17f420a81cf110a 0xc345a7467b830a 0x3e46c883b50342 0x1ffc0c182c7110a)) (q (w 0x163438586930d16 0xcac33085490cf6 0xee44aa8123030a 0x263446283c50476) (w 0x19ee4ce820f1322 0xb1416f8aed0e15 0x1134041803d0762 0x1440c2850f110a))) (q (q (w 0x2f444aa80df0a12 0xf145188ac915a6 0x216c42887cf0f62 0xcac1e98d911e96) (w 0x332611d82f50cc2 0x215c5e88cd716d9 0x21fc44387b11592 0x1c2c33e83e31112)) (q (w 0x33242c685930b1e 0x26444c688c50476 0x198419583df07c2 0x266c33d899d041e) (w 0x3462b980b901a2 0x1ec42168bdf17a1 0xd9a107c32b146a 0x1c7455c86cf195e)))) (q (q (q (w 0x354233dcac90f8e 0x28d4107842d0bf2 0x35fa443c6610656 0x1fdc31c842d089e) (w 0x19ec36786fd0d4e 0x22bc66b871d0e3e 0xcac330888710ce 0x266c442823b003a)) (q (w 0x48c78081851796 0x54c1e283b912aa 0x265c4c8898d118a 0x2bb40f44b6d8a9a) (w 0xecc16282c102fa 0x221408288c70762 0x7a61e28955030a 0x2db41e982f51796))) (q (q (w 0x15344cb8e1312de 0x15cc05c80d117a6 0x2bb670982e881a3 0x37ea068c0b901a2) (w 0x54c3d8820f04f6 0x83e1958991118a 0x339c405846b1745 0x74107886710e6)) (q (w 0x266c442823b0cc2 0xf144aa8f01030a 0x265c3198991131a 0x7a417a420f8c46) (w 0x18cc2e3820f07a6 0x265c709896f0b86 0x34405c8bd30b96 0x265448d8aed0ae6)))))))) (q (q (q (q (q (q (w 0x22a438f40d18172 0x3a0f4c6a30faa 0x16dc041826314ba 0x301a107ccb50b4a) (w 0x60c00741e983d2 0x1c2c16386930d16 0x5a163c4150b1a 0x5a20ac1811d5a)) (q (w 0x67c0d080850b4a 0xed416282c1169e 0x264607c81811b22 0x22ac3ed883b0419) (w 0xf74351871f115e 0x1f825b6c0d115db 0x301c351865f0faa 0x1f86195839707ba))) (q (q (w 0x2f2e0c2820f088d 0x1b4c43688a90579 0xe5c1ee8b53041a 0x197c7a782bc841b) (w 0x22a43eb883b04fa 0xf741068bdf8faa 0x3465b680d1041b 0xaf45ef8a7b1c85)) (q (w 0x2d4a53dc6a30cbe 0x29ee5ef8a7b0da6 0x10b25b6c10b19d1 0xcac657c6a31986) (w 0x255457e8f349987 0x2212664c8c70792 0x33244b74885843a 0xd72664c0b9078e)))) (q (q (q (w 0x291c53f8d850d9e 0x1e8c3fa84dd09b2 0xcac2e585cf085a 0x70c0c4435d8d46) (w 0xec41da84fb1aa3 0xda410f821d0dbe 0x33240684d7f9e6a 0x2f3c32387f49993)) (q (w 0x3324106839707ba 0x19c01e40d181a2 0x374c31a8229089a 0x20c4a68f190c2a) (w 0x26444268105041e 0x10b449d8a89030a 0x39a41e2893506b2 0x2f3e0728c7a841b))) (q (q (w 0x290409c80f717f5 0x250c3aa877f179e 0x13bc09c4a419172 0x9145de4bfb89d6) (w 0x11ac00080e51746 0x31443de40018272 0x15347968d050c9a 0x1dfc3d08bfb0002)) (q (w 0x79c5428755101e 0xa0413f820d03aa 0x20ec1e2837d0596 0x1f6c564883310ae) (w 0x22b44558a350f9e 0x1a8c38f88af114e 0x22e449f894302a6 0x39a449c834707ba))))) (q (q (q (q (w 0x4e606889470172 0x10b2106cbcb1299 0x1bf46f3464d99b2 0x3cb25fdc71f0e3a) (w 0x28c4419850f17ee 0x135c5fd88a7115a 0x2fde2758d050bf6 0x4e606881391229)) (q (w 0x4e463dce13126d 0x1c6a09cc0d1122a 0xbba664cde718a2 0xb14345884d0106) (w 0x10b449a8317030a 0xf140004ebb878a 0x1fdc52387c70003 0x128c1f28ebb0fea))) (q (q (w 0x35c4406877f0f42 0x22e449f89430eaa 0xf1449a4ebb87ba 0x1e8c78c8bcb1dcb) (w 0x48c6318ebb065e 0x24fc15e81eb0df6 0x2f2e35183dd1172 0x2e8c49a820d1275)) (q (w 0x2f2c455883b078a 0x151c2a1846909f6 0xb2c092828104fe 0x8361ac894906fa) (w 0x83c2358ba31299 0x6143aa884d101a 0x109449a893b065e 0x20ec3fa83c5085a)))) (q (q (q (w 0x250c10687d71486 0x54c1ac83dd1172 0x39a431985cf0b8e 0x251c2e185cb1292) (w 0x1f3c000420d9272 0x1e8440f8829148e 0x1d54520880f0efe 0xb2c140827f150a)) (q (w 0x173c45c894306fa 0x17bc2f981e70b96 0x3c6422787108003 0x614426820f129a) (w 0x1b3c36881230a1e 0xf1415e81eb126a 0x1f54518883b1152 0xf7400087d30fae))) (q (q (w 0x39a410685ef0be6 0x18cc49c894702a6 0x31ec2e185cb1292 0x245405c85730272) (w 0x62b98bd301a2 0x77c55086d11725 0x8a46e941398b2a 0x10b435c820d86d2)) (q (w 0x35fc091427f83be 0x294c0bb804b0282 0xdd43ac81a9036e 0x203c13f8a2309ba) (w 0x2e8c744846908d6 0x2b2442b883b0bfe 0x229c45688ab146a 0x1a8c30a871f115e)))))) (q (q (q (q (q (w 0x1bd46338659129a 0x250c09c8e650a9a 0x77c0c683dd1172 0x21320bbc9470b2a) (w 0xdac6bf810b0026 0x2e8c2348540836f 0x22ac3de883b09d2 0x25346438615114e)) (q (w 0x48c1a786ff18ce 0x172c4a48633036e 0x6341ee81770b86 0x24e400083c7126e) (w 0x62b980b901a2 0x262c49e8e6903d1 0x5de05288b681a3 0x39a449e8a7b1315))) (q (q (w 0x34600080b901a2 0x247c0688e1312e5 0x5479a41b78002 0x20ec721427f9afe) (w 0x197c45788ab0fb6 0x2712140c6a31686 0x22ac41d8c67014e 0x9fc4d086ff0e3a)) (q (w 0x198c5fb42cb919e 0x29c09a81dd138a 0x215c41d8aff0bfa 0x2d0c45688ab1066) (w 0x15342ca88cd136e 0x2e44c582cb1382 0x11a432b4135831a 0x22ac092883b0a8e)))) (q (q (q (w 0x1a8c5ef8c870706 0x19644d085c304fa 0x172c4e086f504fe 0x6340688973026a) (w 0x2e44c58573036e 0x44df88cf127a 0x4d653d81e881a3 0x1d520dbc6a31655)) (q (w 0x17ec05a84dd17b6 0x2d6427881f0f8a 0x203466e846b1b15 0x137426c875518a2) (w 0x118432541dd8d46 0x33c331888303d3 0x2efc1148eeb138a 0x9fe46689b7177a))) (q (q (w 0x1e6413f8be31511 0xcb461387550ede 0x2cd4361867d1a3e 0x1f14427887d03ba) (w 0x9f4351865f036e 0xfbc46689b71376 0x25cc49e82e907da 0x262c1f389a117de)) (q (w 0x26fc06883d30172 0x2efa0eec52b0002 0x1f3c564827f8a12 0x21cc435883b0db6) (w 0x271411d80a70c2a 0x77438a865f18ce 0x2fbc4b98347127a 0x2e44c583e71342))))) (q (q (q (w 0x44df80d107a6 0x19f468f83e283bb 0x14344e2870b196a 0x2d4682858d0b1e) (w 0x1f14427885d10fa 0x26ec13e865f036e 0x15342e588cd136e 0xba41f683ef02a6)) (q (w 0x26845f78973127a 0xf4c05c898b07ce 0x26fc0ee89c101a2 0x9fc3de40018002) (w 0x8ec1a387c71592 0x2f4a05ac65d0c2a 0x246a000c5730002 0x77659380d1878e))) (q (q (w 0x77213fc663166d 0x2e42b980010fc2 0x77c797842c83bb 0x2fc454042cb9232) (w 0xb2c3fa8a430c8e 0x2e40ee896f07ba 0x42b98b2709ea 0x405c8ba105d2)) (w 0x3bb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5152286700545276884034265923108961),(3,1338767792904755849467804898082820),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(23,9445602263283052814470),(26,76170960671323168414474373),(38,869297544702009501),(41,12645524643845),(42,102816619552941),(45,1188963496839159812),(46,1188972292932182020),(57,756688309946753156),(61,296760788041313190439944448717391366594693),(63,9334975827192111595665),(74,14942214005766452543494),(78,869299193499590809),(82,770037092184147794407211909142),(83,13208440778806679494697),(84,95668115996806),(90,1032478869355391907146452344873),(92,9371954901326381654134),(95,974901),(101,1062952328007803037),(104,819740898450915381),(112,11363649242107258019859),(115,693273020434064477219677478917),(142,954862087519273109),(144,76775054641742660873953398),(145,1523770),(154,38387748483619838665072681),(155,11342643257),(156,30076359562836554577452125031647133725),(157,10256777044239291965458),(158,959369535638675603),(163,8560081978854747472005),(165,628941247846624910751009652919),(166,534855084482612888824553070738),(167,963857191877664914),(168,963870386419851410),(171,1044930232648343685),(172,15237560108916593541170),(181,86871083368495),(187,21103887997605737578865980822251806742),(191,8117522257819062239384),(194,102815948365981),(195,120409074008211),(197,56220954281838906400981132),(203,102815679930525),(213,12986944727638819987479),(217,9445881489758753128582),(219,15237582626914931818534),(223,7932942211147155800211),(235,693273020434064475570141560849),(238,2832539043191458204162246321462357779661987881),(244,1062977070777532549),(245,210015244263483),(246,783714856385847430),(248,1013405584475791494),(250,1013405584475758726),(253,869290396399902854),(255,12148121769),(259,1135035204906491929),(262,195725217333349),(263,9335083928427649278085),(268,257522056795314166893839196185),(273,9372081019710147657881),(275,9335025395928627650713),(289,128657693253660),(291,11437427216151650689062),(301,69218936137680961276256320),(308,1026919682631073957),(311,106115422937242),(314,1582191373794258791636246970105860),(319,129757741859029),(320,38386973832962032150175785),(321,1135035763789561884),(322,13577290084189758423057),(324,6899798442230055862412),(325,95668787273890),(326,100067236438178),(329,421996660355358394052522362193109764456468),(333,107900466539568310081847304),(337,309076906121597217537297845656321045869507588479238150),(338,93696104703966974746763283),(340,1499271),(344,495451487905120301),(350,210015244730430),(355,479159613841511570776200239053353184378968),(359,138551351525429),(364,1144013822497103998),(370,4685959439010876489769),(372,864791196093325353),(378,837769594772398143),(385,128452426897000134244384806),(388,139652339499127),(389,11476992167),(393,140754602549415),(417,141295700672576),(427,126035018231857714397929491),(429,70730240963628890877870237),(430,11601985131854338675588442815497967296872026734598),(444,11437260579666835849238),(446,93696436785893249061920790),(448,93997708969572126586904612),(450,12752183431),(454,855784545655709849),(488,14093884496543493054526),(497,4103509997918718048664726944687801635594027014),(498,1053962173263708200),(511,9445602261084298018950),(520,9445881514501187780822),(521,869292046204256390),(522,8043699253277296402579),(524,14094213283),(529,1031438677166071941),(530,11806488200064675471392),(531,1026926279700283441),(533,35667370448773717693169734),(541,89070240825411),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(553,25390246427773483714920452),(554,1459221259950268420),(563,1026937276964839556),(565,21878194247),(566,1753287),(568,1144037465621422267),(569,972861642219094151),(570,4605269957576641661647759859619637851299495942),(571,8449424029661579591720),(582,262473514794756239832709087236),(583,15369773209),(584,923326993851793540),(587,12986944728738331992096),(588,9335043409769998745644),(589,986377388634980484),(590,1058434982672908420),(592,128657491853447),(595,995395578844594204),(596,12544182333624451440660),(597,959369536578281629),(600,128452353245149422426816524),(609,314473646569911887250244223026),(610,125908847091925),(615,23575750763104378258849801),(616,8744810658609149419689),(617,886403456061458994283219091522),(618,564565342529856740876622667840),(621,21103705478206154798966263548840378374),(623,1513262256791060496),(627,123159329734800),(632,106390158035979087915786269),(640,981902380739747986),(652,71334482607099957166186636),(664,103367511432038939215175750),(666,12618536781614682906631),(676,17727313896774330156558474650905330319983204470943157915516934),(692,8134127695808088988408676331569188),(702,128150638308093626264731674),(706,6899906537417474097169),(708,963886882651070610),(715,12986944725439058542621),(734,1135030266232471708),(736,105015508533415),(746,227057674469435),(747,12913288357382577635358),(749,633902377437122862257838407832),(753,1008928926708973726),(754,1144037465621479582),(755,1144037465621446814),(756,61150978444605782824132114034838667312),(772,9482567811772752035991),(773,99516809420933),(774,8412670144302153113621),(775,17181745367),(780,124825317342716425280978979),(782,29924234800717893378031620),(785,12482781237),(786,128658163130530),(791,1445786879274057776),(793,999917878961709203),(797,13134568224771864559652),(799,1058469072567173276),(801,1062977070777991381),(804,9335110973118714773668),(806,520009949177694047728876699812459331387424),(807,76473302856242410617045036),(822,815243902067245096),(823,1144042962843959422),(829,38094646038152627273098827304127868901314378768420),(834,227057674960958),(844,16118796210816062383851914162965127193),(848,18444864046566870888793636277804122116),(854,16040935598),(855,8449581680389763965064),(856,7748752016770343704972942597906520),(858,874024055004490868137346400288),(867,16980476097),(870,9445602261084297994374),(892,139103792013528),(896,14499708363115835637818),(911,1720444884026638398),(912,1777863),(913,4685959440663365156900),(918,1396149973036736553),(925,123314344747336099095494722),(931,14351864145614343290884),(932,14352044320389790793794),(933,14499438098204019703812),(934,14647012050793696116740),(935,1582191371073917402547305542893572),(936,693275741697817784297118154772),(937,14794766178158820032578),(938,14610172612439680614406),(939,15089733908562725355524),(940,15089787958356128956422),(941,102816619421853),(942,240188780772717486579109855257),(943,3481897),(944,84930876002923001273434120),(945,3547417),(948,3252489),(949,3219725),(950,3285261),(951,14351918195407746891782),(952,14462598659850004201478),(953,139653614125096),(954,14794640053176776130566),(955,129661795582611912733114394),(956,229254952820781),(957,1657454962382864432),(959,3252503),(960,1744480360882367976155257424183302),(963,3449113),(965,11843246595068828188704),(966,15101239489),(967,3219739),(968,292179540974397115527594188822),(969,3416349),(970,3547421),(971,15237582615369187237914),(973,126035018195834416413818922),(974,128452869835063674763231274),(977,272378243665865460694275981344),(978,8191345281056015605917),(981,3449129),(982,2109509264084285687177835008262164),(984,3547433),(985,3219755),(987,3285291),(989,3416365),(990,15385134061506068627506),(991,1582186420220897410657437207363590),(995,3416373),(996,3449141),(999,3547445),(1000,2547993),(1005,3547447),(1006,3416379),(1011,1338797507697086627684096847953924),(1012,3350845),(1015,1582186424452580546205703156662278),(1016,3350847),(1017,1157531219388539030),(1023,1053962173263822902),(1024,3187015),(1026,3252549),(1027,247610979993596671374374518788),(1028,2097381),(1030,3252551),(1032,1144019321196298385),(1033,14499618272979467206722),(1034,14610298737421724516418),(1035,732891939054745133107468615688),(1036,15053020595190753755202),(1037,15532708014095745040434),(1040,2793753),(1041,3449173),(1043,3514709),(1045,3383639),(1047,29319919505400515398967321),(1049,3514711),(1051,15938536383717355175986),(1052,15790962431127678763058),(1053,3481959),(1058,774708206148550700),(1059,14462814859574179971102),(1062,756693807639068712),(1067,3514721),(1068,1144003375592931454),(1071,6899906537417474179206),(1072,3449189),(1073,107598235323386772274356229),(1076,9445881489758954430598),(1078,3449191),(1079,3481969),(1082,1026909785281298532),(1083,729668911339962396),(1084,963859390498111574),(1085,810737003167514676),(1089,864780198695960640),(1090,6715385049086065410102),(1091,2654377318688996107062422939724892520141264101933267861508),(1093,15237560108916392214578),(1094,729666712316706840),(1095,138549337931908),(1096,12215214247),(1097,954852191243370580),(1098,12617996332616766644249),(1099,64079820704596833462296708),(1100,70125962651879894840049796),(1101,65893984305373307922112576),(1102,1053962173800874068),(1103,65894279507321682803384404),(1104,2576106206328656309979313431003161),(1105,12544222866021097381913),(1106,93696104730989123407880230),(1115,93696104730989123407880214),(1119,572012682375766061),(1124,8412530538214551486492),(1125,12581116359116990382112),(1129,121510733242538),(1130,17249067104),(1132,534854781218009700555769921681),(1134,62870636635070970534658181),(1139,564532698138107373520033136656),(1153,140200283398314),(1155,139654889914487),(1166,105565599793205),(1169,69792217973646697541437462875122106416),(1171,1053962173263609884),(1181,837768498012233768),(1184,14647012061241271173124),(1186,84628386424216047893815318),(1198,15772459218),(1200,141304290852960),(1211,2548021),(1213,17248010336),(1220,1153060608466002085),(1223,9777071615334374490116),(1224,5152358495022741933637719016284307),(1225,70730204146710734223810722),(1233,12482682909),(1234,954858789118541908),(1235,38365834218829891611042977547306936735398860554246),(1236,99516809453721),(1238,1148557009174143198),(1244,8043699254927503499411),(1246,1153060607927615516),(1253,8634071634176657285282),(1254,911213333151244450786676432937),(1256,869299193298362528),(1258,7010587004059828691102),(1260,554626153516774707917492453380),(1261,254443782487278882599412736104065745586019662980874256),(1262,37887541377321827859103476480848560132),(1264,6494033130150792765585),(1266,117659959255191),(1268,138551351279669),(1270,972894631258988677),(1272,138551351410741),(1274,76775054659769703767113875),(1276,76776124665503221772820606),(1278,626469296887594293143093444636),(1294,995398333395869845),(1295,869299743993495686),(1296,6937351636592926365221033232228383),(1297,1612345847780401199),(1298,13577290084191100739601),(1299,52594619603403980974112900),(1300,11437553315291949621270),(1301,120409073991837),(1302,2150158270771006118228631549427716),(1303,144296506903552030783294527340900364894212),(1304,3416405),(1305,11843224074871466770452),(1306,3547457),(1307,3481957),(1308,842261651340263558),(1309,1008892082800304153),(1310,128658163130533),(1311,1026915284316102803),(1313,3383607),(1314,2629943),(1315,3383655),(1316,13171506753864769224774),(1317,4058770140504885927977),(1318,1135007171856506933),(1319,17181614233),(1320,1482773),(1322,8707655931444088512657),(1323,886458763938104511956177436694),(1324,959366238043398301),(1325,23575750763100529028571140),(1326,9335110950025413558412),(1327,2793781),(1328,17281748935912820717339926705188552712),(1329,122060220833990),(1330,14295670931),(1331,15168397525),(1332,3449175),(1333,3137879),(1334,693273020692386448246155976724),(1335,38386973832960382882734105),(1336,139104060350621),(1337,8707655931444424056965),(1338,106390158035981836896362528),(1339,1657394489109315632),(1340,100065961246871),(1341,38387748632241924970307625),(1342,96717644530288697490612249),(1343,3383679),(1344,11437260579666835873814),(1345,945889557857612051978576912406),(1347,4259615215969825411185515176203802978713583622),(1349,972895731307823254),(1350,945894393560890519292442361918),(1351,12282282143),(1352,140754468642973),(1353,8302007727800892760212),(1354,963870936712544402),(1355,2150158270771006118235229424582662),(1356,2393542229418190921537392270819348),(1357,1044931881915932808),(1358,2548009),(1359,12281438247),(1360,2576168112700238546999185020272672),(1361,2576168112700718175857000131002448),(1362,17181769881),(1363,959366236701114504),(1364,141300197654580),(1365,141299324289076),(1366,17181745368),(1367,17114833065),(1368,100616119697552),(1369,1876184),(1370,140754468774061),(1371,12147957907),(1372,1720444882952634419),(1373,1876121),(1374,954868685662224433),(1375,1900697),(1376,70126110225840184721735812),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,3416421),(1381,3023205),(1382,9445602261084029558918),(1383,139103791751321),(1384,1148524020670529670),(1385,6896781864114308599321605406228500),(1386,1148522920890466438),(1387,105015240040582),(1388,869295345141883030),(1389,869299743725060230),(1390,797232803100295327),(1391,70125667260751747770007684),(1392,1153061708312879287),(1393,8117409651884117090444),(1394,16912818262),(1395,15975132598552018321428),(1396,1044961022799683748),(1397,16980443329),(1398,572008834085085225),(1399,16980344941),(1400,1900757),(1401,1745065),(1402,16980123817),(1403,9335038892430503157908),(1404,139103792013465),(1405,140200014766233),(1406,12148121763),(1407,103367511432038939215175702),(1408,9335097462319832473769),(1409,16980312257),(1410,869292046472691846),(1411,138550546104385),(1412,963870936913961112),(1413,140204712984792),(1414,1785062519713071088108514704564229),(1415,106115422937238),(1416,64986884103283316152860806),(1417,102266662387777),(1418,819754099502686233),(1419,1843369),(1420,193132549882357630730099539972),(1421,17181253785),(1422,140200283398294),(1423,1148524019462701190),(1424,176480140083262),(1425,10330573028832560971783),(1426,756690503667720232),(1428,12550619199),(1430,869290396399935622),(1431,138550947881005),(1432,17114833116),(1433,140204713017537),(1434,1657394489109315664),(1435,1062977070778040533),(1436,8560149534498828394632),(1437,139653010940059),(1438,11806208975238510813193),(1439,25692736069540179337207812),(1440,9297974259800998125717),(1441,1720444883154165822),(1442,1153061705292898438),(1443,972894631594500229),(1444,990912329042010308),(1445,1148524019731210374),(1446,69218235075823471862808709),(1447,9371810785588483047585),(1448,89464237146017267181756452),(1449,11437260579666835947561),(1450,118209782268057),(1451,97019543903250137147949076),(1452,3514649),(1453,8707786537483153735837),(1454,8707854109071897698437),(1455,1153060607593390253),(1456,102761941677051505598177305),(1457,118761685926023),(1458,118210252169369),(1459,139104060408001),(1460,17181712537),(1461,129757741858980),(1462,99517413400709),(1463,17181630617),(1464,9335052420824927002781),(1465,17181745321),(1466,16980385945),(1467,2097305),(1468,2097367),(1469,10367507070271575687200),(1470,95668787273893),(1471,869294795788623926),(1472,693275741587177865995402526740),(1473,272379452591685075323450687520),(1474,869295345074593936),(1475,765076263939606970228950638612),(1476,815243894483910684),(1477,2048741263435771121737145893683208),(1478,118209782268051),(1479,17047404663),(1480,15369412777),(1482,129757741859012),(1483,16980345025),(1484,16980386008),(1485,2097377),(1486,8707786535833684967581),(1487,14295670941),(1488,14295670937),(1489,196821105025094),(1490,125908847075538),(1491,9371810779537410039833),(1492,314466089676631061455932989460),(1493,106389051208817216625811481),(1494,15705260236),(1495,102266125385793),(1496,869297543829512349),(1497,93694961032856553415655449),(1498,9445602264932320256134),(1499,89466672332408328712167432),(1500,1144014371111755800),(1501,76772582480766219212824629),(1502,11363446581224343371796),(1503,11363649243207575085076),(1504,1582191373794443236556237485244420),(1505,12544339963460102823956),(1506,128654404575399),(1507,108864805871769),(1508,10367507069172064059424),(1510,93696104703966975753502742),(1511,12544200349672429494291),(1512,89464237146016167670128648),(1513,1144052858851360960),(1514,8006589573104699326596),(1515,2941225),(1516,139652339515511),(1518,70730204146705234585125013),(1520,1044931881915957401),(1522,767558489956262898957153607727),(1523,8117346601489669456017),(1524,6899875012220888047756),(1525,8707908163813707686021),(1526,131403183644834),(1529,7969961814378463568008),(1530,1026913077574344741),(1532,9334921796641772249222),(1533,63473212956931658525613687957230845958),(1534,130307900031163),(1535,8707642418996274503813),(1536,463042169349179571497212215443),(1537,111225234156669794110537761),(1538,121510733267131),(1539,11437260579666835972137),(1540,1026915284315185189),(1541,123160135082128),(1542,2555776748051376657561661292544006),(1543,7969682573058818449417),(1544,262470492258846274375257702404),(1545,8707908163811694452905),(1546,1067479020399337635),(1547,8412471985915394564120),(1548,129205368479917),(1549,1071986469458567338),(1550,1153061708246114526),(1551,756688304644497463),(1552,1139541012483776675),(1553,1153061707172241598),(1554,16912818260),(1555,104466155413667),(1556,7221300422609028972431230869209108),(1557,68915450214100051573244036),(1558,34897455101275552323140190044093742336648392548358),(1559,1603338648726904873),(1560,108203214782563846984228905),(1561,210015244501054),(1562,1144037465016688736),(1563,32644723624129695970598953),(1564,495451488039313449),(1565,19647332212728334591008800),(1566,421969742677092898114105378711087295365124),(1567,479174069520556074732245631325751803641876),(1568,141304223498304),(1569,14496301120),(1570,233654744555590),(1571,2576128491667399616552897576304646),(1572,8634035609228868386856),(1573,15369412781),(1574,108203214755540597872189481),(1575,1612344196633911337),(1576,2576170576490284032236265043787782),(1577,105563317280821),(1578,106389051208817213404487689),(1579,65289927305006456155340949),(1580,2576158202832731638057808460996630),(1581,12147990675),(1582,64079451742694310860136532),(1583,1482789),(1584,1053962173263740972),(1585,262472608100405034160608231430),(1586,1720444884832141374),(1587,1876183),(1588,17181630633),(1589,106389051190801168849281056),(1590,571989592027619369),(1591,1062977070778040453),(1592,1053962173263904832),(1593,140750373961792),(1594,1053962173263806516),(1595,141304223744064),(1596,139102985896000),(1598,76473007690308529708032053),(1599,732891937394475107832152924165),(1600,693275741697817789794676277265),(1601,2576128492272046993798200480104454),(1602,1900759),(1603,210015244238907),(1604,824251101994041494),(1605,100616589557910),(1606,954852741670437013),(1607,7822284277342989131801),(1608,100616589582486),(1609,140754468741277),(1610,810717758425079833),(1611,9335083946570865442860),(1612,963857191877664917),(1613,19608019702233996458672799008914849812),(1614,19608080564318087995829644182501376020),(1615,15385021453372368330777),(1616,583960435153454624953173952919534204821524),(1617,963870936712544405),(1618,16040960174),(1619,107598382910851810972770345),(1620,9335025395927688126617),(1621,13577272068142183063600),(1622,9335119980317432512564),(1623,38386863053418398090657824),(1624,13134568224772870971428),(1625,1603340847750225961),(1626,139103590645933),(1627,104465886920727),(1628,119688341966159519812812806),(1629,3726557585103372230676),(1630,36264825269981265361741495143346520082626266578948),(1631,945879281987893105158389006356),(1632,64683951573016868994351255),(1633,38386863053418398090600480),(1634,9335106465120168443968),(1635,139103993372892),(1636,4259615215969683404606217514387188813565919238),(1637,4686022493257373040688),(1638,105564995911839),(1639,14093884494344469569567),(1640,13577375654233758277680),(1641,16980385949),(1642,12544222869320035377172),(1643,1603340298196131876),(1644,7748752016769568874162902570246176),(1645,141298787926060),(1646,210015244730462),(1647,16911966267),(1648,138550613172381),(1649,815243895893352488),(1650,7822230224806176006290),(1651,7971868418978875625020946746196004),(1652,99517413359749),(1653,99517413433477),(1654,14130755464493819117618),(1655,117658147291287),(1656,1720444884563222575),(1657,1720444884832141391),(1658,3791262811320206461029392480079714459777548292),(1659,688333048816540419273290604562),(1660,12544213862120780636180),(1661,693275137234948523123475161108),(1662,1139541012484030637),(1663,1531272257522393108),(1664,210019539738746),(1665,6896281737547621393248951015276564),(1666,12986944728738332057677),(1667,53839737680053527868115015603807658009),(1668,1585320401054588960),(1669,38387121451964913831690262),(1670,89070240841860),(1671,12544182333624384331796),(1672,202317119479856),(1673,10330573028833030774791),(1674,106390158035981287140532256),(1675,815240603533221912),(1676,1053967671761666148),(1677,17114529985),(1678,118479416146543790589607942),(1679,105564659392553),(1680,59489240992254490302756073288677793817),(1681,12752183319),(1682,12281241623),(1683,115460533326962507700133950),(1684,138554170360012),(1685,31058125321384038766863754439154514044222273798148),(1686,89464347826477860678557704),(1687,9408911452514041708695),(1688,732891939054749633958316810245),(1689,1031449119036588164),(1690,32702415020819415528129265568422789641342726225924),(1691,104465886912675),(1692,202317388120143),(1693,1531274456747122755),(1694,8264956585624875040796),(1695,140200686051478),(1696,7822234731705210650708),(1697,115457101795695841518247991),(1698,2190757758042249769719333323456529),(1699,2048768509300306193827614299308036),(1700,126035018231859363464044579),(1701,815240603533221972),(1702,693273020434064473370916978693),(1703,12544182333623511449619),(1704,981889732597473426),(1705,864790644794064940),(1706,17114661057),(1707,12544200349122673451028),(1708,864791187838803993),(1709,99516809453715),(1710,17114636513),(1711,55012803243485373355442204),(1712,6678496062888065990684),(1713,1031423831543480348),(1714,250093207596888775321025060889),(1715,15369773249),(1716,11474298200046774444057),(1717,1876193),(1718,14093884496544365551703),(1719,954862638415978580),(1720,63473212904933341172349257895842545670),(1721,2892057),(1722,70126110225840184721973384),(1723,8560320693277451124884),(1724,14499438109751106387972),(1725,454894352381354025),(1726,1764762774112797123438590556241924),(1728,14093884494345342009395),(1729,2941239),(1730,487303957775044284740388646570213633032198),(1731,232759024658453856363122933785),(1732,30409133057207596911991481603058958368),(1734,954862637275086994),(1735,138550545227805),(1736,104466155282579),(1737,9298014799894762725508),(1738,93091014604860055328292869),(1739,26307379271),(1740,1053962173263577112),(1741,1153060608197435597),(1742,1031443076219551892),(1743,117112082825364),(1744,8671001134076987064454),(1745,17114833112),(1746,2097365),(1747,120960574849172),(1748,140204713033918),(1749,990910679707459780),(1750,17114833128),(1751,693275741697817783197606526996),(1752,487301631382598363339197726829412815601668),(1753,38387010586834742427328534),(1754,141301472280660),(1755,8707908163812835106949),(1756,2072801),(1757,11400637341584805478450),(1758,16980386005),(1759,2190757759251544686370865824809028),(1760,32644723664662642842509353),(1761,16040935615),(1762,140753059455189),(1763,139103322153113),(1764,1761449),(1765,195719848173613),(1766,911200342216918628434147147817),(1767,107598493591316253230112804),(1768,16980304065),(1769,195720318328868),(1770,1153027618821611665),(1771,6752080343662219419733),(1772,140754602934383),(1773,1153061707172241601),(1774,16980123801),(1775,17181941869),(1776,17181941853),(1777,102768140539667759325454356),(1778,16980287681),(1779,314470320990737138909272211462),(1780,71284212511995035139190429599918137364),(1781,11341864985),(1782,118779396986073866154590212),(1783,2097257),(1784,140754468692181),(1785,13577299091390623776813),(1786,292173496603562474860051693590),(1787,35667370430756019440762928),(1788,2097321),(1789,89464237146016167670128678),(1790,6937351636593147726148268479406105),(1791,7748648029807043737514206829142054),(1792,990910679573217413),(1793,1044953874094915665),(1794,1967621539120760303886273182072840),(1795,9335038908376978964628),(1796,76473192162263870943240276),(1797,761199607496974345),(1798,14093884494345342271579),(1799,210015244238899),(1800,2150175607069896720337866078683142),(1801,12147990681),(1802,1582171565847120350799612606545926),(1803,140202028310681),(1804,17114603673),(1805,3137877),(1806,118780098020886115820675078),(1807,17114661089),(1808,14130692406402655993924),(1809,8302007727800892956829),(1810,76775054655265005635027096),(1811,1582191373794627758048966672064521),(1812,972895731105456151),(1813,562182363670514569638821297914471053148198),(1814,4685950429615417294919),(1815,99517144998021),(1816,17114603736),(1817,17114603689),(1818,633901773416916892264778932308),(1819,15101075625),(1820,120960709206164),(1821,96768365985928),(1822,17114341545),(1823,23576599340355015929888777),(1824,9372085521654668328988),(1826,12986944728738331500553),(1827,982954919004746136508650536964),(1828,13208400238713250390063),(1829,972864940955304072),(1830,7969817686545936883848),(1831,106390158035981287140098077),(1832,31060344256422155993830572333275958307556545470470),(1833,7221379650771543236786418746949652),(1834,1053962173263945860),(1835,1053965472738410592),(1836,999920078253367443),(1837,15168364691),(1838,15369412771),(1839,9372085528807870210174),(1840,118211795853469),(1841,954846687443263509),(1843,140754468692125),(1844,864791195288018997),(1845,864783497632882741),(1846,95668116070537),(1847,1153061707440677054),(1848,12483289211),(1849,1044941227764777105),(1850,9445872502351177424948),(1851,96768365985945),(1852,1384537),(1853,963876435680223384),(1854,98967388602420),(1855,963874786144116888),(1856,102816619552937),(1857,761197407266439254),(1858,1008923978503487577),(1859,4685941424614178988077),(1860,1612353545167478822),(1861,141301472829524),(1862,554663635604186041877978603668),(1863,954868686601748533),(1864,92918933798936),(1865,140754468823269),(1866,1148557006153900166),(1867,196821105025062),(1868,71335183677956398759051412),(1869,9335097462317819207844),(1870,106115422937254),(1871,9335083922380335382668),(1872,9335115437680981401746),(1873,15495557789980421390368),(1874,693275741660924309344107044884),(1875,115457101795695840645857311),(1876,65139919988403118505392991128179048454),(1877,140754468823213),(1878,129205167038618),(1879,972861633695227913),(1880,7969714099905545527432),(1881,1022422130317680802),(1882,141302277341248),(1883,141301471936576),(1884,141300130103360),(1886,8191345281055680061597),(1887,99517144924293),(1888,10920765256400910991396),(1889,68915450169053607925415964),(1890,1144013822496849985),(1891,104465886961832),(1892,99517144072220),(1893,9408839381174296338594),(1894,138548934615085),(1895,13614183572338788548644),(1896,1008905833675489324),(1897,1008905833675989088),(1898,9371761233896812986494),(1899,8117522257818525302825),(1900,76473228902608187870650501),(1901,15570837630),(1902,8117553783565471350924),(1903,123314455468337336381194306),(1904,842273747243344016),(1905,19607897943394122334503222880940245000),(1906,774711499246968872),(1907,1135006623510864018),(1908,138550613188765),(1909,119988322805682997972582406),(1910,9371972910221762240575),(1911,120409275457693),(1912,6899875013320668119180),(1913,2576128492272046993798200681635846),(1914,8458527403595487221965543755251732),(1915,693275741697817789794676293649),(1916,14093884496544902397999),(1917,66497819985342022083092628),(1918,8117553783565672751244),(1919,129205166956698),(1922,12544200349672429264915),(1923,102762089264516544363667481),(1924,959366237305086086),(1925,9335106465120168362038),(1926,17114833049),(1927,17181941965),(1928,17114833101),(1929,972894631594532997),(1930,1144031967324332116),(1931,1616862092597116990),(1932,15302197353),(1933,15772303523),(1934,9371761236095836242046),(1935,138551351525556),(1936,1134996177076560021),(1937,1010197459547257153454353268802),(1938,792357793077526180883293732912),(1939,93694961032856553415680025),(1940,106389051217826615440973855),(1941,1008898681950707761),(1942,846789374619841371450957799494),(1943,810740296265924657),(1944,102762273731958381172138013),(1945,115461713896050382426873918),(1947,972895181216448648),(1949,67706524398987372758450272),(1950,855786745819889814),(1951,57733070796056225020788876),(1953,810733699196157997),(1954,810742501396193332),(1955,76776124651994073097543806),(1957,106389051217826615440973887),(1958,104466155495592),(1962,846786653651262990050518360095),(1963,6899906537417474195588),(1969,954848888547188789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac4c8845f0891 0x33f2165c2271952 0x89c53884f70d26 0xf144aa83c71236) (w 0xdd600085730172 0x28d444085e9134d 0x198431e886710c2 0xcac6638c0912d2)) (q (w 0x22f44ad895f18c2 0x1a2c250438392ca 0x12ec11384f70596 0xb2e65485b50e16) (w 0x12ec16583c50705 0x13dc226870b0cfa 0xf741138ca90b6a 0xec46a883b48707))) (q (q (w 0x24ac2e58aec8a13 0xdd43118383078e 0x77400085730172 0x2e84576896e86eb) (w 0xdd45d0897f0b96 0x7760ee80010172 0x2e40ee8ba105d1 0xb2c77241dd8002)) (q (w 0xdd659283591276 0x15cc1ba8ba1126d 0x77605c81dd0002 0xec44f682c5001d) (w 0x12ac27b84f90892 0x15cc0ee8bd286eb 0x88e111800083bb 0x25cc09ac1351315)))) (q (q (q (w 0x405c8ba105d2 0x18ca1c1c1dd127a 0x2d1c441813d0bca 0x16842d88c711e36) (w 0x298a09ec4f51c72 0xedc65d8b3b08d2 0x1b7c3108225138a 0x37c07e810d1106)) (q (w 0xf4c1f389a1027a 0x13d45d089730706 0x24f405c898b0ae6 0x142209ec00103ba) (w 0x247c1e589591136 0x13e427b85b50b62 0x12ae38185288707 0x39a40ee81351279))) (q (q (w 0x12ac59b450d8172 0x1b74556845d0cc6 0x222c3898c308957 0x179632e8615148e) (w 0x21741c18aef1965 0x26841a384e90bca 0x12ac4e2838387ce 0x3732255c98b127a)) (q (w 0x21f433186431c06 0xe0c4e2865f036e 0x146c28e846d04fa 0x262c2b9850d0956) (w 0x27042e5893d0172 0xe0e00081dd027a 0xe0c255cba112e5 0x27021c1c1dd0002))))) (q (q (q (q (w 0x39a449e898b0502 0xdfc2968c4c8503 0x21745218a470bca 0x8ec32e86150c72) (w 0x149c2268d9d138a 0xa041a38e691382 0x15cc000813d0706 0x24f405c898b04fa)) (q (w 0x188436f450d83ba 0x14b41bf451d938a 0x32ec3e28a430bca 0x434441851d177e) (w 0x9f428680df01fa 0xd1c73489c1127a 0x409e83830502 0x12ac0ee80b91316))) (q (q (w 0x6111800103ba 0xdc207eca7b15d9 0x24b469e8c5b1e76 0x4f65648638821b) (w 0x3f61cb83dd01f9 0x252c05c81dd9332 0x3bc2000c0011386 0x2b0c00042238666)) (q (w 0x5bc6e481508003 0x54603281051c96 0xac2000c5730001 0x132c38f42818d46) (w 0x3946a74383899a 0x143607b8d948957 0x145a28ec2f7150d 0x3dc228850d14be)))) (q (q (q (w 0x180c17d8a868a5b 0x173c79445e5885a 0x10b428e86028bd3 0x187c34386448a3b) (w 0x151423885468c67 0x151e6e4892a88e3 0x105a323cdc91381 0x18ec28744178386)) (q (w 0x381a31dc8611046 0x1a1c5f546db89ee 0x187c32447118c3e 0x291c53f8a8c8c93) (w 0x79c13a47138d46 0x1f6c21688a503aa 0x9d238ac391146a 0xa642168b3d035e))) (q (q (w 0x290c3af87f50542 0x216c1638c070fae 0x278c5df80e50e2a 0x285400e839113f6) (w 0x286411d86610656 0x49460741af841e 0x1fe445b82a1085a 0x1f2c3e48a430ebe)) (q (w 0x4141c881af0f8a 0x286411d86610656 0x1c0442341af841e 0x335c16380b50af6) (w 0x1ea43d78ac910ae 0x1984503899f142a 0x83c50c89510476 0xf6c5a8852b136a)))))) (q (q (q (q (q (w 0x267c2b98391035e 0x254411d8a070656 0x2d64da820f1432 0x1eb43d4850b0279) (w 0x2d413e861516a2 0xcac4cf8391068e 0x254411d8a070cc2 0x2d64da820f1432)) (q (w 0xb1a09ec38116a5 0x215c1bf8c4d0a5e 0x1e9c3d78a43148e 0x19841a3827d16a2) (w 0x15341078a190476 0x254419580b5141e 0x264442c857302a2 0x24cc4b689b5030a))) (q (q (w 0x28541e383c50772 0x2e44cf89c90722 0x3b0205ac001140e 0xb2c4da415184fa) (w 0xf141dc893312da 0x2d42b589c9078e 0x216205ac0b90002 0xdc205cc0fb0216)) (q (w 0xf244b641af84ca 0xdac085885915fa 0x261c55b8e131266 0x2d600089c9016a) (w 0x192c32284611a65 0x2adc78e42658cc6 0x2d450d42a19352 0x79430140018002)))) (q (q (q (w 0x2d622784a51212 0x1bf42e38f4b0e39 0x236c4a288b0858f 0x2d8448042cb8086) (w 0xe06220843d139e 0x110637e85c70e39 0x223434582c517fd 0x16dc2d284151b32)) (q (w 0x20c4464461830a 0xbba252cc01034e 0x169444e889f0d16 0x17a428e452f8b6e) (w 0x22467b8e448a3b 0x1d2c3b3877d00ba 0xd2c1a68b6108a2 0x1bec40940898db2))) (q (q (w 0x17431687671116 0x8c403457b96c2 0x1b641a5834d16c2 0x1df61088bc08e03) (w 0x1aac3ba47998042 0x1bec38e871b0b9e 0x11042cd88410ea6 0x22604487008f43)) (q (w 0x32e42cc85770e39 0x2ac2288941107e 0x1b6442f84a916c2 0x2ef41b389990da6) (w 0x239447189d713de 0x24b41dc89af01e2 0x59c705842c8aef 0x17962f2871a8e03))))) (q (q (q (q (w 0x1f563a5876700b9 0x296c02e8127131d 0x2e041208233084a 0x154c1cf80f102ce) (w 0x349c2bd47e183ca 0x59c3f087f514fe 0x154c07881e5073e 0x214c326457b8482)) (q (w 0x1e0c3c38a7f0ff2 0x1f866f3871a8c9b 0x10b417b8b3d1991 0x2d643fc837b02ce) (w 0x1f343e48a4314fe 0x10b217bc3dd0f8a 0x22bc51a87db17ca 0x1bec1ee86ab0e36))) (q (q (w 0x29fc354871a900f 0x2cf40b346a98df6 0x17a436885e4907f 0x33540f2839f1e0e) (w 0x8ac52d484181e2 0x3c1c3018b3f0162 0x8ac67a48478042 0x3c411d8059116f)) (q (w 0x2f4422a498f8042 0x20543b3880500b6 0x1b4437d850f1026 0x180c26c8de70e36) (w 0x1eac42b82c70bd2 0x1fe43fe8a7f1462 0xcac21687f50fee 0x366403e8edc9323)))) (q (q (q (w 0x1294349868b0416 0x1543ad81850e16 0x26440048584894b 0x118420a88f5111a) (w 0x3dc25285b70b4a 0x22c4480890501be 0x23cc1e288f7030a 0x1f1c77a4585878e)) (q (w 0x17a45438602934f 0x10942168d151353 0x269c3fb8851114e 0x161645889010b0a) (w 0x1fdc3e38ac91851 0x26be1958661085a 0x3044d78e3b11e9 0xb7417081a30416))) (q (q (w 0x36640c183b505be 0x19f4349868b01be 0x32d438584a5121e 0x23cc3ad85850b1a) (w 0x23dc1dc8123078e 0x180a252c001078a 0x264438a84dd10b6 0x161607280f70656)) (q (w 0xb8410581bd075d 0x60c57b81a500fa 0x1a4c3458d990e2b 0x161447a49918e16) (w 0x37c4c8858d08c2 0x23cc4588901120a 0x16161e288f7078e 0x173c4f6c5931991))))))) (q (q (q (q (q (q (w 0x10b41978cd90a3a 0x1fe41bd8cd5084a 0x290c53f882710ae 0x2ef43e287cd0f92) (w 0x129447d83470b0a 0x48c4588901120a 0x34b2252c0010772 0x1d9c3ab87ab00b6)) (q (w 0x379c40988191246 0x18ec440405b8cc2 0x2d426c86810d8a 0x9cc3d88dfa816b) (w 0x206402d8757115e 0x1ddc456405b952e 0x1bf42e382c709da 0x240448280b500b6))) (q (q (w 0x16a139c6611162 0x1e5c43785f51956 0x9cc42788550a92 0x243c0cf866102ea) (w 0x19ac446820f0106 0x11846cc841511ea 0x264457b858d0b6e 0x241406f80f701ca)) (q (w 0x23dc0c288b11202 0x73c1e388f3078a 0x16e21481e703aa 0x16dc2d284151119) (w 0x9ce0c28cb5041e 0x18e42e386811a8d 0x29fc564867b0c7a 0x10b428587f50fee)))) (q (q (q (w 0x22c44808905094a 0xcac07280f706c6 0x264423088f50cc2 0x48c139890f01be) (w 0x23cc1e288f70772 0x2fea072c001078e 0x22bc31e851d8d02 0x142c2f9888710ce)) (q (w 0x3940ea81e700b6 0x264423088f50cc2 0x241406f836301ee 0x9cc48788b11202) (w 0xf1447b83b90246 0x16e00083c711e6 0xd3440c88630ead 0xd9c2e386d70696))) (q (q (w 0x29fc3e38ac90cf6 0x1a0433f87f50fee 0xcac33089af085a 0x39456188f481cb) (w 0x240448284a50a96 0x48c139890f1162 0x23cc1e288f70772 0x39602d8001078e)) (q (w 0xb1c5fd8de71805 0x214443f88a7016a 0x7544588901134e 0xed205ac42903ce) (w 0x60c0d180f785c2 0x1c2c349868b1b32 0x22bc28e86c4858f 0x17cc2fc88871112))))) (q (q (q (q (w 0x2234330801d016a 0x1694230841511ea 0x10a4163858d0b6e 0x3940e781d503ce) (w 0x6144588901120a 0xee40918273121e 0xf1c47983c511ee 0x1c2a02dc05b0002)) (q (w 0x3962db80b58d26 0x29fc5188d270a21 0x26a20eac7f50fee 0x349c288882310a6) (w 0x17a43a742e18aea 0x22b45188857179e 0x10b419782e1114e 0x29da0eac1d5084a))) (q (q (w 0x21bc69385130c62 0x1fdc3fd8a7f1462 0xb860e7842d0fea 0x22c448089051ae1) (w 0x1e6a1b1c31f065e 0x314454b8de70c2e 0x142e0608e3a894b 0x229c25281a90416)) (q (w 0xc7c17582b706c6 0x164c1708317065e 0x22c4480890503aa 0x904119822911ee) (w 0x366473c8575039e 0x19f4345819b0326 0x11843858991058e 0x243c02d8365182e)))) (q (q (q (w 0x48c0728c5304e6 0x23cc1e288f70772 0x3a02dc001078e 0x36444468c191dde) (w 0x614072805b07a6 0xee447988f70246 0x16e00083c7078a 0x36620cdc7571e45)) (q (w 0x379a0eac5b70b4a 0x164c38d82738b9e 0xd9c56986d31572 0x2cfc28842c799aa) (w 0x19f453b42e18bd2 0xdcc170858d0e16 0x30f44aa43638aa6 0xd7c115829706c6))) (q (q (w 0x59c6408057058e 0x1e1c43788571702 0x290c53f87c71462 0x1fdc3fc87fb0ffa) (w 0xe7c1958a7d0fea 0x256c0f2855301e2 0xd8e1e2895f117a 0x215c5c0808902cd)) (q (w 0x164c45788ad0ec6 0x28c44d38367058e 0x154c078839f0f8e 0x2a1c635408983ca) (w 0x345466c85cf1992 0x229c230c425085a 0x22f44ad87f710a2 0x1b4415e451d92be)))))) (q (q (q (q (q (w 0x173c66c45498a22 0x1616212842d1992 0x17b618f85ed1705 0x17ce3518d710e3e) (w 0x16342c9870b0cfa 0x256c0f285530a92 0x109a2fac95f117a 0x9c415a8e890cca)) (q (w 0x59c380831700a2 0x28d43b1883b085a 0x1a8c2fa88af1156 0x147451880890452) (w 0xaa474080a90156 0x3c41cf83730eb6 0x7941dc81230aa6 0x109e49a88bd12b6))) (q (q (w 0x2fea2fac5530a91 0x17b66f38cc90bda 0x13742fcc6a31705 0x19f42f6863b865e) (w 0x17d42c685930e16 0x22f44ad8a3119aa 0x2a641cf812d12be 0x18f6078855303ca)) (q (w 0x1fdc3c2883f0a39 0x1e6228ec1e50aa6 0x10b40b3837b015e 0x1d8c3ed867b884a) (w 0x18f41b388af146a 0xd1c54c851d0f8e 0xe7c1b1842712aa 0x256c0f2855301e2)))) (q (q (q (w 0x66a1b1c3c512be 0x19f42f686bf024e 0xa5c2c685930e16 0x215c5c0816705c2) (w 0x1fec3fe878710de 0x8e41158a7d0ff2 0xe0c0f2839f0656 0x49e2a980f119aa)) (q (w 0x66e0c1864d0af5 0x1a2c2f683e50b9e 0x32d4385894d0cfa 0xe7c2a4858d0b26) (w 0x33541c180e503ca 0x17ca213c55301e2 0x1b7c2748f070952 0x297433e868f0c4a))) (q (q (w 0x217c03e833b14aa 0xd7c09384270552 0x6141cf82c70452 0xee4091837306c6) (w 0x154c078838303ca 0xcac6e488b8884f 0x20ac3fc8535085a 0xb2e16587830f0e)) (q (w 0x109e3e38a31084d 0x14762c984d90c05 0x214423045358b0a 0xe7c21384618fee) (w 0x109e1c181e50aa6 0x2e0466c85cf0f01 0x214c7968425085a 0x208c4158a350ec6))))) (q (q (q (q (w 0x1467f881f1052 0x3c41cf8427087e 0xe0c1b981e50aa6 0x109e0558ee0800b) (w 0x154c68485e9108d 0x60c2bd463d83ca 0x33544a683e50af7 0x1a2c71d855301e2)) (q (w 0x16342c98cb50e16 0x224114835f0c7a 0x342418b832b00a2 0x10b45c081670702) (w 0x1d8c5188857084a 0x22bc45388ad146a 0xdcc1658427000a 0x154c078839f0002))) (q (q (w 0xee4091836301ca 0x30f2002c05b03ca 0x8e40938a7d148a 0x296a165c3830656) (w 0x1d8c38e81670b9e 0x145c42d86d10052 0x154c07888410a22 0x7941cf84250706)) (q (w 0x173c0cd87fe8c9b 0x1c2c664899b0d16 0x19342c68593196a 0xe0c0f2839f084a) (w 0xb2c2a980f119aa 0xc7c35383028337 0xb8431e82130422 0xb86010855301e2)))) (q (q (q (w 0x266c345857b0ffd 0x16342c98cb50e16 0x2e040b382e185c2 0x1fec3fe878710ae) (w 0x7941cf819b0ff2 0x154c0788cd50706 0x27b4326419b8596 0xe0c0f2839f084a)) (q (w 0xc0e2a980f119aa 0x59c10880210fa9 0x1fe4521878706f6 0x4a409683030fea) (w 0xd7c165819b1532 0xe7c3e38a31058e 0x11840f2855301e2 0xe0c0f28553073e))) (q (q (w 0x59c1488a5a8337 0xdec212842d177a 0x290c51a87cf0ec6 0x2a64096881f1052) (w 0xc4c68cff068e 0x7942a980f1073e 0x10c54c88c48007 0xa44001819a8523)) (q (w 0xe0c078855303ca 0x1c2c33e85f88007 0x1ff442b86030b1a 0xcbc0cdc4dd085a) (w 0xd8c072839f0006 0x79400283b90246 0x222001c05b0aa6 0x226078839f177a)))))))) (q (q (q (q (q (q (q (w 0x33545c0829105c1 0xe7c07881671a12 0xdea170c1e50aa6 0xd7c01082e10efa) (w 0x342419580af0112 0x10b45c081670702 0x1f6c5188857084a 0x22ac51a87cf0ec6)) (q (w 0xc45788a7115a 0xe7c00080050522 0xd8c072855301e2 0x16c0f283b90246) (w 0x1622785168007 0x49c48a8b430a8d 0x248445a839f058e 0x154c0788a310f8e))) (q (q (w 0x172c2a3412786e6 0x215c6408601122a 0x10b43fc87fd0f0e 0xe7c093832f09ba) (w 0x49e0f2855301e2 0x205439d80050489 0x2f043a388070f3e 0x844010874d0eae)) (q (w 0x290c3c3837b02ce 0xb2c18187f50ff2 0x4a41a38cd5073e 0x154c0f28a99025a) (w 0x1aa440a429181e2 0x84402985930e9a 0x215c1bd81670c06 0x1fe43fe8a430f0e)))) (q (q (q (w 0xcbc26e842d0fea 0x2a640948bbd0522 0x3354093891b068e 0x3c41cf87c71462) (w 0x248449288b50aa6 0xcbc29a405383ca 0x1fdc428842d1a2a 0x22d42a9839f00a6)) (q (w 0x14e0f28921124a 0x19943518e89125d 0xc5c38082b504e2 0xcac48a816700a2) (w 0xcbc0448229085a 0x1d8c41d842d0656 0x229c4558a350f9e 0x22d44908053115e))) (q (q (w 0xe7c1e383c50006 0x16c0f2855301e2 0x379c33e879a8007 0x1cec36986d70e16) (w 0x269c1b3858d0b26 0x14e5188cd50f8e 0x3c411d8239116d 0x37240a740898aa6)) (q (w 0x14c04489350712 0x1d641d8875b056e 0x3c41cf895f12aa 0x48c6c88a310aa6) (w 0x1e6c54b40538772 0xec4679867d056e 0x1b4c36b870b1bce 0x269c1b3858d0b26))))) (q (q (q (q (w 0x49e5188cd50f8e 0x30641d981831325 0x14c0a7c0e5030a 0xf4c1ef83e107ba) (w 0xe1a029c3b90246 0x16343858bfd178a 0x2e045e28cb68523 0x216c36f87630cf2)) (q (w 0x154c288860309d2 0x25541d8829103ca 0xa4651880f1073e 0xadc15ac69f0f35) (w 0x1c2c1d888150cfa 0x164c36986d71282 0x1f1c4d383670b1a 0xa42165ca3119aa))) (q (q (w 0xf7402984dd029e 0x42a98a310702 0xee4091800307a6 0x53c45e405380b6) (w 0xf4c1dc812300a6 0x372467740538006 0x49c04489150712 0x28c42a980f1073e)) (q (w 0x48c1d98925116a 0x348c5c040898772 0x1c5c3bd870a824f 0x214c30186010b1a) (w 0x49c3c4878710de 0x14c48d808909ba 0xe7c0008a310702 0x16c0f2855301e2)))) (q (q (q (w 0xf7c1f083dd07a6 0xc20f83c5078e 0x2261c4895480a7 0x3b7a093c66114b5) (w 0x1d6409383e319a2 0xf740a78088824f 0x30142dd408987a6 0x2241c4891a8523)) (q (w 0x1e145c081250113 0x48c078839f00a6 0xf741e9805b0772 0x14e00183c5078e) (w 0x22215ac2b51029 0xee409183c7078a 0x2e0409283dd07a6 0xe7c02988af0ec6))) (q (q (w 0xe001805b01e2 0x1c7472b85c316e1 0x8a427486d114ba 0x14e51889a70a22) (w 0x68c4a58ad70a15 0x15dc0c182290476 0x32d43458a111cae 0xe7c029858d0e16)) (q (w 0x28c43e380e501e2 0x48c42f807d029e 0xf1c49688e50772 0x3a7a02dc3c512ce) (w 0x1a8c7448a1104ae 0x3cac092838b04e2 0x2262168161062e 0x269a170c5a51df9)))))) (q (q (q (q (q (w 0x1c2c11483038b1a 0xb8472b868b14ba 0x1d8c41d8089039e 0x16c45788ab146a) (w 0xe7c472885f00fa 0x394000890d01e2 0xf1c49683b90246 0x16e00183c512ce)) (q (w 0x10540df85a51cb1 0x20c38e801b0b86 0x61428880530da2 0x1d5c42140539462) (w 0x349c25485990482 0x395c11985750306 0x1c2c65a868b1422 0x4a450480530b1a))) (q (q (w 0x238c4eb81250262 0x2ef4518892d01ca 0x296a029c0f10f8e 0x1b4438d86a7131e) (w 0x6fe01080f10a22 0x395c0c180f705c1 0x6fc2c6870b0d16 0x7443ec8b5902c6)) (q (w 0x2a641be81cf03c2 0x39447189ef00a6 0x1f1c5de8a31125a 0x2f02029c39f01e2) (w 0x10b40b3832f0042 0x18c435f41bf884a 0x1e7c35382451a56 0xa461e874713b2)))) (q (q (q (w 0x27bc288851709da 0x5aa122c8e313ae 0x3af44ec807d0bbe 0x395c12082e109f6) (w 0x1c2c65a868b1422 0x78421482450b1a 0x4b410881bf039e 0xdf41bd8a090252)) (q (w 0x1d8c3ed886f1766 0x14c45788ab146a 0x16c4cc8347177a 0xe7c47289d713de) (w 0x394000890d01e2 0xf1c49683b90246 0x1f1c00183c512ce 0x189436f40539462))) (q (q (w 0x169427d8cb500b7 0xd9c1148a5d1cae 0x1f407281851c1e 0x12720b5c8e510be) (w 0x105450881bf841e 0x5741708bd11cae 0x252c795842d039e 0x28d43d88ac302bb)) (q (w 0x217c03e816b115e 0x614078839f11ca 0x24b41dc812301ca 0x152c1e28967078e) (w 0x1a2c16282ec82d7 0x32d45d18a108423 0x11ac1088e570b4a 0x17441d87651002))))) (q (q (q (q (w 0xcac19787d70042 0x37d41be815f062e 0x8a44cc890d073e 0x112476c8e5682bf) (w 0x61447284fb09fa 0xdf43e8815e848b 0x57e4cc890d073e 0xd8e2a185c31865)) (q (w 0x105452e80830939 0xdee0c288e51cae 0x73c57b853f18ad 0x169475e812502be) (w 0x57e114824506f6 0xd8c2348c451155 0x32d40af8a1108e2 0x8a4122837b0b4a))) (q (q (w 0x153c0b58999177a 0x1f1c029854b1d0a 0x448680f1073e 0x24b41dc812301ca) (w 0xc1e28967078e 0x1c6c35389d880a7 0xd9c07086d30696 0x33e436887e082bf)) (q (w 0x57c3e688271a06 0x198410c844f17f6 0x7412a8a111296 0x19ac24e822904c6) (w 0xb8472b841506f6 0x1f404481cf03a2 0x238c4eb885f0156 0x614078839f11ca)))) (q (q (q (w 0x1272044c92d01ca 0x395c20a837b04aa 0x2ef20afc18511ca 0x2c344ee88290f9e) (w 0x349c6648cb50952 0x57c2ba85a50306 0x10942168f2b065e 0xe7c47189d713de)) (q (w 0x30f20b5c34701e2 0x57c24e894b003a 0x275c4f78e57082a 0x1c2a122c18511ca) (w 0x16940c182e101ee 0x5ac0e781e1048a 0xd1c1be8129025a 0x3941cf80891332))) (q (q (w 0x1f40ae4089925a 0xe7c472885f1586 0x3de2a580e5030a 0x10b427d815f1e55) (w 0xdf4092815b06c6 0x152c74280f71332 0x1e143d488a70112 0x14c3fb87d310d6)) (q (w 0x24b44b3812301ca 0xe7c1e383c50772 0x14e0008003121a 0xf14496814f12cd) (w 0xf4c1eb8123078e 0x258a001c00300a6 0x3042029c003078a 0x1bf431c86370d02))))))) (q (q (q (q (q (q (w 0x334415e80898d9e 0x224c1078a030cc2 0x279c4e7855d13ea 0x1e842fe40f7830a) (w 0x215c3fa8a7f092e 0x3b407b415b8ffa 0x1fd453f80df06ca 0x1fec43787f71592)) (q (w 0x3b61958a0114fa 0x56c07bc65f06b9 0x7944f389cf11b6 0x1544d280ab031a) (w 0xcac5008a7d0eb6 0xd646478cbe82b7 0x1fdc3e387f514fe 0x2804000890914fa))) (q (q (w 0x382424c415d8656 0xb44114823b14ba 0x56c74280ed02ba 0x44848359191e) (w 0x1544d2807d01ca 0x3b602980030eb6 0xed406082df1c75 0x1a2c44e818305c2)) (q (w 0x251c19d852f0e16 0x1d6c4d2807d01da 0x14c072800300aa 0x251c1958c3a81db) (w 0x26541a3890903ca 0x150c36e8b0082b7 0x1c7c5d185c31406 0x157423886a308d2)))) (q (q (q (w 0x4945238a7f0cd2 0x7942168df50fea 0x3b3c35e415d9402 0x1bec367871f09b6) (w 0x169444f82ec82bf 0x280c24c868f04ae 0x13640af416b85a2 0x1a8c32d82bd1ae2)) (q (w 0x14bc20a8c5c82bf 0x82a122c1850b4a 0x60c57b81a500fa 0x1a8c78b8ba285db) (w 0x177c1768c5708d2 0x60c27d858b0b86 0x914385868b113a 0x57418b855d02d6))) (q (q (w 0x3944848359191e 0x14c076815b132a 0x56e00080031402 0x3a144ff813102ed) (w 0x323c076899502b6 0x2804000890906b2 0x3b60018e8f0006 0xf4c1eb814f0245)) (q (w 0x330a029c05301da 0x14c7b140ed81ee 0x1a9c6be40038006 0x285c3078a0d1e66) (w 0x15c163822b0476 0x1e1c5c081671902 0x1fe453f87c71462 0xcac79287f50fee))))) (q (q (q (q (w 0x277c0f2855301e2 0x14e1cf89f711d6 0x1f240af831f1245 0x1b4c32d86a306ce) (w 0x28cc212415b857a 0x1a542518d710be6 0x278452a82c50cfa 0x217c19d815b0452)) (q (w 0x3c415e86d1084e 0x23ac4ef81e50aa6 0x56e1cf8a1713ee 0x20ec5c08d250ca5) (w 0x56c45788ab0ec6 0x285c351865b0c2a 0xe7c47680f116e6 0x2444029894f13e2))) (q (q (w 0xbda029c0010e8a 0x1fe466a88410b26 0x1f343e4882710ae 0x2a640968347073e) (w 0x56e07881e50aa6 0x1c4c26c884f0c05 0x1bf423588150e76 0x202c32d82bd0df6)) (q (w 0x8cc3a5874d0eae 0x2ef43078a171b2a 0x27dc47589df02b6 0x7942a98a990252) (w 0xd1c4508a0d01e2 0x19ec5de415b873e 0x28d43e787630fb6 0xd1c54c815b115e)))) (q (q (q (w 0x277c4fb8053133a 0xe7c3a2855303ca 0x4001891101e2 0x14e0018a1313d2) (w 0x1e9a0adc0011221 0x9c432f8ec1036e 0x172c64e8125071e 0x339a0aec60f141a)) (q (w 0x1f2c4138a3719aa 0x1d544a083670f9a 0x2e2c02b80590ee2 0x3c40ae8a170cc2) (w 0x23ac4ef81e50aa6 0x32020aec39f13ee 0x32746be84dd16f6 0x285c3078a0d0b96))) (q (q (w 0x574115823b0472 0x7942a980f1129e 0x5761cf89f713be 0x2514744883b0f11) (w 0xe1c09282710d46 0x5745b98a170712 0x56c4ce8745083e 0xc1e983e107be)) (q (w 0xc509805307ba 0x2d82029c003059e 0x15c22881671042 0x56e07886d91282) (w 0x20520aec05702cd 0xc502415f8d56 0x39140b2400380a6 0x15c26c86a080a7)))))) (q (q (q (q (q (w 0x173c0b386030e36 0x1e1442888a70b8e 0x154c07889a71542 0x15e1a6834b0da6) (w 0xf344e2815b0fc5 0x15c2c68595196a 0x25642a988cd136e 0x746864057874a)) (q (w 0x1f8c1708941082a 0xf34072818500fa 0x15c0e781db123e 0x233c46689b70156) (w 0x75a0adc3a512b2 0x165402b89a70f0a 0x56c42f891f03b6 0x25642a980f1119e))) (q (q (w 0x1f94330856880af 0x164c65a83cd138a 0x26dc4dd858d0b2a 0x33542a4815b92b2) (w 0x1f2c53f8827146e 0x15c1b387c50f9a 0x15e2a980f1074a 0xd241b385d50f89)) (q (w 0x270c07880571342 0x319202bc00111fe 0x6920b5c6d3114e 0xb5c0068075023e) (w 0xed420382b7059a 0x31c40c181870766 0x32c44e28cc70d1a 0x269c2c6870b0cfa)))) (q (q (q (w 0x1b5c0b587bb1592 0x270c2a980f106b2 0xc8c168800111fe 0x1d600189bf026a) (w 0x1bec658848d16c1 0x1c7208fc6cf0da2 0x2fea0b5c71b04e6 0x47c58681d30bde)) (q (w 0x1c2c33e816b0da2 0x33542a4858d0b26 0x2d644138a371902 0x1f143e687cb14fe) (w 0x247c4d0807506ce 0x4d402b83cb077e 0x3c446689b71376 0x23fc4e189bf0aa6))) (q (q (w 0x250202bc0030002 0x32d43f189c508a2 0x23344db8959079a 0xd6c63840758692) (w 0x271208fccc70d1a 0x4d6168811f1ba6 0x1c2c0cb867d00ea 0x228c5b0858d123e)) (q (w 0x229c5188ac9134e 0x262c4d08e81057a 0x2ef436986d90692 0x270c2a980f106ce) (w 0x1d649e800111fe 0x3a043f481350799 0x268439d867d032e 0xaf437f86fb0e16))))) (q (q (q (q (w 0x163453f89b71376 0x20da09ac595123e 0x60c37d86171a4e 0x1f944e28c710ea6) (w 0xf340728cb50d16 0x26dc4dd83a50e16 0x11520bbc959123e 0x31c40c38883003a)) (q (w 0x8ae4e28cc70d1a 0x1c7440186fb0e91 0x162c5b085c30456 0x31c40c184fb1a4e) (w 0x374c4e28cc70d1a 0x65c0bb867d05a2 0x270464389a10e16 0x33544db89bb1142))) (q (q (w 0x247c2c9858d0aa6 0x270c07885f50b2a 0x262c1a3800111fe 0x209c51b85f5026a) (w 0x1f343e587cf14fe 0x270c07880750f8a 0x15c49e800111fe 0x37a202bc003137e)) (q (w 0x22b41e6807583b6 0x3bac4e0871b0fc6 0x3c146ab84e90da2 0x3c446689b70a22) (w 0x361209ac2350aa6 0x1c7c64086cf0b9e 0x29fc3b18b43057a 0x197c40f8829148e)))) (q (q (q (w 0x169463841778d46 0x1c2c48e822b8b6e 0x4d422683a50c92 0x1a3c35181770a2e) (w 0x8ec11a89c512b2 0x154c07888cd1376 0x8cc51741358452 0x26ec3358649138a)) (q (w 0x113411488cd136e 0x136440c41778052 0x1a8c360879d0eae 0x256416a82d3045e) (w 0x23344db89bb196a 0x8fc3f3422f90de 0x19f411789c50466 0x26dc0c6822b0e16))) (q (q (w 0x8be1d289c3119a 0x5dc1178075123d 0x27042fa88ad1156 0x13a436886d50052) (w 0x144428b8f051aae 0x314c2a980f119aa 0x1d600088ff1386 0x220a0bbc6650c65)) (q (w 0x256452e84150106 0x8ac0bb89c5047e 0x8be11485b70b4a 0xed408f830d0765) (w 0x1a346388183196a 0x78c03b411f8d0e 0x136422786030962 0x208c42988250aa6))))))))) (q (q (q (q (q (q (q (w 0x1bec30b883880ef 0x1dc2ba84ef1032 0x1fa4638874d0eda 0x39434587e30fca) (w 0x90411f8959079a 0x19f408f89c50466 0x6340cb822f0e16 0x26dc4dd800111fe)) (q (w 0xe941af89c3119a 0x1d243b24077904e 0x8e60b5805d0df6 0x180c2cb802109ba) (w 0x247c0ed8e4f02ce 0x29fc3b1885300ee 0x1d440f88291046 0x3c446689b71376))) (q (q (w 0x314c09a893d0aa6 0x1d600088ff1386 0xcc203bc6651d35 0x334465082b903c6) (w 0x1f0c2ae869f0f36 0x18c43ab874d1032 0x27141198d2b089e 0x22b4455886f00ee)) (q (w 0x113401489c1114e 0x355c2fa84e90daa 0x335428885171e0a 0x3c446689b71376) (w 0x1bfc49e82290aa6 0x1a1440f424592b2 0x268437f83bf048a 0x314c47f813500ea)))) (q (q (q (w 0x271203ac9c30002 0x4d611d8235192e 0x1bec30b869f0985 0x1f943a6875309de) (w 0x90411f83cd0fc6 0x65c08f89c50466 0x26dc4dd83a50e16 0x164c2c6835f119a)) (q (w 0x1d42ca891f0b1e 0x18b425542459386 0x13ac323427386ae 0x26ec1398d470f7a) (w 0x164c2a988cd136e 0x90415e88a70b1e 0x229c518893d0dfe 0x256465a89c5057a))) (q (q (w 0x9144d086ff077e 0x1d42c68135127a 0x15c4df88ff06be 0xc4e1800118a6) (w 0x1d630f8b9480af 0x319c4e042458d0e 0x99401d8a268573 0x233c34382450592)) (q (w 0xb1e346870a848b 0x60c122822b18e2 0x36441d883b3029e 0x3b5c03a822a848b) (w 0x113409d8161039e 0x209c28b8f051aae 0x1d543e6868f0efe 0x33c41f5836712b2))))) (q (q (q (q (w 0x26841a483e7077e 0xf4c46689bb048a 0x3c44d388a70f0a 0x1dc203ac9bf11fe) (w 0x15746738ca103a6 0x1f2c27489c1146e 0x2b4c2888d570f9a 0x23344db89bb19aa)) (q (w 0x205209dc55301e2 0x1b5c4a08cb10d62 0x1f3c51b836719ae 0x273409d8829104a) (w 0x198410c8451089e 0x1ea446689b71376 0x3204453887f10a2 0x3c42a989a70f0a))) (q (q (w 0x17f42e582b88277 0x271403a891f03b6 0x21443c28c810276 0x270c2a98c53134e) (w 0x1d64df88ff01e2 0x1c44115811f0e15 0x19946c881971106 0x32d40bb822a823f)) (q (w 0x26841df895904ae 0x11a45d1413b823e 0x19a4034855d0902 0x145c6ab844d1382) (w 0x372c1e641d38aa6 0x28dc1b389410fc6 0x74c41488250f9e 0x36440cb8883003a)))) (q (q (q (w 0x21ac46689b7074a 0x6340788553134e 0x314c47f813b138a 0x9166ab864683a7) (w 0xd241b387cd104e 0xf4c07881d31342 0x191a0e9cc5311fe 0x76c15cc5fd0b96)) (q (w 0x1d449e81d3123e 0x3c42a989a710a2 0x270c62989bf11fe 0x1d600180570002) (w 0x1a340e9ceef18e1 0xb2666383d30e16 0x15c1648c7d1341 0x1d42ca891f0b1a))) (q (q (w 0xb2600189bf1386 0x2504616869f1029 0xb4e1b38bbd0da6 0x1f2c51b8dcb02b5) (w 0x19f443f88a705a6 0x26ec1d2870b0596 0xf4c07888cd136e 0x314c2c785930b1a)) (q (w 0x154c330821908a2 0x56e00088ff1386 0x209c30b8c8113b5 0x1f143e6888b16b2) (w 0xd241f483eb06ce 0x14140ad89a10dfe 0xb244e286610432 0x23fc2a980f11376)))))) (q (q (q (q (q (w 0x164c02b800118a6 0x26fc4e180750b1e 0x3a04166415b8006 0x262c1d88bfd029e) (w 0x28dc6e942c9977a 0x1c2c33e82c90f96 0xb2647f80f1032e 0x28dc385867d1ba5)) (q (w 0x26841a483670f96 0x24f409d89c50592 0xf4c47f80f102b6 0x165448f858d00ae) (w 0x44e18c5300ea 0x31c203ac003137e 0x6140df415b8d26 0x4d44e289590456))) (q (q (w 0x6fe467823b046a 0x2564345869303a5 0x2714117823f0e16 0x6fc49e811f032e) (w 0xa4208fc3d31b22 0x32d4331864b08b2 0x8d44e289590d1e 0x272a0dfc2290476)) (q (w 0x256403b8c270972 0xf2c64b81770796 0x1de49e822907a6 0x1a7c3cd82fd0575) (w 0x113c3a687b5102a 0x3c1472886d10daa 0x28c466a85110a2e 0xae20bbc55301e2)))) (q (q (q (w 0x5da0e9c93d10a2 0x8fc0e987c706be 0x1dc4e282330482 0x247c0ed8595037e) (w 0x26dc4dd83a5023e 0x23fc4df8553119a 0x1de4e183d318a6 0x4d4115861f16d5)) (q (w 0x8a411a89590d1e 0x47e48e823b138a 0xf8a09ac3d30275 0x18a431583a90f2e) (w 0x1efc3a584ef1116 0x21bc0e981e30ee2 0x91440f88251462 0x3c446689b71376))) (q (q (w 0xfa41a486ff0aa6 0x904119893d07d6 0x351c15a413b847e 0x1bfc51882730e9a) (w 0xf8a0bbc2410466 0x2d843188a5b015e 0x3c40b08167167e 0x1e1412082330aa6)) (q (w 0x379c38c41bf90fe 0x207a0e9c1e30bde 0x5840df8b3f02b2 0x26ec3c288a703a6) (w 0x154c07888cd136e 0x163c2c982410466 0x5641d3817682b3 0x164c2c7870b0cfa))))) (q (q (q (q (w 0x4d44e2813b0b1a 0x154c46689b71376 0xd2437f88ff137e 0xfa41f5811f127a) (w 0x24744d083e718a6 0x400189c300ee 0x194a02bc07500ae 0x15c4e3407585fe)) (q (w 0xdac47c40038006 0x4e202bc0030002 0x345c47981df01ee 0x22c4480890504a2) (w 0x23e41b48001121a 0x362203bc0010006 0x223447980d303be 0x1a0c47b824d1a2e))) (q (q (w 0x1a8c30a872311f6 0x4486803701fa 0x47e1b486610656 0x447c8077121e) (w 0x345a03bc0570006 0x172c7484135958e 0x23d409a88f30272 0x243447c805700ee)) (q (w 0xdaa02bc0030002 0x23d4633890f023e 0x15c2a58e851586 0x15e001800111f2) (w 0x34c10d80371119 0xe241c3836b06d2 0x1de1e983dd11f6 0x15a08fc6830e45)))) (q (q (q (w 0x400188f900ee 0x92412c888c80af 0x4d609b88f480ef 0x4e634186610e45) (w 0x93448788f71a3e 0x4ee1b48d171cba 0x225a0acc0d31915 0xdac1b480370276)) (q (w 0x15c1cb88fb051e 0x4ee000800311f2 0x5de0698c891719 0x402b813b0269) (w 0x4d604d820a80af 0x1ff442b80f70bf9 0x25e44ba88c114fa 0x3cbc1d181e50aa6))) (q (q (w 0x19e463740f7851e 0x16dc10e8c7510f6 0x198c656870b04ca 0x4e44c1413b9186) (w 0xec40c189530276 0x48c6c883b3029e 0x3cbc07b83d307ae 0xc4c08057051e)) (q (w 0x4ee0c1813a837f 0x25e44ba88c101d9 0x8ae1d181d383ca 0x35141f184a510fd) (w 0xe3c4c181250cc2 0x60c15b8bc5195a 0x19f45fe83b30762 0x25bc091814f0e16))))))) (q (q (q (q (q (q (w 0xf741eb83e107be 0x164c2c7822b07a6 0x230479781bf0b1a 0x26042a9897912ea) (w 0x15c1d1828f0006 0xc07b8980837f 0x28c44298c3e81ef 0x58402887850f0e)) (q (w 0x3cf432f812514c2 0xa3c4c085530aba 0x2ea44bf422b8cc6 0x3cbc07585530456) (w 0x79414783a30b2a 0x19f4750422b9302 0xecc79e87230382 0x19844bf855d13ea))) (q (q (w 0x48c11589831752 0xf4c1ee83d712de 0x3ac2ca8f2f01ee 0x40df811d1232) (w 0xa3c00189810aa6 0x7ac09140f780ae 0x6fe2d287a4823b 0x706216832f0b09)) (q (w 0x187c3888e5b10f5 0x32b438585b718ea 0x10941928e1483d7 0x39f2115c1e5085a) (w 0x9162fe822f8b96 0x30ca139c1e50aa6 0x4741d2822b0b9e 0x29fc51a842d065e)))) (q (q (q (w 0x2304139884f10b6 0x63464a81e512f2 0x65c0df81ea84e7 0x32d458941bf8cca) (w 0x25fc2e18937037e 0x335a0dfc9810b96 0xcbc54b88a71592 0x7ae21684250382)) (q (w 0x6fc4a98325195d 0x260464a81e5196a 0x180435d8cd68523 0x2b243f285cf0ea6) (w 0xcbc45383cf0456 0x79421681c1064a 0x1bec3538c62856b 0xf44300871f025e))) (q (q (w 0x25fc2e584eb0a66 0x1fd44158a7f1b92 0x25d446083a5056a 0x32540f2855312f2) (w 0x1aec0f542b59302 0x3164300812f03d7 0x10b46e4897f0b96 0x48c08e88af146a)) (q (w 0x23041488983056a 0x7942a9897912ea 0x164c2c6818d192a 0x3dc49b82730b1e) (w 0xad6001898100ae 0x1ad438f8dcf1305 0x5ac2e78cb50d9e 0xc941978cc912a6))))) (q (q (q (q (w 0x28d4564842d084a 0x213c42d885114fe 0x16342c9858f056a 0x25e44ba88c104e6) (w 0x3dc49b8c9503ca 0x9ce001898100ae 0x304a15ac4f11cf9 0x5aa15bc6650d1e)) (q (w 0x228c66a844f0da2 0xcbc22682b71306 0x28c42168f450a2e 0x216c4288a7f146a) (w 0x3ac2ca82b5109e 0x25d446082731232 0x24dc64a81e50aa6 0xc4c0805701ee))) (q (q (w 0x33bc2958e7c84e7 0x48c15bc3890766 0xf4c1ee83d712de 0x3dc49b800104e6) (w 0x1fa440c40f78006 0x1bfc37d86fd079e 0x39c03c819084e7 0x30f2073c7630f2a)) (q (w 0x10f40b542b99af2 0x344c28b8bc31a1e 0x345452882c98aa6 0x59a165c5530c06) (w 0x180c16580b114a2 0x29fc518878710ae 0x1fd43fb87f90ffa 0x2c60f28553085a)))) (q (q (q (w 0x3b8a165c32b1271 0x1060218041008a 0x29fc51887870591 0x34543fa87f70ff2) (w 0x7aa164c5530c06 0x24fc130894d0a3a 0x180c164832b126a 0x7942a98d091a2a)) (q (w 0x296a0f5c36914a2 0x8c38d832b05f6 0xe0c0b385171786 0x214453f87631462) (w 0x154c0f5884f10b6 0x2f120f5ca5103ca 0xe2c1da86df0cf2 0x343406980d501ae))) (q (q (w 0xdc0f58ac703fe 0x2c41b583690552 0x1da415c805c83d7 0x1c6c17d87550ee2) (w 0x38fc28b42618046 0x229c3b18a3102ce 0x24fc18f8a87115e 0x342468a86030656)) (q (w 0x982169c1e50aa6 0x59c28b8bc3087a 0x29fc3b18a310706 0x213c42d88511486) (w 0x7942a982cb05a6 0xed475986de84c3 0x211406a80d70766 0x2b1c0ff8369006e)))))) (q (q (q (q (q (w 0x29440f5836b04c2 0x28c45e141eb8162 0x17a4550885104c3 0xcac45c42cb8b9e) (w 0x3812169c8bd03fe 0xb4c0f580b7015e 0x154c0588a510596 0x34ec0b540b183ca)) (q (w 0x1bfc55085c70a3a 0x1e1c42b8d1303d7 0x1fe43fe8a7f1462 0xb4e2a987f50fee) (w 0xb4c216832b19c5 0xb4e058812303ca 0xda40ff80371ac1 0x3b2416942d7958e))) (q (q (w 0x2c60588123077a 0xb4e011832b00b9 0xcbc26e878b0859 0xbde2a981e505c3) (w 0x1e1c42b8c5502cd 0x2c217dc7f90ffa 0x294407b40b185ee 0x24d407f8f5685ef)) (q (w 0x198476142fd922a 0xe2c138821b0532 0x1e1c3d58161024a 0xbf4195842d0ff2) (w 0xda476480371ac6 0x44442642fd86d6 0x245449a818501fe 0x343216bc2d706af)))) (q (q (q (w 0x61407f835b8222 0x3f44aa891b118e 0xbf41b582d70b2a 0x48c2ca81e50aa6) (w 0xbf67648ce285af 0x248407f81110875 0x10b419582fc86bb 0x1a7c4ed42fd83ca)) (q (w 0xe0c667871b19e2 0x1fe453f8a310f0e 0x154c17e87f50fee 0x165417b82d70dfe) (w 0x3dc058858f0b26 0x79431d42d780ae 0xbde2c6870b0cfa 0x320419487871d45))) (q (q (w 0xbdc16b42fd83ca 0x2c602b80f70162 0xaa401b821d1a19 0x309c6af42d786d2) (w 0xdac06a82d712aa 0xda217bc3b10766 0xb5c08d895504be 0xbdc0c6836b01aa)) (q (w 0xf5c09183b30762 0x405883d307ba 0x1b4c75440b181ee 0xae61c18c3d0572) (w 0x1ff442b81e50591 0x1a340c380168593 0x86c1358d0d0d0e 0xda41c582a9006e))))) (q (q (q (q (w 0x2634076893885ef 0x4941c181e505ee 0x17ca076c58d0e16 0x19f40768ac706ba) (w 0xe0c164858d0e16 0x147468987f514fe 0x1e1c0b087fd10ae 0x7942a980df0ff2)) (q (w 0x154c192842d0336 0x3b61b582d103ca 0x1c2c33e8cff0bd9 0x28c402082c90b1a) (w 0x1fd453f83830fee 0x1ff442b851d1a2a 0x1fe43c38161025a 0x66c0f2855301be))) (q (q (w 0x7942a98325085a 0x48a020c36b01da 0x10602080ed8776 0x1020cdc2fb0591) (w 0x8741b440418792 0xdac06a82d71abe 0xb5a17bc3b10766 0xbda16bc36b01aa)) (q (w 0xf741eb81230792 0x3dc058804107a6 0x3b245c4404180ae 0x1bd432c87228163) (w 0x2a5436f86830a72 0x86c10f894d0716 0x245407f884d08ee 0x4dc192836b006e)))) (q (q (q (w 0x37ac49c42f786d2 0xbec17b80b085f7 0xa2a17bc3990746 0xe2c1888015026e) (w 0x63408d80d30712 0xdac1b4803705ee 0x1041cc83a305f6 0x10602b80f70002)) (q (w 0x259c02bcafd0219 0xbde5ab842c821b 0x28444a583210271 0xdac1b48d3d04a2) (w 0xb1e2db82c68273 0x4320eec1dd1295 0x3b4c02080f70272 0x43602080f7125a))) (w 0xdac1b48037112d 0x9cc1dd031a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1144037463540572278),(1,76775054641742657115570229),(2,102762421323925919114043412),(3,1338767792904755849467804898082820),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(23,9445602263283052814470),(26,76170960671323168414474373),(32,345768926170824872671025706224710045933604),(38,869297544702009501),(41,58491711129414101500490109144608718865),(42,102816619552941),(43,1008905833943924764),(45,128658162991266),(46,1188972292932182020),(57,756688309946753156),(58,108203214782563846782967855),(59,6678482553739794333720),(61,296760788041313190439944448717391366594693),(63,9334975827192111595665),(68,484583194484848313484609682312212359970820),(74,14942214005766452543494),(78,869299193499590809),(82,770037092184147794407211909142),(83,13208440778806679494697),(84,95668115996806),(88,99508755431452),(90,139102986543277),(92,9371761230047717007486),(95,974901),(101,1062952328007803037),(104,819740898450915381),(112,11363649242107258019859),(114,139101979648157),(115,324033548168091217132330743090220640086523130436288528),(118,12482781229),(123,345768926170824872672981101640464776831012),(126,572022028224618537),(134,345768926170824872671025706218111633752092),(142,210019204194369),(143,4685941424612031438884),(144,76775054641742660873953398),(145,1523770),(147,275381894294905395317737659912790822246427204431953924),(154,8265006132368407511192),(155,11342643257),(156,37222684200998693309550168881951678493),(157,5132016662785788986476866076557364),(158,250082628352133904007818453028),(163,8560081978854747472005),(165,628941247846624910751009652919),(166,534855084482612888824553070738),(167,1139515171880149149),(168,10920765256401850540068),(171,1044930232648343685),(172,824251101658390675),(173,76473302901278406086074432),(174,693273020434064477219409002501),(175,980486898604376493412441407535),(181,519972560624373212526065771457149558456326),(187,7932924202796765585555),(191,8117522257819062239384),(194,102815948365981),(195,120409074008211),(197,56220954281838906400981132),(203,102815679930525),(205,29322792856900742433362348009092443347150210015252),(213,12986944727638819987479),(215,125906229297285),(217,9445881489758753128582),(219,15237582626914931818534),(223,344403809019173567484511448790031359442984),(224,19184980896527265831212200417613908185009067813922904616468486),(233,29910206063363439023310883339855274009),(234,9335106465116410019864),(235,693273020434064475570141560849),(244,1062977070777532549),(245,285878493063048163018832305555442827123132726323052550),(246,783714856385847430),(248,1013405584475791494),(250,1013405584475758726),(253,869290396399902854),(255,12148121769),(259,1135035204906491929),(262,195725217333349),(263,9335083928427649278085),(264,9335110950025614958756),(268,257522056795314166893839196185),(273,6899870508621260685452),(275,9335025395928627650713),(277,239464030011233769188854638671517712622801592084725766),(279,6641589044697962897460),(284,285857938220849641622931994260996286485549685948858372),(289,128657693253660),(290,7139853889981332514740948290666528),(291,11437427216151650689062),(301,69218936137680961276256320),(304,15385138550811373772820),(306,1062975417147867270),(308,1026919682631073957),(311,106115422937242),(313,314473947325474125029243715612),(314,1582191373794258791636246970105860),(319,129757741859029),(320,572012681570418733),(321,1135035763789561884),(322,13577290084189758423057),(324,6899798442230055862412),(325,95668787273890),(326,100067236438178),(328,2821356003485069864833117788352827258468368409),(329,421996660355358394052522362193109764456468),(333,107900466539568310081847304),(336,9371761236095299428478),(337,309076906121597217537297845656321045869507588479238150),(338,93696104703966974746763283),(340,1499271),(344,495451487905120301),(346,7139853889981332514737098456465437),(347,57430876338236152368791604),(348,285874654246208552100099184605023467126382968501747716),(350,210015244730430),(355,139103590523037),(356,3579442487414641410321644814955679381014609936),(357,172883050476396106069464443605377454694420),(359,138551351525429),(361,9740191655030348185609),(363,100617462046875),(364,1144013822497103998),(368,240188176162134634838727327761),(370,4685959439010876489769),(372,864791196093325353),(374,344402978170544091245290102142813628203156),(378,837769594772398143),(379,1785012996066870552296478654775316),(381,819686471887028249),(382,1967611628648458475278250492985361),(385,1032508789162550651258862338068),(388,139652339499127),(389,11476992167),(393,140754602549415),(417,141295700672576),(427,56523960545025250742829084),(429,6678451024144154902662),(442,534854480056560543610554261638),(444,11437260579666835849238),(449,210015244378174),(450,12752183431),(454,855784545655709849),(488,14093884496543493054526),(498,1053962173263708200),(511,9445602261084298018950),(520,9445881514501187780822),(521,869292046204256390),(522,8043699253277296402579),(523,9371810785588483047579),(524,14094213283),(529,1031438677166071941),(530,11806488200064675471392),(533,35667370448773717693169734),(544,14093884494344469831742),(546,887298196832829572),(547,109412279795844),(548,950348591616016516),(549,1022406185653944452),(553,25390246427773483714920452),(554,1459221259950268420),(563,1026937276964839556),(565,21878194247),(566,1753287),(569,972861642219094151),(570,4605269957576641661647759859619637851299495942),(583,15369773209),(584,923326993851793540),(589,986377388634980484),(590,1058434982672908420),(592,128657491853447),(595,995395578844594204),(596,12544182333624451440660),(610,125908847091925),(615,23575750763104378258849801),(616,8744810658609149419689),(617,886403456061458994283219091522),(618,564565342529856740876622667840),(623,1513262256791060496),(627,123159329734800),(632,106390158035979087915786269),(640,981902380739747986),(644,981887534513750162),(646,93091014735466093991051269),(652,71334482607099957166186636),(654,12986944725439595782176),(662,250091696476507745731731668997),(664,103367511432038939215175750),(702,128150638308093626264731674),(708,963886882651070610),(715,12986944725439058542621),(734,1135030266232471708),(736,105015508533415),(747,12913288357382577635358),(749,633902377437122862257838407832),(753,1008928926708973726),(754,157163363504351362054899922506974568148296856426425122912150470662),(755,1144037465621446814),(756,106390158035981836896182303),(772,9482567811772752035991),(773,99516809420933),(774,8412670144302153113621),(775,17181745367),(780,124825317342716425280978979),(782,29924234800717893378031620),(785,12482781237),(786,128658163130530),(791,1445786879274057776),(799,1058469072567173276),(801,1062977070777991381),(807,76473302856242410617045036),(822,815243902067245096),(823,1144042962843959422),(844,16118796210816062383851914162965127193),(854,16040935598),(855,8449581680389763965064),(867,16980476097),(870,9445602261084297994374),(877,1139531116745236628),(892,139103792013528),(905,15237582626914931621950),(906,344405138247169364188702636183750532333716),(911,1720444884026638398),(912,1777863),(913,4685959440663365156900),(918,1396149973036736553),(925,123314344747336099095494722),(931,14351864145614343290884),(932,14352044320389790793794),(933,14499438098204019703812),(934,14647012050793696116740),(936,693275741697817784297118154772),(937,14794766178158820032578),(938,14610172612439680614406),(939,15089733908562725355524),(940,15089787958356128956422),(941,102816619421853),(942,240188780772717486579109855257),(943,3481897),(944,84930876002923001273434120),(945,3547417),(949,3219725),(951,14351918195407746891782),(952,14462598659850004201478),(953,139653614125096),(954,14794640053176776130566),(956,229254952820781),(960,1744480360882367976155257424183302),(963,3449113),(966,15101239489),(967,3219739),(968,292179540974397115527594188822),(969,3416349),(970,3547421),(971,15237582615369187237914),(973,126035018195834416413818922),(977,272378243665865460694275981344),(981,3449129),(982,2109509264084285687177835008262164),(984,3547433),(985,3219755),(987,3285291),(990,15385134061506068627506),(991,1582186420220897410657437207363590),(995,3416373),(999,3547445),(1005,3547447),(1006,3416379),(1015,1582186424452580546205703156662278),(1016,3350847),(1017,1157531219388539030),(1023,1053962173263822902),(1026,3252549),(1028,2097381),(1030,3252551),(1032,1144019321196298385),(1033,14499618272979467206722),(1034,14610298737421724516418),(1035,732891939054745133107468615688),(1036,15053020595190753755202),(1037,15532708014095745040434),(1041,3449173),(1043,3514709),(1045,3383639),(1047,29319919505400515398967321),(1049,3514711),(1053,3481959),(1058,774708206148550700),(1062,756693807639068712),(1067,3514721),(1068,1144003375592931454),(1071,6899906537417474179206),(1072,3449189),(1073,107598235323386772274356229),(1076,9445881489758954430598),(1078,3449191),(1079,3481969),(1082,1026909785281298532),(1083,729668911339962396),(1084,963859390498111574),(1085,810737003167514676),(1089,864780198695960640),(1090,6715385049086065410102),(1093,15237560108916392214578),(1094,729666712316706840),(1095,138549337931908),(1096,12215214247),(1097,954852191243370580),(1098,12617996332616766644249),(1100,70125962651879894840049796),(1101,65893984305373307922112576),(1102,1053962173800874068),(1106,93696104730989123407880230),(1119,572012682375766061),(1124,8412530538214551486492),(1125,12581116359116990382112),(1129,121510733242538),(1130,17249067104),(1132,534854781218009700555769921681),(1134,62870636635070970534658181),(1139,564532698138107373520033136656),(1153,140200283398314),(1155,139654889914487),(1166,105565599793205),(1171,1053962173263609884),(1181,837768498012233768),(1184,14647012061241271173124),(1186,84628386424216047893815318),(1198,15772459218),(1200,141304290852960),(1211,2548021),(1213,17248010336),(1220,1153060608466002085),(1224,42041379171200835079528178246426460184),(1233,12482682909),(1234,954858789118541908),(1235,1032469801304868079467978063892),(1238,1148557009174143198),(1239,17946626627417278626491726053383602196),(1244,8043699254927503499411),(1246,1153060607927615516),(1256,869299193298362528),(1258,7010587004059828691102),(1266,117659959255191),(1268,138551351279669),(1272,138551351410741),(1274,76775054659769703767113875),(1276,76776124665503221772820606),(1278,626469296887594293143093444636),(1294,995398333395869845),(1295,869299743993495686),(1296,6937351636592926365221033232228383),(1297,1612345847780401199),(1298,13577290084191100739601),(1300,11437553315291949621270),(1301,120409073991837),(1302,2150158270771006118228631549427716),(1304,3416405),(1306,3547457),(1307,3481957),(1308,842261651340263558),(1309,1008892082800304153),(1310,128658163130533),(1311,1026915284316102803),(1313,3383607),(1315,3383655),(1316,13171506753864769224774),(1317,4058770140504885927977),(1318,1135007171856506933),(1319,17181614233),(1323,886458763938104511956177436694),(1324,959366238043398301),(1325,23575750763100529028571140),(1326,9335110950025413558412),(1329,122060220833990),(1330,14295670931),(1331,15168397525),(1332,3449175),(1333,3137879),(1334,693273020692386448246155976724),(1335,38386973832960382882734105),(1336,139104060350621),(1337,8707655931444424056965),(1338,106390158035981836896362528),(1340,100065961246871),(1342,96717644530288697490612249),(1343,3383679),(1344,11437260579666835873814),(1345,945889557857612051978576912406),(1347,4259615215969825411185515176203802978713583622),(1349,972895731307823254),(1351,12282282143),(1352,140754468642973),(1353,8302007727800892760212),(1354,963870936712544402),(1355,2150158270771006118235229424582662),(1356,2393542229418190921537392270819348),(1357,1044931881915932808),(1358,2548009),(1359,12281438247),(1360,2576168112700238546999185020272672),(1361,2576168112700718175857000131002448),(1362,17181769881),(1363,959366236701114504),(1364,141300197654580),(1365,141299324289076),(1366,17181745368),(1367,17114833065),(1368,100616119697552),(1369,1876184),(1370,140754468774061),(1371,12147957907),(1372,1720444882952634419),(1373,1876121),(1374,954868685662224433),(1375,1900697),(1376,70126110225840184721735812),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,3416421),(1381,3023205),(1382,9445602261084029558918),(1383,139103791751321),(1384,1148524020670529670),(1385,6896781864114308599321605406228500),(1386,1148522920890466438),(1388,869295345141883030),(1389,869299743725060230),(1390,797232803100295327),(1391,70125667260751747770007684),(1392,1153061708312879287),(1393,8117409651884117090444),(1394,16912818262),(1395,15975132598552018321428),(1396,1044961022799683748),(1397,16980443329),(1399,16980344941),(1400,1900757),(1401,1745065),(1402,16980123817),(1404,139103792013465),(1405,140200014766233),(1406,12148121763),(1407,103367511432038939215175702),(1409,16980312257),(1410,869292046472691846),(1411,138550546104385),(1412,963870936913961112),(1413,140204712984792),(1415,106115422937238),(1416,64986884103283316152860806),(1418,819754099502686233),(1419,1843369),(1420,193132549882357630730099539972),(1421,17181253785),(1422,140200283398294),(1423,1148524019462701190),(1424,176480140083262),(1425,10330573028832560971783),(1428,12550619199),(1430,869290396399935622),(1431,138550947881005),(1432,17114833116),(1433,140204713017537),(1434,1657394489109315664),(1435,1062977070778040533),(1436,8560149534498828394632),(1437,139653010940059),(1440,9297974259800998125717),(1441,1720444883154165822),(1442,1153061705292898438),(1444,990912329042010308),(1445,1148524019731210374),(1446,69218235075823471862808709),(1447,9371810785588483047585),(1448,89464237146017267181756452),(1449,11437260579666835947561),(1450,118209782268057),(1452,3514649),(1453,8707786537483153735837),(1454,8707854109071897698437),(1455,1153060607593390253),(1456,102761941677051505598177305),(1457,118761685926023),(1458,118210252169369),(1459,139104060408001),(1460,17181712537),(1462,99517413400709),(1463,17181630617),(1466,16980385945),(1467,2097305),(1468,2097367),(1470,95668787273893),(1471,869294795788623926),(1472,693275741587177865995402526740),(1474,869295345074593936),(1475,765076263939606970228950638612),(1479,17047404663),(1480,15369412777),(1483,16980345025),(1484,16980386008),(1485,2097377),(1486,8707786535833684967581),(1487,14295670941),(1488,14295670937),(1489,196821105025094),(1490,125908847075538),(1491,9371810779537410039833),(1493,106389051208817216625811481),(1494,15705260236),(1495,102266125385793),(1496,869297543829512349),(1497,93694961032856553415655449),(1498,9445602264932320256134),(1499,89466672332408328712167432),(1500,1144014371111755800),(1501,76772582480766219212824629),(1502,11363446581224343371796),(1503,11363649243207575085076),(1504,1582191373794443236556237485244420),(1505,12544339963460102823956),(1506,128654404575399),(1507,108864805871769),(1508,10367507069172064059424),(1510,93696104703966975753502742),(1511,12544200349672429494291),(1512,89464237146016167670128648),(1513,1144052858851360960),(1514,8006589573104699326596),(1515,2941225),(1516,139652339515511),(1518,70730204146705234585125013),(1520,1044931881915957401),(1523,8117346601489669456017),(1524,6899875012220888047756),(1526,131403183644834),(1529,7969961814378463568008),(1530,1026913077574344741),(1532,9334921796641772249222),(1533,63473212956931658525613687957230845958),(1534,130307900031163),(1536,463042169349179571497212215443),(1538,121510733267131),(1540,1026915284315185189),(1541,123160135082128),(1542,2555776748051376657561661292544006),(1546,1067479020399337635),(1547,8412471985915394564120),(1548,129205368479917),(1549,1071986469458567338),(1550,1153061708246114526),(1551,756688304644497463),(1552,1139541012483776675),(1553,1153061707172241598),(1554,16912818260),(1555,104466155413667),(1557,68915450214100051573244036),(1558,34897455101275552323140190044093742336648392548358),(1559,1603338648726904873),(1560,108203214782563846984228905),(1562,1144037465016688736),(1563,32644723624129695970598953),(1564,495451488039313449),(1565,19647332212728334591008800),(1566,421969742677092898114105378711087295365124),(1568,141304223498304),(1569,14496301120),(1571,2576128491667399616552897576304646),(1572,8634035609228868386856),(1573,15369412781),(1575,1612344196633911337),(1576,2576170576490284032236265043787782),(1577,105563317280821),(1581,12147990675),(1583,1482789),(1584,1053962173263740972),(1585,262472608100405034160608231430),(1587,1876183),(1588,17181630633),(1590,571989592027619369),(1592,1053962173263904832),(1593,140750373961792),(1594,1053962173263806516),(1595,141304223744064),(1596,139102985896000),(1599,732891937394475107832152924165),(1600,693275741697817789794676277265),(1601,2576128492272046993798200480104454),(1602,1900759),(1605,100616589557910),(1606,954852741670437013),(1608,100616589582486),(1609,140754468741277),(1610,810717758425079833),(1612,963857191877664917),(1613,19608019702233996458672799008914849812),(1615,15385021453372368330777),(1616,583960435153454624953173952919534204821524),(1617,963870936712544405),(1618,16040960174),(1619,107598382910851810972770345),(1624,13134568224772870971428),(1625,1603340847750225961),(1626,139103590645933),(1628,119688341966159519812812806),(1629,3726557585103372230676),(1630,36264825269981265361741495143346520082626266578948),(1632,64683951573016868994351255),(1633,38386863053418398090600480),(1634,9335106465120168443968),(1635,139103993372892),(1637,4686022493257373040688),(1638,105564995911839),(1639,14093884494344469569567),(1640,13577375654233758277680),(1641,16980385949),(1642,12544222869320035377172),(1643,1603340298196131876),(1645,141298787926060),(1646,210015244730462),(1647,16911966267),(1648,138550613172381),(1650,7822230224806176006290),(1652,99517413359749),(1653,99517413433477),(1654,14130755464493819117618),(1655,117658147291287),(1656,1720444884563222575),(1661,693275137234948523123475161108),(1663,1531272257522393108),(1664,210019539738746),(1666,12986944728738332057677),(1667,53839737680053527868115015603807658009),(1668,1585320401054588960),(1669,38387121451964913831690262),(1670,89070240841860),(1672,202317119479856),(1674,106390158035981287140532256),(1675,815240603533221912),(1676,1053967671761666148),(1677,17114529985),(1678,118479416146543790589607942),(1679,105564659392553),(1680,59489240992254490302756073288677793817),(1683,115460533326962507700133950),(1684,138554170360012),(1687,9408911452514041708695),(1688,732891939054749633958316810245),(1690,32702415020819415528129265568422789641342726225924),(1691,104465886912675),(1692,202317388120143),(1695,140200686051478),(1696,7822234731705210650708),(1697,115457101795695841518247991),(1699,2048768509300306193827614299308036),(1700,126035018231859363464044579),(1701,815240603533221972),(1702,693273020434064473370916978693),(1705,864790644794064940),(1706,17114661057),(1707,12544200349122673451028),(1708,864791187838803993),(1709,99516809453715),(1710,17114636513),(1711,55012803243485373355442204),(1712,6678496062888065990684),(1714,250093207596888775321025060889),(1715,15369773249),(1716,11474298200046774444057),(1717,1876193),(1718,14093884496544365551703),(1719,954862638415978580),(1720,63473212904933341172349257895842545670),(1721,2892057),(1722,70126110225840184721973384),(1723,8560320693277451124884),(1724,14499438109751106387972),(1725,454894352381354025),(1728,14093884494345342009395),(1729,2941239),(1730,487303957775044284740388646570213633032198),(1731,232759024658453856363122933785),(1732,30409133057207596911991481603058958368),(1734,954862637275086994),(1735,138550545227805),(1736,104466155282579),(1737,9298014799894762725508),(1739,26307379271),(1740,1053962173263577112),(1741,1153060608197435597),(1742,1031443076219551892),(1743,117112082825364),(1744,8671001134076987064454),(1745,17114833112),(1746,2097365),(1747,120960574849172),(1748,140204713033918),(1749,990910679707459780),(1750,17114833128),(1751,693275741697817783197606526996),(1752,487301631382598363339197726829412815601668),(1753,38387010586834742427328534),(1754,141301472280660),(1755,8707908163812835106949),(1756,2072801),(1757,11400637341584805478450),(1758,16980386005),(1759,2190757759251544686370865824809028),(1760,32644723664662642842509353),(1761,16040935615),(1762,140753059455189),(1763,139103322153113),(1764,1761449),(1765,195719848173613),(1768,16980304065),(1769,195720318328868),(1770,1153027618821611665),(1771,6752080343662219419733),(1772,140754602934383),(1773,1153061707172241601),(1774,16980123801),(1775,17181941869),(1776,17181941853),(1777,102768140539667759325454356),(1778,16980287681),(1779,314470320990737138909272211462),(1781,11341864985),(1782,118779396986073866154590212),(1783,2097257),(1784,140754468692181),(1785,13577299091390623776813),(1787,35667370430756019440762928),(1788,2097321),(1789,89464237146016167670128678),(1790,6937351636593147726148268479406105),(1791,7748648029807043737514206829142054),(1792,990910679573217413),(1798,14093884494345342271579),(1800,2150175607069896720337866078683142),(1801,12147990681),(1803,140202028310681),(1804,17114603673),(1805,3137877),(1806,118780098020886115820675078),(1807,17114661089),(1808,14130692406402655993924),(1809,8302007727800892956829),(1810,76775054655265005635027096),(1811,1582191373794627758048966672064521),(1812,972895731105456151),(1813,562182363670514569638821297914471053148198),(1814,4685950429615417294919),(1815,99517144998021),(1816,17114603736),(1817,17114603689),(1818,633901773416916892264778932308),(1819,15101075625),(1822,17114341545),(1824,9372085521654668328988),(1826,12986944728738331500553),(1827,982954919004746136508650536964),(1828,13208400238713250390063),(1830,7969817686545936883848),(1831,106390158035981287140098077),(1832,31060344256422155993830572333275958307556545470470),(1833,7221379650771543236786418746949652),(1834,1053962173263945860),(1835,1053965472738410592),(1836,999920078253367443),(1838,15369412771),(1839,9372085528807870210174),(1840,118211795853469),(1841,954846687443263509),(1843,140754468692125),(1844,864791195288018997),(1845,864783497632882741),(1846,95668116070537),(1847,1153061707440677054),(1848,12483289211),(1849,1044941227764777105),(1850,9445872502351177424948),(1851,96768365985945),(1853,963876435680223384),(1854,98967388602420),(1855,963874786144116888),(1856,102816619552937),(1857,761197407266439254),(1858,1008923978503487577),(1859,4685941424614178988077),(1860,1612353545167478822),(1861,141301472829524),(1862,554663635604186041877978603668),(1865,140754468823269),(1866,1148557006153900166),(1867,196821105025062),(1868,71335183677956398759051412),(1870,106115422937254),(1874,693275741660924309344107044884),(1875,115457101795695840645857311),(1877,140754468823213),(1878,129205167038618),(1879,972861633695227913),(1880,7969714099905545527432),(1882,141302277341248),(1883,141301471936576),(1884,141300130103360),(1887,99517144924293),(1888,10920765256400910991396),(1890,1144013822496849985),(1891,104465886961832),(1892,99517144072220),(1893,9408839381174296338594),(1894,138548934615085),(1896,1008905833675489324),(1897,1008905833675989088),(1898,9371761233896812986494),(1899,8117522257818525302825),(1901,15570837630),(1902,8117553783565471350924),(1904,842273747243344016),(1907,1135006623510864018),(1908,138550613188765),(1910,9371972910221762240575),(1911,120409275457693),(1913,2576128492272046993798200681635846),(1915,693275741697817789794676293649),(1916,14093884496544902397999),(1917,66497819985342022083092628),(1919,129205166956698),(1922,12544200349672429264915),(1923,102762089264516544363667481),(1924,959366237305086086),(1925,9335106465120168362038),(1926,17114833049),(1927,17181941965),(1928,17114833101),(1929,972894631594532997),(1930,1144031967324332116),(1932,15302197353),(1933,15772303523),(1935,138551351525556),(1936,1134996177076560021),(1939,93694961032856553415680025),(1941,1008898681950707761),(1943,810740296265924657),(1944,102762273731958381172138013),(1947,972895181216448648),(1950,855786745819889814),(1951,57733070796056225020788876),(1953,810733699196157997),(1955,76776124651994073097543806),(1958,104466155495592),(1962,846786653651262990050518360095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7761d982d70761 0xf5c4cc82d78246 0x3b421aec3d307ba 0x10408681390792) (w 0x1792020c00101ee 0x44444740f78bd2 0x13f40a48542821b 0xe8c09b89368273)) (q (w 0x1c6c3a6815e86bf 0xae4369835306a2 0x57e53f8a43187a 0xae20aec0ef02b9) (w 0x57215cc3290636 0x1fd43fc815f0f0e 0x57415c415f8aa6 0x29fc51a876314fa))) (q (q (w 0x154c427885b1486 0x29ac55c42b983ca 0xd962ae8bd286c7 0x1e021bdcdc912c9) (w 0x4dc4a7437d8086 0x24441c7c3a30703 0x172c1b28a0c8753 0x1c3c20d83cd8bfa)) (q (w 0x2e046b9855303ca 0x338449880eb0b2a 0x26741c48387024a 0xf321f1c3d307ba) (w 0x4488855303ca 0x1c3c20d85030082 0x33c1e8837c879b 0x223c1658b811786)))) (q (q (q (w 0x25ac01b824d01be 0xc8418d836906d6 0x1d8c518842d0652 0x214415c8a7f146a) (w 0x23ac1e6884f10b6 0x154c0f289f713be 0x448883a907c6 0x140c0018041130a)) (q (w 0x2672067c70f0836 0xbdc0af81250716 0x6144b5832114fa 0xdc06f888f05fa) (w 0x338462d836906d6 0x16542c785931262 0x27dc4ef88eb019e 0xea41f1855303ca))) (q (q (w 0xc4c280011222 0x1c3c20d85030082 0xda45a0836a819f 0x24c4076896b02bf) (w 0x26140678123077a 0x106c28180410006 0x3ba476640cf8e1e 0x2614076c1ff12d6)) (q (w 0x104067894f0006 0x33e387841b0a06 0xd7c47c42b998be 0x43608689308637) (w 0x24c46ad8371158e 0x1d8c26781668643 0x109428e81c1115e 0x7942a982e10592))))) (q (q (q (q (w 0x59c16985168653 0x216c42887631462 0x10b455085c70652 0xb24212876f0eca) (w 0xb262a981e505c2 0xb4e0f282d50859 0x66e2a981e50335 0x145c22a866119a1)) (q (w 0x39c00e88291112 0x4e4402876b10f6 0x318c2ae8cb90ee2 0x1474301897f09ba) (w 0x25d44608d1509e2 0xf7c2a981e512f2 0x16541ee896f07c2 0x201468340e781d6))) (q (q (w 0x32e414b8127095a 0x32040b381910a2e 0x1ec4518886f02ba 0x21543cb87630f2a) (w 0x39c427885b10a2 0x246479780eb0b2a 0x23044a9814f184e 0x154c0f2897912ea)) (q (w 0x5d414783e107be 0xf4c1eb89710766 0x24646c8813a81cf 0x39c11b89830792) (w 0x1c3c1d983b11676 0x39e1eb897107a6 0xf5c4b883d3056d 0x39c1ee896f126e)))) (q (q (q (w 0x74c073c31b11f2 0x447c831b019e 0x106c2818003130a 0x472093c2b90e1e) (w 0xb2208ec7f514fe 0xad4165885104c2 0x25d446080eb0b2a 0x24dc2a981e512f2)) (q (w 0x31d42d282ec8273 0x8ac18b81a90422 0x23044c2841b085a 0xc6c47c81e512f2) (w 0x91209dc3a51232 0xb8409d87fd10ae 0x3942a981e50452 0x49c49b81391232))) (q (q (w 0x447c831b01ce 0xc15c8985019e 0x4ee387841b0a06 0x1c2c345871518e9) (w 0x2464072813b0b1a 0x261407381270272 0x33c00088f90636 0x1c3c20d85030006)) (q (w 0x229c07b413b8572 0xeac3ef87dd10ae 0x38740bd83550426 0x38c21287710f1e) (w 0x2a842e385cf05c2 0x3de37f855303ca 0x29fc518885703d5 0x3dc3fa87f70ffa)))))) (q (q (q (q (q (w 0x3de2a981e505c2 0x1fdc42888a70381 0x32d44c180071a92 0x16342c785930a0e) (w 0x4ec09186ff01ee 0x230406f80e301de 0x154c0f2897912ea 0x261407381270272)) (q (w 0x33c00088f90636 0x106c281800312a6 0x8aa003c2b90e1e 0x794165819b05c2) (w 0x84c15d40f78aa6 0x229c34f86170f36 0x1f940b587b70ea6 0x10941e78273065e))) (q (q (w 0x8e209dc1e5085a 0x144c0108631144a 0x1e1c4378d2702ce 0x1fe43fd8a7f1462) (w 0x60c09d87f50fee 0x19f4345898318ea 0x163c2c9870b196a 0xe9407280f70b1a)) (q (w 0x7944bc89751182 0x49c09c89190aa6 0x23e418d898501ce 0xc4a980cf0002) (w 0xae4387841b0a06 0xb2c16440f7800e 0x39f209dc55303ca 0x59c0108a5b025e)))) (q (q (q (w 0x5ac457876302c2 0x23042168425065e 0x24dc0f2897912ea 0x163c2c9811d0dfe) (w 0x3dc09186ff0276 0x25e44ba88c1000e 0x33c073831b0aa6 0x44c288f9024e)) (q (w 0x1c3c20d85030006 0xa444c140078572 0x1bec39d87570462 0x25e44ba88c102d6) (w 0x345453f81391232 0x215c122858d0a3a 0x1c16987f50ffa 0x26140738127126e))) (q (q (w 0x7942a9831b019e 0xae447c80ef01c6 0x1c3c00085030006 0x8c43ab40f78836) (w 0x1a7c0df873b1306 0x3dc26e86c10c02 0x24644bc89751182 0x1fec43783250272)) (q (w 0x1ff442b82450b1a 0x49c49b800705a6 0xc6c067898501ce 0x3bc07181e50aa6) (w 0x140c00182b911f2 0x38e20d870f0002 0x8411c822f1c89 0x163457780e302ce))))) (q (q (q (q (w 0x215c68a851d048a 0x1fe43fe8a7f0f0e 0x24dc00382d30fea 0x261406780e7024e) (w 0x7944bc89751182 0xae418d88f90aa6 0x1c3c00085030006 0x13fc20a40078836)) (q (w 0x3a3457180dd010a 0x12ec01e40cf8302 0x284c62f804081bb 0x106c28180031302) (w 0x2132003c0070e1e 0x10649a825f049a 0x94c12482591089 0x197465340418082))) (q (q (w 0x8dc08f40e38c2a 0x3be2b88ac281cf 0xdac06b80370891 0x244207bc6df06d2) (w 0x3b9a08ec0071b72 0x47e4b58369156e 0x253c093c32b01ce 0x15c437a86591732)) (q (w 0x110c3284139800e 0x35ac50b413b887e 0x15c45cc813902d7 0x15c45618007023a) (w 0x39b209cc11d000e 0x7d40b681730286 0xe744a7417b8ade 0x15c45cc819b930a)))) (q (q (q (w 0x47609c8007023a 0x5ca09cc3251be5 0xe5c4ce41a980d6 0x39a41748936837f) (w 0x74e09b811c8383 0x4740e980ef000d 0x476233847c81df 0x36e40778153071d)) (q (w 0x49c50b40ef800e 0x35ac4a78f191222 0x6147904127800e 0x22fc4b5841b13d2) (w 0x3a245eb8dfa83a7 0x101c1c3827103d7 0xee409181d302f6 0x285c0bdc32b0d46))) (q (q (w 0x3bc0038911130a 0x49e4a781270552 0x49c003848f1221 0x9340ac811a824f) (w 0x57c1b4836b006e 0x197c073415992d6 0x140c0ac816b01cf 0x14f436f415982a6)) (q (w 0x2a464c84e508fa 0xb141608ccd0c4a 0xc401b82f105e6 0x34c44780390056) (w 0xc60658c8b0ada 0x1d5426f81d10f45 0x742958cbd103a 0x3004055888f152a))))))) (q (q (q (q (q (q (w 0xf4c20381f10152 0x9c413d8a8f070e 0x27a4065803103d6 0x8ec4b5867d0d02) (w 0x285c45f861505ca 0x54c20d82a90bd6 0x337c09186a30cbe 0x27dc4ef88eb0656)) (q (w 0x5644c280f11ad6 0x49c07780070656 0x3f44ce401d929e 0x105200ec01d129e) (w 0x28e2018c59f0b5a 0xb041a240cb80fa 0x49e7778d2881df 0x5660c080310341))) (q (q (w 0x57e21e84430c69 0x4320b5c35706dd 0x1052086c93101fe 0x31d20e8cae3010a) (w 0x1c24787868b0b3a 0x23ea0e9c9530e0e 0x167449341eb81fa 0xf144de41f58d16)) (q (w 0x74a109c73d078e 0x1ffa0e9cc931e86 0x16ac5af422b8d26 0x1c240fa8706845f) (w 0x5406a8c2a83eb 0x19d41da85090016 0xb7c1b442318d2e 0x1a2c00b85090473)))) (q (q (q (w 0x2da448742318462 0x36e400342458e7a 0x2c5c003401d803a 0x38a45d14007803a) (w 0x9863398624803b 0x9ce15e86151c41 0x7860f0832f0859 0xa460ec80eb02c1)) (q (w 0x145203cc02500f1 0x106c78f42978daa 0xade05f88a4856b 0x190a15cc5a51969) (w 0x356417d42c98cc6 0xb4e05f87908597 0x27f2053c6e1014d 0x197461842d5897a))) (q (q (w 0x5461cb815085c3 0x3a1a174c0bf1531 0x110c6a342ed8cb6 0xc96370871285f7) (w 0x311a0dbc6e1036d 0xe145884329808e 0xd561ae8a14868b 0x1c8a17ec3a305f9)) (q (w 0xe6434c43578cb6 0x1ee04c807a86bb 0x3cc21afc6cb1a69 0x1ba4170436f8a9a) (w 0x3f637080fc85c3 0x1ea073c32301cd 0x13ac1af407b8926 0x1a9c13c8dfe86bf))))) (q (q (q (q (w 0x1a1beca7f1486 0x36c2c4438f8dc2 0xdc06a888481b7 0xecc1b4836b0762) (w 0xbd61e983dd05ea 0xb5e1e983d705ad 0x290c53f8d811765 0x16346ab43a58dca)) (q (w 0x19e411286248753 0xf3601b8d0c8757 0xf3e1d1839f126d 0xf4650681451221) (w 0xf7e02380450ca9 0x3a5c1388ca306d5 0x242c5a188ab1076 0x87c78443e185ae))) (q (q (w 0xf8e1b4836b0dbe 0x198c48743e789ea 0x1bd41f383e1083f 0x36f448682a90ace) (w 0xf861c789091222 0x28145ba86e10241 0xe3c20d8ba10e1e 0x2ee40f5412187c2)) (q (w 0x40c03b41eb8e1e 0x7ac47a836906d6 0x1de090838f1212 0x28120f5c0fd1329) (w 0x1b941f0c00116ea 0x484387841b132a 0x1dc5d0838f00ee 0x16cc2d1841480ef)))) (q (q (q (w 0x1c2a1f3c0cf0243 0x44c44644279842 0x159c48444298202 0x10ee47c80bf000e) (w 0x10fe2da83c711e5 0x23cc0c284291321 0x9fa214c3c711ee 0x23f213fc6870c3e)) (q (w 0x2e641dc83c50852 0x2fc00389090836 0x2fc0038909087e 0x1dc47c843b1222) (w 0x15c418480008853 0xe3c4be443b8ac2 0x1c3c1f0443f80ee 0x10fc05f80070836))) (q (q (w 0x371c00043e18852 0x261420d870f0dc2 0x66c0bd894e887f 0x452782a90e7a) (w 0x5ee05f870f0836 0x267433e873d0e0d 0x8ec19580fd06ae 0x66c109894e8337)) (q (w 0x5ec05f870f0002 0x106c21483e1087e 0x5ee1f08af300ee 0x106c0008245142d) (w 0x10fc0bd80bf0e1e 0x1de03b842907c2 0x106c3708d6b0001 0x1de21480770e1e)))))) (q (q (q (q (q (w 0x3c520bdc03b0889 0x11120cdc70f071e 0x9162918e010202 0x6141f0c5a91526) (w 0x2994773896a8853 0x10a221fc3c906d2 0x44c0d3437586ea 0x13e403e888f0853)) (q (w 0x101c1f081f10152 0x23b41ba81850812 0x91429241f18b52 0x25f41848006848b) (w 0xf8605f800286eb 0xe6620d83990595 0x28020f8c1f113d1 0x25f2221cc35000e))) (q (q (w 0x227222ac70f0006 0x84c0e944618d0e 0x2fc22a41d38e7a 0x2b1c449421392fa) (w 0xc6a22ace2f18b6 0x37f218dc153073e 0x2960528bb306c6 0x2f4a1b1c3dd0262)) (q (w 0x3f44ce44718836 0x1c3c2384477929e 0x241c00344718ace 0x2bc2246c70f140a) (w 0xe3c4a3448f8cc6 0x110e3878442892f 0xc24001870f06e9 0x7aa001c70f0836)))) (q (q (q (w 0x32641c441eb871e 0xdd665180a30622 0xdac24ccca316fa 0x54c23b84a386d2) (w 0x1a0414244a580ee 0x17442e98755102a 0xd4455c83530e9a 0x21bc5d9869f1a62)) (q (w 0x29fc1d2837d0f56 0x1fd43fc87fb1486 0x7c44f842858cc2 0x129420d8985059e) (w 0xdf623b848d0ada 0x12941be84710005 0xb40158d7686fb 0x120423d80c500e6))) (q (q (w 0x10fc498407388ba 0xe3c50284f51c46 0x106c1b2837d0aba 0xb3a1d2c37d0e1e) (w 0xcac140896b03e2 0x106c6338a1708ee 0x28144a7837d0aba 0xe944c280bf000e)) (q (w 0x1e63b5807883e3 0x106c1be81f106c9 0x115c72a41f18e1e 0x7c21b2ce010a46) (w 0x165c5fd437d9b72 0x1ff40978a7f10ae 0xbdc2e589290fea 0x236c4e78d4b14fa))))) (q (q (q (q (w 0x66c003832b13fe 0x37c65182fd0436 0x54c1b482d706d6 0x4be0f284970746) (w 0x172c1ee832b06b9 0x2f6400389ff132a 0x110c0018e85025e 0x125c1be81530e1e)) (q (w 0x540bb412f80ee 0x35bc073896282ef 0x5dc08d838f1406 0xda41b58c67006e) (w 0x4bc24b807702a6 0x66e0f58496825f 0x66c097838f0425 0x2662097c37d0836))) (q (q (w 0x198c039419b81fa 0xa1421640738ace 0xd547958a111332 0x282447189d713de) (w 0x7ae3878bd90732 0x3f44cb85cb1985 0xdf451d81eb05ea 0x11b403984a30732)) (q (w 0x2e7c03b8153025e 0x172c1b140fd825e 0x252c4a489390aa2 0x3f40f5c70f17b2) (w 0x1dc0a984a30732 0x33bc79e40fd86fa 0xf5c09182138766 0xa1603b815307a6)))) (q (q (q (w 0x19f41e38a711259 0x3cac4c08a1105ca 0x34c4668808885af 0x25fc50582bd0476) (w 0x21bc5a1838313a6 0x1fec53f8ac90f56 0x29f43fa87f70ff2 0x140c16b80770656)) (q (w 0x22678c8077079e 0x914072868b1891 0x24ec2da81850e16 0x22fc49a83c7122a) (w 0x22445d8937129a 0x54c2368073050a 0x4bc03b80fd0ace 0xd5a142c37d03e2))) (q (q (w 0x129c385832b0cfa 0x3bb44b7823b078e 0x1cc044870f07ba 0xf3c0f5850308da) (w 0x54c07e828506fa 0x2260f8812f00ee 0x48c36f83ab0761 0x29f207ec3d307ae)) (q (w 0x10620f5c32b1642 0x1bfc0f5428589ea 0x2d8c1f141eb8246 0x4bc04484f50ace) (w 0xed406a89f485cb 0xbd624f86790a12 0x89408c86db0a11 0xbd43128015001a)))))))) (q (q (q (q (q (q (q (w 0x19cc0c2869685eb 0x16d4730870b048a 0x13d45b186df05ea 0xb9416b81eb05eb) (w 0x159c0a9870f01fa 0x7c4044812f09ea 0x159c559807706fa 0x45c42640fd825e)) (q (w 0xda41b58a65050a 0x1c3c17a862283d7 0xf92142c07702a6 0x13142d885a112ba) (w 0x3f40f58937050a 0x13d40f8856706fa 0x1fd207ec12f0112 0x3c641958a7d064a))) (q (q (w 0xf74068896e83d7 0x11bc6d585b503d6 0x66c1728c67190a 0x389423481f10ace) (w 0xdf4097870f01fa 0x346044807702a6 0x35c426c86811669 0x21f445481e1084a)) (q (w 0x2e8c192886d0fea 0x22e44a1894d1e32 0xf7463381e5127e 0x11a4068894b1272) (w 0x22407e83991c4a 0x54c387837d025e 0x196c6c4408980ee 0x280c55e80d30c2a)))) (q (q (q (w 0xdac5c881ff1a82 0xc35181e506d2 0x2e3c0038b170886 0x54c09b870f0836) (w 0xe0448af300ee 0x222068cc5b1529 0x172c05240fd962e 0x3f42218e85014b)) (q (w 0x26544ff83dd0262 0x1dc0a98089026e 0x1c3c0018bd9000e 0xc57980888007) (w 0x4c42a880a48007 0x2246e4800280ef 0x2262a88a748007 0x29600880091119))) (q (q (w 0x68207ecb2f12d5 0x562097c1a50196 0x4407f8ae30196 0x3644020816a8197) (w 0xafc30c4041922a 0x106764804082b3 0xdfa0b5ced31295 0xda20cdc6c9042e)) (q (w 0x8845e2849d006e 0xec41b5838701aa 0x1b7a0f0c3850766 0xec42808bed044a) (w 0x7ae7778d910e52 0x7c601b821b10b1 0x34320d7c111035d 0x85e0888d5f070a))))) (q (q (q (q (w 0xe24395853b0de5 0x132429889ea8443 0x177464c836c850b 0x1cdc378872b054e) (w 0xafe39b8b9a854f 0x59216bc55b0bb5 0x66c3de42e58ec2 0x3320cdce1d1af2)) (q (w 0x6b453642dd85ba 0x95406e8b5a85eb 0x18603e806113aa 0x275453984b711b9) (w 0x1b5423a40818102 0x296c01185130da2 0x59c67f85d70c02 0x8e3ba884b19aa))) (q (q (w 0xa6206ec7310441 0x1442110c661046e 0x32641b542fd89da 0x1cc41c4872b0392) (w 0xd566758d92864b 0x1d8c148893103d6 0x1cac2e18895106a 0x153c29583d30a06)) (q (w 0x7ae1ea89b30262 0xc4c2ee82a71981 0xe24509897b0e56 0xc3c35642a7870e) (w 0x3945d6430f8cee 0x1c1c3388bac86bb 0x1c2461183639e1e 0x4d40d3436d8e52)))) (q (q (q (w 0x6bc72e888e826b 0x6bc6bd8a16835f 0x3ba44a7835512d6 0x26741ea89b31b22) (w 0x34dc08641af87a6 0x6340d7836906d6 0x81c64241af87a6 0x28344c281af1262)) (q (w 0x7ac153899c835f 0xf4c0a985eb0e6e 0x3b2a0f5c0030a56 0x5f436f85e3044a) (w 0xecc77783550a02 0x1cba153c3b11b22 0x1d7416085c30d5a 0x16544ce867912d6))) (q (q (w 0x24c41c486df0792 0xecc1538cef01b6 0x284c66f89b30762 0xf4c281815303d6) (w 0x6bc29589850842 0x4d609a82cc835f 0x75e0eb84dd1791 0xf4c0f5c73106d9)) (q (w 0x137430141af835e 0xf4c06e8324854f 0x6bc1d183810732 0x3760d7831b02a6) (w 0xe7c001832b0045 0x209c5ac87c501e2 0x8e0f287cd10ae 0x186040819300c1)))))) (q (q (q (q (q (w 0x11f43568d2f1e79 0xb745ae40818aba 0x1ec01e81990326 0x2a403184e308b6) (w 0xb040be80831a52 0xec41d98d93058a 0x27a416789f11dde 0x23b406e83d30836)) (q (w 0x1bc206ec3d303d6 0x390438541938ee6 0x26d460c896c835f 0x16ac1de83c90cde) (w 0x1c2c50a81af0b3a 0xecc0cc836a835f 0x97c66682f2859b 0x150c27e84490312))) (q (q (w 0x25b40ff8c270aba 0x24cc2dd83c9097e 0x301453c8b3b059a 0x267c1ea89b50766) (w 0x23c4281841b02a6 0x6bc2f5870b141e 0xc06e8a1b07a6 0xe1c0a481f08313)) (q (w 0x6241c4836906d6 0x3740018a0f07a6 0x169460c866e8293 0x24cc4b689b50b6e) (w 0xf1c1e283b90e16 0x286c1e98149130e 0x85a0a4c0dd0006 0xdac1c38c5b0436)))) (q (q (q (w 0xda20c4c37306d2 0x35ec4a841f19daa 0x1a4c50c896d03e2 0x3bbc5fe866f058e) (w 0x267c1ea89b51b22 0xc06e8a1b07a6 0x3741e989330312 0x8e41d841f18006)) (q (w 0xef41e489b512da 0x5241e9841d03e2 0x26d20a4c00301ba 0x24cc0a7c96d029e) (w 0x261c1e383c50772 0xc50d83d30292 0x130409a414981ba 0x1c2c337811119d6))) (q (q (w 0xb3433c82250896 0x60c0be83b10dbe 0x26d46c883b301b6 0x140c20d899f07aa) (w 0x286c66988f107a6 0x36e49983d30312 0x261c1e283b9029d 0xf4c0a9893301b6)) (q (w 0x14ac00180dd1436 0x1e43b840db8292 0x147428b81d70322 0x23bc38581af0b1a) (w 0x5d4075842113f6 0x25b40ff89510766 0x1e4c1ed83d90792 0x1e1c42987851462))))) (q (q (q (q (w 0x7744cf81310522 0xf1c4c383bd136a 0xc06e8a1b07a6 0x10740a4854f01b6) (w 0x261c4b683b10472 0xef41e383c9136a 0xc06e83d301b6 0x106168804080f3)) (q (w 0x36e5a98d83189d 0xd6a06ec3750515 0x36441b4836b043a 0x4d6154840b0762) (w 0x223c0c080310195 0x35ec4b5818519d6 0x38cc4a78d5d142e 0x36c50b4031933a))) (q (q (w 0x54c16b84691aba 0x32e4a78737133a 0x7d20a4c65f185d 0x53e39989171e22) (w 0x7aa002c5930009 0x102c1b641898816 0x75e1038e1e835f 0xada0eec73116f1)) (q (w 0x167433741f192ee 0x7d6384822f0d16 0xdac12f817710b1 0x5244b68afd06d2) (w 0x5de4a88c671432 0xdac068821b0799 0x24c210bcc5b06d2 0x36c2018c03103ae)))) (q (q (q (w 0x91c14f835100b2 0x9f432f8c3b1502 0x1eac0ae81d78656 0x1fe45218a470f0e) (w 0x253c1958a7d0fea 0x284c0f2855301da 0x277c4fb80790062 0x94c1904031933a)) (q (w 0x284c0f28c3a81db 0xcac4ce80790196 0x376417040cb929e 0x89639b8d5d142e) (w 0x1fd41128a7d1425 0x1f5c52185c31076 0x32c5068bb31b0e 0xd3c076894f0656))) (q (q (w 0xc407e8123077a 0x46a018c079133a 0x2c7401b80d3026a 0x337c1b4836b0246) (w 0xc628181530062 0x1d545de850d1c8d 0x4b41a3831f0046 0x3c403c82e90252)) (q (w 0x34a2011c1e50aa6 0x30646c983b300c2 0x102c42f875b1dde 0x13f42a1406191da) (w 0x6146c9888f0e4a 0x5f451c81cc81db 0xcec0548ad50bc2 0x1a4111828d055e))))))) (q (q (q (q (q (q (w 0x157407682550106 0x4c4506866918d2 0x1844ce82e9024a 0xafc50981e50aa6) (w 0x261407888ed00f2 0xad46c78931030a 0xd1c0654061960e 0x116c04040cb933a)) (q (w 0x364c694806309c6 0x15442f8eef1832 0x18e47680cb0816 0x4c450981e505d1) (w 0x2064c2899d057e 0x153c040840b0425 0x3c40308063141a 0x2c1c6c789851262))) (q (q (w 0x1e40a98031056a 0x18609882e88063 0xc2031caaf0061 0xd8c393408183ba) (w 0x103c04085e30197 0x1c242d28cd303d6 0x32a040c0310e62 0x1ff442b85fd0b86)) (q (w 0x7942a9832b085a 0x48c1dd82d50c9e 0x3c4403180790102 0x334c0c687070b1a) (w 0xc439887090b4a 0x35742ce82308103 0x1cc438387091e22 0x15fc65287268197)))) (q (q (q (w 0x7ac20680cb0b76 0x1c2478880630a06 0x20401887310e0e 0x1c9c2068ca48197) (w 0x74c2dd857f1846 0x1c2478885030196 0x20401887310e0e 0x10b431787268197)) (q (w 0x28ec19586610afe 0x53c48a892f124e 0xeec1de8ab50d16 0x18c03c8123175e) (w 0x1c1c33e87091e22 0x32c04080310e62 0x69405d81a08063 0x2060888d6080c7))) (q (q (w 0x106205804103c1 0x10409183bb0161 0x48c0c483808083 0xe6418d8041077a) (w 0xc60a980310746 0x10601880031435 0x278c4fd81d7133d 0x1eac3fa8a471486)) (q (w 0x10b43fc878702ba 0x154c4a8832b00f2 0xc0188a1503ca 0x2c40bb82168163) (w 0xcac21687f71592 0x334c4a88a1503ca 0x1e40a9804105b2 0x106001803111e2))))) (q (q (q (q (w 0x2c608880ff10b1 0x25b439e81f50e0d 0x1044998a1b0792 0x75a05dc0030062) (w 0xc01889e313f6 0x1eac3fa8a471486 0x1e4195842d0ff2 0x5dc6ab8a0e8197)) (q (w 0x1e1c0ae80cb133e 0x1fdc3fc8a311592 0x7fc4a8832b085a 0x25b407581d900f2) (w 0x28542ca85530792 0xc02089330176 0x105442c40418062 0x2ee0c282b9041e))) (q (q (w 0x8cc10a81f106cd 0x8c04a87b90576 0x27ec477832f063e 0x39405d8a1913c6) (w 0xf144b683b9136a 0xba40968061068e 0x154c07881e500f2 0xf1c4998cd3142a)) (q (w 0xc02089871436 0x391402e40238062 0x1d1c42487650bae 0x33540b382330e9a) (w 0x1e1c42b8bbd0a1a 0x1fe43fe87c71462 0x4b4011842d0fee 0xd1c17480610252)))) (q (q (q (w 0x3c44f188ef00f2 0x334c50a855303ca 0x26d407280bb1432 0x24cc1e2896d0772) (w 0x1044c38a1b078e 0x33a011c0310006 0x1a2c42c866f1cb2 0x16343b9870b02ae)) (q (w 0x372450785e71aae 0x394669818502a6 0x23c442f875b12a2 0x1cec67d875880bb) (w 0xc7c35b86030c02 0x7944f189fb11de 0x23c442f80ab0aa6 0x3a2434e882310a6))) (q (q (w 0x2fc07280bb1432 0xe2c40f8a4704e2 0x20a43b18945024a 0x334c50a80f100ba) (w 0xee44da83c71266 0xf144b68023133e 0x106c02089871436 0x28d421680310006)) (q (w 0x8c4cf805d1052 0xee44da80f100f2 0x28541e2896d03ca 0x286c1e3893319a6) (w 0xc420d8041130e 0xc0c38540238006 0x26bc216867d0fee 0x2864011823b0656)))))) (q (q (q (q (q (w 0x3940f285530176 0x3c403c8cd3142a 0x25b41e389331436 0x261c1dc89b5078a) (w 0x8e00180310082 0x2542020c2411c8d 0x8c1d18ba71d8a 0x8e20d80030062)) (q (w 0x2814018caf3129d 0x11544a3405d8046 0x25f203cc7090b6a 0x1cc403c83c51522) (w 0x258a03cc02300ba 0x1cc403c80959522 0x309203cc02300ba 0x24d2055caaf0046))) (q (q (w 0x1e405589150792 0x32e0118a0480f3 0xf401a82c505d5 0x168c76e40358106) (w 0x39471a8706819f 0x3f6557805c81db 0x1c2434585a107c9 0x251c3988f110e0e)) (q (w 0x8c03c805d01fa 0x8140fd800080bb 0x286c00189c680f3 0x2a5207ec40b07ea) (w 0x8dc49e41298436 0x11ca09ac9c512b2 0x1cfc4ac414f8096 0x4041f341578006)))) (q (q (q (w 0x464128864a82bb 0x1d1401587031106 0x27143318aad090a 0x150c23480d31746) (w 0x17f426b85c314c6 0x216c4e1870f0c06 0x146c28f858d10e6 0x271430f8b368057)) (q (w 0x5de23d84691746 0x2e8c4c584690295 0x198c49e89c5014e 0x168463881770cd2) (w 0x1c3c3a287030b62 0x27142698cdc8297 0x17c426c814b0c1e 0x270c4dd89b709ae))) (q (q (w 0x5de4e088af10e6 0x99456f82510231 0x1c0c60580c51b6e 0x198c55687450296) (w 0x11a40698ba3138a 0x17fc2e18a630a86 0x54c0ed802b02ee 0x216c4e1870f119e)) (q (w 0x147c2c6818d10e6 0x25ca015c9c10a36 0x43e0878001017e 0x216c2c680890055) (w 0x1c3c08788ff03b6 0x404441402b9386 0xbe4628410f8226 0xaf20a5c7190e3e))))) (q (q (q (q (w 0x291c53f8e97153e 0x736191822082ef 0x36aa0e9c3c312b1 0x9340e941d78aae) (w 0x247c01b81031106 0x127c34b41d3822a 0x1c2c28481dd8926 0x4540e989a1138e)) (q (w 0x220c1268251043a 0x14220e9c0370206 0xf0c4d041e191a6 0x8740e981e112b2) (w 0x454441891f049a 0x271a081c0370206 0x1b7c533851b084e 0xdc134826d043e))) (q (q (w 0x93c44141d38206 0xdc4f489f10202 0x7860e9810312e6 0x16d4290802b123d) (w 0x2684515891e8057 0xefc1e5821d18e2 0x1c2c4ac82670d1a 0x7ae4b98cc7196a)) (q (w 0x25646d080d51d59 0x247c48e8c710796 0x7ac2da85a10b62 0xdc46781d303c2) (w 0x40e579810312e6 0x74e17086b316a1 0x247a0f0c56b1b45 0x3c407489bf0b6a)))) (q (q (q (w 0x281c011891283d7 0x3ac75241f18006 0x37606e8ca283eb 0x6140ae81131105) (w 0x83e2ec89ac840b 0x83e1078dc31cdd 0x27243708b750001 0x271c109c5731b46)) (q (w 0xcb418e8a96842b 0x37ac6ac893c842f 0x6f60de8f3e8443 0x222112c3e11391) (w 0x2924659422f90a6 0x8c605f86150cba 0x13ac0fa8c9f0f09 0xdfc757829c8473))) (q (q (w 0x1f3c3ed87b1177a 0x1a2c0ad4247868e 0x91e123887282b7 0x892128c0e91d49) (w 0xa62133c73d0e62 0x1bfc6a14269846a 0x40c66285288523 0x117459b8ae90d0e)) (q (w 0x187c6628ba48207 0x40e33181030dba 0x195a14fc32d053d 0x892157c6a504f6) (w 0xad62f5870f0ace 0x1b8c4158a7f1505 0x111422485228577 0x128400c800f002e))))))))) (q (q (q (q (q (q (q (q (w 0xb360ad8958857f 0x287a16bc183025d 0xb6621c84350406 0x2fc1a486ff1115) (w 0x840568a5a85bb 0x58417a82ff0526 0x3c9c1bf836702c6 0x20a452187cf0ec6)) (q (w 0x3c41a380bf103e 0x199c0f440218262 0x7a67088532815b 0x7ac59880e71391) (w 0x1f3c16889f106ce 0x329c433823511fe 0x39ac34186610c2a 0x31dc0d741eb851e))) (q (q (w 0x39c4f889c91316 0xefc4d081eb068e 0x3c3400041af85a2 0x2fc16881af13e2) (w 0x1cdc52741af8bd6 0x1cf4598800083d7 0x1ce439542358e7e 0xba604184288527)) (q (w 0x322a179c7311b49 0x8ba17fc015027e 0x16545d5422f9046 0xc6e2b38d1a8607) (w 0x1c2218fc56b0ded 0x1cfc5274321846a 0x10dc19e8a1e864b 0x157c5f9432d8872)))) (q (q (q (w 0x379c0a586be865f 0x2c2c5678000867b 0xc2c1d84355817e 0x1042185ce9d07ea) (w 0xfd41d8435b8e62 0xdb624f850886c7 0x5141978ad903f5 0x127c107437580e2)) (q (w 0x10dc19f8a1e841f 0xaa4463437d85b2 0x12c2aa8a8a8553 0x1cd43844381809e) (w 0x59400f874c8707 0xfcc0f187ed02c2 0x234446b803f181a 0x14e0f18052807f))) (q (q (w 0x24008838310b1 0x233c2c688ed0026 0x2920b0c0230a22 0x29644985730046) (w 0x346a0b2c6c711d9 0x345c10443858ae6 0xbda0a7c171029e 0x37c0f2872f07a6)) (q (w 0x178c35681310aa2 0x138447085290036 0x159c23e8a8b096a 0x12c01189a508ae) (w 0x27c04b804f0092 0x125424982a90142 0x4c004801110b2 0xd7447642098006))))) (q (q (q (q (w 0x125424983c710ee 0xaa41cb8d7b108a 0xbde00880130012 0x23a417b814f1185) (w 0x12402588990cc6 0x15cc04f8097009e 0xe5c19582091166 0x4400488830552)) (q (w 0x8244598e190026 0xe5c001832b10b2 0x2400881651106 0x22ca0a7c2a90026) (w 0xc01188591c32 0x4c00880091126 0x22642b380a48413 0x12400980090022))) (q (q (w 0x2162052c097009e 0x24008800300ba 0x15841ad42f78026 0x2b14459435b9b46) (w 0x22ec0b2888305ee 0x4c0048011029e 0x1242b9847c829f 0x53c25b84bb009e)) (q (w 0x1c9c42c435d9166 0x23a4098827d1a16 0x23842f188bb0d5a 0x157437686690cc6) (w 0xd7423e847f0a96 0x4c00480110036 0x28404f804f0092 0x12ec24a84930552)))) (q (q (q (w 0x11f21aec14f096e 0x12ec02780490ada 0x53e1ae814f096e 0x220c0018e3110b1) (w 0xd7600480130022 0x83443d438f9a36 0x19f44358ac91966 0x440048165014e)) (q (w 0xd720b2c2a90026 0x59443a420d9ace 0x21341c78859041a 0xd7400480130022) (w 0x2162106ce3702cb 0xc104888d03d6 0xa3c106888305ee 0x4c004801102ca))) (q (q (w 0x139c23e41658ada 0x53c04b804f0092 0xbd401f41eb82ca 0x288c1a88353069e) (w 0x291c3b1837f06f2 0x58440f88291486 0x1854685836b01be 0x154c1cd865904fa)) (q (w 0x13ac09886eb0046 0x6c1548d6510f6 0x44004801302ca 0x269442688750de2) (w 0x4404b80a1013e 0xfe40480130012 0x53c233855d03d5 0xfc43c860f0012)))))) (q (q (q (q (q (w 0xfe00480130022 0x2a940f5866308cd 0x22340a780090ae6 0x4c0088009007e) (w 0x139c331811c807f 0x8c4468573014a 0x12400980090022 0x26940b2814f009e)) (q (w 0x25e04b80a1013e 0x220c04fc73f111d 0x4c0048011012e 0x1cc4447403f807e) (w 0x24009801110b2 0x21d204bc03f1b4a 0x1cc09885511a16 0x6c02780a1911a))) (q (q (w 0xfc1c0887902ca 0x44426827d012e 0x29615480090026 0x21d4053823b048d) (w 0x29418f86590cc6 0xe0443c86eb0726 0x9f404b803f0ace 0x4c008884d0552)) (q (w 0x2a9c05040a58012 0x12402580a510f6 0x21e40b2801b009e 0x9f404b803f0702) (w 0x4c008884d0552 0xc441809f0012 0x4c0088009012e 0x2afc17b888c8037)))) (q (q (q (w 0x4c00480111106 0x223a01fc01b051e 0x44004803f15d6 0x2600d86690026) (w 0x462ab814d0a89 0x36ba009c0091a19 0x118c28c401b81d2 0x12600480a8807f)) (q (w 0x28e2025c009143d 0x24568404f8012 0x2860048ad4812f 0x1242052c00915b5) (w 0x2422440a98012 0x536004849c823b 0x11120a7c0090935 0x2458241618012))) (q (q (w 0x7ae00483fe82cb 0x6ca104c009163d 0x2459641b38012 0x91e0048b4a841b) (w 0x2fe2154c0091599 0x245da42f78012 0xd4e0048868863f 0xba1aec0090825)) (q (w 0x245a2402f8012 0x7ee00481fa8703 0x9921c7c0091d29 0x2407b42658012) (w 0x916004824481ef 0xb62097c009025d 0x240bd42d98012 0x7b600481ec82f7))))) (q (q (q (q (w 0x1e216bc00905ad 0x2436640798012 0xcb6004832c8747 0xdf21bac00906e9) (w 0x61428440098012 0x5921bec0150586 0x7ce19682d903e6 0x392440b80590eb1)) (q (w 0x11ac523875f101e 0x4c409687c50f96 0xb4c5de8cbb0f5a 0xe4c1a380bf01e2) (w 0x2c62169c27d0c2a 0x2d4440b82f9015e 0x2fc1bf872d0362 0x2be13e8393068e))) (q (q (w 0xc140dd80c70091 0x4dc4a54305886e 0x2a7476043a58742 0x24321d5c27d16a6) (w 0x25ec6d243a5874a 0xef63bc886a8777 0xeec0018eb51b49 0x39ec4d1892c8787)) (q (w 0x378a1d1cb790746 0x3a141d189990042 0x3c44f78b791412 0x37e44a583a11402) (w 0xb4a1d1c90d12ce 0x2ddc1d142d38cc2 0x16345cb43a39386 0x3c40108d57079b)))) (q (q (q (w 0x21746e543cf8742 0x39ec091861505ba 0x2bd44a542dd96f2 0x13ac16e8999079e) (w 0xe8c5bc8a091d0a 0x2ddc4868a1113de 0xb7650088091386 0x846ab858d1661)) (q (w 0xe044cc43a381e2 0x27bc5048e850746 0xe9448689c31402 0x284c1e182dd142a) (w 0xb7450a8f0d16f2 0x285216ec3c31426 0x243405f80071e1a 0x280416e8a130046))) (q (q (w 0x1c4bd42dd8786 0xf0c50082dd1882 0xd7216ec0bf1426 0x9a21c0c42f071a) (w 0x1a1c38242698646 0xe8e02583b2871b 0x1b7c28085391921 0xda462d8ed30de6)) (q (w 0x260438386730b6a 0x169472b873f05ba 0x28521d2ca130b6e 0xe6c351890d06b6) (w 0xe944cc8d7b1496 0x19f434386711422 0x16dc2d28e570e0e 0x15c4b3816b0e7e))))))) (q (q (q (q (q (q (w 0xb744c08a13031a 0x5ae1cd8d7a80af 0x284c39f80570e11 0xd6e5cb8a1280af) (w 0x259c57e862501ed 0x355c4128a370292 0x2804075858d1422 0x1cfc5bc8a09125a)) (q (w 0x159c31f8af51296 0x26041ad8057121a 0x2baa02bca1305ba 0x1bcc50980570cc6) (w 0x1cfc5bb8a130e7e 0x2ddc48640579426 0xc4bd8a010046 0x25ec6d280571386))) (q (q (w 0x15e02b89c30006 0x6a207bc6631aa9 0x5f402441a98406 0xa2e145838685bb) (w 0xbc6162868905e1 0x13e031804f0341 0x18e19d83330091 0x8340b283f70869)) (q (w 0x33a2106c32d03de 0x3408c4333822e 0xbd4753400d802a 0x21c00585088233) (w 0x226c1148a5d017a 0x9b405e8a5c810f 0x102400580630092 0xdf41d8850900aa)))) (q (q (q (w 0x2f61ac8bbd1316 0x27d47568307082d 0x3c6c22f81611372 0x2244e084f50a4e) (w 0x1f343e788570056 0x3a46298087017a 0x163447f891f03b6 0x16842d8889b198a)) (q (w 0x272415a81030e16 0x89402b80bf0002 0xdf4561826c8057 0xac10882ef0066) (w 0x331415a889b0206 0x15c38585b10b42 0xae11289c906b2 0x1b6c00682610dbd))) (q (q (w 0x1a3c0ad84f7056a 0xd6402b891d0056 0x8944e480bf0002 0xb5c0ad400d92b2) (w 0xae2da82050e16 0xce11282cd14e1 0x217443088810545 0x18d41d383eb07d2)) (q (w 0x184c351865b04e6 0x148c22686df0dfe 0x29c44e282b50cfa 0xcc2ba82b909ee) (w 0x342da802b0246 0x233405f800112b2 0x15c4e48225136e 0x13e422f8882801b))))) (q (q (q (q (w 0x65c08782450a52 0x40c4e281af127a 0x48c48f85b5056a 0x272400683bf0796) (w 0x24f2006c057044a 0x344e3402b9586 0x24cc5488a1a801b 0x40f88003078e)) (q (w 0x2f72019c00d017e 0x3a6453885b10b42 0x117433185670592 0x13dc15f408784fe) (w 0x21c381868d174a 0xb5a043c56704fe 0x1a2c33788590226 0x16d4072818502ba))) (q (q (w 0x336c091893314e2 0xf141dc83c71436 0x340f880030066 0x27e2000c0bf0002) (w 0x1942006ca7101ca 0x279a019c4c9099a 0x1cc400040bd8046 0x63c492410f8e7e)) (q (w 0x34242f5810f1522 0x27dc26584c70bf6 0x185455689f282b7 0x159c37786590066) (w 0x27dc2f5810f017e 0x56e0ad884f148e 0x576001878d1375 0x366c1c6820f057d)))) (q (q (q (w 0x63e2d3873d0aca 0x63c4f986150855 0x371438286590cfa 0x1cf42d3815d13f6) (w 0x131c05f815b00ae 0x56e4fb84cd0992 0x26ec0038da313f5 0x57605f855d1ba2)) (q (w 0x8c4fd8f0d1209 0xf347834007800e 0x1c4dd8ddd120a 0x20b451889eb09d6) (w 0x2fc265815d050a 0x15cc57c8354800f 0x2bac4dd415d8cd2 0x56c00389e6831f))) (q (q (w 0x377c118400793ee 0x6be4a1815b93e6 0x15444f58c690c1e 0x13342648057021e) (w 0x6ba102c00713ee 0x133426486690cc6 0x241410286f90e7a 0x6be003854b13ee)) (q (w 0x56a102c9f716ea 0x81408783550cc6 0x13240d7815d1286 0x1c2a589f7099a) (w 0x43e5ba8056800f 0x20adc56d00ad 0x36b457586f10e7a 0x6be1958d108003)))))) (q (q (q (q (q (w 0x15a05ec0bd1209 0x1d0402b42058ac6 0x84639e8056841f 0x15a100c20100ad) (w 0x15c402b42258e86 0x9862d380568463 0x15a136c60500ad 0x16a402b42738b5e)) (q (w 0xa162d5805684ff 0x15a151c5ad00ad 0x167402b42b58c0e 0xb262cf80568573) (w 0x16f202bc61100ad 0x17ac2f142d78bd6 0xd562f584e685eb 0x16ea1adc5eb0b71))) (q (q (w 0x17ac2df438d8bd6 0x82e2f5820a874b 0x1e21d3c5eb0e89 0x1b9414840798136) (w 0xa4632f82ae8137 0x1da128c39504a1 0xe5c6e040778dd6 0xeae1cb83aa855f)) (q (w 0xcf2010c3950041 0x984384433d9a72 0x8c410280bc8787 0x1bca05ec2110de6) (w 0x2f40ad89bb041e 0x239c5c88942817b 0x244045865b0cbe 0x122c24484870126)))) (q (q (q (w 0x14c2003c00712f2 0x22e26584c90a9a 0x36b44fd8003031d 0x279a049c6630123) (w 0x21c4419808b1bca 0x24c4f986150066 0x27ac37380bd000e 0x22c0d789ba8117)) (q (w 0xcc523887d1286 0x1b9c04989f30c2a 0x242003c00713d6 0x2de4003c0070cd2) (w 0xce00189fb0e62 0x1c0198dd11375 0x814379400793ee 0x23dc01189588067))) (q (q (w 0x3fc57e888c8117 0x22c08380230222 0x2edc1c54091820e 0x58c0b381250166) (w 0x24e3d8876300b2 0x22c0488afd1105 0x24607f8111020e 0x99a059c0a315b9)) (q (w 0x2941c440bd8e7e 0x59e0038bc082c7 0x1d520c7c0070c39 0x1c40a41af800e) (w 0xf36003877084cf 0x20621e7c0070eb1 0x1c40943d5800e 0xf86003874887af))))) (q (q (q (q (w 0x34721f1c007152d 0x1c6c243e7800e 0x9d6003827487d3 0x1cea1f5c0071ae1) (w 0x1c3df43f7800e 0x10460038e2687ff 0xd7a209c0071ca1 0x1c3f7435f800e)) (q (w 0xbee00382fa882f 0x28b220cc00718a1 0x1c0a5441d800e 0x85e00382168297) (w 0xb4a010c0070041 0x1c05742d3800e 0x2be1cd8c6c800f 0x2d92115c68b0455))) (q (q (w 0x13a210c06d014a 0x3b4494404f8306 0xf141e380ed92c6 0x281439889bf140a) (w 0x10964df8003140e 0x242409b83a1128d 0x166c1f0883c884f 0xda451e86de87c3)) (q (w 0x227438485810d1e 0x10a650286930d16 0x10a621487071409 0xe32215c15b0de5) (w 0x1bda216c697093e 0xe6c61b442f82b6 0x1a0c5bc80d1132a 0x258c4a383231406)))) (q (q (q (w 0x46c484826b0436 0x28fc1b5803716ee 0x20246fc842906d2 0xdfc1ed841081a3) (w 0x120210dc39706f2 0x21621cbc4830966 0x2ac21edc10501f2 0xcbe197814500f2)) (q (w 0x2724208c73f1435 0x2b1448980230853 0x281a21fc28f0326 0x2ba221fc43f15e6) (w 0x16947a344438cce 0x112621d86f2888b 0x2f3214fc059053d 0x13e442c444b817e))) (q (q (w 0x81452c82e9048a 0x244c150893288af 0x21620efc1e503be 0xa8655b8b6d15fa) (w 0x764499827f08ad 0x77c150891303e2 0x8f463f41d9839e 0x3aac72f870883bf)) (q (w 0x267a22bcc77047b 0xf044da826f05a6 0x23bc11d8b771226 0x19bc2c18ab51432) (w 0x1a2c22289331e1e 0x116e50d87090e0e 0x116c4c38afd00b5 0x2ad4787866f0b02)))))))) (q (q (q (q (q (q (w 0x281c50d87091d56 0x16e50d8193047a 0x3c1c06f836b130d 0x38c43288271aae) (w 0x152c5078a1909d6 0x2bac3798b790cc6 0x16c4b68da5140e 0x1c1c384867d0b1a)) (q (w 0x218a02dca1b0326 0x38e0798451052e 0x246a079c6ed0001 0x116e4b7829796fe) (w 0xdde36c83770a65 0x14ca22fc33703f5 0x3002099c4f30266 0x284206840f03ee))) (q (q (w 0x3292207c0f91b22 0x3140774315862a 0x1a4401f8b9d16b6 0xf406782f1001e) (w 0x47201fc4650106 0x15fc17a40c589f2 0x283c74b8a0a81df 0xe0403882aa823b)) (q (w 0x39dc726835c8557 0xaac14381fb00e2 0xafa155cb1b0ae6 0x5340a780a9074a) (w 0x15cc2368d74857f 0xdd43348af31576 0x51a155c2ab00e2 0x2354379406580ca)))) (q (q (q (w 0x374c5658138828f 0x8dc14d41398d06 0x25b214dc65d0292 0xcac14d82a18542) (w 0x25442b9817100a2 0x50c558829b84e2 0x2aec50c8a8f0132 0x1e21aecafb0006)) (q (w 0x13640f440798dce 0x1b144bd854d144a 0x1a74352882b1102 0x1a0c09c885d10c2) (w 0x8a4126896d0292 0xcac32e89e311de 0xda450784eb171e 0x15cc3798abb1432))) (q (q (w 0x384c3044149824a 0x182c01d81731e6e 0x52442c80b900ce 0xee2b986f30836) (w 0xc4414d80790091 0x283c01d83890716 0x2e845038abb1432 0xee17f835d12a2)) (q (w 0xec5b285c116a9 0x1a3434380168077 0xe601c817280cf 0x39b2014c029031d) (w 0x2d5419783110396 0x156427a854316ca 0x55c66d4079828a 0x16845a4414592d6))))) (q (q (q (q (w 0x55e5bb88f68293 0x10b20c7c4010525 0x7a65cb86c7097a 0x1c9c126c1cb01dd) (w 0x31843388da90527 0x2cc478887070b4a 0x55e0a281568537 0x258c4b68205028d)) (q (w 0x54c4ac808b0006 0x894217414782ae 0x245c040836a85ff 0x894379408192a6) (w 0x51c1aec15b0623 0xdd657a8934828f 0x25921c0c1451011 0x2244b6438b96f2))) (q (q (w 0x10d438482470b1a 0x1843c383d310a6 0x76c0a2855104a2 0xe2c0ab80e9028e) (w 0x1acc6594061828a 0x1d7c51b82e116a2 0x2efc3e287cb148e 0x3a403089351812)) (q (w 0x55c1ca838112d2 0x22f4169809480c3 0x24d44b48157028a 0x18448b83811812) (w 0x51c03b8156812b 0x375404b896d07a6 0x2541bd8145063e 0x55c1ca8061122e)))) (q (q (q (w 0x2560a28df880c3 0xd2437f8dbb06cd 0x18544ab80f109d6 0x159c4b28e7b12c6) (w 0xe841c7896d16f2 0x1bcc04a89351812 0x54c05f806112aa 0xe044b4814502ae)) (q (w 0xda4094808080c3 0x316c0c6815702a6 0x25b2040c06112a6 0x25a413e8d0b0536) (w 0x4c40a385510702 0x2de44b2808112aa 0x3582040c157028a 0x2560c68ac71c5e))) (q (q (w 0x254c04a80811269 0x28fc5ea408180c2 0xa3c1b583691606 0x55c0a983810102) (w 0x363204ac06112a6 0x254c0a281531b4a 0x2c0ab808100c2 0x3692005c375012a)) (q (w 0x54c0458963028a 0x112a005c1570016 0x2c4b5406184fa 0x188412584428017) (w 0xbe405b83fe8103 0x10d2045c6bf0d7a 0x9c14e4095860a 0x79c153401f803e)))))) (q (q (q (q (w 0x1d2c0208158804f 0x6c41e681af0f66 0x290c1a3844b056e 0x161c0e282f48083) (w 0x2622f8008816f 0x1c9c394840505e9 0x1c1c2d284608253 0x26aa0a2c709058e)) (q (w 0x344017897d077e 0x26fa017c9bf1d6e 0x3a744ca41478e7e 0x251c0e68d7b04e2) (w 0x1ec41df89ab005e 0x3444be8dcb10ce 0x51c4df81451406 0x2ddc213402f8016))) (q (q (w 0xbc75b80d112fa 0x5160ae893c805f 0xaa0a3c56706c9 0x27244e2815781ce) (w 0x37942b38da30206 0x1d2017c02f0016 0x163c28740758602 0x7162e38e0c82b3)) (q (w 0x73630a844f06bd 0x3a0a0f3caf51261 0x16d422a881b09d6 0x185462d8ac71c5e) (w 0xaf445486e9069e 0x25c21f86ff07a6 0x2dfc39f8dd5063e 0x1344386409785ee)))) (q (q (q (w 0x53443a873f012e 0x38bc5638c5b0152 0x7fe0ff800a812f 0x316c5638097111d) (w 0xd4a04bc1e71c5e 0x122123c739048e 0x10e440881c7060e 0xf4c21a41c7886e)) (q (w 0xa6e55486f28497 0x3c443848ddb18e9 0x20340d7429d9d56 0x77c6bc83e6854f) (w 0x20d43b187b11dee 0x9f41bf8a8106ee 0x19742e585510262 0xb1e20683b0857b))) (q (q (w 0x2b0424080c90071 0x368c4c240398906 0xa6c4b98003130e 0x8c4be85670537) (w 0x2b844b742f792e6 0x3de07b82f685f3 0x35ec005829d1309 0xbe417b87390736)) (w 0xbdc39c80f71306 0xf7926e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980443189),(1,1040449),(2,102762421346443917250895892),(3,421999318527428415874276884223008618627076),(4,9445602263283589783705),(5,1409068),(6,76776124579932077993205886),(7,128657491853445),(8,64987622063126504023457938),(9,10872832132),(11,128657491853459),(12,128657491853475),(13,693275741697817796392014520342),(14,108206830817338530791727127),(15,89464347826474012186419205),(16,103064173140964010541621273),(17,5704785945),(19,12986944727638820266001),(20,29924234791706847107760134),(21,118760141226024),(23,1139505274261504064),(24,16913178664),(25,17181614176),(26,41875002483513201614377615823303934085),(28,574473094970082793241600729224),(29,76773541869103832089215041),(31,38053472008014293418654931751623884933),(32,2531761961353774705968857058251964818564503147360838270980),(36,11678236816),(37,106115691405456),(38,869297544702009501),(39,990912327095394452),(41,7140101456227307312071546056654865),(42,102816619552941),(43,9445732883617782431840),(45,1153061155536617497),(46,140192094945305),(48,11437233557519181619222),(49,97318390276254),(50,8560081978854747611269),(51,1139541013222342803),(57,1031441425945133208),(58,13208400238713250504751),(59,38386973832962032150175769),(60,9371914380474607411318),(61,4219248810406530747288944932692101),(63,9334975827192111595665),(64,125908376952995),(67,9482765990500811309208),(68,106390158035981836828803097),(69,61146719138589014755740871110577864710),(72,7084364962158684577836),(73,8782736475870869931911225108758545),(74,1153027620230979735),(75,8412584591856782237724),(77,1720444884026351671),(78,869299193499590809),(79,1157531217979129988),(80,140200551866512),(82,106115691372688),(83,1612358492365447209),(84,112710814679172),(85,140199074471961),(86,1062975417483559045),(87,571989591960395801),(88,9371761230047985442942),(89,97318323159199),(90,139102986543277),(91,122609909063777),(92,9371761230047717007486),(93,628950012964591427842961809534),(94,1157564206682734645),(95,974901),(98,117112149655684),(101,138552692711449),(103,8080633273820288024716),(104,140751716917332),(109,30527959768693672912502825),(110,7896030714649346506901),(112,11363649242107258019859),(113,7221379649562506696173298448048133),(114,139101979648157),(115,69825766727721),(118,9445872492998885212188),(119,1004424227301081185),(121,141304224489525),(123,9408911433270506717209),(126,138551284424887),(129,9335083944373252522048),(134,1135006622772535324),(135,16979796064),(140,519997982211214556927826553360643860406292),(142,13209012796440078630950),(143,138550613057580),(144,8154420250116200046739),(145,1523770),(147,9298212967625356959901),(148,77380661366790431497003105),(151,8117409660680814149780),(153,103367511432038939214929939),(154,8412580083309285474341),(155,11342643257),(156,4058752126107047534628),(157,1612353545167503427),(158,250082628352133904007818453028),(162,9334917276542423179304),(163,1053963273715228882),(164,1139531116745236676),(165,519972560543223766163619605086582148825094),(166,129203489095812),(167,120407396073604),(168,1333101227520892964),(171,7969858200796748316717),(172,102762273745469729810300996),(173,1777760),(174,139099563565109),(175,1603340847951945795),(176,108312768168068),(177,106115154231440),(178,106114751766686),(179,163424709612943488351884935172),(181,454893801954418713),(187,1860087259941781605),(189,108312969625746),(191,8117522257819062239384),(194,102815948365981),(195,120409074008211),(196,140204712616119),(197,56220954281838906400981132),(199,140202632290487),(201,140754535039016),(203,102815679930525),(205,2556496667995714520074068419601224868048546672584956100612),(212,7969862727489610219665),(213,12986944727638819987479),(215,1783450743219552262),(217,1153061705292816544),(219,1860056472072470566),(222,57733070791552625393418380),(223,1135007166018035753),(224,864791196094234681),(226,14093884494345342296155),(227,77380624270622706512429207),(230,59485062432063345757953383757504364548),(232,66498963701488990584733843),(233,886454532660828861807764774948),(234,9335106465116410019864),(235,120960709206212),(236,9371761236093218332705),(238,130307430506668),(239,732891939054749630109824786437),(240,140204712829081),(243,106114214756380),(244,76472970760792142274330721),(245,1153027619761266848),(246,95668317429913),(248,139652205051969),(249,1153027620029702297),(250,693275741661054914284801466393),(253,106114550341785),(255,12148088876),(256,106113677893728),(258,14564368480),(259,1135035204906491929),(260,140200685969568),(261,7084274890716094791777),(262,1153027620029702301),(263,141304224292960),(264,17249050720),(265,139101107068992),(266,12886155328),(267,262470491963644311155090112518),(268,257522056795314166893839196185),(269,421969742433701504874254496610196740292617),(272,864791188308697113),(273,6899870508621260685452),(274,17248559200),(275,9335025395928627650713),(277,9335119974267702583350),(279,103065612032041606598361113),(280,14563876960),(282,1157564207220334710),(284,29319661241960341291900953),(286,9445877019147159052414),(289,128657693253660),(290,8117540287063797285021),(291,140200685936797),(293,140750441807935),(294,1004424227301351521),(296,84628386433217749590450201),(301,69218936137680961276256320),(304,139103053717600),(306,129757741351058),(307,1783483732595408962),(308,89464347826480609726111782),(310,122610379333728),(311,106115422937242),(313,139103053258848),(314,163424709428498568361369796612),(319,121510330343520),(320,572012681570418733),(321,1135035763789561884),(322,139103053652064),(324,6899798442230055862412),(325,855784546192654498),(326,100067236438178),(328,1612353542482681897),(329,77380661366792080764428385),(331,869294795787780124),(333,14496989236),(335,89464347826474012186451985),(336,1144013821423108140),(337,121509793472608),(338,93696104703966974746763283),(339,1472702368930988038),(340,1153027619761234077),(341,106115154387097),(343,3984951619221446828073),(344,495451487905120301),(346,121510598811744),(347,11437260579666835972134),(348,139103053766752),(349,15237582613719718486038),(350,3456788388822804125061617863767885246288306182),(351,623987069653133492836201693281),(355,140200283332778),(356,121510732996704),(357,864791187838910489),(358,9335119974268372779052),(359,138551351525429),(361,250089579638694187830291406854),(362,76473302842704113206362140),(363,1135028616360591457),(364,1153027620029726873),(366,842268798367260816),(368,1612349146516611113),(370,17281748935912820717348933904443293704),(372,8117526754271327133829),(374,572012683382399021),(376,8671001141774105477260),(377,17114833109),(378,1004422578033639521),(379,105565196288025),(381,30529029805961730265759748),(382,12544200351321898524692),(383,15570837600),(385,106389051190801168848887833),(388,139652339499127),(389,106115422937256),(391,1958059),(392,14497095776),(393,140754602549415),(394,16040960191),(397,17114505409),(400,139102986117238),(402,139102516682905),(404,314468810017993117254992379920),(406,1153027620029702304),(407,9371914363979919589494),(409,117110136479877),(414,34897455101274887506303342037412338192672935247878),(417,141295700672576),(418,7932969250889076678816),(425,1153061705292841117),(426,114912656490593),(427,572016533082341412),(429,9298154428528259072097),(430,1581152),(431,59485062424635705522272627305501212676),(433,106115422937258),(438,1058448728179048594),(439,12544222867120810532893),(444,11437260579666835849238),(446,119859318202531),(449,140204712886465),(450,17114341529),(454,8154442781860312612961),(455,140204712665271),(459,1044953874564694152),(460,100059920670745),(465,106115422699664),(466,9298154428527721807969),(467,1157564759123951713),(468,12544781313474604245012),(469,2398355982999064223780),(477,14295220320),(478,197369115615277),(481,140754468642912),(486,1765436344710070278),(487,1841997538375368710),(488,1135007721545449496),(490,1837526928123854914),(491,1769972933713297474),(493,9371675658906017898622),(495,1612353544764801031),(496,32039965719555534158839836),(497,262470491963644309505084358662),(498,1053962173263708200),(499,14462819345579271913478),(500,59485346408086460539598203116574605318),(501,7748194934684171916563299061334022),(507,15053020599040051159106),(519,9408681745840482754707),(520,141304291401854),(521,3791545929739032714090645594009954964568481798),(522,8043699253277296402579),(523,158475367750253137817556353030),(524,314473947251642101741538902022),(526,262470491963644302907209203716),(527,128103306002456),(528,968380035038912649),(529,1031438677166071941),(530,116561118134325),(532,141304290852928),(533,2097248),(541,1144033615250096281),(543,17047036030),(544,14093884494344469831742),(546,9372085528807869751422),(547,109412279795844),(548,1153061155469951129),(553,25390246427773483714920452),(555,9372085517259776180288),(557,869294787264938012),(565,21878194247),(566,1753287),(583,1876181),(588,7896030714649547833493),(593,963870937719308440),(596,12544182333624451440660),(618,564565342529856740876622667840),(662,250091696476507745731731668997),(702,128150638308093626264731674),(774,8412670144302153113621),(822,815243902067245096),(823,1144042962843959422),(854,16040935598),(855,8449581680389763965064),(867,16980476097),(877,1139531116745236628),(911,1720444884026638398),(912,1777863),(918,1396149973036736553),(933,14499438098204019703812),(934,14647012050793696116740),(936,693275741697817784297118154772),(941,102816619421853),(943,3481897),(945,3547417),(969,3416349),(982,2109509264084285687177835008262164),(984,3547433),(990,15385134061506068627506),(995,3416373),(999,3547445),(1005,3547447),(1016,3350847),(1017,1157531219388539030),(1028,2097381),(1030,3252551),(1035,732891939054745133107468615688),(1037,15532708014095745040434),(1043,3514709),(1045,3383639),(1047,29319919505400515398967321),(1049,3514711),(1053,3481959),(1062,756693807639068712),(1067,3514721),(1068,1144003375592931454),(1072,3449189),(1078,3449191),(1079,3481969),(1082,1026909785281298532),(1084,963859390498111574),(1089,864780198695960640),(1093,15237560108916392214578),(1095,138549337931908),(1096,12215214247),(1098,12617996332616766644249),(1101,65893984305373307922112576),(1102,1053962173800874068),(1124,8412530538214551486492),(1125,12581116359116990382112),(1129,121510733242538),(1130,17249067104),(1132,534854781218009700555769921681),(1153,140200283398314),(1184,14647012061241271173124),(1200,141304290852960),(1213,17248010336),(1220,1153060608466002085),(1233,12482682909),(1235,1032469801304868079467978063892),(1256,869299193298362528),(1266,117659959255191),(1294,995398333395869845),(1296,6937351636592926365221033232228383),(1297,1612345847780401199),(1300,11437553315291949621270),(1304,3416405),(1306,3547457),(1307,3481957),(1311,1026915284316102803),(1313,3383607),(1315,3383655),(1318,1135007171856506933),(1319,17181614233),(1323,886458763938104511956177436694),(1326,9335110950025413558412),(1330,14295670931),(1332,3449175),(1335,38386973832960382882734105),(1342,96717644530288697490612249),(1343,3383679),(1347,4259615215969825411185515176203802978713583622),(1352,140754468642973),(1357,1044931881915932808),(1358,2548009),(1361,2576168112700718175857000131002448),(1365,141299324289076),(1367,17114833065),(1368,100616119697552),(1369,1876184),(1371,12147957907),(1373,1876121),(1376,70126110225840184721735812),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,3416421),(1385,6896781864114308599321605406228500),(1394,16912818262),(1395,15975132598552018321428),(1397,16980443329),(1399,16980344941),(1400,1900757),(1401,1745065),(1402,16980123817),(1406,12148121763),(1407,103367511432038939215175702),(1409,16980312257),(1412,963870936913961112),(1415,106115422937238),(1418,819754099502686233),(1425,10330573028832560971783),(1428,12550619199),(1431,138550947881005),(1432,17114833116),(1433,140204713017537),(1434,1657394489109315664),(1436,8560149534498828394632),(1441,1720444883154165822),(1446,69218235075823471862808709),(1447,9371810785588483047585),(1448,89464237146017267181756452),(1452,3514649),(1456,102761941677051505598177305),(1458,118210252169369),(1459,139104060408001),(1463,17181630617),(1467,2097305),(1468,2097367),(1474,869295345074593936),(1475,765076263939606970228950638612),(1480,15369412777),(1483,16980345025),(1487,14295670941),(1488,14295670937),(1489,196821105025094),(1494,15705260236),(1496,869297543829512349),(1501,76772582480766219212824629),(1502,11363446581224343371796),(1503,11363649243207575085076),(1507,108864805871769),(1511,12544200349672429494291),(1512,89464237146016167670128648),(1520,1044931881915957401),(1523,8117346601489669456017),(1524,6899875012220888047756),(1530,1026913077574344741),(1536,463042169349179571497212215443),(1546,1067479020399337635),(1547,8412471985915394564120),(1548,129205368479917),(1549,1071986469458567338),(1550,1153061708246114526),(1551,756688304644497463),(1553,1153061707172241598),(1554,16912818260),(1555,104466155413667),(1558,34897455101275552323140190044093742336648392548358),(1564,495451488039313449),(1569,14496301120),(1573,15369412781),(1581,12147990675),(1583,1482789),(1585,262472608100405034160608231430),(1587,1876183),(1590,571989592027619369),(1592,1053962173263904832),(1593,140750373961792),(1595,141304223744064),(1596,139102985896000),(1600,693275741697817789794676277265),(1601,2576128492272046993798200480104454),(1602,1900759),(1605,100616589557910),(1606,954852741670437013),(1608,100616589582486),(1610,810717758425079833),(1613,19608019702233996458672799008914849812),(1616,583960435153454624953173952919534204821524),(1624,13134568224772870971428),(1625,1603340847750225961),(1629,3726557585103372230676),(1634,9335106465120168443968),(1637,4686022493257373040688),(1639,14093884494344469569567),(1642,12544222869320035377172),(1643,1603340298196131876),(1646,210015244730462),(1650,7822230224806176006290),(1653,99517413433477),(1654,14130755464493819117618),(1656,1720444884563222575),(1664,210019539738746),(1666,12986944728738332057677),(1675,815240603533221912),(1676,1053967671761666148),(1677,17114529985),(1679,105564659392553),(1680,59489240992254490302756073288677793817),(1684,138554170360012),(1688,732891939054749633958316810245),(1695,140200686051478),(1701,815240603533221972),(1702,693273020434064473370916978693),(1705,864790644794064940),(1706,17114661057),(1707,12544200349122673451028),(1716,11474298200046774444057),(1718,14093884496544365551703),(1721,2892057),(1724,14499438109751106387972),(1725,454894352381354025),(1736,104466155282579),(1737,9298014799894762725508),(1739,26307379271),(1740,1053962173263577112),(1742,1031443076219551892),(1743,117112082825364),(1745,17114833112),(1746,2097365),(1747,120960574849172),(1748,140204713033918),(1753,38387010586834742427328534),(1754,141301472280660),(1759,2190757759251544686370865824809028),(1761,16040935615),(1764,1761449),(1765,195719848173613),(1769,195720318328868),(1771,6752080343662219419733),(1773,1153061707172241601),(1774,16980123801),(1775,17181941869),(1776,17181941853),(1778,16980287681),(1779,314470320990737138909272211462),(1782,118779396986073866154590212),(1783,2097257),(1784,140754468692181),(1785,13577299091390623776813),(1787,35667370430756019440762928),(1788,2097321),(1789,89464237146016167670128678),(1801,12147990681),(1803,140202028310681),(1805,3137877),(1806,118780098020886115820675078),(1813,562182363670514569638821297914471053148198),(1814,4685950429615417294919),(1822,17114341545),(1828,13208400238713250390063),(1831,106390158035981287140098077),(1833,7221379650771543236786418746949652),(1838,15369412771),(1841,954846687443263509),(1843,140754468692125),(1845,864783497632882741),(1848,12483289211),(1849,1044941227764777105),(1850,9445872502351177424948),(1853,963876435680223384),(1855,963874786144116888),(1856,102816619552937),(1860,1612353545167478822),(1861,141301472829524),(1865,140754468823269),(1867,196821105025062),(1870,106115422937254),(1874,693275741660924309344107044884),(1877,140754468823213),(1878,129205167038618),(1880,7969714099905545527432),(1883,141301471936576),(1884,141300130103360),(1887,99517144924293),(1891,104465886961832),(1899,8117522257818525302825),(1901,15570837630),(1904,842273747243344016),(1908,138550613188765),(1913,2576128492272046993798200681635846),(1916,14093884496544902397999),(1917,66497819985342022083092628),(1919,129205166956698),(1922,12544200349672429264915),(1923,102762089264516544363667481),(1925,9335106465120168362038),(1926,17114833049),(1927,17181941965),(1928,17114833101),(1929,972894631594532997),(1932,15302197353),(1936,1134996177076560021),(1958,104466155495592),(1962,846786653651262990050518360095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478316 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a0e4c1c91a7d 0xbd424f86ad0626 0x1ce4200818f0392 0x260c73a8984831f) (w 0xdfc3eb883b1d12 0xbd20e4c739069e 0x2ec41d7872b0b0e 0x24640e4812307f6)) (q (w 0x2c54098827d0472 0x1a6c187818f12de 0xbdc39c893701ee 0x37e44bf86e712fa) (w 0x15742b382f70e72 0xa6a07bc29b02b6 0x3dc47c818f8ae6 0x25fc6eb815a81ef))) (q (q (w 0xa6c2b3897d0aba 0x66a0e4c0f7130e 0xfdc0ac82fd08a2 0xf9c34f83cf07c6) (w 0x35b40298ef907de 0x22a464a80771a0a 0x1d8c3ed8a31109e 0x20d4416882b14d2)) (q (w 0x7244b78131112a 0x23e42a589751182 0x261c2e58309031e 0x25fc275815b01ee) (w 0xa6c2b3897d0aba 0x1dc02983e682b3 0x143c22783d7192a 0x20ac3b18a31109e)))) (q (q (q (w 0x4c444a8835105a 0x23e42a589751182 0x25fc27585cb031e 0x378437d86fd0aba) (w 0xa6c2b3897d02b6 0xc4c281591556 0x25ba0cdc0f7130e 0x1bfc091819b1cf6)) (q (w 0x261c001897302b2 0xa6c2ae818f01ee 0xc55586f082b3 0x260c33180f7130e) (w 0x7ac005415982b2 0xf543f883f0831f 0x71403a81b10dfe 0x18545a182bb19ba))) (q (q (w 0x172c53f8a470d46 0x7262e68f548337 0x5c402b84790ded 0xe6c4ce40578462) (w 0x63416b80571222 0x72c19681b3038e 0x31b421b843902ca 0x244c09188f511e6)) (q (w 0x10dc0b281cb00ae 0x6cc0e384390672 0x20c0a6429b865a 0x316c68b81bd1b32) (w 0x15c14d82c90546 0xcb40d981c715fa 0x10dc21c81650396 0x6f417183708537))))) (q (q (q (q (w 0x59457e8c5b1a2e 0x15c14d88fa837b 0x6cc0e381bd05ae 0x10e40b281cb065a) (w 0x81c3784057886e 0x24540578932837b 0x67a057c123037a 0x2c20dec37105c6)) (q (w 0x19b41cd81bd18da 0x6cc168899d015e 0x5940e1832d0246 0x2bf421c8339086e) (w 0x15e0f5805701a2 0x2be054814f06b5 0xafa058c1150379 0x2bf41b581170a3e))) (q (q (w 0x2c4019c03314ca 0x10dc0b281c300ae 0x2e7c01940578872 0xdc412f80ae8067) (w 0x2bf41008c5b033a 0xb5c15a86f28163 0xce02b80330162 0xb5c62d8ceb015d)) (q (w 0x2e7c1d2405795fa 0xda412f80a9029e 0xcc112805714ca 0x2994009403395fa) (w 0x15e10a88fe8027 0xa3202ec05d11e9 0x95c00540a99536 0x22a4318833c815f)))) (q (q (q (w 0x104c66a81e310de 0x29a41b385130952 0x2e1c1f78c9b1062 0x4c444a83470042) (w 0x13ac371855300ee 0x24c2058c0f10b96 0x20bc05881591dd2 0x277c4758dd7133a)) (q (w 0x33b466e41178b96 0x3354014414f8c2a 0x3c45b087bd06ce 0x25a014ca310692) (w 0x4ac01481591722 0x281457f8d0509d6 0x2bc43e7883310ae 0x229c4568669026e))) (q (q (w 0x1bfc2e58cdd115e 0x91c1128a1b0aa2 0x13409186e70552 0xaac48888eb031a) (w 0x375c5c88a168053 0x89450d8af1140a 0x1360ac86f11aaa 0x165404bc8cb06dd)) (q (w 0x286c2e58af1140a 0x89439c855103b6 0xaac488804d0de2 0xa633480291262) (w 0x1364888137022d 0xe4241839706a9 0x2814026857300e2 0xe63348a1715e6)))))) (q (q (q (q (q (w 0x80c46c8eb10351 0x1c422c848306aa 0x1363348573178e 0x341402984191ad9) (w 0x29a43c1884f1152 0x1a8c2a688950576 0xfb41f781310b96 0x4dc612805380ee)) (q (w 0x286c01c804d1222 0x277c47582250e72 0x14ac2368029133a 0xe63748e2a8053) (w 0x2cc46d482930785 0x1544172404d8e62 0x4c419581d90436 0x8f450784570422))) (q (q (w 0xe6c13e86e9009a 0x270401180d0809b 0x48c07b83fb009a 0x2c690834f068e) (w 0x274c0b587311b52 0x198430a8a231486 0x9f474b8627023a 0x283452382e10d36)) (q (w 0x317c4bf404d8262 0x198418e8dfb0532 0x1343d3839b04fa 0x92c06d40778262) (w 0xc5c4e0846b0e7e 0x20341168b5102a2 0xf340d781671af2 0xa7c0ef8a0d00ee)))) (q (q (q (w 0xe6c13e804d0f4e 0x4c44e9812d0086 0x8c487404d8cc2 0x3c00b844680ef) (w 0x93c00540db8032 0x45e0ea88f281ef 0x47650c80031389 0xa42095c2b91a31)) (q (w 0xfa430d8c831c5a 0x137426c85cb0b9e 0x365a096c65f0d46 0x106432883d70392) (w 0x9ec36786d10df6 0x4b40db871f0e32 0x20ac5238a7f038a 0x197c35184dd09b2))) (q (q (w 0x546130870a826f 0x2a0b3cc770325 0x56c581419395fa 0x244c0ad8da28353) (w 0x6ce0d488ff0006 0x37ca0dbc0a50869 0x2bd447f41bd8646 0x2abc48941c38006)) (q (w 0x375c48941c38386 0x71e48581b3071e 0x23f41dc84a311f1 0x71c47f81f10312) (w 0x70c2ae85671212 0x626378841f0de6 0x1cfc489800311fd 0x6260c481c38e62))))) (q (q (q (q (w 0x1a4c16f88d30719 0xda40f486c7172e 0x1c24787838c838f 0x1a6c6ed81288397) (w 0x291c05382e11226 0xda41148dd310ba 0x19f438481b316f2 0x6ce0c488fb0e0e)) (q (w 0x243c0d98df911e9 0x1cfc0d9c6f10cc6 0x2e605c837083ab 0x25f200fc01f000d) (w 0x7c5df41d981a2 0x21cc3e787db0f62 0x7e13e82e10476 0xb620efc2eb0015))) (q (q (w 0x172c04b40098012 0xb0400540978b2a 0x270439f800883c7 0x3a5a004ca0f0006) (w 0x8c418841eb877a 0x1c246ed81ca8403 0x6d41f942038e6a 0x195423588950e2e)) (q (w 0x202c01186d7069e 0x1d2a0dac3010fd6 0xd440da8e1d1a9a 0x6d613e82a506fe) (w 0x2a10dc5a5009d 0xcec005422d84a6 0x92e131800a848f 0x2a127c25f0015)))) (q (q (q (w 0x1a4c005425384aa 0x95e348800a84ab 0x2a042c0850015 0xb441a0425f85de) (w 0x98e168826a84c3 0x2a135c3390015 0x20c005428d8586 0xa4616886968107)) (q (w 0x2a149c68b0015 0xcd4005429b858a 0xa7e16d800a853b 0x2a151c2e30015) (w 0x1f400542a585ce 0xaa6770800a80fb 0x2a02ac0550015 0x2f9c00542b594ba))) (q (q (w 0xb0660c800a857f 0x2a161cbe90015 0x2744005416582ca 0xb2644d800a858b) (w 0x2a16bc2d11a3d 0x312c00542db868a 0xb8e6c9800a85bf 0x61a104c2090015)) (q (w 0x1ec005418785a2 0xb96613800a80f7 0x2a173cc150015 0x3bec0054185830a) (w 0xbbe5a6800a85d7 0x2a17ac4150015 0x39400542f79802 0xbe6756800a81cb))))))) (q (q (q (q (q (q (w 0x2a097c12f0015 0x48400540bb8176 0x88e111800a8243 0x4d201ac0350015) (w 0xb4451f413585a2 0xba6174800a85fb 0x2a180ceab0015 0x34005406380c6)) (q (w 0xc161be800a801b 0x2a184c3330015 0x83400541f383e6 0xbc6178800a841b) (w 0x2a059c2d10165 0x744005403f807e 0x8f611e800a83a3 0x2a05ac0b50015))) (q (q (w 0x8ac005430f881e 0xc4e22b800a8457 0x7a2017c2d1005d 0xb440ee41e985a2) (w 0x196032800a83bb 0x8e2005c0330015 0xc5439340338736 0x1c1c1c6857f1846)) (q (w 0x1912168cb311e22 0xb2c47d42e785ce 0xc5611080568597 0x7c218fc00312c1) (w 0xc7c4e342a18542 0x742112c211044a 0x894215404f809e 0x2444103810c83a3)))) (q (q (q (w 0x1de03b89c4844b 0xc36186830703bd 0x7460e888d50855 0xb2e20d8c1f0595) (w 0x76c0448d731d49 0x64c1848012863f 0xa8600182a10027 0x242184c0771405)) (q (w 0x46c0c98d4b013e 0x27e0a9836b0026 0xe6c18f8c851419 0x8941168595129e) (w 0x1cfc1b48a1b021a 0xdac06f81d10e72 0x29a196c01502a6 0x27042ae8ca110e2))) (q (q (w 0x31dc0ff831f127a 0x247c4e3859503b6 0xdcc06f832d062a 0x8c1b580ff01ae) (w 0x1da053c1d10aa6 0xb7c50b407785be 0x54c05380770e7e 0x26fc0018db480ef)) (q (w 0x4c03b80a79d16 0x27c127836880ef 0x70c488407780ee 0x1dc1b5810b013f) (w 0x244455b888e81af 0x35c03b873f0326 0xc5655d8a168217 0xdac07d8193111d))))) (q (q (q (q (w 0x15c150873101ae 0x1cc448880770216 0x1dc08580570542 0xc01d899e80ef) (w 0x1cfc39880570077 0x2b140a98077023e 0x265401188fa81af 0x4c06540fb9316)) (q (w 0x1ce439889c71222 0x1fcc0bf410b81ae 0x93c44780d3161e 0x35c1b5836903fe) (w 0x1cfc00981930016 0x2e39f8077133a 0x324208fc22f1aad 0x7fc127888301a6))) (q (q (w 0x3ec6a98369191a 0x35c08581f10016 0x2e1b5801300ee 0x1de23488710cad) (w 0x1c9a069cb77121d 0x15fc06bcc231b86 0x3c4459882931b32 0x8c0f889110e0e)) (q (w 0x2ddc009800b01a2 0x35c4e440fb8016 0xe342bf87070526 0x1c241b580911e1e) (w 0x3ec0e8801301a2 0x47c63940d78016 0x76c2ca80df01ae 0x15c1b58091123e)))) (q (q (q (w 0x2c06880fb03a2 0x24607d89c70026 0x89206bce3d087d 0x54c02d86f10406) (w 0x7bc0b240fb81a2 0x16c10480fb06a6 0x64c009836b03a2 0x266a07dc00b0122)) (q (w 0x2324505894d0066 0x2832019cb790cc6 0x42e0058b791bbe 0x20b45b38a310751) (w 0x172c4178895021a 0xdac06f81d10216 0x34407d80910326 0x42e33e80130016))) (q (q (w 0x116c0bfc1db023d 0x16340ff80dd132e 0x37c0e8835916ce 0x64c00980d106d6) (w 0x2c5bc80fb02a6 0x89437841ff8122 0xdac08581ff0413 0x2c06881530326)) (q (w 0xdaa085c67d0026 0x3440a981930412 0x10d20ffc0130016 0x217418b8a7f1a02) (w 0x317c104cdd306ae 0x2c07d810b0122 0x48c10681c68217 0x7440ff810b0dfe)))))) (q (q (q (q (q (w 0x3ec048800b0026 0x19a401940fb8c4e 0xdac0e883730de2 0x64c009800b01a2) (w 0x3744cd401381f6 0x4c1b482df045a 0xdac0a98b7901f6 0x2442009c1930016)) (q (w 0x4c048800b0366 0xa2a005c00b16ee 0x8ec1694013802a 0xce0788cbb008e) (w 0x7a048c0a90565 0x32c488401f8cba 0x32e02d89128153 0x24ac15e85cb1ad1))) (q (q (w 0xe6c37088b51242 0x8fc1b4815881bb 0xc0478540fb8452 0x4045dd89868217) (w 0x105a0c9c113022a 0x6ce22085c71df2 0x19e363818700cd 0x24cc0558ac511e5)) (q (w 0x2ae0f3891f0006 0x247a0c3c7210de9 0x1cfc39889330006 0x80c48f41c79262) (w 0x159c47989290046 0x56c4988da30ae6 0x10aa0e8c9311b46 0x379449841e7838e)))) (q (q (q (w 0x7444998003123e 0x80e0e3880883ff 0x23cc06e8dd71235 0x24bc5bc8b771256) (w 0x79c0ff89290406 0x24540e381d11266 0xa7421a40ab8156 0x3760c781fb07fa)) (q (w 0x77472e86410171 0x2bac5d087070396 0x2c20d8a1b18ee 0x384c05540b9831a) (w 0x16a05cc2010172 0xf24005405b8822 0x2aa0e3c05b1392 0x7c40e381cb973e))) (q (q (w 0x71e0a9805b1392 0x244a0e8c3430855 0xaba0f3c1c71576 0xec0f38a190d06) (w 0x71c48980b9042a 0xee21f89510016 0xc4a05cc2850169 0xf2c01d8987078e)) (q (w 0x293a0e3c03b130e 0x2ddc06541e798ee 0x272422481f08197 0x2f2065c03b0196) (w 0x261c0e380cb078e 0x32a0e3ca1b0076 0x32e50d8c771522 0x62c04e807d0149))))) (q (q (q (q (w 0x5b409f814302ca 0x2760fc81090ad6 0x32e0e380cb0155 0x32a084c2db1cfd) (w 0x4fe01d8987078a 0x50e01d83c5130d 0x2164016843b02e5 0x1f417b866f056a)) (q (w 0xf6c10d81f700fe 0x61415480550eb6 0x2ac50d83b9136a 0x4fc01d89870836) (w 0xb6065899f038e 0x286c4da80e50175 0x15601d89870772 0x64c4da821b0019))) (q (q (w 0x286c01d89870772 0xf140118a070156 0x71c065802d1226 0x286a016c03b130e) (w 0xbc055407f821e 0x2722017c3c50796 0x272202dc02300b6 0x16c4898ddd0286)) (q (w 0xadc54e8dfa8177 0x32e195827907b2 0x2f3c01382750081 0x28c442b8a210772) (w 0x1ea43d78a431056 0x153429680cb0f4e 0x306c01c4027868e 0x9c4da8a0f0536)))) (q (q (q (w 0x37ec1dc869b0f4e 0x278c477801f0c2a 0xec21d8987068e 0x19ac4e4832b1226) (w 0x2862013c02d04fa 0x1c0c222802700aa 0x2ac05d82350b1a 0x2fc0ae8951078e)) (q (w 0xec21d86f3130e 0x16c4898ddd1392 0x1fc48940279436 0xd2013c02700b6) (w 0xeec50340358226 0x8d411e4041804e 0x2fc05585b5078a 0xf1c0f3803b130e))) (q (q (w 0xec4c38a1b03ce 0x1bca02ac027140e 0x34055405b8852 0x261c06f80e90db6) (w 0x13dc122407f8076 0x2ac2da800d032e 0xf141dc83c7136a 0x254450d803b130e)) (q (w 0x3602d8027140e 0x1eb411d80871431 0xe9c13e83c500fe 0x106c006832b0de6) (w 0xd1c02a891300b6 0x281c01d8987005a 0x281c2b38041004e 0x44c3400d804e)))))))) (q (q (q (q (q (q (q (w 0x286c00686590076 0xe440b38a1a801b 0xec4c3800d0726 0x2e840ac400d805a) (w 0x293c0148ae4804f 0xa62b58b03129e 0x9c0148145138d 0x762014c00d0006)) (q (w 0x281475b894702ba 0xa600680030052 0x2dda00fc393003d 0xb600680031d6e) (w 0x1a8c6d98043003d 0xee30a8393068e 0x274020c3c10155 0x2674073830b0246))) (q (q (w 0xa3c016800d064a 0x89c02040438052 0x1bfc1a4814f09d2 0x322a020c5cb017e) (w 0xc1417c836d01b2 0x16c42d08cc50592 0x1044d083210b6a 0x293c4e0821101ce)) (q (w 0x10c4e3898b00f2 0xec14780bf0ad6 0xc0a98029005a 0x27941da4029801a) (w 0x271c081811c8077 0xc52020c00d0006 0x15ac0148041064a 0x9e0168027005a)))) (q (q (q (w 0xa655d8b03142d 0xc0405c812b0e11 0xa455d811c805b 0x39c4a740298ae6) (w 0x271a020c00b158a 0x8c400680030622 0x2834210832e8087 0x13ac2e5814e80ab)) (q (w 0x1a8c00f899d00aa 0x2fc0a986ff0692 0x271c475804102b2 0xa4021894f0006) (w 0x2672021c00d004e 0x54c351830b003e 0x253c00189c711d6 0x1040ac80430246))) (q (q (w 0x7a020c00d0052 0x2b14020401f8d46 0x222c6f6880a8083 0x291c5d181cd08d6) (w 0x10e32d86150dc2 0x8cc021887d0115 0x374c0af86350482 0x1a8c32d86151b96)) (q (w 0x11ac26e82a68087 0x22045d18075166a 0x1b8442e8861148e 0x10a02ac65b0c2a) (w 0x1c6c6b680551966 0x1a8c37087190b9e 0xc28180bd1bbe 0x10c5b788de8087))))) (q (q (q (q (w 0x140c05e86a31ada 0x5744a440438006 0x270406e899705c2 0x15628180bd16de) (w 0x16346e983610a21 0x153440d87091bbe 0x20ec6e5805509d6 0x22ac4548a311592)) (q (w 0xc05e8043114e 0x1a8c30a86e10a06 0x1cfc07d82088087 0x56400580570d06) (w 0x10e00181530086 0x2c02b8e1303d1 0x153457f405582a6 0xfac40581b108d6))) (q (q (w 0x4ec19483d718c6 0x20ac5238a7f1746 0x11418c832709b2 0x7ac15882ed10ba) (w 0x1a8c32d86e11b96 0x17f42a6846a808b 0xfac1eb81ad1016 0x318c26e84d90b9e)) (q (w 0x2e8c09d8e49166a 0x29fc42b888107be 0x21744328861148e 0x18543708dd306ae) (w 0x66a02dc6a30cb6 0x2f3c40f882b0266 0x15346df844f083a 0x16c11982410b96)))) (q (q (q (w 0x1a8c09d861507be 0x252203ac6e10cb6 0x1b445b780750012 0xc842c6805b0476) (w 0x1bf405e8ddf0dc2 0x48c02a81590df6 0x189c02080430dfe 0x3400180270a06)) (q (w 0x17c45e740098052 0x234047841d0296 0x13741eb87c10662 0x18d459a86bf089e) (w 0x2b2443e88a902be 0x21ac523886d1462 0x8ec12082330012 0x114190858d00b6))) (q (q (w 0x1540ac80bd1bbe 0xc02186fb0dfa 0x10401386270a06 0xa432d86150dc2) (w 0x104087800d0d46 0xae416687068013 0x3c3447a40278e12 0x24f40018023001a)) (q (w 0x1061c280088053 0x11627a85551b39 0x1cfc00680031279 0x19f44a787070e62) (w 0xc6f2893c80ab 0xc6c02dc94f001a 0x1d402e893c80eb 0x253a02dcba100b6)))))) (q (q (q (q (q (w 0x2874384405d8e7e 0x323410e805d129e 0xdac387800900b6 0x19c4a7405d86d2) (w 0xdc02e884d04c6 0x176005836b06d2 0x1bfc02a82091299 0x8a439f805d0246)) (q (w 0x1bc202ac94f06d2 0x1cfc1b480551312 0x2de44a44055929e 0x9b460e83e480bb) (w 0x2de409440678572 0xb4473383e50ce2 0x2ccc788838300ce 0x3468d8739129e))) (q (q (w 0x251c014805b00aa 0x13a014c94f00b6 0x454055404f8242 0xec40bd830c80ab) (w 0x88a02dc1e30a52 0xc006406784a6 0xe601c87a680eb 0x18e031825303bd)) (q (w 0x2aa03cc0a9138d 0x1694055407f8b46 0x22e0d380aa810f 0xb1a046c40b0581) (w 0x106c212408f83c6 0x34502873103b2 0x7b417b409d8006 0x2e66c884070812)))) (q (q (q (w 0x2561c380950711 0x2ee0898101111d 0x223c27a85571e25 0x2ac0c280bb009e) (w 0x106c16780a9078e 0x82c10240d9878a 0x369a072c0a90836 0x2a405d804f02f6)) (q (w 0xf1420d82cf030a 0xfa07dc3c70156 0x39402d403f8496 0x69417481b90092) (w 0x2ec027888f0106 0x77a02dc1850152 0x16c063808301f6 0x2ec027888f05d2))) (q (q (w 0x106c16781850152 0x3961e380ab078a 0xeb4694807b0069 0x223c04180cf0536) (w 0x3940c280bb009e 0x16c06080c9018e 0x223c04182e9034a 0x61405480bb009e)) (q (w 0xf1c055841b059e 0xf4c1604035878a 0x244442d8a3514fa 0x18c4a7832b04fe) (w 0xd4141829b0106 0x2ec027888f0a06 0x2ac16780a9030a 0x16e20d83c5078e))))) (q (q (q (q (w 0x23463180cb1339 0x17f400685c50b9a 0x285c02d86030112 0x277c031894f007e) (w 0x223c041839f11d6 0x16340c280bb009e 0x2ac13f855103ca 0x19ac48880d9141a)) (q (w 0xf1c01a82830536 0x106c16780a90a06 0x2845a7403f878a 0x5f43ad83af033e) (w 0xa6c01f80a30132 0x223c04180350506 0x2a428180bb009e 0xf1420d82cf030a))) (q (q (w 0x285a01ac3c70156 0xb3c114823b05e2 0xf4c1a383aa807f 0x18c4a7803f0582) (w 0x20c14d82f902fa 0x125424f82f5111e 0xf1c05582cf030a 0x267201fc41b078a)) (q (w 0xf14160803f01fa 0xf201fc41b059e 0x13e25a807b0972 0x240c205805f024e) (w 0x20c00682a905d6 0x61479080b9111e 0x4f202dc0ab0006 0xbbc01e8a170452)))) (q (q (q (w 0x60c02f8d290972 0x20c144819f0092 0x23c18781ed111e 0x6147908003001a) (w 0x16c4ce83470156 0x106c1678035007e 0xcac1ce83c5078e 0x23c004403d929e)) (q (w 0xafc097817d0092 0xf140c28f21007a 0xb3c1e380ab006a 0x17c027403d8836) (w 0xb8c0f68049034e 0x5f4042808f0762 0xf745948127001a 0x13e0c28f2107a6))) (q (q (w 0x3340c184b51a51 0xafc0fb8247033e 0x614790807d00d6 0x23c16e83b280bf) (w 0xf402f80090142 0xfc02d899d009e 0xf1420d82cf006a 0x1c1a01ac3c70156)) (q (w 0xfe006803d8e62 0x9545d685a51661 0x2ac1e2803d0526 0xd603a8035078e) (w 0x3201ec5b10169 0xbcc006404f8e62 0x17e04e89be80b7 0x882035ce170011))))))) (q (q (q (q (q (q (w 0x97405640758732 0x260f0800880f7 0xc0a030c39300c1 0x3dc17340858aa6) (w 0x23633081bc8113 0xc2a010c54f0041 0x153404b408f8556 0xb6107802c812f)) (q (w 0x53a04cc65b0271 0x1b84096409d8dc2 0x28e37081368143 0xd7a054c3950161) (w 0x8ec00340ad8daa 0x2c639c800c800f 0x3205ac7350019 0x100400640b98816))) (q (q (w 0x3061fd800c8177 0x32063c4030019 0x1ca400640c9880a 0x336395800c8197) (w 0x32067c7270019 0x604055400d8e5e 0x3960ca80aa81b3 0x2aa07bc17d0155)) (q (w 0x16dc05540fb8306 0x4562d980aa821f 0x2aa083c1070155 0x40405540ff81fe) (w 0x3e607c80aa8203 0x2aa08ec5b50155 0x7f4055412183f2 0x4a60ce80aa824f)))) (q (q (q (w 0x2aa088c1110155 0x41405541138226 0x4ae0cc80aa820b 0x2aa041c0830155) (w 0x7bc055407d80fa 0x4be13980aa825b 0x2aa099c1a10155 0x67c05541378346)) (q (w 0x46e0c6811a8157 0x6d209cc18d0719 0x21c638413d8dd2 0x4fe3848f0f1d26) (w 0x50e0678dc30199 0x2c0738ab31389 0x56c01581d102b6 0x30e463389c48057))) (q (q (w 0x27042ae8ac3127a 0x23344c5807500a6 0x1a8c02b800b136e 0x372426a41458056) (w 0x53e0a2802b1722 0x126412d80e71389 0xdac1b4814f127a 0x5160058215028a)) (q (w 0x53e4c580750471 0x295a0aec1451d71 0x291c5ac8379027a 0x1e9c3d78a431056) (w 0x4fc4e3413d84fa 0x4c409e8299026a 0x262c03a814f04fa 0x5745bc89c10946))))) (q (q (q (q (w 0x233414782d70cbe 0x154c0058215136e 0x37e2015c0570056 0x514015893d1d72) (w 0xac00089728057 0x25cc00089c680af 0x4ba03ac6690056 0x2b4c2a980270796)) (q (w 0x1f3c41387090b1a 0xe84078886710ca 0x140c4e380bd1966 0x25cc03a893d0476) (w 0x2f46ef40278056 0x25cc01389c70a06 0x2f437940278056 0x25cc2818573138e))) (q (q (w 0x9e01388ff0056 0x9c4e2866300ad 0x2bcc02f4027938e 0xaec3c14057804e) (w 0x1c241608cc480eb 0x1b4c6168c770172 0x1f3c4d183c106ce 0x32cc35f8867052a)) (q (w 0x8ec05f865b119a 0x3a443f808d114e 0x17c4c5800911fe 0x31dc38340bd804e) (w 0x76c77985fe826b 0x377c38582110b1a 0x26dc46686b9026a 0x1a0433f867d10a2)))) (q (q (q (w 0x2fc32d8653017a 0xb8400488ff0c2a 0x4d6013805f10d6 0x5e42e485910af9) (w 0x54436986d9035e 0x3841b3874d083a 0x18e44338a370f9e 0x1642b3847d089a)) (q (w 0x2f4469884d700a2 0x39ac07481350d86 0x19f433f868111fe 0x9dc13d80bd0012) (w 0x194432982e108d2 0x9c02f89b7119a 0xa3c05f86150cb6 0x21fc3d4886b0476))) (q (q (w 0x262c05c89a280a3 0x31dc06583d30e5a 0x1f4c028869b0d46 0x17c08e8aee80a3) (w 0x39c63c4059804e 0x2f6013805f023a 0x2841b386d30e31 0x1b6c3518b3501be)) (q (w 0xb34079821118ee 0x233438580bd0e12 0x47411d80bf136e 0x29fc523802700be) (w 0x220443387cf10ba 0x196c02c8cb310c2 0x260048e6a80b3 0x114c0ba80250321)))))) (q (q (q (q (q (w 0x76c1b3834b05f2 0x84c47f80e901c2 0x1c2c0a48c710b1a 0x11340798211007a) (w 0x18e46ef867d0d02 0x2b244d18cb11b96 0x16402887930f8e 0x8ec30a865b119a)) (q (w 0x9c02f828f0012 0x2402b893c8013 0x9c2b3805e8013 0x40a012cc770de6) (w 0x55c005403d8ace 0x94013805f0ace 0x9c02f803d138a 0x20ec00e8a28804b))) (q (q (w 0x26c45788ab0fb6 0x244e2401d8d46 0x25cc013805f0206 0x9c02f8567004a) (w 0x3605c800c8013 0xa3418280fb0769 0x9e00489c6804b 0x120423d806f06a9)) (q (w 0x4dc14f83ae807b 0x265cb800880a3 0xdac17e80370235 0xefc0ac403786d2) (w 0x31c02440578246 0x47438440598192 0x26e06c888e80df 0xb9444780d90745)))) (q (q (q (w 0x1f603e80830096 0x3462050c03502b1 0x1c247878293010e 0x15418440bd8e0e) (w 0x15620d836b020e 0x31e12c824910e9 0x15600583c900a9 0x3ce02a81a91389)) (q (w 0x3ee02a8b971389 0x40e1e986ff1995 0x2c0c36f853701dd 0x40a077c73f019e) (w 0x19f433880ef1bde 0x3bfc05987071362 0x4a468c84370872 0x3ec043810f0256))) (q (q (w 0x31c10f894d0646 0xdac1b480ff1192 0x1544e2873f0016 0x1044e240b381e6) (w 0x37944e240c780aa 0x2cc005803700aa 0x77409c4037818e 0x1cfc6fc80368167)) (q (w 0xde50b8055138a 0x6da02ac1270091 0x63c096812702ca 0x25605d8094818f) (w 0x2ef40fa81f3182d 0x9bc3e787631336 0xf041b781231052 0x2f4501858301ea))))) (q (q (q (q (w 0x34646f88709005a 0xdc4c1830104aa 0x3bfc0a640bb8e0e 0x5a408280f90256) (w 0x10dc18382610186 0x355a061c12105b2 0x30c487860d0042 0x19d41b1803b1336)) (q (w 0x140c2c6810f1a32 0xbc0ee83cb0012 0x260c50580bb00ae 0x86383841b006e) (w 0x32842a086a300ed 0x157478c827d0286 0x253401b8983017e 0x9bc4cd81db0aa6))) (q (q (w 0x160c2bf83c10246 0x2f4501860d0b1a 0x37c427d8709005a 0x260c18082551a32) (w 0x2dbc4878707006e 0x9f4134402d8042 0x1ea41b1899b1e32 0x154c68c89a70cea)) (q (w 0x3c42c6812f021e 0x7745fa83cb0012 0x243c0168057005e 0xdc4c1802116de) (w 0x264a687070836 0x260c00483a101a5 0x32a004c94d006e 0x37e400440218182)))) (q (q (q (w 0xd44c140098e7e 0x2600489c5006e 0x592016c0f700a1 0x48421c84370192) (w 0x2450b402f8162 0xde0588da48013 0x24da01dc0b116ed 0x10aa028c0350052)) (q (w 0x31c4ce407792f6 0x3c3c33882908177 0x3c6431b40bd8e0e 0x9a061c0090c2a) (w 0x35ec4ce40c98142 0x32400480290016 0xedc5b280b681a7 0x3f476380b9001a))) (q (q (w 0x3604c869b165e 0x34c0e081bf0055 0x8dc006402b80be 0x2403c80a10016) (w 0x253c015802700ee 0x2e8401a8984801b 0x36488800d004e 0x271c01a800b1309)) (q (w 0xd40e589848057 0x344e3815300f2 0x341e4802a801b 0x14449e400d938e) (w 0xd600580c88057 0x32c0678b6f0499 0x23ea04cc70900a3 0x2f404c81891af6))))))))) (q (q (q (q (q (q (q (w 0xd402780770012 0x6241654099801a 0x1c2405e80508143 0x1dc04c80a1009e) (w 0xd60068035004e 0x3c3c38380b30e11 0x8c02d805e80a3 0x3601a800d004e)) (q (w 0x8e38382d50e11 0x2b14006c00d0055 0xac57980788057 0x2ce4048402b801a) (w 0x340278df8806b 0xae01d800d8056 0x3200ac01519c9 0x8402b405b81ae))) (q (q (w 0x253c00680b1017a 0x1a6c046405b80b6 0x22041df81230042 0x16c0588dcb10c2) (w 0x86006800902b2 0xdac07f81110299 0x3c3c3838291158e 0x53428f8ebe80b7)) (q (w 0x1441488a650de6 0x1dc0148ac700b6 0x2d478787090e0e 0xa5a02dc00d0042) (w 0x3694028405f82d6 0x240ea805b00be 0x2d404a802b00ee 0x162028c00d0042)))) (q (q (q (w 0x16621a8439024e 0x16e0588df90051 0x25414b816b1221 0xac010805100b6) (w 0x34202dc009001a 0x1bc437982070ace 0x84028805b1222 0x8600680b10056)) (q (w 0x162015c12d00a9 0x166011805184d6 0x1640588051129d 0x14600680b10042) (w 0x166010802f0019 0x8ac6cc80331139 0x3c3c3848087018e 0x16402dc3010e0e))) (q (q (w 0x5640048021001a 0xbc019891080b3 0x14402c8a050176 0x3400481590162) (w 0x38c003402f8042 0x290c413875f146e 0x1f143e687cb008e 0x3d432e8bbf1976)) (q (w 0x15fc0a140078b2a 0x33406089a2808f 0x95438481390afe 0x8405a8077007e) (w 0xfe0178159001a 0x244400682071db5 0xbc01f803b140a 0x1acc658402f801a))))) (q (q (q (q (w 0x1f2c5238a3705c2 0x8ec5df87ad0f8a 0x9f430a83470cc2 0x20ec0e98cb08077) (w 0x1f4c3eb8ac90ebe 0x155c01c403f8c2a 0x554026881709ea 0x9f401d803f00c2)) (q (w 0xe84330823b0c2a 0xdc0064039868e 0xbec658400d805e 0x219c0718f05000a) (w 0x3ac2a986611052 0x84005800c800b 0x8607283ae801b 0x12a017c27708a5))) (q (q (w 0xde21c8435024e 0x337201fc65b0011 0xf5c1e786fb0b9e 0xda026c80b101e) (w 0x724091854d014e 0x35b40a586d10dfe 0xfac026846b0b96 0x2e8c1ef813b038a)) (q (w 0xc644158a4714fe 0x137426c885d062e 0x1a8c30a8dd30502 0xc013868305da) (w 0x56411f80bf001a 0x253a01fc03f0012 0x4341b540018002 0xc575802680a3)))) (q (q (q (w 0x19a45638051001a 0x166073800880a3 0x3401f80510052 0x154404f8036807f) (w 0x1b4437f81c90246 0x11ac2e58d6d0296 0x4ec0e283eb009a 0x291c53f83df1746)) (q (w 0xc5c18c885d1056 0xa046e584dd09b2 0xbb435186150cb6 0x1ac0ac80bf0012) (w 0xfc0068003004e 0x310a01fc03f0396 0x1460ad800d0006 0xc013803f06b9))) (q (q (w 0x3ac0bf403f801a 0x28144888a0d0b2a 0xa46e4866915d6 0x9c1e581590082) (w 0x106006803f0006 0xfe01f83cb02b1 0xd7202fc11f1419 0x3400180270082)) (q (w 0x18605380d08083 0x10402cc0590019 0xfc56180288083 0xfe02c80410ace) (w 0xb1403886690069 0xaac01f826b0242 0x13740264041804e 0x71459a846b09b2)))))) (q (q (q (q (q (w 0x2e8c09d83df1c92 0x21845238a7f1102 0x1a8c6e9835710ba 0x1360048615001a) (w 0x3541e083af0245 0x2244223814102de 0xd45f08ac11536 0x9ac005815900ca)) (q (w 0xc01382ab007e 0x1043348071001a 0x2b04236800d0006 0xfc135866900ca) (w 0x1c40068003004e 0x7cc73840358ae6 0x253c4a3873f0086 0x9c01f8009006a))) (q (q (w 0x394a01ac00d0006 0x1f3c5188ac90826 0x10607888af114e 0x340018af5004d) (w 0x240548ae480b3 0x56400689df11d6 0x2b92032c03f0016 0x1c600686ff1ada)) (q (w 0x14b44d382330159 0x20ec22785050cb6 0x229c45580410f7a 0x2fc37f834900e2) (w 0x1a8c004865b0c2a 0x32542a989df11d6 0x3c4006803f0016 0xb140dd80548083)))) (q (q (q (w 0x48c07e8e81161e 0x564032899d0082 0x2444013803f0016 0x76c04b8ae48083) (w 0x16450289110082 0x5640068003006a 0x172020c03f0016 0x1cfc01181db012e)) (q (w 0x253c4a388f502b2 0x9c01f80410052 0x8e01a800d0006 0xd60808113111d) (w 0x4cc04180d902c1 0x9a020c08b0a52 0x9402040558006 0x2d9c6f8822a804b))) (q (q (w 0x16606281468083 0x1761fa84311dad 0x592032c03f0015 0x1a7c616402d805a) (w 0x222c1a5834d083a 0x220442e80bf14fe 0x1984006863710c2 0x38b46fb40718012)) (q (w 0x23ac00f899c80ef 0x140c011800d0012 0xfc005815900a2 0x1c240f98116803f) (w 0x20e39f83010246 0x144011839318d9 0xc013801f0106 0x2c0ac800d0a06))))) (q (q (q (q (w 0x10c47d4087807e 0x20c37f80510012 0xfc0018027003e 0x2672021c087001a) (w 0xfc00581590066 0x2402885030046 0x56402d80088067 0x9c39f803f0016)) (q (w 0xf8a02dc00d0006 0x333c6408cd519ae 0x16c019408399e2 0x140c011804302a6) (w 0x375c1e8404380a2 0x16e028800d0012 0x16c0b8806d02c5 0x1cfc48881210ae6))) (q (q (w 0x9c01f8043018e 0x6ca02dc00d0006 0x1e1445380930232 0x163c66a89a71052) (w 0x198411d80bf0dfa 0x1cfc47583730012 0x340018027018e 0x16c1d080f10aa6)) (q (w 0x8c01f800b02b2 0x1b602180510a06 0x1f3410b8b590ea1 0x99c4a083670f5a) (w 0x1b6457340878742 0x19fc66b807110ce 0x1b404386170df6 0x3a745878271024a)))) (q (q (q (w 0x23ac1b9823b0246 0x10c063873f13be 0x3c40068003004e 0x864228844f0742) (w 0x198401f800b02b2 0x16c2a985030046 0x20a036c00900a2 0x29fc5ac8827146e)) (q (w 0xd9c3e287cd0f96 0x864227806d0692 0x16c2a980f10742 0x31c39f88eb13be) (w 0x2fc00180270086 0xfc00581590476 0x8c0048661001a 0x23ea021c0510a06))) (q (q (w 0x2401181f3000e 0x2c0ac804300a2 0x9c00f873f007e 0x268c00685030006) (w 0xfc00581590086 0x244404789a2800f 0x10c0068003004e 0x1c01f800b02b2)) (q (w 0x1cfc06e8188803f 0x9c01f8007003e 0x105a003c00d0006 0x1f3c18e8a87177e) (w 0x2fc6ef80050d7e 0x379c04288a710fe 0x3204591801b0356 0x2144727843d0f0a))))))) (q (q (q (q (q (q (w 0x165407a83a1134e 0x113c02181db0476 0xfc00581590432 0x1c2a980230cc2) (w 0x9c39f800900a2 0x1600685030006 0x48c0028b0f0065 0x1e1400d81250782)) (q (w 0x1c2a983a1134e 0x9c021859501ea 0x56411d800d0006 0x140c011803f0016) (w 0x2442001c00900a2 0x3b2002ca0500d6 0x1e001803f014e 0x70c037401b80d6))) (q (q (w 0x281200dc0070036 0x2444035801f8006 0x159c012401b8036 0x8412f4025807e) (w 0x594025804903c6 0x562010c12d024e 0x244ce800b0072 0x9e00d801f007e)) (q (w 0x3641d680630299 0x10cc055824307f2 0xfc13582c3004a 0x19c04d83ae804b) (w 0x49c218804903c6 0xb0c01a8025025a 0xfc135807d006e 0x155c27a801c804b)))) (q (q (q (w 0x940918a6f141a 0x5644ce894f149a 0x2400f80270016 0x54c028803f001a) (w 0xa3412f401d8036 0x84045802d006a 0x27200fc0fd00fa 0x15e400f81230692)) (q (w 0x19fc1f086fd0b8e 0x34028867d095e 0xc502800b02b2 0x1634004803f003a) (w 0x960018c248043 0x220459a85f70145 0x8ec061885d10c2 0x84012894f0cc2))) (q (q (w 0x5644758051001a 0x86004803f0016 0x3f400f82c10485 0x2a8c7798076803f) (w 0x2430a866100a2 0x18e2013c00d0d46 0xa6469880e1005e 0x1ae43d387c510ba)) (q (w 0x14400680270146 0x8ec33080bf0006 0x2433f86810c2a 0x37c2268d9e804f) (w 0x1f1442e83670c72 0x154450684f502ee 0x48c37f8349004e 0x3254475867d003e))))) (q (q (q (q (w 0x8ec330800d00a2 0x6c0108025129e 0xc502800b02b2 0x2430a803f003a) (w 0x1342a880a2803b 0x21744308881166a 0x198411d801d0186 0x56405f8025129e)) (q (w 0x3400488eb0016 0x6e00d8051007e 0x1c00ec11d172d 0x1cfc02040078036) (w 0x273c00e89de8037 0x3402a8003000e 0x9440988074800f 0x14400385510b96))) (q (q (w 0x2b944a7401d801a 0x1540018005003a 0x16c45b34005801a 0x3402a803f04aa) (w 0x3140088878803f 0x3c06d8017003a 0xc0400f80191b32 0x14007c73f1be2)) (q (w 0x3402a806b007e 0x2444074803a800b 0x3c00383930012 0x15401f806b000a) (w 0x160328159001a 0xfc39f810b0035 0x144ce800d00aa 0x1540f989a2800b)))) (q (q (q (w 0xfc0058159014e 0x3e0018007001a 0xe4c0078e630075 0x8c4ca800b02b2) (w 0x14401f8009000a 0x152002c0070006 0xc4004c00d1bca 0x5644d18006801f)) (q (w 0x3d32008c03f0016 0x3c147801101fa 0x268a004c009000a 0x2c0c06e855d1cf6) (w 0x2c0ac8a05014e 0xc01f80050012 0xe0068055000e 0x199c00140058cc6))) (q (q (w 0x2622e8002800f 0xa005c4590005 0x192c001400d8c3e 0x463468002801f) (w 0xa00bc2570005 0x2e4400140198d0e 0x7663380028037 0xa00fc4230005)) (q (w 0x99400140218d5e 0x9603980028047 0xa013c07b0005 0x123c001402d9576) (w 0xc60408002805f 0xa019c0890005 0x1140014035815e 0x4400c8bac8007)))))) (q (q (q (q (q (w 0x2e005800e8023 0x2a006c00d1759 0x2e01a8007002e 0xa1c052802b0589) (w 0x9ac01a82ad1ce6 0xcc2234007800e 0x1fc0898101001a 0x11b40eb8003022a)) (q (w 0xf2001c009000a 0x159c00180250016 0x8a001c0050012 0xa2a005c2a3054a) (w 0x2c08480ab002a 0x2e219829d0026 0x2674029801d1419 0xc50289df11d6))) (q (q (w 0x3c1a006c911192a 0x13ac5a1858d1c36 0x2c50683d300ba 0x1bc40038001003a) (w 0x154c0ac8005001a 0x60018a051222 0x1e64d81251561 0x172c02984eb133a)) (q (w 0x73c093801d141a 0x154c64a80f10002 0x23ac4ef8911140a 0x60ac80bf0006) (w 0x124c24a811500b1 0x8401e803100d2 0x140048567004a 0x7c25b83548007)))) (q (q (q (w 0xcfc5c2888f004e 0xfd402b4009866e 0x2c2400484328017 0xc5028053133a) (w 0x24444758005030e 0x2600e8a0d13be 0x2c0048f4d00ad 0x277c4758053133a)) (q (w 0x140c38003140a 0x244464a801d141a 0x49c00340018002 0x13ac4ce8001039e) (w 0x172c50280f100a6 0x61c50680030aa2 0x277c4888c95003a 0x56405f800511d6))) (q (q (w 0x128a000c0051db6 0xe6c02940078036 0x277c4888061141a 0x6c14b802911d6) (w 0x61c0018edb000e 0xbfc0028001003a 0x3b6a000c02d000a 0x76c002801d00be)) (q (w 0xbc50280eb0b2a 0xd7401680011222 0xe24f80468003 0x60028aeb0001) (w 0xc008400580aa 0x1402787070e12 0xb4000802f00f2 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h51 h56 h58 h62 h64 h89 h92 h100 h122 h123 h124 h125
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,Z4133,Z800,Z800⟩,Z1586,(R Z2460 u64 64)⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,(R u51 Z935 51),(R u100 Z1868 100),(R u56 Z2765 56)⟩,⟨⟨Z473,Z3946,Z473,Z473⟩,(R u7 Z1149 7),Z2112,(R Z3129 u62 62)⟩,⟨⟨Z631,Z4027,Z631,Z631⟩,Z1366,(R u101 Z2307 101),Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),(R u30 Z1609 30),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,Z996,(R u101 (R Z1904 u69 69) 101),(R u56 Z2810 56)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1193,Z2161,(R Z3236 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4050,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1408,Z2361,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z884,(R u37 (R u1 Z1677 1) 37),Z2580⟩,⟨⟨(R u71 Z365 71),Z3903,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u101 Z1941 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z523,Z3986,Z523,Z523⟩,(R Z1231 u120 120),(R Z2217 u123 123),Z3306⟩,⟨⟨(R u71 Z742 71),Z4071,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1506 30),Z2381,Z3546⟩⟩,⟨⟨⟨Z179,Z3778,Z179,Z179⟩,Z908,(R u100 Z1754 100),(R u56 Z2660 56)⟩,⟨⟨Z443,Z3924,Z443,Z443⟩,Z1112,(R u100 Z2048 100),(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨Z569,Z4007,Z569,Z569⟩,Z1296,(R u124 Z2259 124),Z3337⟩,⟨⟨Z775,(R Z4100 u62 62),Z775,Z775⟩,Z1563,Z2427,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z4140,Z808,Z808⟩,Z1591,Z2481⟩,⟨⟨(R u7 Z304 7),Z3832,(R u7 Z304 7),(R u7 Z304 7)⟩,Z954,(R u37 Z1879 37),Z2786⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R u71 Z1165 71),Z2126,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z647 u69 69),Z4034,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2320 101),Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,(R u30 Z1620 30),Z2545⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u37 Z1910 37),(R u51 Z2817 51)⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,Z1199,(R Z2169 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z705,Z4055,Z705,Z705⟩,(R u30 Z1450 30),Z2368,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z892,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z369 71),Z3907,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1064,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z535,Z3991,Z535,Z535⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3318⟩,⟨⟨(R u71 Z749 71),Z4078,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1514 30),Z2386,Z3566⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3784,(R u100 Z183 100),(R u100 Z183 100)⟩,Z912,Z1765,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z452,Z3928,Z452,Z452⟩,Z1121,Z2064,(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨(R Z593 u92 92),Z4011,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u100 Z2264 100),Z3353⟩,⟨⟨Z779,Z4115,Z779,Z779⟩,Z1568,Z2434,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4147,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1597,Z2486⟩,⟨⟨(R u7 Z315 7),Z3839,(R u7 Z315 7),(R u7 Z315 7)⟩,Z971,(R u101 Z1890 101),Z2798⟩,⟨⟨Z483,(R Z3958 u62 62),Z483,Z483⟩,(R u71 Z1172 71),(R Z2140 u58 58),Z3225⟩,⟨⟨Z674,Z4039,Z674,Z674⟩,Z1395,Z2333,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,Z871,Z1642,Z2557⟩,⟨⟨(R u7 Z341 7),Z3895,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),Z1931,(R u56 Z2862 56)⟩,⟨⟨Z503,(R Z3978 u62 62),Z503,Z503⟩,Z1203,Z2191,(R u124 Z3291 124)⟩,⟨⟨(R u7 Z722 7),Z4059,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2372,Z3515⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,Z899,Z1732,(R u51 Z2615 51)⟩,⟨⟨(R u1 Z389 1),Z3913,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z545,Z3998,Z545,Z545⟩,(R u57 Z1250 57),Z2230,Z3323⟩,⟨⟨Z764,Z4086,Z764,Z764⟩,(R (R u30 Z1526 30) u62 62),Z2394,Z3572⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3791,(R u100 Z187 100),(R u100 Z187 100)⟩,Z917,(R u100 Z1848 100),(R u101 Z2729 101)⟩,⟨⟨Z456,Z3938,Z456,Z456⟩,(R Z1127 u94 94),(R u57 Z2076 57),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z597 u92 92),Z4018,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u124 Z2268 124),Z3384⟩,⟨⟨Z788,Z4119,Z788,Z788⟩,Z1574,Z2440,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z833,Z4157,Z833,Z833⟩,Z1605,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,Z992,(R u101 Z1896 101),(R Z2803 u120 120)⟩,⟨⟨Z487,Z3962,Z487,Z487⟩,(R u56 Z1186 56),Z2148,(R Z3232 u64 64)⟩,⟨⟨Z685,Z4043,Z685,Z685⟩,Z1400,(R Z2353 u62 62),Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,Z878,(R (R Z1658 u92 92) u94 94),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z361 71),Z3899,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1038,(R u101 Z1936 101),(R u56 Z2875 56)⟩,⟨⟨Z515,Z3982,Z515,Z515⟩,Z1219,Z2200,(R u124 Z3297 124)⟩,⟨⟨(R u71 Z733 71),Z4066,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1501 30),Z2376,Z3524⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,Z904,(R u100 Z1750 100),Z2647⟩,⟨⟨(R u65 Z424 65),Z3920,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1103,(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨Z552,Z4002,Z552,Z552⟩,Z1288,Z2253,Z3328⟩,⟨⟨Z770,Z4090,Z770,Z770⟩,Z1558,Z2411,Z3578⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3806,(R Z270 u5 5),(R Z270 u5 5)⟩,Z922,(R u100 Z1863 100),(R u101 Z2745 101)⟩,⟨⟨Z467,Z3942,Z467,Z467⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z603,Z4023,Z603,Z603⟩,Z1362,(R u37 Z2281 37),Z3390⟩,⟨⟨Z796,(R Z4129 u62 62),Z796,Z796⟩,Z1582,Z2453,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,Z4134,Z801,Z801⟩,Z1588,(R Z2461 u64 64)⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,Z938,(R u100 Z1869 100),(R u56 Z2766 56)⟩,⟨⟨Z476,Z3947,Z476,Z476⟩,Z1151,Z2117,Z3198⟩,⟨⟨Z635,Z4028,Z635,Z635⟩,Z1367,(R u101 Z2311 101),Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z853 65),Z1611,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,Z997,Z1905,(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,(R u56 Z1195 56),(R Z2164 u122 122),Z3246⟩,⟨⟨(R Z702 u94 94),Z4051,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1411,Z2362,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z885,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3904,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,Z1957,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z525,Z3988,Z525,Z525⟩,(R Z1232 u120 120),(R Z2219 u123 123),(R u124 Z3309 124)⟩,⟨⟨(R u71 Z745 71),Z4072,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1508 30),Z2382,Z3547⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3780,(R u100 Z180 100),(R u100 Z180 100)⟩,Z909,Z1756,(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z444,Z3925,Z444,Z444⟩,Z1114,(R u100 Z2050 100),(R u57 Z3011 57)⟩,⟨⟨Z570,Z4008,Z570,Z570⟩,(R u30 Z1300 30),(R u100 Z2260 100),Z3339⟩,⟨⟨Z776,Z4101,Z776,Z776⟩,Z1564,Z2430,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,Z4141,Z809,Z809⟩,Z1592,Z2482⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z966 u115 115),(R u37 Z1880 37),Z2788⟩,⟨⟨Z480,Z3952,Z480,Z480⟩,(R u71 Z1167 71),Z2132,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z651 u69 69),Z4035,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2325 u125 125),Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z866,Z1623,Z2548⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,(R Z1017 u92 92),(R u37 Z1911 37),Z2821⟩,⟨⟨Z497,Z3972,Z497,Z497⟩,(R u56 Z1200 56),Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1473,Z2369,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z894,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z370 71),Z3908,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z538,Z3992,Z538,Z538⟩,(R u57 Z1244 57),Z2223,Z3319⟩,⟨⟨(R u71 Z751 71),Z4082,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1517 30),Z2388,Z3568⟩⟩,⟨⟨⟨Z184,Z3786,Z184,Z184⟩,Z913,(R Z1787 u36 36),Z2700⟩,⟨⟨Z453,(R Z3935 u62 62),Z453,Z453⟩,(R Z1123 u94 94),(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z594,(R Z4015 u62 62),Z594,Z594⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u124 Z2265 124),Z3373⟩,⟨⟨Z782,Z4116,Z782,Z782⟩,Z1569,Z2435,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4151 u62 62),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1598,Z2488⟩,⟨⟨(R u7 Z316 7),Z3840,(R u7 Z316 7),(R u7 Z316 7)⟩,Z973,(R u101 Z1891 101),Z2799⟩,⟨⟨Z484,Z3959,Z484,Z484⟩,(R u71 Z1174 71),(R Z2141 u58 58),Z3226⟩,⟨⟨Z679,Z4040,Z679,Z679⟩,Z1396,Z2340,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,Z873,(R (R Z1653 u92 92) u94 94),Z2560⟩,⟨⟨(R u7 Z342 7),Z3896,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1021 u92 92),(R u101 Z1932 101),(R u56 Z2863 56)⟩,⟨⟨Z509,Z3979,Z509,Z509⟩,Z1209,Z2193,Z3293⟩,⟨⟨(R u7 Z723 7),(R Z4063 u62 62),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2373,Z3519⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,Z901,(R Z1734 u36 36),(R u51 Z2616 51)⟩,⟨⟨(R u65 Z415 65),Z3914,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 Z1081 30),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,(R u57 Z1251 57),Z2236,Z3324⟩,⟨⟨Z765,Z4087,Z765,Z765⟩,Z1553,Z2401,Z3574⟩⟩,⟨⟨⟨Z188,Z3792,Z188,Z188⟩,Z918,(R u100 Z1854 100),(R u101 Z2732 101)⟩,⟨⟨Z458,Z3939,Z458,Z458⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z598 u92 92),Z4019,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1341,(R u124 (R u100 Z2269 100) 124),Z3385⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,Z1577,Z2442,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),(R Z4167 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1606,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z993,(R u101 Z1898 101),Z2806⟩,⟨⟨Z488,Z3963,Z488,Z488⟩,Z1187,Z2150,(R Z3233 u64 64)⟩,⟨⟨Z689,Z4044,Z689,Z689⟩,Z1402,(R Z2354 u62 62),Z3477⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,Z879,Z1659,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3900,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1044 u5 5),(R u101 Z1937 101),(R u56 Z2878 56)⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,Z1220,Z2203,Z3300⟩,⟨⟨(R u71 Z736 71),Z4068,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1502 30),Z2377,Z3528⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3764,(R Z163 u36 36),(R Z163 u36 36)⟩,Z905,(R u100 Z1751 100),(R u56 (R u51 Z2648 51) 56)⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1105,(R u56 Z2027 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z553,Z4003,Z553,Z553⟩,(R u30 Z1289 30),(R u124 Z2255 124),Z3331⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,Z1559,Z2414,Z3579⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,(R u51 Z924 51),(R u100 Z1865 100),(R Z2748 u125 125)⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u57 Z3116 57)⟩,⟨⟨(R Z621 u5 5),Z4024,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1363,(R u37 Z2290 37),Z3422⟩,⟨⟨Z797,Z4130,Z797,Z797⟩,Z1583,(R Z2456 u64 64),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R Z4138 u62 62),Z802,Z802⟩,Z1589,Z2462⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,Z945,(R u100 Z1870 100),(R u56 Z2769 56)⟩,⟨⟨Z477,Z3949,Z477,Z477⟩,(R u71 Z1161 71),Z2122,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z637,(R Z4032 u62 62),Z637,Z637⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2313 101),Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z856 65),Z1614,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,Z999,(R u37 Z1906 37),(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z493,Z3969,Z493,Z493⟩,(R u56 Z1197 56),(R Z2166 u122 122),Z3247⟩,⟨⟨(R Z703 u94 94),Z4052,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1447,Z2365,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z887,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3905,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1058,Z1958,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z529,Z3989,Z529,Z529⟩,(R Z1233 u120 120),(R Z2220 u123 123),(R Z3314 u120 120)⟩,⟨⟨(R u71 Z746 71),Z4073,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1511 30),Z2383,Z3563⟩⟩,⟨⟨⟨Z181,Z3782,Z181,Z181⟩,Z910,Z1758,(R u124 Z2688 124)⟩,⟨⟨Z450,Z3926,Z450,Z450⟩,Z1115,(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨⟨Z571,Z4009,Z571,Z571⟩,(R u30 Z1305 30),(R u124 Z2261 124),Z3351⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,Z1565,Z2432,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R Z4145 u62 62),Z810,Z810⟩,Z1594,Z2483⟩,⟨⟨(R u7 Z312 7),Z3835,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z969 u115 115),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z481,Z3953,Z481,Z481⟩,(R u71 Z1169 71),Z2135,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z652,Z4036,Z652,Z652⟩,(R (R Z1392 u92 92) u123 123),Z2329,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,Z868,(R Z1631 u64 64),Z2551⟩,⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),(R u37 Z1912 37),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,(R u56 Z1201 56),Z2185,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4057,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1487,Z2370,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z895,Z1712,(R u51 Z2610 51)⟩,⟨⟨Z386,Z3909,Z386,Z386⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z540,Z3993,Z540,Z540⟩,(R u57 Z1245 57),Z2224,Z3321⟩,⟨⟨Z754,Z4084,Z754,Z754⟩,(R (R u30 Z1524 30) u62 62),Z2389,Z3569⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3787,(R u100 Z185 100),(R u100 Z185 100)⟩,Z914,(R Z1817 u115 115),(R u37 Z2712 37)⟩,⟨⟨Z454,(R Z3936 u62 62),Z454,Z454⟩,(R Z1124 u94 94),(R u57 Z2070 57),(R u124 Z3095 124)⟩,⟨⟨(R Z595 u92 92),Z4016,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u124 (R u100 Z2266 100) 124),Z3376⟩,⟨⟨Z785,Z4117,Z785,Z785⟩,Z1571,Z2437,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4152,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1603,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z975,(R u101 Z1892 101),(R Z2800 u120 120)⟩,⟨⟨Z485,Z3960,Z485,Z485⟩,(R u71 Z1175 71),(R Z2142 u58 58),Z3227⟩,⟨⟨Z680,Z4041,Z680,Z680⟩,Z1397,Z2342,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,Z875,(R (R Z1654 u92 92) u94 94),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3897,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1022 u92 92),(R u101 Z1933 101),(R u56 Z2866 56)⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,Z1210,Z2194,Z3294⟩,⟨⟨(R u7 Z725 7),Z4064,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2374,Z3521⟩⟩,⟨⟨⟨Z153,Z3761,Z153,Z153⟩,Z902,(R Z1735 u36 36),(R u51 Z2618 51)⟩,⟨⟨(R u65 Z418 65),Z3918,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1087 30),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,(R u57 Z1253 57),(R u100 Z2251 100),Z3325⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,Z1554,Z2406,Z3575⟩⟩,⟨⟨⟨Z247,Z3801,Z247,Z247⟩,Z919,(R u100 Z1859 100),(R u101 Z2736 101)⟩,⟨⟨Z459,Z3940,Z459,Z459⟩,Z1129,(R u121 Z2093 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,Z1349,Z2276,Z3386⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,Z1580,Z2444,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3691,Z35,Z35⟩,(R u65 Z843 65),(R u30 Z1607 30),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z322 71),Z3867,(R u71 Z322 71),(R u71 Z322 71)⟩,Z994,(R u101 Z1899 101),(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨Z489,Z3964,Z489,Z489⟩,(R u56 Z1189 56),Z2152,(R Z3234 u64 64)⟩,⟨⟨Z691,(R Z4048 u62 62),Z691,Z691⟩,Z1405,Z2358,Z3486⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,Z880,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3901,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),(R u101 Z1939 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z520,Z3984,Z520,Z520⟩,Z1222,Z2211,(R u124 Z3302 124)⟩,⟨⟨(R u71 Z739 71),Z4069,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1503 30),Z2378,Z3540⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,(R Z164 u36 36),(R Z164 u36 36)⟩,Z906,(R u100 Z1752 100),(R u51 Z2651 51)⟩,⟨⟨(R Z436 u89 89),Z3922,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1106,(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,Z1291,(R u124 (R u100 Z2257 100) 124),Z3333⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,Z1560,Z2418,Z3591⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,(R u51 Z926 51),(R u100 Z1866 100),Z2753⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,(R u7 Z1143 7),(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,Z1364,Z2299,Z3424⟩,⟨⟨Z798,Z4131,Z798,Z798⟩,Z1584,(R Z2458 u64 64),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z807,Z4139,Z807,Z807⟩,Z1590,Z2474⟩,⟨⟨(R Z295 u69 69),Z3831,(R Z295 u69 69),(R Z295 u69 69)⟩,Z948,(R u37 Z1873 37),Z2784⟩,⟨⟨Z478,Z3950,Z478,Z478⟩,(R u71 Z1163 71),Z2124,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z644,Z4033,Z644,Z644⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2317 101),Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z859 u89 89),(R u30 Z1617 30),Z2541⟩,⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1000,(R u37 Z1907 37),(R u56 Z2815 56)⟩,⟨⟨Z494,Z3970,Z494,Z494⟩,(R u56 Z1198 56),(R Z2167 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z704 u94 94),Z4054,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1449 30),Z2367,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z891,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3906,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,(R u57 Z1239 57),(R Z2221 u123 123),Z3317⟩,⟨⟨(R u71 Z748 71),(R Z4077 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1512 30),Z2385,Z3564⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3783,(R u100 Z182 100),(R u100 Z182 100)⟩,Z911,Z1763,(R u100 Z2689 100)⟩,⟨⟨Z451,Z3927,Z451,Z451⟩,Z1118,(R Z2061 u120 120),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨Z572,Z4010,Z572,Z572⟩,(R Z1312 u58 58),(R u124 (R u100 Z2263 100) 124),Z3352⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,Z1566,Z2433,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4146,Z811,Z811⟩,Z1595,Z2484⟩,⟨⟨(R u7 Z314 7),Z3837,(R u7 Z314 7),(R u7 Z314 7)⟩,Z970,(R u101 Z1889 101),Z2797⟩,⟨⟨Z482,Z3954,Z482,Z482⟩,(R u71 Z1171 71),(R Z2138 u58 58),Z3211⟩,⟨⟨(R u30 Z668 30),Z4037,(R u30 Z668 30),(R u30 Z668 30)⟩,(R (R Z1393 u89 89) u123 123),Z2330,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,Z869,Z1641,Z2553⟩,⟨⟨(R u7 Z340 7),Z3886,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,(R u37 Z1913 37),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z500,Z3974,Z500,Z500⟩,(R u56 Z1202 56),Z2188,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z714 7),Z4058,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1494 u89 89) u94 94),Z2371,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z897,Z1729,(R u51 Z2612 51)⟩,⟨⟨Z387,Z3910,Z387,Z387⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z541,(R Z3997 u62 62),Z541,Z541⟩,(R u57 Z1248 57),Z2227,Z3322⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,(R (R u30 Z1525 30) u62 62),Z2392,Z3570⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3789,(R u100 Z186 100),(R u100 Z186 100)⟩,Z916,(R u100 Z1847 100),Z2722⟩,⟨⟨Z455,Z3937,Z455,Z455⟩,(R Z1126 u94 94),(R u57 Z2074 57),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R Z596 u92 92),Z4017,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u100 Z2267 100),Z3382⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,Z1572,Z2439,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4156 u62 62),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1604,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,Z986,(R u101 Z1895 101),(R Z2802 u120 120)⟩,⟨⟨Z486,Z3961,Z486,Z486⟩,Z1182,(R Z2143 u58 58),Z3231⟩,⟨⟨Z682,Z4042,Z682,Z682⟩,Z1399,Z2344,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,Z877,(R (R Z1655 u92 92) u94 94),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z344 7),Z3898,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,(R u101 Z1934 101),(R u56 Z2869 56)⟩,⟨⟨Z514,Z3981,Z514,Z514⟩,Z1213,Z2197,(R u124 Z3296 124)⟩,⟨⟨Z728,Z4065,Z728,Z728⟩,(R (R Z1499 u89 89) u125 125),Z2375,Z3522⟩⟩,⟨⟨⟨Z155,Z3762,Z155,Z155⟩,Z903,(R u100 Z1749 100),(R u51 Z2619 51)⟩,⟨⟨(R u65 Z422 65),Z3919,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1099,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z549,Z4001,Z549,Z549⟩,(R u57 Z1254 57),(R u124 Z2252 124),Z3327⟩,⟨⟨Z769,Z4089,Z769,Z769⟩,Z1557,Z2408,Z3577⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3803,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u51 Z921 51),(R u100 Z1860 100),(R u101 Z2742 101)⟩,⟨⟨Z460,Z3941,Z460,Z460⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z602,Z4021,Z602,Z602⟩,Z1353,(R u37 Z2278 37),Z3388⟩,⟨⟨Z795,(R Z4128 u62 62),Z795,Z795⟩,Z1581,Z2446,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z847 65),(R u30 Z1608 30),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,Z995,(R u101 Z1901 101),(R u56 Z2808 56)⟩,⟨⟨Z490,Z3965,Z490,Z490⟩,(R u56 Z1191 56),Z2156,(R Z3235 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4049,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1406,Z2359,Z3488⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,Z882,(R u37 (R u1 Z1672 1) 37),Z2573⟩,⟨⟨(R u71 Z364 71),Z3902,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1047 u5 5),(R u101 Z1940 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,Z1225,Z2214,(R u124 Z3303 124)⟩,⟨⟨(R u71 Z740 71),Z4070,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1505 30),Z2379,Z3545⟩⟩,⟨⟨⟨Z178,Z3776,Z178,Z178⟩,Z907,(R u100 Z1753 100),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,Z1109,(R Z2033 u36 36),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z567,Z4006,Z567,Z567⟩,(R u30 Z1293 30),(R u100 Z2258 100),Z3335⟩,⟨⟨Z774,(R Z4099 u62 62),Z774,Z774⟩,Z1562,Z2421,Z3595⟩⟩,⟨⟨⟨Z288,Z3827,Z288,Z288⟩,(R u51 Z932 51),(R u100 Z1867 100),(R u56 Z2754 56)⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨Z629,Z4026,Z629,Z629⟩,Z1365,(R u101 Z2304 101),Z3425⟩,⟨⟨Z799,Z4132,Z799,Z799⟩,Z1585,(R Z2459 u64 64),Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
