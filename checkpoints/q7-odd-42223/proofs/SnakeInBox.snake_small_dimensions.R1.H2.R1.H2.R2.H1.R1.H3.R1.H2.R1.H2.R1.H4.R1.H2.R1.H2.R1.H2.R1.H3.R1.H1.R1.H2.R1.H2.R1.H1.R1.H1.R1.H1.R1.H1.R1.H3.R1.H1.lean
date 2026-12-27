import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 35738356244527) (lf 1153054011731837136) (lf 116559775957036)) (node (lf 819742003801809042) (lf 62128917192781) (lf 141304358756543) (lf 138553901154406)) (node (lf 56628540153895) (lf 68725718605853) (lf 3326251) (lf 56628540153895)) (node (lf 1466419) (lf 135255904018598) (lf 3441009) (lf 1466419))) (node (node (lf 24740957921293) (lf 140200551866551) (lf 2089207) (lf 131953610063926)) (node (lf 50031738724379) (lf 12544200348022960848916) (lf 3162371) (lf 50031738724379)) (node (lf 101166882300070) (lf 1826911) (lf 3375425) (lf 101166882300070)) (node (lf 1396149973036711958) (lf 68727060930667) (lf 3506557) (lf 1396149973036711958))) (node (node (lf 14026940553) (lf 1613893) (lf 8523849851) (lf 131954281152576)) (node (lf 14966579351) (lf 1540282755446358086) (lf 3195149) (lf 14966579351)) (node (lf 15906250925) (lf 53332689952801) (lf 3178833) (lf 15906250925)) (node (lf 101717107875993) (lf 139104396091621) (lf 125354526933016) (lf 101717107875993))) (node (node (lf 10537345173) (lf 181426532859980) (lf 16846119099) (lf 139652204838996)) (node (lf 1335331) (lf 14564368537) (lf 3490073) (lf 1335331)) (node (lf 62126769446959) (lf 13134568226422340206628) (lf 3408225) (lf 62126769446959)) (node (lf 11585104751532957909018) (lf 13503584176538450182190) (lf 138548935098396) (lf 11585104751532957909018)))) (node (node (node (lf 2483134469) (lf 35738356211743) (lf 1007667) (lf 126455380754476)) (node (lf 18143619751945) (lf 5839167571) (lf 9408965512754617893054) (lf 18143619751945)) (node (lf 10847144912193109418018) (lf 68725987057741) (lf 3178801) (lf 10847144912193109418018)) (node (lf 3959840803) (lf 62129454243881) (lf 3424627) (lf 3959840803))) (node (node (lf 385041) (lf 140200551833759) (lf 17114783975) (lf 1523770)) (node (lf 10478164982626875818004) (lf 121510330785941) (lf 3252619) (lf 10478164982626875818004)) (node (lf 32438747504683) (lf 53332690001951) (lf 3506497) (lf 32438747504683)) (node (lf 7010591510958326464662) (lf 68727060930661) (lf 3408255) (lf 7010591510958326464662))) (node (node (lf 10403111059) (lf 1459221259950268420) (lf 8523833451) (lf 1835104)) (node (lf 53330676293663) (lf 122610110881991) (lf 3211535) (lf 53330676293663)) (node (lf 3154468903) (lf 1585320401323032608) (lf 3424597) (lf 3154468903)) (node (lf 1581241) (lf 139104127590605) (lf 92369446043676) (lf 1581241))) (node (node (lf 954848893111279762) (lf 15705260236) (lf 208915598884956) (lf 131955757547606)) (node (lf 6644129827) (lf 6376104027) (lf 3326235) (lf 6644129827)) (node (lf 35737416605713) (lf 15839568068) (lf 3375461) (lf 35737416605713)) (node (lf 1532061) (lf 1144045712696983726) (lf 102265856147496) (lf 1532061)))) (node (node (node (lf 1122313) (lf 34638576148527) (lf 1666398938913718322) (lf 102266795671606)) (node (lf 1261025489527668744) (lf 14698586323) (lf 17249067201) (lf 1261025489527668744)) (node (lf 127005875314855) (lf 121510733455517) (lf 3506487) (lf 127005875314855)) (node (lf 1466531) (lf 7315742763) (lf 3449251) (lf 1466531))) (node (node (lf 1140957193) (lf 175926223028272) (lf 16577781943) (lf 138550948364346)) (node (lf 2080595991) (lf 119311307415701) (lf 3350935) (lf 2080595991)) (node (lf 10994736881380318601250) (lf 12913153249393756520478) (lf 3227973) (lf 10994736881380318601250)) (node (lf 9076653869361651826838) (lf 68727060930605) (lf 3539327) (lf 9076653869361651826838))) (node (node (lf 15944596496389) (lf 1630279) (lf 17114833147) (lf 2064508)) (node (lf 53328528777233) (lf 8191327264458147414166) (lf 3326223) (lf 53328528777233)) (node (lf 7449468967) (lf 6778806307) (lf 3490135) (lf 7449468967)) (node (lf 106115288604825) (lf 62129856929895) (lf 105563585773596) (lf 106115288604825))) (node (node (lf 47830836387863) (lf 6241755205) (lf 1153060609606910172) (lf 131956428636256)) (node (lf 55528357437477) (lf 14967087323) (lf 3227943) (lf 55528357437477)) (node (lf 62126769446953) (lf 15839568068) (lf 3359079) (lf 62126769446953)) (node (lf 1581213) (lf 62129722499121) (lf 123156577386536) (lf 1581213)))) (node (node (node (lf 1188963496839159812) (lf 69823216705567) (lf 2056403) (lf 117659958689846)) (node (lf 88520954912905) (lf 1744981) (lf 17248952545) (lf 88520954912905)) (node (lf 10920940892388331929636) (lf 8265136760400524181660) (lf 3440955) (lf 10920940892388331929636)) (node (lf 1515669) (lf 109412288176133265261609002) (lf 3391869) (lf 1515669))) (node (node (lf 5436088337) (lf 175926222913568) (lf 140753998905528) (lf 117660629778496)) (node (lf 6375596055) (lf 972894631594852500) (lf 3178761) (lf 6375596055)) (node (lf 59926672416781) (lf 1008928926708973726) (lf 3195211) (lf 59926672416781)) (node (lf 12416639129) (lf 68726792233005) (lf 100065759117336) (lf 12416639129))) (node (node (lf 10182728842672787832836) (lf 1884359) (lf 17114816747) (lf 125358553464916)) (node (lf 53330676293657) (lf 14564384981) (lf 3277079) (lf 53330676293657)) (node (lf 16040452263) (lf 59930162520133) (lf 3277151) (lf 16040452263)) (node (lf 1531963) (lf 69826572574767) (lf 123155772080156) (lf 1531963))) (node (node (lf 100615985504407) (lf 14027432133) (lf 1720444884832075838) (lf 131956697071716)) (node (lf 1368103) (lf 53332555817045) (lf 3522857) (lf 1368103)) (node (lf 97318390276241) (lf 108202919607636519910162470) (lf 3285391) (lf 97318390276241)) (node (lf 2072733) (lf 13577312605488242360368) (lf 138549740404776) (lf 2072733))))) (node (node (node (node (lf 1335443) (lf 35738356244511) (lf 1153054011597390000) (lf 117659287601196)) (node (lf 963857191877664914) (lf 62128917192721) (lf 9445881521099734106334) (lf 138554572243056)) (node (lf 56628540203047) (lf 53332555767885) (lf 3391789) (lf 56628540203047)) (node (lf 3959873587) (lf 135255433986214) (lf 3457393) (lf 3959873587))) (node (node (lf 24740957888517) (lf 140200551866543) (lf 2023655) (lf 138550679928886)) (node (lf 10404368998033204142098) (lf 1531274456545656852) (lf 3187075) (lf 10404368998033204142098)) (node (lf 101166412513416) (lf 53332690034775) (lf 3408193) (lf 101166412513416)) (node (lf 1396146124410372118) (lf 68726792478821) (lf 3539325) (lf 1396146124410372118))) (node (node (lf 1543675923) (lf 55531042086981) (lf 8389615723) (lf 138551351017536)) (node (lf 14966841503) (lf 1540282755446358038) (lf 3244301) (lf 14966841503)) (node (lf 3288719399) (lf 1585320401457348688) (lf 3211601) (lf 3288719399)) (node (lf 12416639145) (lf 132507057823949) (lf 131951596797976) (lf 12416639145))) (node (node (lf 117108525703317) (lf 1794253) (lf 2072701) (lf 123159664394326)) (node (lf 2617548835) (lf 15101272217) (lf 3522841) (lf 2617548835)) (node (lf 35737416605737) (lf 13134550210374361710628) (lf 3440993) (lf 35737416605737)) (node (lf 9224227823600260169882) (lf 140203907735783) (lf 139648446742556) (lf 9224227823600260169882)))) (node (node (node (lf 4630618117) (lf 69823350956087) (lf 811091) (lf 131952938975276)) (node (lf 1261025489527685140) (lf 6107603027) (lf 17249067261) (lf 1261025489527685140)) (node (lf 100616656707747) (lf 68725987057693) (lf 3359031) (lf 100616656707747)) (node (lf 3959840787) (lf 62129454227497) (lf 3506547) (lf 3959840787))) (node (node (lf 148437157003280) (lf 1581121) (lf 17114783959) (lf 117660227125306)) (node (lf 10478164982626875768844) (lf 117112149942421) (lf 3285391) (lf 10478164982626875768844)) (node (lf 32438613270563) (lf 69825498701855) (lf 3522881) (lf 32438613270563)) (node (lf 9076653869361651925158) (lf 62129722662989) (lf 3441023) (lf 9076653869361651925158))) (node (node (lf 1220629) (lf 125908377247941) (lf 8523833435) (lf 1867876)) (node (lf 18143888220177) (lf 122610110881943) (lf 3244303) (lf 18143888220177)) (node (lf 4228243499) (lf 8302034753247350751392) (lf 3490133) (lf 4228243499)) (node (lf 12416524441) (lf 130307497500845) (lf 94568469331996) (lf 12416524441))) (node (node (lf 1237015) (lf 5436448837) (lf 1711436586065690716) (lf 138552827412566)) (node (lf 11476983971) (lf 6376087579) (lf 3391773) (lf 11476983971)) (node (lf 62126769446957) (lf 1933541) (lf 3391845) (lf 62126769446957)) (node (lf 2072763) (lf 1974385) (lf 1376296) (lf 2072763)))) (node (node (node (lf 13745036271621) (lf 34638576148511) (lf 2056439) (lf 105565330604086)) (node (lf 101715094462613) (lf 14295916691) (lf 17249050865) (lf 101715094462613)) (node (lf 127005875298467) (lf 139103322218709) (lf 3522871) (lf 127005875298467)) (node (lf 1466515) (lf 7449960547) (lf 3187075) (lf 1466515))) (node (node (lf 5435957261) (lf 175926223028256) (lf 16577650871) (lf 139650460008506)) (node (lf 4228112411) (lf 121510330671253) (lf 3424517) (lf 4228112411)) (node (lf 1053937981860438178) (lf 12913288357932669026334) (lf 3227975) (lf 1053937981860438178)) (node (lf 9076653868811560468630) (lf 68726792429645) (lf 85772107743256) (lf 9076653868811560468630))) (node (node (lf 46731190542357) (lf 21878194247) (lf 16980599019) (lf 2080894)) (node (lf 53330676293661) (lf 9076798002144061571222) (lf 3195157) (lf 53330676293661)) (node (lf 7449600047) (lf 7181492323) (lf 3539287) (lf 7449600047)) (node (lf 12953526441) (lf 69826572574827) (lf 1277980) (lf 12953526441))) (node (node (lf 47832447000599) (lf 7315497029) (lf 2089087) (lf 138553498501216)) (node (lf 55528088969221) (lf 16846135515) (lf 3375401) (lf 55528088969221)) (node (lf 62126769446929) (lf 1892455) (lf 3457383) (lf 62126769446929)) (node (lf 2072769) (lf 13577312605488510992464) (lf 125355600674856) (lf 2072769)))) (node (node (node (lf 1188972292932182020) (lf 96114251522628260181950494) (lf 2056371) (lf 123157516910646)) (node (lf 1269787) (lf 1531274456545771588) (lf 17248952513) (lf 1269787)) (node (lf 10920940892388331929608) (lf 9298167940976811344028) (lf 3522875) (lf 10920940892388331929608)) (node (lf 12349489300) (lf 16040960235) (lf 3416479) (lf 12349489300))) (node (node (lf 5436219409) (lf 12953575601) (lf 16510550200) (lf 123158187999296)) (node (lf 6375858207) (lf 990909030104334484) (lf 3211529) (lf 6375858207)) (node (lf 11068532859376786292772) (lf 1144037465621479582) (lf 3244363) (lf 11068532859376786292772)) (node (lf 1515703) (lf 132507057873125) (lf 1245208) (lf 1515703))) (node (node (lf 10268876947) (lf 15436792007) (lf 17114816731) (lf 126458065109076)) (node (lf 53330676293649) (lf 15101272279) (lf 3375385) (lf 53330676293649)) (node (lf 16040583343) (lf 59930430971973) (lf 3318163) (lf 16040583343)) (node (lf 34638576115739) (lf 69826438324327) (lf 125354795368476) (lf 34638576115739))) (node (node (lf 118209782161559) (lf 14832738501) (lf 1720444884831944766) (lf 138553766936676)) (node (lf 30239321546787) (lf 68725987057755) (lf 3162411) (lf 30239321546787)) (node (lf 132503030833321) (lf 13208364209916567142438) (lf 3342703) (lf 132503030833321)) (node (lf 1135012671697289372) (lf 13577312604388730732592) (lf 100067101294636) (lf 1135012671697289372))))) (node (node (node (node (lf 1327250) (lf 69823350956091) (lf 1007715) (lf 123156845821996)) (node (lf 1253401) (lf 1513262256791060496) (lf 9445881521099734106302) (lf 139654083887216)) (node (lf 10846928735012546469922) (lf 68725987057749) (lf 3457325) (lf 10846928735012546469922)) (node (lf 3691405347) (lf 62129454243941) (lf 3482023) (lf 3691405347))) (node (node (lf 9887797112474236461060) (lf 140200551866527) (lf 2023639) (lf 139650191573046)) (node (lf 10404369013426501148690) (lf 119311307530389) (lf 3195139) (lf 10404369013426501148690)) (node (lf 828759099802173576) (lf 69825498701915) (lf 3440961) (lf 828759099802173576)) (node (lf 1396149973036613654) (lf 59930565189677) (lf 3359103) (lf 1396149973036613654))) (node (node (lf 1812127763) (lf 55531042021381) (lf 8389615707) (lf 1736788)) (node (lf 18144022470681) (lf 1540278906820018198) (lf 3326221) (lf 18144022470681)) (node (lf 4228259887) (lf 1585320401457348640) (lf 3375445) (lf 4228259887)) (node (lf 12416639129) (lf 132507057823917) (lf 138548666662936) (lf 12416639129))) (node (node (lf 14295441557) (lf 1925325) (lf 1711436586065690716) (lf 125358687682646)) (node (lf 2886000675) (lf 1008925627905638552) (lf 3162395) (lf 2886000675)) (node (lf 26941055115281) (lf 13134568224772871192612) (lf 3490145) (lf 26941055115281)) (node (lf 1581243) (lf 1080995317913796782) (lf 94569274638376) (lf 1581243)))) (node (node (node (lf 4630683653) (lf 69823350956079) (lf 811059) (lf 138550008840236)) (node (lf 1261021641035644936) (lf 5704933395) (lf 17249067249) (lf 1261021641035644936)) (node (lf 127004935774371) (lf 68725718556749) (lf 3408183) (lf 127004935774371)) (node (lf 1499315) (lf 7449976939) (lf 3539315) (lf 1499315))) (node (node (lf 11678236816) (lf 35738356162593) (lf 17114783927) (lf 123157785346106)) (node (lf 4228128799) (lf 121510599237829) (lf 3293443) (lf 4228128799)) (node (lf 58827831877675) (lf 69825364451415) (lf 3547567) (lf 58827831877675)) (node (lf 9076653869361651925142) (lf 62129722662957) (lf 3473791) (lf 9076653869361651925142))) (node (node (lf 15944596496403) (lf 14228750533) (lf 8523833403) (lf 1884262)) (node (lf 35736342732825) (lf 119311441649815) (lf 3260687) (lf 35736342732825)) (node (lf 7449468971) (lf 6913040483) (lf 3539285) (lf 7449468971)) (node (lf 1515689) (lf 9298240007368015970476) (lf 100066027552796) (lf 1515689))) (node (node (lf 30238247673875) (lf 6241787981) (lf 1711436586065690716) (lf 125359358771296)) (node (lf 55528088969251) (lf 6107586587) (lf 3522845) (lf 55528088969251)) (node (lf 62125695672337) (lf 15839568068) (lf 3424613) (lf 62125695672337)) (node (lf 12550774941) (lf 62129856946225) (lf 116559507521576) (lf 12550774941)))) (node (node (node (lf 22541666164741) (lf 69823216705591) (lf 2023635) (lf 1490998)) (node (lf 88520954929289) (lf 14698602707) (lf 17249050849) (lf 88520954929289)) (node (lf 1035923583082487970) (lf 123709890928797) (lf 3359035) (lf 1035923583082487970)) (node (lf 12550856883) (lf 7449960491) (lf 3219847) (lf 12550856883))) (node (node (lf 3288473609) (lf 1441187619047604256) (lf 17181884632) (lf 1572928)) (node (lf 6375596059) (lf 990910679573217476) (lf 3514795) (lf 6375596059)) (node (lf 1417261) (lf 12913288357382577635358) (lf 3342663) (lf 1417261)) (node (lf 12953526455) (lf 68726792429613) (lf 92369177608216) (lf 12953526455))) (node (node (lf 46730922074117) (lf 21878325319) (lf 16980599003) (lf 117661971955796)) (node (lf 35736342700049) (lf 9076770979996205891734) (lf 3211543) (lf 35736342700049)) (node (lf 16040468655) (lf 1876069) (lf 3359067) (lf 16040468655)) (node (lf 12953526425) (lf 69826572574823) (lf 116558702215196) (lf 12953526425))) (node (node (lf 10256777031044749778962) (lf 5167947789) (lf 69826438225983) (lf 139653010145376)) (node (lf 55528357404677) (lf 9224371956933029675162) (lf 3408169) (lf 55528357404677)) (node (lf 91882494582086001678942224) (lf 13208364209916567371846) (lf 3359083) (lf 91882494582086001678942224)) (node (lf 1417373) (lf 13577312605488510992432) (lf 126455112319016) (lf 1417373)))) (node (node (node (lf 92919001391241) (lf 106115691372719) (lf 1728691) (lf 125356540198966)) (node (lf 32437673631771) (lf 1531274456545771540) (lf 17248821441) (lf 32437673631771)) (node (lf 10920940892388331913224) (lf 9298167940976811278492) (lf 3277119) (lf 10920940892388331913224)) (node (lf 1499191) (lf 16040943787) (lf 3441021) (lf 1499191))) (node (node (lf 10805715081) (lf 141300197744817) (lf 17181638840) (lf 125357211287616)) (node (lf 10671579287) (lf 990910679573102740) (lf 3227913) (lf 10671579287)) (node (lf 11068532859376786292748) (lf 1843297) (lf 3260747) (lf 11068532859376786292748)) (node (lf 106115288719529) (lf 139104127639781) (lf 116558433779736) (lf 106115288719529))) (node (node (lf 10537312403) (lf 745549) (lf 17114816699) (lf 131955623329876)) (node (lf 106113677910169) (lf 14564384921) (lf 3408153) (lf 106113677910169)) (node (lf 35737416622125) (lf 59930162274341) (lf 3342687) (lf 35737416622125)) (node (lf 67624193450011) (lf 69826438324271) (lf 126454307012636) (lf 67624193450011))) (node (node (lf 118209782145171) (lf 15906480325) (lf 1720444884026638398) (lf 139653278580836)) (node (lf 30239724216359) (lf 53332555816989) (lf 3195179) (lf 30239724216359)) (node (lf 106114751733905) (lf 13208364209366475784230) (lf 3375473) (lf 106114751733905)) (node (lf 1564735) (lf 141303419363565) (lf 105564659515436) (lf 1564735))))) (node (node (node (node (lf 872488965) (lf 35738356211759) (lf 1007699) (lf 125355869110316)) (node (lf 18143619768341) (lf 1513271052884082704) (lf 9445881521099733975230) (lf 139654889193596)) (node (lf 10847144907794660253730) (lf 53332555767837) (lf 3522861) (lf 10847144907794660253730)) (node (lf 3691405331) (lf 57731273498665) (lf 3359091) (lf 3691405331))) (node (node (lf 9887797121270329483268) (lf 140200551833775) (lf 2023607) (lf 105565599039546)) (node (lf 1286173) (lf 121510330785989) (lf 3227907) (lf 1286173)) (node (lf 101166882300040) (lf 69825498701911) (lf 3473729) (lf 101166882300040)) (node (lf 105015642742935) (lf 68726792478765) (lf 3383707) (lf 105015642742935))) (node (node (lf 10134659219) (lf 1459212463857246212) (lf 8389615675) (lf 1753174)) (node (lf 35736342749209) (lf 122610110882003) (lf 3162383) (lf 35736342749209)) (node (lf 7449485359) (lf 1585320401457250336) (lf 3391829) (lf 7449485359)) (node (lf 12953526425) (lf 132507057627309) (lf 139648178307096) (lf 12953526425))) (node (node (lf 14295474325) (lf 1925339) (lf 208915598884972) (lf 126458199326806)) (node (lf 6644097059) (lf 1794139) (lf 3195163) (lf 6644097059)) (node (lf 62125695672361) (lf 13134568226422339960868) (lf 3514795) (lf 62125695672361)) (node (lf 1532077) (lf 1144046262788374702) (lf 100066832859176) (lf 1532077)))) (node (node (node (lf 78582687194285503361908741) (lf 69823350956063) (lf 679987) (lf 139649520484396)) (node (lf 1261025489527685128) (lf 14430150867) (lf 17249067233) (lf 1261025489527685128)) (node (lf 100617059377319) (lf 68725718556701) (lf 3424567) (lf 100617059377319)) (node (lf 1532083) (lf 7315742819) (lf 3252619) (lf 1532083))) (node (node (lf 1187857) (lf 1441187619047604256) (lf 16577781975) (lf 131953878499386)) (node (lf 6375612447) (lf 121510599237781) (lf 3326211) (lf 6375612447)) (node (lf 10994736874783114616866) (lf 69825364418591) (lf 3178821) (lf 10994736874783114616866)) (node (lf 9076626847213796245654) (lf 68727060930637) (lf 3506559) (lf 9076626847213796245654))) (node (node (lf 46730922074131) (lf 15302492357) (lf 8255135803) (lf 1966192)) (node (lf 53328528777241) (lf 9076798002144061571270) (lf 3293455) (lf 53328528777241)) (node (lf 4228243495) (lf 7181475939) (lf 3359063) (lf 4228243495)) (node (lf 1515673) (lf 1957999) (lf 102265050841116) (lf 1515673))) (node (node (lf 30238650343447) (lf 5436448781) (lf 208915598770268) (lf 126458870415456)) (node (lf 55528357404707) (lf 104576584825608357357961242) (lf 3309861) (lf 55528357404707)) (node (lf 35737416572945) (lf 1876164) (lf 3457381) (lf 35737416572945)) (node (lf 1581229) (lf 62129856716849) (lf 117659019165736) (lf 1581229)))) (node (node (node (lf 22541666230281) (lf 69823216705583) (lf 2023603) (lf 116560447045686)) (node (lf 119307280507017) (lf 14430134419) (lf 17249050817) (lf 119307280507017)) (node (lf 1384489) (lf 139103053717661) (lf 3391803) (lf 1384489)) (node (lf 12282388643) (lf 7181459499) (lf 3375485) (lf 12282388643))) (node (node (lf 5435957257) (lf 1441187619047604256) (lf 17181884600) (lf 116561118134336)) (node (lf 4228112407) (lf 990910679573217428) (lf 3547567) (lf 4228112407)) (node (lf 26941055131685) (lf 140202833862871) (lf 3162443) (lf 26941055131685)) (node (lf 12416639145) (lf 59930162339885) (lf 94568200896536) (lf 12416639145))) (node (node (lf 46731190509573) (lf 1753287) (lf 16980598971) (lf 123159530176596)) (node (lf 53328528744465) (lf 9076798002144061472918) (lf 3227927) (lf 53328528744465)) (node (lf 11745452199) (lf 59930430972003) (lf 3211615) (lf 11745452199)) (node (lf 12416524441) (lf 62129856897071) (lf 117658213859356) (lf 12416524441))) (node (node (lf 10256777044239291965458) (lf 7315496973) (lf 1720444884832075870) (lf 126459138850916)) (node (lf 10773096719422698307588) (lf 1810525) (lf 3424553) (lf 10773096719422698307588)) (node (lf 106114751783081) (lf 13208364209916567371814) (lf 3211631) (lf 106114751783081)) (node (lf 2072749) (lf 13577312605488510795824) (lf 131952670539816) (lf 2072749)))) (node (node (node (lf 10201727113) (lf 106115691372703) (lf 137455463973042) (lf 126456051843126)) (node (lf 32437539397651) (lf 1531270608053633044) (lf 9482770506746634698944) (lf 32437539397651)) (node (lf 828759099802173576) (lf 9298167940976408625308) (lf 3350935) (lf 828759099802173576)) (node (lf 1396149973036711974) (lf 1941613) (lf 3473789) (lf 1396149973036711974))) (node (node (lf 11879456905) (lf 9445602264933327044768) (lf 2056315) (lf 126456722931776)) (node (lf 12819095703) (lf 1761367) (lf 3178765) (lf 12819095703)) (node (lf 11068532859376786243596) (lf 53332690051153) (lf 3342667) (lf 11068532859376786243596)) (node (lf 12953526455) (lf 130307900350637) (lf 117657945423896) (lf 12953526455))) (node (node (lf 14295408787) (lf 876635) (lf 16846250171) (lf 138552693194836)) (node (lf 106113677861009) (lf 15101272277) (lf 3424537) (lf 106113677861009)) (node (lf 35737416622121) (lf 13134568226422340206660) (lf 3375457) (lf 35737416622121)) (node (lf 11585104751532957909034) (lf 13503521126143666995246) (lf 131951865233436) (lf 11585104751532957909034))) (node (node (lf 118209782210711) (lf 15906611405) (lf 141304358985919) (lf 131956831289446)) (node (lf 56628003282983) (lf 68725718605909) (lf 3309867) (lf 56628003282983)) (node (lf 8855301943827497320592) (lf 135255904018630) (lf 3408241) (lf 8855301943827497320592)) (node (lf 35738356244535) (lf 141303419347121) (lf 1409068) (lf 35738356244535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8e17e83230689 0x1a26161840f0341 0x40e08183d706ed 0x5d426385930a11) (w 0x12c425741758056 0xe7c1b544af8002 0x1a2e0f986508a13 0x984253858f0a75)) (q (w 0xf041b5468d8002 0x1a3e2cd85468783 0x15ba295c4b70a55 0x12a425346918b0a) (w 0x9c04f84c30002 0x1322253c0ab0152 0x401584a50b2a 0x130e0dd84368953))) (q (q (w 0x142a349c5910a49 0x1a5e29086958b4e 0x58c080822f033e 0x15c62d385708d33) (w 0x49a34dc1cd086d 0x7e42e9469d803a 0x1a86032819a8d3f 0x10e20dcc18d0372)) (q (w 0x166c2cc46a385c2 0x11a4353c5230d4b 0x148a355c2330d53 0x1a9c11946ad8b36) (w 0x1aae06c86aa8d5f 0x8ca25ac4b50a95 0xb7432346b181b2 0x49600e81248d67)))) (q (q (q (w 0xdaa35ac421086d 0xc2c1a243c5878a 0xac25884d08d6f 0x12e235cc53509a3) (w 0xac00d84c70b26 0x1af60e784368d77 0x165a35fc30f08d1 0x104423485870b4e)) (q (w 0x1b0e210869a8d83 0xb3a362c59b09b9 0x169c29046c7851e 0xa46148841e8d93) (w 0x143a365c1110705 0x1b362d5850f8b22 0x107a367c0cd0471 0x6340d6445788ae))) (q (q (w 0x1b4e03986468da3 0xd1236ac5a70b49 0x144a36bc30701a6 0x109421d4513896e) (w 0x66a36dc2dd0db3 0x1b7e15b86dd883a 0x8dc2d2c6c90b49 0x1b862d284788d93)) (q (w 0x11dc2bec6d50af9 0x1a942bf46e387ea 0x1b9e1cd837e8dcb 0x1582374c28f05a9) (w 0xd142ccc5990b36 0x1bb6170843a8dd7 0x159c2b246ef839e 0xd14378c5290acb))))) (q (q (q (q (w 0x1bd635382388de7 0xada37bc423086d 0x14841194315862a 0x1bee1df836a8df3) (w 0x66a37ec4230869 0x2fc04146ff882e 0x66a380c1ab035e 0x10da381c18d0376)) (q (w 0x14e2382c19b082e 0x98426487078b2a 0xf5c1e887098056 0x142c2d384da8e17) (w 0x11ea386c08b0a17 0x58c2ff470f842a 0x109416c84388e23 0x13ce34a84f28e27))) (q (q (w 0x1a6238ac6d50abd 0x73421e469983fe 0x6ec21384388e2f 0x1b8637082308e33) (w 0x1c6e32b848f0cc1 0x10f22b6c5910ad9 0xa24208471d892a 0x1ab635684ea8e3f)) (q (w 0x140a27ec59509f9 0x165427345038b36 0x15ae2cd856a89cf 0x14120bbc1770059) (w 0x13b2282c59f0b0a 0x8740d444ed896e 0x1c8e2b385a08e43 0x8740d8c4170361)))) (q (q (q (w 0x167a20bc10f0e42 0x141423347218b0a 0x109412d4505827e 0x101c234425b8846) (w 0x1c9e22384688e4b 0x1ca622083b508cd 0x1c72395c45d03c5 0x444091471d85c6)) (q (w 0x9f413d84708e5b 0x5ee0bd81268e5f 0x10ea275c59b09d5 0x43c0164731884e) (w 0x1cd618283488e67 0x11ec39bc6d50b2d 0x114c22a82688e73 0x115611081ac88a7))) (q (q (w 0x14fa39dc32708f5 0xa3c15b44b18962 0x10ac2434317862e 0x894016473d866e) (w 0x14e413042238446 0x1cfe2048468844b 0x15223a0c2150341 0x1d0e2ce85498b22)) (q (w 0x77a3a2c40908f5 0xa241614747889a 0xe341c9835e8e93 0x1d3622084668e97) (w 0x14de251853704c1 0x8c23a7c6950b2d 0x15e428e47518416 0x86e015821b099a)))))) (q (q (q (q (q (w 0x131c25185410509 0x74411f44a38056 0x153a28ec0df02fa 0x1bd4233454f8b4e) (w 0x126c21b475381b2 0x1b8620486e08eab 0x1d5e1c381010231 0x1d661b0840508cd)) (q (w 0x119c3adc6a70461 0x119a3aec44703fe 0x1ce622382150e72 0x1d7e0b583b10eb9) (w 0x137a3b0c101033d 0x22c11787638d26 0x984255853c8ecb 0x14f608581aa8957))) (q (q (w 0x47a3b3c3c906d5 0x5641f34095812a 0x1da616e843a87cf 0xb523b5c0d90115) (w 0x169c2c3476d80f6 0xa2414f871f0a8a 0x1b142a34545869a 0x161e06682328a8f)) (q (w 0x178a29dc53b04c1 0x1a4c27b46c583f2 0x1c7e24a86748d27 0x13da378c6f10691) (w 0x1a4c08e44f78b22 0x1dc622886528edf 0x1a623b9c1110355 0x143c3b046998306)))) (q (q (q (w 0x66421b47758a4a 0x1326264802a8eef 0x137a25bc4b709c5 0xea423344df8b22) (w 0x138639184e089c7 0xdba2b7c7210add 0x1cc0d047218562 0x1dee08587008ef3)) (q (w 0x119c3bec6e507f5 0x1e0616d84388eff 0x11b43c1c7430539 0x1bc03684a88f0b) (w 0x1e26203829c8f0f 0x8bc3c5c6970ef1 0xa723c6c1ff0306 0x107415c478f860a))) (q (q (w 0x1d0c23447918336 0x6ec36847438f1e 0x1de434b82328da3 0x14fe29f82608f27) (w 0x111c3cac30b08d1 0x1e66249843c8f2f 0x7a3cdc4230875 0x105a01ec03d0132)) (q (w 0xf8c1bf4099837a 0x163c25e41bd8852 0x12f62c78530882f 0x12862c984a10001) (w 0xc6a298c44108f5 0x19e218dc31f04c6 0xa6a18fc3b50762 0x1e762348679880e))))) (q (q (q (q (w 0x152e2a5872308dd 0x8a611382290059 0xb20bbc17d02ed 0x1cca0bec21f043a) (w 0x8760d681ab00f2 0x133210fc2890539 0x110423444cd8af2 0xb4420a82d68af3)) (q (w 0xcbc196870885a3 0xcbe3c1846885af 0x4bc13084b10a01 0x14e42ca8576825f) (w 0x1452258c26107be 0x14b428d45018b4e 0x129625280008a2b 0x98613087070aad))) (q (q (w 0x1cc0d1451b8662 0x1336266802a8a73 0x1c1e14480730585 0x1c8e1ea834d06ed) (w 0x1d02368c4270da1 0x70410e47338306 0x62568000843b 0xaa007c4b3001d)) (q (w 0x131c01544ad8996 0xae267802a8967 0xe62177c55505dd 0x162420843998aea) (w 0x132e2c68410898f 0xbba208c58b0821 0x169c1cc42ef8b4e 0x133e2c285728733)))) (q (q (q (w 0x15422aac5850b05 0x166c28b45518ace 0x3e2c8800e8a2f 0x141a263c591098d) (w 0x14b427c45078a5a 0x13962c984e489f3 0x12ca27dc59309f5 0x165426044b38b26)) (q (w 0x134e2ca84d28983 0x892252c5950949 0x163c29942258b2a 0x135e2c784d68a5b) (w 0x2278c58f09e1 0x156c01540018ab6 0x131628f84c48057 0x1b2a274c51f09d1))) (q (q (w 0xc9c298451f8862 0x17cc1d485f68a67 0x9fc13e82ba8ab7 0x654110872a8577) (w 0xb4c21782588acf 0xe8438442d385a2 0x3f40cf457382c2 0x124c21a45758306)) (q (w 0x9f412645838846 0x16161b7836b049b 0x162621184250ccd 0xfea2c5c1c90c81) (w 0x7cc31a458d82ce 0x14442a882c48b1f 0x164e2c786508b23 0x12a22cac0fb0f0d))))))) (q (q (q (q (q (q (w 0x8442ba44a98252 0x3f607e85948423 0x107a2bac1630461 0xf3c1c045958322) (w 0x169e14087088b37 0x160a365c1910009 0xa3414e458385b6 0x594010813e8e57)) (q (w 0xa5614a841e82cb 0x1d06192832b0e11 0x1e0e256852d04a9 0x16943c3c3d508f1) (w 0x1e7e22682050462 0xf9e1bf83e70705 0x1e1a3d0c1f70bfd 0x6ec21d47a3889a))) (q (q (w 0x1e9e226873a8f4b 0xa723d4c6c90f45 0xb3a3d5c053060e 0x136a03fc07f0676) (w 0x3342ec47ad8a9e 0x109c26147af81b2 0x1ec607883608987 0x1ece22682050e75)) (q (w 0x12b23dac4c30c29 0xdfa3dbc20d041e 0x1fc16a47b9879e 0x109c0df843680ff) (w 0x1eee1028586837f 0xbd22bec57d07e9 0x1b8a04dc09b0642 0x11ea17ac38907aa)))) (q (q (q (w 0xf5423b46e38432 0x42627881088f7b 0x1e8a3dfc49b037d 0x7e42e447c1840a) (w 0x131e26385aa8f87 0x11e23c0c4250f01 0x1f16226821707b2 0x1b8e226832b0dc5)) (q (w 0x2b605680af08f5 0xa2c17c832505dd 0xa2c174829c815f 0x31c05c808a85d3) (w 0x12942ab83308173 0xa74138829e8f8f 0xa8a14fc22504e3 0xd123e4c26d04d6))) (q (q (w 0x34c11942f985f2 0x34606883488f97 0x682076c0ed06c1 0x64c36542138426) (w 0x54079811c8f9b 0x18340fa85e08f9f 0x67c07e81a08fa3 0x1f4e0fa860081fb)) (q (w 0x67a076c35101d9 0xebc2324351842a 0x17400247d5861a 0x7823ecc5d90faf) (w 0x7d430240b18162 0x7d430547db8bb2 0x35411c47dd8bbe 0xf7423c416f82de))))) (q (q (q (q (w 0x1f7e10a847887bb 0x123f0c1830ec1 0x83411847e380fa 0x36411c47e582be) (w 0x84a3f4c1630fcf 0xd7a109c18300de 0x111c35f47eb869e 0x5440a381188fdb)) (q (w 0x1fc61b585c08fdf 0x1d4a1a7c34f0f61 0x152414d47f382c6 0x28405747f58b3a) (w 0x111c0b88752815f 0x5c437a84688ea7 0x1aaa3fbc44701b2 0x124435a46ab860a))) (q (q (w 0x1e9c36687788d6b 0xd123d3c2150306 0xc9c3c782c3010e 0x1fda3fcc3050512) (w 0xa0438547fb860a 0xfec1fa870b8506 0x27406280a887f7 0xa0c06b8734818b)) (q (w 0x1b3e0b886ce8e6b 0x14423d2c4270f49 0x59c3bf45118aa2 0x1fd423447fd8762) (w 0x14fa3fac28b05fe 0x7841c880a309d2 0xe460f0804503be 0x13a621282db0869)))) (q (q (q (w 0x1d4a3d8c3b50f61 0xc9c23b47538752 0x1a442cf84668fff 0x1ec63d883b50d23) (w 0x1d34400c6e507e9 0x173e0f885ce9007 0x1292402c6f508dd 0xd3a403c185030e)) (q (w 0x1ae4129434f874a 0xe961bb837501fe 0x1ae6129852d0a75 0x2cc01384c10991) (w 0x10d2013c0a90156 0x3ac09948098932 0x1de428887068267 0x4ce0ab81328a23))) (q (q (w 0x55e21282d90d8d 0x188a363c6a708cd 0x8e2405c611088e 0xc84169476f8ede) (w 0x1f340cd480d80d6 0x1b9e373836a901f 0x93a397c72f049d 0x1ffa408c2b704f6)) (q (w 0x73438248138afa 0x2056171843c8e0b 0x13a240bc0cf0115 0x122c2614819892a) (w 0xb0c3d6808a9037 0x207616f84388f5b 0x5c410587750ea1 0xa742a3808a903f)))))) (q (q (q (q (q (w 0xa642c24547819a 0x14e608085389043 0x1a8a411c2830691 0xeb41fa46a3839e) (w 0x209e0e78798904b 0x692414c40f01f9 0x5541f4482b8d2e 0xda413c84030802)) (q (w 0x9e614185a682ab 0xad21f4c44b08ed 0xb341c14401851e 0x112e0b582368807) (w 0x169e25984bf0049 0xb3c06080470101 0x44c0d942d585aa 0x1e420d9c1970862))) (q (q (w 0x82c357479180ca 0x194407482d8e9a 0x1c8e1c28722905f 0x166623285990685) (w 0xb4420e84810359 0x10ea3b6c07b0eda 0x11c381483185c6 0x1ade06786b6808f)) (q (w 0x20ce1198763011d 0x11a241ac6d50a61 0xc143a146eb8dd6 0xf4c38447438512) (w 0x1ac36843d987b2 0x1c603882c2906f 0x11ba161c2df0f49 0x70c21b477d8efa)))) (q (q (q (w 0x5c43704839884e 0x1b86105881f07aa 0x10f240fc4990879 0x126c21e483b85ba) (w 0x1084246869a907b 0x10842468436907f 0x1da60eb87689083 0x210e23387370f0d)) (q (w 0x15f63c383d50af9 0x211602780550949 0x13a2423c48f0869 0x19c18a4849891e) (w 0xb4e03582d2862b 0x692274c49909d1 0xcea425c4790d9a 0xb5406082b705e2))) (q (q (w 0xb6421281570dd2 0x1c541a240c1851e 0x201c264433b88f6 0x36418283448e2b) (w 0x213e16f8434909b 0xa5c04080bf090d 0xcdc16782d10832 0x2fe0e487548103)) (q (w 0x15ca167c5cf0c4d 0xb6436c42d1875e 0x1084247869a866f 0xc14392878e8833) (w 0x1d322b9c6a50d1e 0x108442745cf8ade 0xe9c2334627891e 0xb6415b47258886))))) (q (q (q (q (w 0x73436c484f851e 0x108c34d485185b2 0x215627884ac90a7 0xd1401d80bb0959) (w 0x1cb242bc1450692 0x14bc123472d8382 0x102423344a18942 0x216e205835e90b3)) (q (w 0x217622183a308cd 0xa5622d842b0529 0xf9a0d4c1b10351 0x6ba0d8c4230dce) (w 0x11e088818d008e 0x10ec38080970e59 0x100c088818d035e 0x4440c681af008e))) (q (q (w 0x11043ca40478876 0x1b9e18586ea8807 0xfe090803f0245 0x1cb60cb8113035d) (w 0x60c3b0874f08d1 0x20e05e808290bf 0x2f613c83ef0731 0x2a423580a105a1)) (q (w 0x1a9439442d182e6 0x11ae183833a8733 0x218631b849b0cb9 0xd0a431c04b0e85) (w 0x1a942b2846507e2 0x1662432c5a90b5e 0x21943ff83ef07da 0xd821f6c441064e)))) (q (q (q (w 0xd861d4834d070a 0x121f7c48b086d 0x219615b859980be 0xd82433c2150f45) (w 0x181a2e7c3a90b9e 0x182231ec63d02d6 0x180231fc63f02d6 0x1a12434c63702d6)) (q (w 0x1c0a435c6830916 0x7e42e6486d90c6 0x131e0c184c690df 0x18a43d982050d91) (w 0xc3c197487183d6 0x152c14e487380a6 0x200a2a5c053061e 0x111c31448758752))) (q (q (w 0x21e60f3862890ef 0x204e1c283d51025 0x1d32024c0490105 0x4440d740838762) (w 0x14f60cb853c90f7 0xd823bdc1970ef5 0x6aa348c3a90d22 0x5fa113c10f044e)) (q (w 0x159a090c121007e 0x1740cd417f8092 0x204415c45678326 0x21de43b84669023) (w 0x1e7634786a50f39 0xc62164c2c90905 0x99c1cd847103f2 0x120c0ad83e504ca)))))))) (q (q (q (q (q (q (q (w 0x1e120adc451090e 0x99e144830f00a6 0xc6616285510821 0x12121f2c1e910ed) (w 0x1b9a208c45d0442 0x7c09144718882 0xc3bd403f807e 0xe661cc85a88247)) (q (w 0x1e8a086c10d0701 0xac412645518e6e 0x1c5c382836f06d6 0xc9c19286b8849b) (w 0x2f61f880bc8563 0x217a1f8c4210ca5 0x205a35cc44703fe 0x7340cd470580e6))) (q (q (w 0x1dee0e7819a8e2f 0x132a2a3c30f0a8d 0x1c52265c7790a26 0x11a38ac017002a) (w 0x10b411340478386 0x2be22780ae844f 0x1fa3fac4450fe9 0xf54143407f8866)) (q (w 0x95413584b30a82 0xd0c01c84ad0a5a 0x54c3a480b7068a 0xa6c2d085650e76) (w 0xc9c160859d0a92 0x1b543ff854f0512 0xc1422084690b2e 0x116422d82688073)))) (q (q (q (w 0x11e218804684d7 0x55212dc25b1011 0x14c2a341558786 0xb4622382d08583) (w 0x207a1a1c3f10869 0x166a1e1c2e303ae 0xb54408454781f2 0x1d143b042d5851e)) (q (w 0x1cee24784c28b37 0x6823a2c5850cf5 0x109c418450b8a16 0xa2419747498376) (w 0xc9c19d47ff861e 0x148240bc30b01a6 0x1412418c6b1106a 0x1caa282c3b501e2))) (q (q (w 0x123c30d404f809e 0x123c307472b8c4a 0x193c1c5864a906b 0xefc1e5826890bf) (w 0xcc60398330877f 0x6aa084c1090f6d 0x10c408981b30126 0x6ce27987568127)) (q (w 0x13ce11886a70e51 0x95a3abc2db04ad 0xb7c1a14877866e 0x21fe06c882c90fb) (w 0x1d44440c6a70e99 0x34c18588049107 0x20ee0ea883a910b 0x1c223c6c0cd0f19))))) (q (q (q (q (w 0x10ac040488782d2 0xd460c183508103 0x1f2a444c1010349 0x82c418488b83fe) (w 0x223e0f28628911b 0x59c448c3b11005 0x119a449c3d50712 0x5c411848958762)) (q (w 0x22562238894912f 0x224244cc3af08dd 0x3da448c3d502d6 0x342000c00109de) (w 0x13c43db40d18506 0x13be24a843881ef 0xd1a44dc1c30e61 0x19aa136c34504da))) (q (q (w 0xad21a3c67305b6 0x5ac3f342b58e5e 0x1984245865e8e5f 0x122c2478672913b) (w 0x227c38f8686913f 0x127424886748e3f 0x1c0608987008ceb 0xdb222ac19508a9)) (q (w 0x9a21b6c24b0796 0xa5c20f489f8496 0x228644f836e852f 0x116420f48a388b6) (w 0xda644f8368914b 0x119a453c6a50af1 0x8a410e48019002 0x8a612b81bc843b)))) (q (q (q (w 0x37606f80dd0059 0xc5a001c0030e01 0x2c41c840df80ce 0x1f2c2d287b28163) (w 0x1a4c3f74317840a 0x17b21c8c4b10fca 0x205a2d2c5ef0072 0x1c0632f86938882)) (q (w 0x19421fec3fd06d5 0xb7432387ef8072 0x11c60698470902f 0x3241a248a9864e) (w 0x1cb6218872c9157 0x180a456c0d30dcd 0x34c23548af83ea 0x81435983270ba6))) (q (q (w 0x7e40f58629089a 0x19241708645102e 0xbe2235c6530c6a 0xc8c38442f9864a) (w 0x79c306426d84da 0x1b543d986468647 0x205e10287cb0a42 0x1ec2458c1710f3d)) (q (w 0x11ac3d248b3869a 0x22d62c2866488d7 0x82c10281e90c21 0x82c1028610916f) (w 0x1a5436a859a8c23 0xd8e12283628b37 0x11e222bc18f08ad 0x15d43e947b98f72)))))) (q (q (q (q (q (w 0x14ac2ba47d38a56 0x7e401c86229173 0x22ee16e86170c32 0x180c45cc8b90b45) (w 0x110418281f508d2 0x1fbc45ec6550cd6 0x1f4c2d848bf8416 0x22fc32f85330fa7)) (q (w 0x22ec10581f9117a 0x17ac235863505ba 0x13cc2c2866c9177 0x7e433987db02c6) (w 0x186c2f8863b0416 0xb84053846b1176 0x22ee0fb85fa8cdb 0x15e233cc67908f1))) (q (q (w 0xc9c32348bf8d5e 0x14a42b286d71183 0x1842461c6450f96 0x174c46188c583d6) (w 0x22fc32848c385ba 0x1952463c0d3060e 0x1862380c8c70e02 0x231e30b86230072)) (q (w 0x174c463820b0e01 0x19b423582dd1186 0x1c060f586288cdb 0x19b431a48c3889a) (w 0x231e34b83508cdb 0x7dc31686050aea 0x2326080820b03d6 0x19b6170866d0c91)))) (q (q (q (w 0xd8a01bc0370691 0x1a9c201436381e6 0x14c445385a89197 0x7e431188cd860a) (w 0x10ea45bc46b116e 0x234621288cf839e 0x11ac469c3270c32 0x185c2e6866d116e)) (q (w 0x162446748b788d6 0x235e0e7843891ab 0x11ea46cc1e90c51 0x1b3622683510d9a) (w 0x236e105810111b2 0x233a46ec66d11a1 0x237e34088cf8846 0x82c33688db119a))) (q (q (w 0x22f2466c1f9116e 0x82c466832711ba 0x1f4a45ec1f9116e 0x234432a47d38416) (w 0x22f432f87d30a66 0x22dc105866d03f2 0x1b2423e47d38ba6 0x11f6069817107aa)) (q (w 0x73c23e87990c41 0x11f43cd861e88fb 0x188a23ec8c5039e 0x11ac336847d08e2) (w 0xf4c13c834888e3 0x1b542b284790f8a 0x113411a85210a52 0x11ac469847084f3))))) (q (q (q (q (w 0x10f21e9c7d30cda 0x1b343804471839e 0x11ea23ec20b0202 0x8dc29086d51186) (w 0x1b2610580d302e2 0x11f436488cf0cfd 0x231c3e5447d904e 0x82c08081eb0c52)) (q (w 0x11f623e832711aa 0x82c2cd855f0dad 0xc9c468866a8abf 0xc1c45f88df0abe) (w 0x8ca2afc20b01a6 0x157c32f86c99196 0x34c1e9820b08fa 0x1d21e9c66d0fa6))) (q (q (w 0x1f0a23ec289051a 0x1b642d2455f87a6 0x157c2fc81cf0b4b 0xcea2afc3d30cda) (w 0x1b5e18380d31186 0x17ba3e1c5ed0416 0x73c3e183270db2 0x1f0c2d285f88f87)) (q (w 0xf4c2f3855f039e 0xf4e31a866d08d6 0x20ba2afc0d30d91 0xf4e1e985a5839e) (w 0x1134399880d08f5 0x1f0e0e7880e8d93 0x18b236ec0650db9 0x232433747d383ce)))) (q (q (q (w 0x1e6c337480d8f36 0x19b40e7880c904f 0x18ec2f8846b0c36 0x7a42ec480d87a6) (w 0xd442bc862d061e 0x148429186950d4a 0x19cc10586050aea 0xc3c35c87d28c5b)) (q (w 0x40431681350fb6 0x20340e788270ce6 0x11ac30d866d0cae 0xf4e1e9863b0be2) (w 0x18b60b883a91105 0x18621e9c5a507a5 0x18ee16e86d7064e 0x1b5405786e304f1))) (q (q (w 0xc1c06982350a42 0x2bc0b588ba815f 0x184431d87990c42 0x75c0f5886f0c52) (w 0xf4c23586130c2e 0x5440068678815f 0x136426984cd00b2 0x10e021807509aa)) (q (w 0x11e426c81510999 0x10c14e840708fa 0x8dc01d83488087 0xcac455405981b6) (w 0x67c02181a080eb 0xb7446086d68087 0xeb42be42798416 0x134e0eb86d888fb))))))) (q (q (q (q (q (q (w 0x19a4333816b0f51 0x7dc19386290c06 0x1e6c26986d703d6 0x1a7c06982790f32) (w 0x2bc10583d303ae 0x27413642798c6a 0x15943a381e1025a 0x16bc0b4815d0a2a)) (q (w 0x60c3d988710b62 0x18a430080d3089a 0x7e40f581f70baa 0x82c16e8655064e) (w 0x21a406987a882bb 0x7ac0fb85d50c52 0x19743cd865b03f2 0xf4c0eb815d0f32))) (q (q (w 0x2bc13c86370416 0x1e3c006829a815f 0x10c264840f100e 0x1a543a88059028e) (w 0x1b5423c85a30a56 0x152410584410b2e 0x16842b280750b3a 0x157c01c83050af2)) (q (w 0x1b6c30c400d8416 0x75c23586230072 0x10943b4404387a6 0x10c006865080b3) (w 0x18e2006c0af010a 0x3432180390db6 0x3605783d303ae 0x180439485850cb1)))) (q (q (q (w 0x1a9434985d503ea 0x16432a85330b52 0x82c057865f07a6 0x3431b846b0c2e) (w 0x10e1278400801b 0x1940e586ff0ddd 0x36324800d07a6 0x1d8202cc3b51059)) (q (w 0x3432940af8366 0x57619583d8801b 0x6ce18182810691 0x2420e5c2430545) (w 0xc3c45f4015802a 0x93e392888683af 0x57623c815d08f5 0xdda136c4e70991))) (q (q (w 0x342dd4279829e 0xdde29182308607 0xf721e9c2050e01 0x150411284b30892) (w 0x5760ae82870a86 0xf7611c86ad0151 0x3f2207c0070b4d 0x1f240ae40fd900e)) (q (w 0x148c36a868f0f12 0x5761a482f90a42 0x158417cc68f0f11 0x1d619580750676) (w 0x5cc14186f1046d 0x159401b8090846f 0xde292852909be 0x159406c807502b9))))) (q (q (q (q (w 0x3643e580370a52 0x1a7c1838053040a 0x1d618181eb0c52 0x19220aec0730ec9) (w 0x1104355407580ea 0x15e445c85b68607 0x157c2d985c503ea 0x1d400685c5060a)) (q (w 0x58c0f385b68677 0x7a42d980d30472 0x18a42bc85a30a56 0x16d4182833b040a) (w 0xcee03a800d0b8a 0x212a00ac0550029 0x16ea0a1c143028e 0x11cc115800d0606))) (q (q (w 0xc0e1058614828f 0x112623486a70fcd 0x11ae18288a70ac1 0x134e2ff820510f1) (w 0x1dac04780550035 0x1edc20b84d700ee 0x15243f3804f02c6 0x168c2ce852b096e)) (q (w 0x82c22084d308d2 0xc9c18280d9041e 0xec224401b909a 0x36423583490036) (w 0x6e0a383050882 0x14f401c87e30b7d 0x16e40e68427035a 0x18a40c7801b0676)))) (q (q (q (w 0x51c0fe82050416 0x1944239822b001a 0x6e239822b00ea 0xf7203ac1f50b99) (w 0x1de06c8053060e 0x2c60c180b10e65 0x11e20a3c5091105 0x1a5436a83510a8e)) (q (w 0xf762ba85210677 0x192220bc0d50991 0x3e41a8401b8036 0x11ae3d782328893) (w 0x292191c1eb0645 0x1dca146c2ed051a 0x7a42e442ed8862 0xe1443a44d38bd2))) (q (q (w 0x126421b44d587aa 0x16dc0fa85b289af 0x145624c84c289b3 0x130a2a3c2db0f35) (w 0x11a22b0c01b092a 0x1d5c28f457985fe 0x125441c451f9136 0x16be0fa86068afb)) (q (w 0xecc16b45e98bb6 0x184e0fa85fe85af 0x18e632585d30e52 0x209231dc2e30f35) (w 0x131c3d1464382d6 0x192c380834d089a 0x191c14486150ca2 0x195642d82a0898f)))))) (q (q (q (q (q (w 0x195e0d887570f35 0x200c0f383b10bfd 0xe241ea879f0c52 0x194432785eb02e2) (w 0x3dc082466d8c9a 0x19e635386be81ef 0x7a42e546938d9e 0x3340eb46ad83ce)) (q (w 0x1386270808a83af 0x220a35cc1f50bb9 0x7d42f246d78762 0x18a2371c5c90db7) (w 0x5c25140b18162 0xc3417f851a8947 0x11a4039806f07b6 0x166c352888908f2))) (q (q (w 0x148429186950daa 0x21c19743db8882 0x11a42cb86951112 0x2222043c2ff0516) (w 0xcc634a859b0662 0x22241be807304a5 0x16c42d68513099e 0x1c241c6838f08f2)) (q (w 0x165c3a68469061a 0x14d42ae80870662 0x8cc0b780c709a2 0x6c19e83db0fca) (w 0x21e080820b0882 0x16fa080c28507ed 0x1c0c02587ff0a8e 0x18a40f487490b66)))) (q (q (q (w 0x814220866d0036 0xb8c46742858376 0x6c14285b90663 0x176a142c20b0cda) (w 0xea43f8437d83d2 0x148c352874d073e 0x18ea1c6c1710462 0xdf4058438f838a)) (q (w 0xbfc1b5838f0c3a 0x1d34234839f0752 0x140435286bf0faa 0x8c429085230d2a) (w 0xe340b884410036 0x6a058c66d050a 0x19b405885b50662 0x2243e484a28163))) (q (q (w 0x224084811a8113 0x82c1c580ed0efe 0x152427c820f041a 0x8e40b7859d0ada) (w 0x110423385a30a56 0x6c2044c3a902e2 0x6ec32b41098eae 0x1104349847306fa)) (q (w 0xdcc04482050c52 0x19b4181801b067a 0x7d42ed40898162 0xea41b585e88237) (w 0x1a94041874d073e 0x1a4c0b882310a46 0x22605880890882 0x17aa058c1e70bc9))))) (q (q (q (q (w 0xbac25840898112 0x8440f084790a62 0x110434a85010daa 0xe4c1b2420d8306) (w 0x15ec12280f307be 0x134426480fd08f2 0x57c34a86d50ada 0x165c2ce80c701aa)) (q (w 0x1104233882d1106 0x22432740f38416 0x73c40f40898ca2 0x6ec26b40fd85c6) (w 0x16ea0afc4270036 0x22400d8499102a 0x8460e785ba841f 0x138435f420f841e))) (q (q (w 0x222142c0cd00a6 0x1852198c01b0a2a 0x1822043c64d010e 0xcc4043438d83ce) (w 0x5442584087841e 0x1c941dc81a5065a 0x220c039868908f2 0x1a542a786d50d4a)) (q (w 0x1484291861d0cca 0x11040b1857509e6 0xe3e0eb85d28663 0x31c3c187150631) (w 0x5c03982330fca 0x13244038318802f 0x8cc3f280c70f06 0xe421c9c07302de)))) (q (q (q (w 0x1b543838479065a 0xd741c985210a9e 0xa24220824506b2 0xcb607983a30766) (w 0x14b439982550b21 0x1fd40f6853b0c52 0x1cc1d983a3065a 0x191c2ff80f30512)) (q (w 0xc0c1c783310c2a 0x7b61b982990b0a 0x12bc00b80550119 0x6140c3852b096e) (w 0x95416283190aa6 0x1fd429d853f0a5a 0xecc1d1835706b6 0x191c079828900e6))) (q (q (w 0xc0c32581ed0c2a 0xa642c283730882 0x12641f584c309d2 0x22410780870036) (w 0x6940c28106802f 0x12b434a84f10ef2 0x1ca40a181690b2e 0x1cc105844109e6)) (q (w 0x143c2d587b8810f 0x5e00b85ea8113 0x1942046c26502a9 0x3ce2b08017802e) (w 0x5c2dd81cf0e39 0x42437e41078036 0x2bc0c187008213 0x177a057c16301e2))))))))) (q (q (q (q (q (q (q (q (w 0xbac3e3414383f2 0x1de40f080fb00da 0x84c1a8873308f6 0x7ac314844d0306) (w 0x140436a84f70f9e 0x1d4429085250d2a 0xcf407986150416 0x217c083801b002e)) (q (w 0x1b632781710c96 0x1d8432385830c99 0x130c30a81830f1a 0x58c11785210d2a) (w 0x7dc2e985ff019a 0x7ac314849503f2 0x1b40f58629040a 0x1b6083801b002e))) (q (q (w 0x193432786e10f69 0x125423983c10212 0x5e00d801700da 0x1b621381bb09dd) (w 0x16ea00bc0170bd5 0x220c30f40f385c6 0x5ac26a41078d02 0x426328864b0bfe)) (q (w 0x3cc3cd864f0c9a 0x18e2079c1e7039a 0x16a435286510fda 0x1e6c32641558f82) (w 0x6c2dd82e3030b 0x193c0aa8017039a 0x5c00d80f30c52 0x556105815c81e7)))) (q (q (q (w 0x220a084c1e70211 0x147c2ff861502d6 0x5760f383a90c9a 0x14c3118155068d) (w 0x5ac28f879b019a 0x7a430686810bc2 0x79c0e6833d02ba 0x3341be41098212)) (q (w 0x20c2d1852b0472 0x42433d86070c7a 0x1f42084c22b03ce 0x15543dd864309c6) (w 0x16a42d6852b0d4a 0xf543e083850b62 0x120aac629089a 0x174c211810d0ace))) (q (q (w 0x11e41e781cd0c9a 0x75c27185970daa 0x18a4102844d002e 0x60c0448778821b) (w 0x1e6c3118757068e 0x43434084230a3e 0x73400d833d02aa 0x18a4102844d002e)) (q (w 0x1e7c08d863c8113 0x43610281d70456 0x147c30e875f0b5d 0x75c2ed810d0cee) (w 0x18a410280890cf6 0x3cc00b801b0212 0x82c07b40898c9e 0x1b54391847901c6))))) (q (q (q (q (w 0x165c0b981610ae2 0x11043a685cf09aa 0x105a071c3d50752 0xf0c2dd40f3818e) (w 0x42600b801b01ef 0x5c00d84990d35 0x60c46c410d8112 0x174c32382890996)) (q (w 0x110418181d70c2a 0x434212834d0212 0x20b2086c08902be 0x21e1da8087018e) (w 0x177404381f50c11 0x162430f828910e6 0x126408b869b10a6 0x42422080170036))) (q (q (w 0x22400d810d0a2a 0x193a044c64b0ca2 0x118c30a820b098e 0x6c00b80890afa) (w 0x5c0e6878101ee 0x3de00d8089092a 0x1a540f587330c51 0x334029808b09b6)) (q (w 0x18540fc80730ba6 0x206432384951072 0x6c044801701ee 0x426429864c81ef) (w 0x22400b80f7092a 0xfa00bc8210036 0x1d3c399401b839a 0x22624a824c807f)))) (q (q (q (w 0x38a07bc4990499 0x4361ea887502e2 0x20a08dc52b112d 0x1c22041c16b0eb6) (w 0x22a05cc0b905d2 0xa820aac0cd00a6 0x1d5c12d415d8816 0x58621083ee82bf)) (q (w 0x24a0b9c42d08a9 0x65c0014093832e 0x61e219876c8007 0x1b32018c031081d) (w 0x35c01b41d7842a 0xe2188002806f 0x8da06bc42d0439 0xeac32a41ed81b6))) (q (q (w 0x142c0aa420f8486 0x6dc218887a8427 0x19ac03d85c4843b 0x8be24c881c80f7) (w 0x3211bc3891121 0x16ec239822b0e92 0x9561c388b28487 0x66a036c2df00d9)) (q (w 0x159c365425b8b32 0xa8603382658336 0x3437080fd0cb9 0x3f630b84730456) (w 0x3407e863b0cb5 0x11f207ec4730456 0x18a43008869089a 0x38c32f81eb03ee)))))) (q (q (q (q (q (w 0x197432c865b070a 0x17b41e185850f36 0x82c00682e301fa 0x90c239822b0c2e) (w 0x16ec41780170b76 0x66c20e8810801b 0x58c27940fd85c2 0x1a94284846e8487)) (q (w 0x84400642c58a46 0x84624c86fc801b 0x13bc20a84130569 0x4ba15ac4950626) (w 0x1862097c0e50292 0x19120a4c171028e 0x3e400d4017802e 0xc4e1da87f285d3))) (q (q (w 0x10a18cc3271061 0x55c03f826305e2 0x18a2021c2d9051e 0x174c0218649102e) (w 0x6ec0fa822f03ce 0x11cc213864f0bfe 0x4342208255002e 0x10e1b98259070e)) (q (w 0x1fe16c842505a9 0x5bc3f282d70a61 0x14842d5846710ba 0x143434a850f0d4a) (w 0x191c10580731112 0x964021807f0c2a 0x110400b808506e6 0x22043674043801a)))) (q (q (q (w 0xb7c108410d8752 0x846033870282df 0x81412183190fb5 0x8be00681e90c52) (w 0x174a12ac2d90f49 0x5bc327810d0422 0x22a411785d2821b 0x34323810d0c92)) (q (w 0x21e2086c01704aa 0x14841d983a3041a 0x192406c86b1105a 0x90c32785ff02de) (w 0x43430a820b0c5a 0x5c00680430c9a 0x19c445486688087 0x83606685c8821b))) (q (q (w 0x20c42e9820511b1 0xb0c3248327115a 0x9543238441001a 0x73440f422f802e) (w 0x38c16f85eb0c9e 0x198c105855e8487 0x440bd42638c32 0x16403988330c0a)) (q (w 0x98c454861b0416 0x4360e680cd021a 0x18642eb8059115d 0x186c02c87da82f7) (w 0x18440f485cc84c7 0xc6413142d58416 0x1ca20bdc2d502f6 0x1f6c0398629007e))))) (q (q (q (q (w 0x364331861b03d2 0x34086817b0f5e 0x38c12185eb007f 0x4360fa85c881c7) (w 0x156c2f2882d019a 0x17d42f3816f010e 0x33435c417b8bde 0xea4043882d0c12)) (q (w 0x1e6c33f86670c3e 0x5ec16f81cd103e 0x179c193888c810f 0x19ba0bdc5f10bde) (w 0x127c429861f10fe 0x11cc01f83eb0752 0x21c0bd822b001a 0x10c00b800d01c6))) (q (q (w 0x834416403f845e 0x21e2f3855b062a 0x57c04381cd0f35 0x1fc12c82d9051e) (w 0x157c3714087810a 0x179c06c820b00b2 0x21c3cd81cd0be2 0xfc16c807f04b2)) (q (w 0x340428043045e 0xfe328864b002e 0x10e36a86950d91 0xfa02cc0f90e45) (w 0x21e161807f8b0a 0x5c41d88237020d 0x1b840f385fa81c7 0x1be2071c0e3071a)))) (q (q (q (w 0x38c3274107819a 0x1d440b580b081c7 0x82c23c85b10a56 0x17dc2fa85e707aa) (w 0x20a058c44101c6 0x51c2fd40838606 0x20e0f381710106 0x3e414782d30349)) (q (w 0xf3c1bf838104ae 0x1b5429884790642 0x58c11885210d2a 0x20c310860b0416) (w 0xb7c21181e70882 0x179c0b586d68107 0x79c04185e50bee 0x1b4c44440838162))) (q (q (w 0x58c3a885210d2a 0x17fc30a864d0416 0x13a41e285eb0163 0x34043808302de) (w 0x2c2041c07f007e 0x193a058c4e9078a 0x162437440e39162 0x1ccc3bc806b0292)) (q (w 0x5c43a885210d2a 0x38c30f867f0306 0x81416f82590162 0x5c40a386148163) (w 0x15d43dd87dc81c7 0x38c310833b0a42 0x1104058842302de 0x1eec08640b1840a))))))) (q (q (q (q (q (q (w 0x16c40b5852b0bca 0x38e10287870f3e 0xc5434a81070b91 0x20242f784150ef2) (w 0x41e0c182df09d2 0x1d443dd816b0dc5 0x17d4211833b0a42 0x179c08385f701c6)) (q (w 0x21c10284410162 0xfc00680830c52 0x82c421408380fe 0x1d92043c4410c2a) (w 0x17741058073019a 0x21c30f863f0b12 0x1c340d240878456 0x177c1058073019a))) (q (q (w 0xe7c04386210cd2 0xcdc025806706d6 0x3e40cd843b0f36 0x3dc0e6818f03ce) (w 0xb7c44d80850036 0xc840eb8614810f 0xf400f80410696 0xacc0fd8141024e)) (q (w 0x203c033836b06de 0x21400d81cd01f2 0x21c31482df1136 0xfc006822b0106) (w 0xe242f5401f80fe 0x192420185d2807b 0x1ebc11c85230d4a 0x79c302804182c6)))) (q (q (q (w 0x22a432340838be2 0x10435640838106 0x7a416c80830b92 0x192446088308083) (w 0x199a043c2050107 0xc9c34a86190fc2 0x192435888310a42 0x21c31440b1840a)) (q (w 0x1fc00682d90082 0xc0c0414041803e 0xdfc1fe849e8107 0x20a043c4230dfa) (w 0x118445040838f4a 0x10940c7841f08be 0x2c2041c083051e 0x8ac12b817b010e))) (q (q (w 0xf74302408788e6 0x2c6102861b0be2 0x1ac4290833b0c29 0x1bf424f83c50162) (w 0x21c21280c104b2 0x20c31482050f4a 0x214239822b0082 0x1fc220803f001a)) (q (w 0x1c843814041803e 0x7a423540839136 0x21c07c882a810f 0x186c10580730036) (w 0x66a043c0850cc6 0xc2c16a40b18e42 0x1a94292846f0d62 0x4404884dd09be))))) (q (q (q (q (w 0xdac1cf83ff024e 0x73424f880f0096 0x11cc04380d9049a 0x46428822b0106) (w 0x14843dd82a10bb1 0x60c3bc8695039a 0x21e10286630c36 0x1a5430c84490035)) (q (w 0x1ac44188521064e 0x21441028085010e 0x10400886290106 0xfc006807f003e) (w 0xa2c19740118ca2 0xe9c29f401f85fe 0x20e430b403f8772 0x1fe1e980108083))) (q (q (w 0x7e430a878d0ba5 0x7dc388406d80da 0xc5c34f406d80da 0x17ac323806d0c92) (w 0x340f58629002e 0xc5c0a1406d8022 0x42041c6690ce2 0x115a043c06d1032)) (q (w 0x3062128017051e 0x148412a80430c29 0x37c32485d30f96 0x18a400b82d9051e) (w 0x1fc00880870182 0xb7c15a404380da 0x1852036c1cd0112 0x112c2ff40878f4e)))) (q (q (q (w 0x3642d8852b03ee 0x18a432386490f66 0x1b403f800d03d6 0x1fe0088043002e) (w 0x18a2044c5990e05 0x1b403f81eb0106 0x1fe0088043002e 0x18a432380870c91)) (q (w 0x1fc249883903d6 0x44021801700da 0x10c0e68337001a 0x1104271400d802e) (w 0x5e0b585f68023 0x10e31581e90bad 0x1b60c4812b0e8d 0x226203fc4450af1))) (q (q (w 0x9cc2554083861a 0x11a4237879d0886 0x1c22043c6a500fe 0x9c438440c18106) (w 0x123c39e401f803e 0xa1420382c081bf 0x1c13b802681c7 0x13b404880ab006a)) (q (w 0x11bc3c4854d096e 0x3de18780530d7e 0xd40038275004d 0x152404880ab0546) (w 0x168c2ce84b709da 0x1e187805301ee 0x1a3c35287890d7d 0x1c013c2390a46)))))) (q (q (q (q (q (w 0x1cf2003c30f00a6 0x183c3028603106a 0x1a9435f843f03ce 0x24600386ac806b) (w 0x1a3c2b9821f0069 0xd61878053001a 0x148c04881450471 0xd60fe86ad006a)) (q (w 0x24622e81e90bc5 0x68a07bc83f0bdd 0x20fc2ef40e781ce 0x76426981e90bc6) (w 0x93c1dc846e820f 0x7a42e9414180fe 0x178c06f85d88287 0x51e0ec81e90086))) (q (q (w 0x82438382610665 0xa342a54149801a 0x2cc09c84c909ce 0x168c27680a90156) (w 0x2ce0a2830f00a6 0x2cc0a080b701c5 0x5a40a1830f03b2 0x14c0138035028a)) (q (w 0x402013c143061e 0x4ca014c02902a6 0x3640a34035873a 0x2ce00680cd0122) (w 0x211440380e70d81 0x3cc22282ff00aa 0x152438381490172 0x167434a854f096e)))) (q (q (q (w 0x36406a85970b46 0x1560398289040e 0x9c00680cd020d 0x97412f8054816f) (w 0x1c1c26685590666 0x31c00685970a9e 0x15610380d901aa 0x15403f87250181)) (q (w 0x7f410380b3016e 0x2ce01380d5018e 0x4f409d80090049 0x2e60488146816f) (w 0x14f400240c183fa 0x13042a1802881cf 0xfdc004826f004a 0x141c2aa813d0276))) (q (q (w 0x54c1d885a30b3e 0x15fc01440098296 0x13142a080b70a06 0x20c0a5853f0a6e) (w 0x86c004807f0e4a 0x3405981070762 0x35406380cd03b2 0x26013822d01b2)) (q (w 0x68c05b80fb0261 0x119c2378409061a 0x144c283803f0e4a 0x12fc19987070aa6) (w 0x12cc268855909fe 0x1fc03984cd0056 0x3410380b900aa 0x31c06681d903fa))))) (q (q (q (q (w 0x9c11680d901aa 0x9d414d40098012 0xd40f14025861a 0x123c0d58049090a) (w 0x173421681bb0da2 0xafc0f485e30f5e 0x4d400480910182 0x63c0fe800d010a)) (q (w 0x1ab401380d9019a 0x10d2004c027019a 0x7a013c41f058e 0x111c096812b108a) (w 0x4f401280b6803f 0x35407984c1003e 0x16742a485a30a0e 0x119c37a844708ce))) (q (q (w 0x9624787b4803f 0x5ac2fd800700e9 0x14ac24682390c42 0x11a419085a3090e) (w 0x186c06c83050dd6 0x9400683f1088e 0x1e0fe820103fe 0x1b4424382cb0e31)) (q (w 0x6ec1f880e68053 0x1f400685eb0057 0x159c01540358da2 0x21b42f8402b8376) (w 0xae006802b0bde 0x118c115803503f6 0xd63148025088e 0x1a2024c0e30bbd)))) (q (q (q (w 0x21403e870303ea 0x175a02ac6d10532 0x38c38185d910c6 0xd402a802b088e) (w 0x1ac3148025088e 0x1aa43f4402b8da2 0x111c338860b060a 0xd43fd8648806b)) (q (w 0x1fec34987da80ab 0x15409a81f50092 0x1ac2238029091a 0x1d600683f10da2) (w 0x198c1d88289003d 0xd43fd81710c0a 0x1fec2ec401f888e 0x123400f81f50092))) (q (q (w 0xac03a84c301c6 0x9400386d100d6 0x7fc101820103fa 0x194a003c0090c52) (w 0x1e003801f801a 0x2431481ff0c29 0x1daa015c73b004b 0x12c3ec857309ba)) (q (w 0x1ac01580e30336 0x104c0db853d035a 0x1c20d81fd004a 0x1f642085f680eb) (w 0x210401a81f50091 0x1b440dd806b00fa 0x94004862903fa 0x152012c02b00ea)))))))) (q (q (q (q (q (q (q (w 0x1fec34985d903ea 0xac01283eb0bd6 0x18a4003843f00ea 0xb6c04040078012) (w 0x1e003801e8013 0x1ab40b583b11009 0x70c0d6806b01c6 0x18c2012c195085a)) (q (w 0x18aa015c45108ba 0x9a01ac66b03d6 0x10ac2468487031e 0x1c01580350c52) (w 0x7ac317402783fa 0x9e00380270d06 0x37a01ac3070151 0xae003802b03fa))) (q (q (w 0x1c01581eb0cd5 0xbac13680a48057 0x1dac01b8345008a 0xc1c03b84df0aca) (w 0x1784292852900a6 0xc8c0f4872f02d6 0x19cc103820901b2 0x7ac01580070c46)) (q (w 0x20dc0454037804e 0x1784292805309be 0x36419181e90e5e 0x7ac00381fd0ce6) (w 0x18a401380370056 0xae24684c2804f 0xa201bc0070ca1 0x1dc430a842b0916)))) (q (q (q (w 0x3c408c4045801a 0x7fc02240498716 0x11601b802703fa 0xdc022881b0c31) (w 0x1852013c02703fe 0x7fc380404580e6 0x14c3d640558b9a 0x7e41908055019a)) (q (w 0x1dc414481fd090e 0x122c2108045001a 0x9e01380371036 0x1a1a01bc1eb0d0d) (w 0x9c00680070d8a 0x1c0138036808b 0x137c0aa4037801a 0x1cbc368852500d6))) (q (q (w 0x7dc0ff860f0c4a 0x124c43580370c66 0x9c34381fd0e3e 0xde022800d000e) (w 0x18cc0ff84c30c49 0x1c013868703d6 0xcd2003c037001a 0x6842ac884d00de)) (q (w 0x14a434a80870aca 0x102422285210a46 0x36418286ab0466 0x1e2a013c007001a) (w 0x36435582330812 0x211414f4037800e 0xe5c07483330aae 0x168a022c2eb016a))))) (q (q (q (q (w 0x1abc23340558236 0xec4363857480df 0x17c40af800880eb 0x1de246883f01ee) (w 0x1f6c338875f0c35 0x180c3af866880fb 0x1dc03e88490c32 0x7d431484470d56)) (q (w 0x1de003808503d2 0x1de203fc83f0bd5 0x148c34a86a510b2 0x5ac1d882310a42) (w 0x77c02281e08103 0x132c28685170d1e 0x1cc0c181a10a22 0xfc434d40458512))) (q (q (w 0x123c043c00d0107 0x24402285e68123 0x18a422386ab00fa 0x3403b807f03d2) (w 0x1a9c1f24077800e 0x19c40b583b10462 0x1aac015873b0fb6 0x1dc0f48629088e)) (q (w 0x9c2ec4077800e 0x1f62e685d71092 0x111c022407f80ee 0x172c0f380458c52) (w 0x173403f80370102 0x20fc2ef8007001a 0x6aa03fc0770b92 0x88401240818442)))) (q (q (q (w 0xc1435584470c52 0x1fc39d85d90f5e 0x1dc2e4883f0bbe 0x243234025800e) (w 0x1de247808502be 0x10c22384e31169 0x5c411885230d4a 0xa6403b88490cd2)) (q (w 0x6f2021c025000e 0x123437e83e30592 0x111c355864880ef 0x1fe00381e90c52) (w 0x188430d87fb11b1 0x1f4021807e8123 0x1160f480448087 0x185419e8007001a))) (q (q (w 0xb9437e407d8086 0x29601b864880ff 0x121c111802f050d 0xd2429b83210a82) (w 0x15942378273109a 0x148c29486a50f3a 0x10fc22184451016 0x36418286ab0466)) (q (w 0xfac24680a50c36 0xbe00683f1000e 0x3400380370089 0x9403e802f0122) (w 0xa2017c5d30086 0x19c2014c45d0442 0x111c35587db00ea 0x1cec01581e90c52)))))) (q (q (q (q (q (w 0xec43564043800e 0x111c0b88629100a 0xac18286ab0bbe 0x10c39d85d90f5e) (w 0x19440038025005e 0x9e01b8026804b 0xae0c681b70335 0x8ca012c69f0049)) (q (w 0xe7c3c2402f8cf2 0xbc17c8522806f 0x14c017c30f0466 0x19440038025019a) (w 0x60c03982128087 0x191c30a8045800e 0x1c0203ac1eb0c52 0x1d40124045808a))) (q (q (w 0x10e39d80431092 0x192430a80270ca1 0x17fa03ac043004f 0x185432585eb015e) (w 0x1d41e081f70c9a 0x9a03ac83f000e 0x8ca03ec0430916 0x1f434d40918de6)) (q (w 0x242052c00d07e2 0x56c1908649060e 0x1c14c807d004e 0x341f88025019a) (w 0x19ca013c0750086 0x11630d8663008a 0x19ac38287630465 0x192203ac0cd0c46)))) (q (q (q (w 0x1aac328407d8086 0x1c03b843f08a2 0x1f4013800d07e2 0x5441486148123) (w 0x1a5434784df0f56 0x8cc29085230a4a 0x1c32785eb03da 0x29400ac307019a)) (q (w 0x1f6012807d0122 0xa64042848d00fd 0x1fe021807d004e 0x1d424588530029) (w 0x1c03f802f008a 0x9c0128053019a 0x201200ac04300fa 0x122c32840278752))) (q (q (w 0xbc00a84c30087 0x1c01280cd00a6 0x56353846e800f 0x1e00680070ca5) (w 0x9630b887d0c35 0x11cc1f8848f1039 0x116174819e805f 0x181441f875f0ce1)) (q (w 0x9203ac4190ce6 0x7a431480750e56 0x211a012c473000e 0x942f685f105be) (w 0x96239800707e2 0x11203ac1ff11b1 0x17b40f486290306 0x7341324045810a))))) (q (q (q (q (w 0x1f3420f407d80ce 0xae4188889f08b2 0x17bc16c828f109e 0x19c23983f100fa) (w 0xc7c41f85f280ff 0x1de403f8467076a 0x7a43148183088e 0x148c34a86a5008a)) (q (w 0x1d406c82330a42 0x181a022c651000e 0x1a94271877900fe 0x148c0c184470d2a) (w 0x8cc314860b0a42 0x18342f281e9107e 0x1c03a80450c02 0x179a012c02501b2))) (q (q (w 0x94003861700fa 0x42c3eb402583f2 0x63411387030242 0x9411581c31082) (w 0x1c10885ec808b 0x193a012c025008a 0x1c6c0414045907e 0x192203ac473000e)) (q (w 0x1d60e68075005e 0x561d880150e5d 0x66a03ec30b0bfe 0x1c140d1804b0302) (w 0xcdc07c866b00e6 0x188c04281cd0036 0x148434a80070cbe 0x1834397852509be)))) (q (q (q (w 0x11403a85d300fa 0x122c361401b804a 0xb641a1401b8036 0x6e00d85ea808b) (w 0x674020c0070081 0x1ce003801b0bda 0x197403ac30b0029 0x197c039848d0e36)) (q (w 0x1c2ea860108e6 0x122c0204073804a 0x6c2f6819d00e6 0x130c00d4041800e) (w 0x14f40c6825a80e7 0x9640ab848100fb 0x11e023842d0386 0x11c041c1230111))) (q (q (w 0x214216804100e6 0x17da00dc01b0386 0x17942fc85f100ea 0x123c246801b0b92) (w 0x6e01280730916 0x7fc3cb86a70f95 0x1060038644804b 0x1a9429282d10471)) (q (w 0x22c26e84df09d6 0x7f410186d100d6 0x1a943cb4047819a 0x1de434b858680e7) (w 0x2260f3801a80eb 0x191a045c3f1086d 0x8cc29086950ef2 0x24630a81ff0306))))))) (q (q (q (q (q (q (w 0x214431381f50f5e 0x10400d80890c52 0x20c0e18336814b 0xfc404280a50386) (w 0xd0a041c04108e6 0x4ba052c473091a 0x11bc0cf83af0742 0x1bf412c40af8616)) (q (w 0x2ba004c48f0012 0x17240ef81e10142 0x1fc34a85010d4a 0x36411985210a46) (w 0x2942fb80090be2 0x111c00d8135010a 0x10416c82bf0bf2 0x20c2f381ff0306))) (q (q (w 0x112004c0890c52 0x17c203fc473091a 0x8cc2e480d9062a 0x138c2d1852b0b0e) (w 0x242f9807f0bee 0x18a422385e703fe 0xb6404185f90112 0xb643d28041051e)) (q (w 0x60c03a40098082 0x179c0ff80090bde 0x43404180890c52 0x1aea03ac0830036) (w 0x1ac023808f00a2 0x80401d86d102ea 0x1ac43f3834903fa 0xca429584b70aca)))) (q (q (q (w 0x1e5c37585a30b42 0x17242f887af0616 0x4d40dd86db005e 0x18a422380410036) (w 0x242f785f90112 0x7dc004c0750106 0x58c00b401b8036 0x148c2b58364802f)) (q (w 0xed418987e9080a 0x7fc3f0402f81e2 0x11e1da87588077 0x1002024c1670091) (w 0xb6412b405185b2 0x77c0a6847880d7 0x1c2e34075842e 0x582041c00d0cc2))) (q (q (w 0x34c11c4089839e 0x78405a847a811f 0x10b404040a58432 0x2be1d8846e8103) (w 0x1a82059c1e90ba1 0x1f3414840b5839e 0x2e61f18410816f 0x168402984b50545)) (q (w 0x1f7a060c30f08ca 0x3fc1bd40c7889a 0x9d41b340cd87ae 0x10f206ac3b7027e) (w 0x38e17080df83aa 0xe6429940e78936 0x193c073864481d3 0x27404f84a881cf))))) (q (q (q (q (w 0x3ce22681e10e8e 0x229207bc30b015d 0x3c402340fb8852 0x35a023c6a50ad6) (w 0x7040cb810b024a 0x40604e81e081ff 0x1d52065c0cb0155 0x11343874107884a)) (q (w 0x4361d8858c8217 0x138a08cc3050e4d 0x108405f411b8ade 0x48637b864c817f) (w 0x1932091c37f0c99 0xdcc08a41258706 0x4ae211864c822b 0x1932097c42f0c99))) (q (q (w 0x44432641338852 0x44e089864c8223 0x193209cc6fd0c99 0xdcc046413d837a) (w 0x5061f3864c811b 0x1932049c0930c99 0xc32641458452 0x51e396864c8007)) (q (w 0x19320a4c1b10c99 0x874326414b85da 0x1de03b864c82ab 0x193207dc0fb0c99) (w 0x126c0a040b98172 0xcac05683448283 0xb740c38438815b 0x39c2e14157838a)))) (q (q (q (w 0xa3c097841e82b7 0x57e03c81a8825f 0x107a0b0c17d047d 0x1b40794169832e) (w 0x5be08b801a80db 0x3ee14a80fb113d 0x2020bac1cd0309 0x25404c4081832a)) (q (w 0x10d204ac0dd021e 0x123c324406b80d6 0x37616f86488133 0x19220bdc2db0c91) (w 0xb8c3244181893a 0x62619e831a830f 0xc720c7c33d0671 0xcf424f4195867a))) (q (q (w 0x3361c480cc832f 0x29204ac1d10129 0x113403a40a5889a 0x506248814080eb) (w 0x4cc22880770289 0x3ee14780fa80ef 0x7d42db80070bf9 0xc9c3de413380c2)) (q (w 0x6863b38452833f 0x235a0d1c0dd0685 0x12f429d41a5830e 0x1dd444b41a9848e) (w 0x1a320d8c18303fe 0xbba0dec09f0142 0x3cc0de830108ea 0x2c05283d90b4e)))))) (q (q (q (q (q (w 0x103420580330f8a 0x3b406a83671006 0x1ff43d88505069e 0xeb407881670716) (w 0xce36a85010882 0x15d2052c1cf1081 0x3b60ff803b0d2e 0x3ce0ff81830f25)) (q (w 0xd8a0e1c3b508dd 0x15e02b824502ba 0x4820aec193052d 0x79405941c58936) (w 0xa4c00240b3859e 0x25400e816083a3 0x6b200ec1c1023e 0x2560c681c1084e))) (q (q (w 0x1e404b8177024d 0x1a7204bc1c1012a 0x70404b817d047a 0x25c0e08730812f) (w 0x69c28e802c812f 0x8ec0af402d80f2 0x25c0e0801d02ee 0x43c04b802c803b)) (q (w 0x1a7200ec095003a 0x70400e817d0476 0x61c04c843c803b 0x111c08d835e805b) (w 0x1e61c2834d0752 0x1c2204ac18d02a9 0x99a04bc0a1013a 0x154444a410f876a)))) (q (q (q (w 0x47e0bf81728237 0x8c010818300d9 0x141c2b680328043 0x442cb85a30b3a) (w 0xce1f886ee8023 0x61c00683f111ad 0x5560c380de824f 0x57e06e80990685)) (q (w 0x10f20b0c0dd0b09 0x1ac09e417383a6 0x11041f6881280d7 0x52c02c81aa827b) (w 0x110c222853a80b3 0x1fac1a683e08297 0x30c0c7417786be 0x208a061c483090a))) (q (q (w 0x71c41740db81b6 0x78404d810a82fb 0x26e0c18215089a 0x12085c33f07e5) (w 0x54c13c417f8326 0x63e19283e882a7 0x10e203ec1b700f9 0x2154082419381ba)) (q (w 0x15602a846e820b 0x48a0d3c30508c9 0x9433541b78736 0x70606c80f30bae) (w 0x18d20e3c5c50c46 0x7f403e41d383de 0xea4012806f0b72 0x111c00683f10b82))))) (q (q (q (q (w 0xdba037c0d30b8a 0x1f60e6843b055a 0x1f42e1806f0b65 0x12340b781f50dde) (w 0x341f881e70c52 0x1bbc2da406f83a6 0x341f8806f0012 0x6c2da406f83a6)) (q (w 0x5dc0a681de8037 0x894244857703fa 0x103417382f305e2 0x9ec3a5835f032a) (w 0x1e4203ec3cf0482 0x1f444285b3039e 0x167414085010ada 0x138c3be88010b2e))) (q (q (w 0xfc417b83a90716 0x1f62238171001a 0x1943c882a71021 0x1f603e85c1039e) (w 0x18a403e85a50b89 0x5de17085ba80fb 0x19438180250c41 0x1f42e1886b0bbe)) (q (w 0x18a4246800d02ee 0x7fc284805480fb 0x5a41b6826a80ab 0x16e438185990552) (w 0x1bbc2e285c300aa 0x18a424682f700fa 0x74c00683f103ce 0x1fda02ac1f500de)))) (q (w 0x222a03ec65105ee 0xabc3d24169858a 0x177c01286210e06 0x7d402a807d10d6) (w 0x12340f3862900de 0x2ac1d3001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1623493642814782324740),(1,7896035226495378194534),(3,5704785945),(4,1148556447806980121),(6,1040449),(7,127241951433774327643832325),(8,38388006967745190874685481),(10,37783101264017565820493849),(11,1080956273908129837),(13,1148510274157289512),(14,106115154387097),(15,2080833),(16,777464730353653584870536093709),(18,4612122903329330618397),(19,37783101282031964330000416),(20,9445881518898630058167),(21,12282306708),(22,140200081825888),(23,309515538777264968922904731673),(24,2804112281281264459785),(25,14295441534),(26,85837312243812533516058644),(27,71633467047674943768248340),(28,572025878663061589),(29,11437445232199628939305),(30,92366560895079),(31,1837537374759501869),(32,14227611673),(33,17249067132),(34,140751918506110),(35,15385147564608570368041),(36,10920981453922304860198),(39,1531274456545304595),(40,120960709206212),(42,77682892884746132774035553),(43,7221379649562506696173298448048133),(44,59487942754610315891826499003689607269),(53,9445881518900375101542),(54,6368991071057130144741433542836228),(56,12617996332616565121049),(57,1878069770600275997),(58,14094726672420039966767),(59,140204713058406),(60,4612194981816908152891),(61,9297983254902872915992),(63,140203907539157),(64,1148520721666203814),(65,139652205051969),(67,17181253697),(68,17114833049),(69,17181376638),(70,9445877012551163289703),(71,1441205211434975261),(72,7896026154417957109785),(73,7010586996361904955494),(74,100616656568422),(75,32039338390624545710235664),(76,17249067104),(77,7748657970505590600471017901482039),(82,17114734745),(86,115465402853049207104438303),(87,1711436585461579821),(88,1031443625975152818),(89,4295442460),(90,14295646361),(91,137455464046805),(92,77380661402831871087665254),(94,562166743172481012388667231381406129405982),(95,17114734785),(96,37783433354946640403996697),(97,633902378359595186577863262305),(98,85837127659277656353087508),(99,1720444884026351671),(101,85837127524166368393043980),(102,13208377720163478659113),(104,12987016787981905403921),(106,881503981245039526144649830436),(107,9408663734191557648528),(109,12987016787981905698833),(110,14564368480),(111,140751985451161),(113,140751784124569),(115,106113140654164),(116,38388006913699798202171437),(118,3800322045599231090729),(121,3210026235240525332505),(123,14020088508101597437981),(125,77077470577609399957078118),(126,1026937825378115732),(127,9408663733092046102681),(128,94905178124557991190716445),(129,108203030288100962167349295),(130,16322195845417702990790672),(131,132505581134008),(132,17181253734),(133,911158025127214137756913229917),(134,111225787599528249327460393),(135,309521885785477477703784570905),(136,100616656707686),(137,100616522457190),(138,783718705347706983),(140,1711436584387780667),(141,38388006967746290587754541),(143,77076917049170455245963416),(144,17181376614),(145,135255903748198),(146,135253219131494),(147,140747756798017),(149,2023526),(151,1126018118638256230),(153,864777450117832748),(156,17181638758),(158,2576175538829722853669514609655895),(160,9482734468051192258662),(161,1531932),(162,140203907530854),(163,828762947690086502),(164,1144046262116991078),(165,217711691915340),(169,13208337187768711503919),(170,140750441619552),(171,9408947481310993506457),(173,1080970020957880344),(174,137455464013971),(175,140202027761760),(176,15369707616),(178,90673421170501635002310673),(180,567014320503649840268967338013),(183,140199074471961),(185,140751985451177),(186,14496899174),(189,14564384864),(190,14295769241),(191,1466530),(192,17248559200),(194,14497022054),(195,14563876960),(196,1135028616360591457),(199,1720444884026663003),(201,1153056758832758880),(202,9298154428527721807969),(203,9482770506746634436705),(207,115457101795693092269727831),(208,16980599013),(209,140751783575648),(210,140753998389344),(211,14020088513050138386517),(212,3911115113777477492740),(216,4169428067158065602601),(217,12987016787981436035104),(219,1108015816233238630),(220,14295687321),(222,32039338390617948640468996),(223,17181450423),(224,623986463087002077109328207897),(225,1711436584656273453),(226,132504104665190),(227,5111697113468915950824308569808955),(229,12544240884268099280916),(232,14295916706),(263,7221379652282700511306904238661652),(264,14295687325),(274,216061149134924),(310,155583982583824),(326,10404346509174138716187),(328,1126035161471426738),(344,4685950429615417294919),(349,1067470223769706644),(378,314473646385435442063478226985),(393,309521885785522502704942096409),(411,14430150840),(417,17181638782),(432,13134644792563942072356),(436,1062978170289602773),(443,228702781161520),(466,7261375016351812576093181711728656),(479,130307497607341),(480,16980517093),(504,2023550),(509,7464206541237527728241128952430622),(520,9445881518900173562039),(568,17181638809),(592,3099395315890317836292),(594,216056316706820),(595,386576056485746841128533113405176614617092),(601,213858098855952),(606,3252549),(609,2097335),(616,224853215133712),(618,4686036006804967432240),(620,83565836730392),(625,1711436586065731685),(626,3186971),(629,3416349),(630,3547421),(635,3449129),(637,3186987),(638,3219755),(640,3383611),(641,3416365),(643,3547437),(661,3547457),(662,3252551),(665,14093884498192760496190),(668,93695551441256352714137625),(674,302088503152122026567353647124),(676,3449173),(679,3383639),(682,3481969),(690,3514721),(693,3416421),(694,3449189),(696,3383655),(706,1876180),(709,131953811390528),(711,2072640),(713,1015872),(714,137455463973027),(716,14295515285),(756,125351036813340),(777,1286188),(826,141300197212256),(837,1581180),(839,3416405),(840,4612235519711247114276),(842,3383607),(844,31132238197548901095252000),(847,2072604),(849,140753998880921),(850,3416445),(851,3121473),(854,12549718044),(857,14563876950),(858,17114341560),(859,12987070831177568067609),(862,17181884569),(871,11806425149668885504025),(874,3383679),(876,14497276088),(878,117112149835929),(879,990910679573004436),(882,3121521),(883,4612235510914549547037),(886,135254225911961),(893,15772459181),(896,2072634),(897,1499284),(901,34156250045221731679477790),(905,140751918506168),(907,11946762388),(908,17181638839),(913,13208440776058035019814),(922,106390084321065884673318929),(923,3137917),(924,4686036004055584038967),(927,208915598639155),(928,38387305919409498479771664),(929,4612235510914080219156),(930,138552693194852),(934,208915733127276),(937,309519165702428369790238531609),(942,4612172442925231693872),(943,4612194960923368546349),(951,31434469602905265302405128),(955,17181884565),(957,11946631316),(963,14093884496544566927422),(970,1711436586065600541),(976,2072620),(990,14093884496544566927454),(991,16174817463),(993,1253524),(994,1720444884227678255),(998,179),(999,89464348029139843910148101),(1006,131948911886364),(1012,11806353092075116109849),(1015,1134976931596001365),(1020,7140255034235639892578951104208921),(1026,4612172457769041264672),(1029,1135009372893569078),(1031,1507476),(1042,111225344864159682825420845),(1052,17181368489),(1053,140751918342297),(1054,132505648242872),(1055,17114734761),(1063,120960709206164),(1064,14430150825),(1067,119696643086575925438324768),(1072,1157541659983642688),(1074,990910679573217442),(1075,14093884491596093153335),(1081,4612235504316674449433),(1083,14295818424),(1090,4612172460517820334109),(1093,11806353092076055748637),(1095,1581114),(1097,4686036006804966973481),(1098,1711436585461309485),(1099,1441214007528112169),(1102,1157541660923494484),(1103,1053968221517553861),(1105,1148555909394112725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xec408686e508dd 0x1f6076862880df 0x18a40bbc1e70bfd 0x4f61d4813c83a7) (w 0x75e32283050ca1 0x1b9a02ac0550bfd 0x76622080cf064e 0x18d2074c21501d1)) (q (w 0x79e34281e3801a 0xd4c3a082b10199 0xa04193832b074a 0x3361c483d50506) (w 0x20920f6c1cd0b69 0x3ac08a41f582ce 0x204208811f02b2 0x3ae0f785fe8103))) (q (q (w 0x17fa08ac1790bfd 0x4d40fd411f878e 0x5e61e585fe82b3 0x17fa09ac1350799) (w 0x1bec2ff41ef877e 0x11cc0f981e683ef 0x22434241e78d06 0x1902044c1e70d06)) (q (w 0x170c003858b0d6a 0x2260f386850112 0x79e329818103c5 0xdaa0fdc0830c6d) (w 0x7c31a41ef83de 0x8160e486348403 0x81400681a30105 0x20a102c1e7039e)))) (q (q (q (w 0xfc40c98439030e 0x3ac31a4207801a 0x79c10282070413 0x8160d1864483cf) (w 0x1b3a0afc47302bd 0x188430e84e30d4e 0x16ea103c5b90b9a 0x836322820b800e)) (q (w 0x79c04c8421034a 0x79c0af80eb0c6a 0x10c006834282bf 0x19ac06c80f28087) (w 0x1e8431181e78b8a 0x10e0af804305b2 0xb843d080550dbd 0x57c03281cf0d46))) (q (q (w 0x74c00683f10086 0x57c06c80908087 0x74443282d903a6 0x1943bd84d880cb) (w 0x192a032c59902fe 0x1442ef80fb0ea6 0x18a407985d700fe 0x16cc06c800902ee)) (q (w 0x64430985cd016a 0x57c021846300ca 0x3ec012820680cb 0x111c053807f00a2) (w 0x70203fc4630012 0x81a048c0a708c6 0x2422380a7028a 0x228c14840a788c6))))) (q (q (q (q (w 0x3ce1b781f7113e 0x1fe03f8091014d 0x3cc03f80250b71 0x57c0c880b500ff) (w 0x194021800d07e2 0x341f8807e8123 0x2d4021815f00ca 0x1960e9809102fe)) (q (w 0x74a013c171004d 0x192c0138621004a 0x2406c806b05ee 0x341f886a30b76) (w 0x118c0af806500aa 0x1ac3ee407f8086 0x118c02a800d07e2 0x1fc0af80650086))) (q (q (w 0x1d4c35686288123 0x16ec004809100fe 0x15400683f10d46 0x10c231815f00ca) (w 0x4e203fc07f0bd2 0x15403f836f055a 0x57c021846300ca 0x4bc23f87128087)) (q (w 0x1408980030356 0xfc405a870300be 0x10c0dd818d001a 0x240e082068007) (w 0x170a004c1c7088e 0x111c10380090362 0x10e31481c70c52 0xfc435180090b75)))) (q (q (q (w 0x1e5202ac629001a 0x1a9401d86231016 0xee29085230d2a 0xec2e9888b0c29) (w 0x20fc01dc01b0ba6 0x341f886a300aa 0x184c0ca40558c52 0xa4202fc7a102be)) (q (w 0x9fc02f406588b6 0x17e00683f100ca 0x9a4147839b0185 0x1164134407f883e) (w 0x1ddc15d407f80fe 0x10e2048c00d07e2 0x7b2053c199054a 0x1c0c0cd80430012))) (q (q (w 0x184c3148091014e 0x1440bc800302ee 0x1fc08f805f04fa 0xfc43d080650d46) (w 0xae2004c15f001a 0x213c16c819504f6 0xc38180548087 0x184c021841f08ba)) (q (w 0x341f887a100ca 0xec314404382be 0xda43bb80428077 0xfc4032841f08b2) (w 0x66a004c009001a 0x10e0dd8719054a 0x10c309803b02bd 0x1a8c004808702ee)))))) (q (q (q (q (q (w 0x341f887a10006 0x17243a985de8007 0x260af830b0bd2 0x2432580270c9d) (w 0x16ec2f5815f01b2 0xc24681ef0ca2 0x1940bb86290f42 0x16ea001c00d07e2)) (q (w 0x2d4309800302de 0xe104801f0f9a 0x18a434380250bc5 0x57c0bb87a10c26) (w 0x1f0c2dd4009801a 0xc3228635000e 0x192c00185848077 0x175418581688087))) (q (q (w 0x16ec00386170cbe 0xee075803a80a3 0xec001861300d1 0x126c3274055810a) (w 0x125c328405f8c6a 0x1a6003820880cb 0x1e8431b80510c51 0xc0af80eb02ee)) (q (w 0xc2c0134051810a 0x123400d889d0c9e 0x18dc0fd800d02de 0x196407580cf010a) (w 0x17403485d500a2 0x67401d800302be 0x914000405180aa 0x5d404f869100f2)))) (q (q (q (w 0x18435985d30bd6 0x78401d804b0e86 0x111c0c185970a02 0x4642d1852b112e) (w 0x38402181ff02be 0x122c246864f0ca2 0x1407586350012 0xc322803b00b6)) (q (w 0x4cc01285b28003 0x122c00085bd0b8a 0x57c07586350012 0x74c028803b0006) (w 0x1d0c359843a8003 0xfc401d804b02be 0x5dc3148447001a 0x3ac31a80030c8a))) (q (q (w 0x83c1e881bc8013 0x15ac1bc80a900ae 0x148c2b884eb0d1e 0x3e412882350a42) (w 0x6bc0ab834d03fa 0x1ec3358147035a 0x5c40708427010a 0x7742a240258716)) (q (w 0x76c2538093048a 0x2a40d980db03fa 0x14ac2768563046a 0xa2414e854d0a92) (w 0xc1c070804b004a 0x193c3a2817101a6 0x18d4314801f091a 0x17842fc80eb02ee))))) (q (q (q (q (w 0x2432f8623000a 0x16c030800302be 0x26000803b0f9a 0x2424b848b0401) (w 0x45407f80048013 0x34329861501ae 0x1f3400480eb0c6a 0x6000803b00b6)) (q (w 0x18d42dd80030081 0x822004c0010922 0x400180090106 0x40cc803a8003) (w 0x341f88199086e 0x607586350076 0x11cc2dd80070409 0x10840d280bf0c6a))) (q (q (w 0x1a6430a4003891a 0x7e400d85d301a6 0x18d441f800100ee 0x12342618003017e) (w 0x14e432340098e02 0x1a54352873f0c2a 0xc2c3f485210a46 0x6c2e986510002)) (q (w 0x10842dd816f00d6 0x2400180bf0c6a 0x7a4239848d008a 0x6ec01480808007) (w 0xc41c80b90842 0x562001c421091a 0x2405f80010422 0x3b430a40098006)))) (q (q (q (w 0x20fc000806b0036 0x18a405f86350842 0x83424680090006 0xe05280bf0c6a) (w 0x2635e84270c29 0x2400dc49b0401 0x79410040098006 0xc10040258006)) (q (w 0x55409386348053 0x1061f886a28077 0x194a021c1f30051 0x3a432340458006) (w 0x20ec3324045808a 0x19f433d80e70072 0x441d80448097 0x94314804b0ca2))) (q (q (w 0xfac01d80290086 0xc00d80090006 0x62404d888e8013 0xe430c826903e2) (w 0x11942cb85010daa 0xf043228441060a 0xfc420984151076 0x38c1b583bb073e)) (q (w 0x10f40c38437011a 0x126c0ea81c50f7e 0xf0432880030012 0x2600182010012) (w 0x164c00dc003003d 0x6c41e8634803f 0x7c0878000804b 0x192c01b836a8077))))))) (q (q (q (q (q (q (w 0xa24029830f0076 0x16ec01280dd0c8a 0x7c32984410012 0x7c42e986470006) (w 0x10f2012c01b0c6a 0x18d424d802502f6 0x7642e940258036 0x94083864703e2)) (q (w 0x2400185bb0ca6 0xe00f801b0c6a 0xa004c4d1007d 0x9b405140038392) (w 0xe00180288037 0x4840a081b706d5 0x5840b9401f8256 0x60421e40258302))) (q (q (w 0x21dc0a44029830e 0x11040cf40378006 0xfe0f885d28077 0x4c2021c1c90115) (w 0x12cc02682fd018a 0x14bc25081a909f6 0x91c0a880e5072a 0x1240fa813b02ca)) (q (w 0xeb43e780d506ce 0x13ac00380f10716 0x13dc291856b0a06 0x23c29385550a4a) (w 0x184c2e9404582ce 0xaf403185d28097 0x215a026c2f70616 0xfec12983410a5a)))) (q (q (q (w 0x11dc3c3818f07e6 0x159409e80ad06ea 0x16842b886d50aaa 0x13423285970b3e) (w 0xea41ea84410482 0x1192026c385069a 0x16742c084770216 0xd7c2b4856d0daa)) (q (w 0xea41a68385009a 0x2026c3d50882 0x3341fc40518762 0x165c2cf85710aaa) (w 0x192a02ac38907aa 0x165c36a803b006e 0xde0ea846f0ca6 0x75403186dd056d))) (q (q (w 0xec18585d28077 0x14401b403b85ee 0x65c323864f0076 0x75419b84630006) (w 0xde2318003032e 0x194c026812b0dd9 0x118c001819703aa 0x65c042815b006e)) (q (w 0x2ba01bc4630006 0x174c063830b0e6e 0x5d40f8861707aa 0x174a01dc001003a) (w 0xbd40f8805501ee 0xec2f68167030a 0x75422080010762 0x21842318003032e))))) (q (q (q (q (w 0x223c329800d006e 0x11c42318003032e 0xdc0c080de806f 0xde329800d0c6a) (w 0x164c01b82e10c89 0x191a01bc653001a 0x1fbc35981cf0db2 0x4dc19580bc8077)) (q (w 0x18d401d8028809b 0xdc329800d039e 0xa4006858e8053 0x22014c02d0ca6) (w 0x11b409480a1013a 0x14642ce81df03c2 0x16540024009888e 0x6040958192800b))) (q (q (w 0x1ce410a83270236 0x1ad4329402d8762 0xee03385d2806f 0x25a028c20d0c69) (w 0x1560ef81e10252 0xf608b803d0c9d 0x15e0b1804706ed 0x60c01080cb00d9)) (q (w 0x1d400d81e080b7 0x14c06780aa8037 0x18e00185c280bb 0x402033c2ab06e1) (w 0xc32740698406 0xfd41d8865080d7 0x176183805c80db 0x194a03ac4590ca5)))) (q (q (q (w 0x1244329407788b6 0x1ee245865280f3 0x174a03fc0990ca5 0x85408d406180c2) (w 0x225407b80b28103 0x1dc03a82688107 0xa60e7802880eb 0x82a03bc07f0345)) (q (w 0x68c31a86450052 0x19d4021402980fe 0x72c02a40298052 0x165c28081df025a) (w 0xc3c004846d0a92 0xed40c1844700a6 0x53c018813e8013 0xa04024811d0a0e))) (q (q (w 0x1bc27a85a30192 0x15c0e18027110a 0xeb41c58305008e 0x19440b8800101e2) (w 0x191400185eb0c9e 0x9e31a864b0052 0x58c1da88850285 0x18a43ae86148063)) (q (w 0x40b183b50062 0xc631a80290c96 0x16ec01881b9004d 0x91a013c5eb0ca2) (w 0x52c09f84bd0016 0x201429183090a06 0x3c41da87e9005e 0x192c025831302c6)))))) (q (q (q (q (q (w 0x18d401480d9000e 0xed44424007804e 0x18d4003800102c6 0x17ac32880290c96) (w 0x1a013c7a1000f 0x113c034402f8d3e 0x89425981310316 0x12ec25c84fd094a)) (q (w 0xe5401180e50032 0x35402483f5029a 0x15540b2813b027e 0x1404281856b09ee) (w 0x148429185250a4e 0x3c40b182390ede 0x192c1d6838b01a6 0x18d4013802f0052))) (q (q (w 0x191400180888033 0x104003801908c6 0x1c00c807b00c6 0x9c022869e8033) (w 0x18d401480070c96 0x1e2f5806b0032 0x18d410680610f85 0x73c01d80fc8033)) (q (w 0x1d7c0f340238032 0x8c42881430c52 0x401480070032 0xac30a40198c6a) (w 0x66003801900c2 0x64106803b101d 0x1ac31a8007039a 0x1ec21b40198d3e)))) (q (q (q (w 0x1e00383f1039a 0x5ac1d688850ca1 0xa4325800700d6 0x1e31a80190002) (w 0x1e00380790086 0xfd41f9818f0099 0xe141b087bd0206 0x192c1d683d5069a)) (q (w 0x1b542b8806b0882 0x15542ce856d0b2e 0x6a00cc0070b3e 0x165c3a6401b864a) (w 0x192c0358007075a 0x914009800e8047 0x16c004802101ea 0x165c280859d042a))) (q (q (w 0x192c27185a309da 0xc3c003844100d6 0x44447400980a6 0x1c0068592801f) (w 0x4e01c86b28023 0x60c00482150035 0x165c36a85010e72 0x69c2d085650e6a)) (q (w 0x192c1d680070882 0x16ec027888f00d6 0x640c280ad0026 0x1b5400686350392) (w 0x15942ce85490b2e 0x4422081a70b42 0x192c03583ad000e 0x44416681248013))))) (q (q (q (q (w 0x191c3c38185012a 0x16ec02c87f903fa 0x1854213801d031a 0x1b542a485650012) (w 0x16742d0854f0ae2 0x19140eb81a70b2e 0x18d40e4864b075a 0x110423185eb001a)) (q (w 0x2603580070022 0x191c01681d90165 0x18d40be81c90b76 0x242f58851001a) (w 0x4e008806b000e 0x1e1c32382d90309 0x63402c81fd0a66 0x11043258615084e))) (q (q (w 0x15c436a8013000e 0x72400480830b2e 0x442f5800d0c6a 0x412004c06b000e) (w 0x135404080ef02da 0x2ec0f286290d22 0x1c8c3c387bd02a6 0xe1401185710daa)) (q (w 0x240c08109069a 0x192c2f580110882 0x1c006863500d6 0x1ac00780108013) (w 0x3431a864b0012 0x1c0f180eb000e 0x1a004c355000f 0x92c003400d86d6)))) (q (q (q (w 0x461e48006801f 0x1a004c0090491 0xef4003401386de 0x6e44f80068033) (w 0x1a010c585000d 0x7c00340238342 0x9e0588006803f 0x1a012c025000d)) (q (w 0x21dc00f400780ce 0x574002401f8392 0x1d40918257051e 0x3400781350736) (w 0x40f180030026 0x6a002c12b003e 0x340098019016e 0x64134400d8046))) (q (q (w 0x34002400f8022 0xa32002c0210256 0x14bc27284b30f8a 0xd400580090656) (w 0x30402e86b70366 0x110402980cf10e6 0x15942dd830701a2 0x168c2d086d509da)) (q (w 0x407b83b10b2e 0x2e43380048013 0x18a400580730b51 0x1854035803f03ca) (w 0x36449806a8017 0x2e00580250bd5 0x1ac005889301d5 0xda005c68b000a)))))))) (q (q (q (q (w 0x1912005c00b0392 0xfc115805f0012 0x16ec0ec86468013 0x6d40048337007e) (w 0x3407540098016 0x240df400d800a 0x2c0df80650016 0x7400685ea8013)) (q (w 0x2634580090016 0x2c00481b5006d 0x6fc00540098302 0x2e0f180098012) (w 0x1c2006c0090c69 0x213c2338647080e 0xbdc17d833f0e16 0xec400a810d00da))) (q (q (w 0x153c352855500d6 0x1fa429085230a4e 0xf400080170d3e 0x343e687170bd6) (w 0x194400280030076 0x9c21d40038d3e 0x4600583f1039a 0x4185801500d5)) (q (w 0x1f2001c00d0006 0x34381861503d6 0x442f580050002 0x600187cd0ca2) (w 0x1654148800f000d 0x42cc86510046 0x1f3400583f10006 0x600480510b76)))) (q (w 0x834000800b00ed 0x78c0194001801a 0x1080090002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1555,(R Z2906 u116 116),Z4008⟩,⟨(R Z540 u67 67),Z2025,Z3247,Z4160⟩,⟨Z926,Z2339,Z3525,Z926⟩,⟨Z1235,(R (R Z2642 u113 113) u116 116),Z3828,Z1235⟩⟩,⟨⟨Z261,Z1592,(R u124 (R u121 Z3026 121) 124),Z4046⟩,⟨Z609,(R Z2142 u58 58),Z3317,Z609⟩,⟨(R (R Z1018 u82 82) u116 116),Z2382,Z3614,(R (R Z1018 u82 82) u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2755,Z3878,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z367 71),Z1712,(R u57 Z3106 57),Z4075⟩,⟨(R u71 Z749 71),(R (R Z2191 u44 44) u59 59),Z3373,(R u71 Z749 71)⟩,⟨(R u94 Z1117 94),Z2444,Z3689,(R u94 Z1117 94)⟩,⟨Z1428,Z2790,Z3954,Z1428⟩⟩,⟨⟨(R u90 Z478 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3150 121),Z4139⟩,⟨Z811,(R u124 Z2265 124),Z3437,Z811⟩,⟨Z1191,(R Z2563 u58 58),Z3759,Z1191⟩,⟨(R Z1470 u30 30),(R Z2832 u39 39),Z3978,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1559,(R u57 Z2925 57),Z4012⟩,⟨Z557,(R u57 Z2067 57),Z3263,Z557⟩,⟨(R Z943 u3 3),Z2343,Z3545,(R Z943 u3 3)⟩,⟨(R u57 Z1253 57),Z2654,Z3837,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z305 7),Z1598,(R u121 Z3036 121),(R (R Z4053 u36 36) u100 100)⟩,⟨(R Z675 u30 30),Z2150,Z3322,(R Z675 u30 30)⟩,⟨Z1025,Z2389,Z3618,Z1025⟩,⟨Z1388,Z2764,Z3882,Z1388⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1735 u33 33) u36 36),(R u57 Z3116 57),(R (R Z4107 u36 36) u100 100)⟩,⟨Z768,Z2201,Z3384,Z768⟩,⟨(R u7 Z1141 7),(R (R Z2461 u44 44) u64 64),Z3710,(R u7 Z1141 7)⟩,⟨(R u124 (R u90 Z1433 90) 124),Z2796,Z3960,(R u124 (R u90 Z1433 90) 124)⟩⟩,⟨⟨(R Z488 u66 66),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4143⟩,⟨(R u1 Z830 1),(R u37 Z2278 37),Z3449,(R u1 Z830 1)⟩,⟨Z1196,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3775,Z1196⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z2858 u103 103),Z3983,(R u94 (R u90 Z1532 90) 94)⟩⟩⟩,⟨⟨⟨Z141,Z1564,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4034⟩,⟨(R (R Z572 u28 28) u44 44),(R u121 Z2096 121),(R u124 Z3297 124),(R (R Z572 u28 28) u44 44)⟩,⟨Z952,Z2362,Z3578,Z952⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u37 Z2710 37),Z3861,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3040 121),Z4063⟩,⟨(R u7 Z716 7),Z2158,Z3328,(R u7 Z716 7)⟩,⟨(R Z1049 u5 5),(R Z2404 u39 39),Z3635,(R Z1049 u5 5)⟩,⟨Z1392,Z2768,Z3886,Z1392⟩⟩,⟨⟨Z451,Z1765,(R u121 Z3132 121),(R (R Z4112 u36 36) u100 100)⟩,⟨Z773,Z2218,Z3390,Z773⟩,⟨(R u7 Z1148 7),(R u57 Z2497 57),Z3722,(R u7 Z1148 7)⟩,⟨Z1437,Z2807,Z3965,Z1437⟩⟩,⟨⟨Z500,(R u37 Z1910 37),(R Z3205 u122 122),Z4149⟩,⟨Z877,(R u101 Z2304 101),Z3501,Z877⟩,⟨Z1200,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3784,Z1200⟩,⟨(R u94 (R u90 Z1538 90) 94),Z2875,Z3992,(R u94 (R u90 Z1538 90) 94)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1569,(R u121 Z2940 121),Z4042⟩,⟨Z583,Z2117,(R u124 Z3307 124),Z583⟩,⟨(R Z992 u28 28),Z2377,Z3593,(R Z992 u28 28)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z2722,Z3874,(R u94 (R u90 Z1326 90) 94)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R Z3101 u122 122) 124),Z4071⟩,⟨(R u7 Z723 7),(R Z2167 u122 122),Z3351,(R u7 Z723 7)⟩,⟨Z1092,(R Z2430 u103 103),Z3663,Z1092⟩,⟨(R u90 Z1423 90),Z2773,Z3943,(R u90 Z1423 90)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z3142 121),Z4134⟩,⟨Z777,(R u124 Z2252 124),Z3427,Z777⟩,⟨(R u71 Z1174 71),Z2547,Z3754,(R u71 Z1174 71)⟩,⟨Z1447,Z2815,Z3973,Z1447⟩⟩,⟨⟨Z525,(R u101 Z1932 101),(R (R Z3233 u59 59) u64 64),Z4154⟩,⟨Z917,Z2330,Z3515,Z917⟩,⟨Z1220,Z2617,Z3823,Z1220⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z2884 u64 64),Z3997,(R u94 (R u90 Z1545 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1556,(R Z2911 u116 116),Z4009⟩,⟨(R Z541 u67 67),Z2031,Z3258,Z4163⟩,⟨Z935,Z2340,Z3528,Z935⟩,⟨(R u57 Z1248 57),(R (R Z2644 u113 113) u116 116),Z3829,(R u57 Z1248 57)⟩⟩,⟨⟨Z264,Z1594,(R u124 (R u121 Z3027 121) 124),Z4048⟩,⟨(R Z621 u5 5),(R (R Z2143 u44 44) u58 58),Z3318,(R Z621 u5 5)⟩,⟨(R (R Z1020 u82 82) u116 116),Z2383,Z3615,(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2758,Z3879,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z389 1),Z1729,(R u57 Z3110 57),Z4077⟩,⟨(R u71 Z751 71),(R (R Z2193 u44 44) u59 59),Z3375,(R u71 Z751 71)⟩,⟨(R u7 Z1135 7),(R (R Z2456 u44 44) u64 64),Z3690,(R u7 Z1135 7)⟩,⟨(R u124 Z1429 124),Z2791,Z3956,(R u124 Z1429 124)⟩⟩,⟨⟨Z479,(R u101 Z1891 101),Z3158,Z4140⟩,⟨(R u1 Z814 1),(R u124 Z2268 124),Z3439,(R u1 Z814 1)⟩,⟨Z1193,(R Z2565 u58 58),Z3760,Z1193⟩,⟨Z1499,Z2837,Z3979,Z1499⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1560,(R u57 Z2926 57),Z4013⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z2070 57),(R u124 Z3291 124),(R (R Z569 u28 28) u44 44)⟩,⟨Z945,Z2345,Z3572,Z945⟩,⟨(R u57 Z1254 57),Z2660,Z3840,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1606,(R u121 Z3037 121),Z4057⟩,⟨(R Z678 u30 30),Z2152,Z3324,(R Z678 u30 30)⟩,⟨Z1028,Z2392,Z3619,Z1028⟩,⟨Z1389,Z2765,Z3883,Z1389⟩⟩,⟨⟨Z440,Z1755,(R u57 Z3117 57),(R (R Z4108 u36 36) u100 100)⟩,⟨Z769,Z2203,Z3385,Z769⟩,⟨(R u7 Z1143 7),Z2483,Z3713,(R u7 Z1143 7)⟩,⟨(R u90 Z1434 90),Z2798,Z3961,(R u90 Z1434 90)⟩⟩,⟨⟨Z493,(R u37 Z1906 37),(R (R Z3182 u30 30) u64 64),Z4145⟩,⟨(R u65 Z849 65),(R u37 Z2291 37),Z3452,(R u65 Z849 65)⟩,⟨Z1197,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3776,Z1197⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2859,(R (R Z3987 u36 36) u100 100),(R u94 (R u90 Z1533 90) 94)⟩⟩⟩,⟨⟨⟨Z152,Z1565,(R u121 Z2935 121),Z4035⟩,⟨Z575,(R u121 Z2100 121),(R u124 Z3301 124),Z575⟩,⟨Z958,Z2367,Z3579,Z958⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u37 Z2712 37),Z3866,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3041 121),Z4064⟩,⟨(R u7 Z719 7),Z2161,Z3332,(R u7 Z719 7)⟩,⟨(R Z1072 u69 69),(R Z2406 u39 39),Z3645,(R Z1072 u69 69)⟩,⟨Z1393,Z2770,Z3939,Z1393⟩⟩,⟨⟨Z453,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u121 Z3136 121),(R (R Z4113 u36 36) u100 100)⟩,⟨Z774,Z2219,Z3413,Z774⟩,⟨(R u7 Z1149 7),(R u57 Z2499 57),Z3724,(R u7 Z1149 7)⟩,⟨(R u124 Z1438 124),Z2808,(R (R Z3968 u36 36) u100 100),(R u124 Z1438 124)⟩⟩,⟨⟨Z503,(R u37 Z1911 37),Z3211,Z4151⟩,⟨Z880,(R u101 Z2310 101),Z3508,Z880⟩,⟨Z1202,Z2594,Z3789,Z1202⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z2880 u64 64),Z3993,(R u94 (R u90 Z1539 90) 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1579,(R u121 Z2941 121),Z4043⟩,⟨Z599,(R (R Z2138 u44 44) u58 58),(R u124 Z3308 124),Z599⟩,⟨(R Z995 u28 28),Z2378,Z3596,(R Z995 u28 28)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u101 Z2729 101),Z3875,(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1634 94),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z4072⟩,⟨(R u7 Z725 7),(R Z2168 u122 122),Z3352,(R u7 Z725 7)⟩,⟨(R Z1098 u30 30),(R Z2432 u103 103),Z3665,(R Z1098 u30 30)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z2780,(R (R Z3948 u36 36) u100 100),(R u124 (R u90 Z1424 90) 124)⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3143 121),Z4135⟩,⟨Z778,(R u124 Z2255 124),Z3432,Z778⟩,⟨(R u71 Z1175 71),Z2553,Z3756,(R u71 Z1175 71)⟩,⟨Z1459,Z2817,Z3974,Z1459⟩⟩,⟨⟨Z529,(R u101 Z1936 101),(R (R Z3234 u59 59) u64 64),Z4156⟩,⟨Z919,Z2332,Z3517,Z919⟩,⟨Z1221,(R Z2619 u59 59),Z3825,Z1221⟩,⟨(R u94 Z1550 94),(R Z2885 u64 64),Z4000,(R u94 Z1550 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1557,(R u57 Z2923 57),Z4010⟩,⟨Z546,(R (R Z2033 u36 36) u39 39),Z3259,Z4164⟩,⟨(R Z938 u3 3),Z2341,Z3531,(R Z938 u3 3)⟩,⟨(R u57 Z1250 57),Z2648,Z3830,(R u57 Z1250 57)⟩⟩,⟨⟨(R Z269 u5 5),Z1595,(R u124 (R u121 Z3028 121) 124),Z4049⟩,⟨(R Z625 u5 5),Z2147,Z3319,(R Z625 u5 5)⟩,⟨(R Z1021 u116 116),Z2385,Z3616,(R Z1021 u116 116)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2760,Z3880,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z398 1),Z1732,(R u57 Z3111 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z759,(R (R Z2194 u44 44) u59 59),Z3380,Z759⟩,⟨(R u7 Z1137 7),(R (R Z2458 u44 44) u64 64),Z3707,(R u7 Z1137 7)⟩,⟨(R u124 Z1430 124),Z2792,Z3958,(R u124 Z1430 124)⟩⟩,⟨⟨(R u90 Z482 90),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),Z4141⟩,⟨(R u1 Z823 1),(R Z2271 u100 100),Z3441,(R u1 Z823 1)⟩,⟨Z1194,(R Z2566 u58 58),Z3762,Z1194⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z2855 u103 103),Z3980,(R u94 (R u90 Z1527 90) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1562,(R u57 Z2927 57),Z4015⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z2074 57),(R u124 Z3295 124),(R (R Z570 u28 28) u44 44)⟩,⟨Z947,Z2346,Z3574,Z947⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u37 Z2703 37),Z3841,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1614,(R u121 Z3038 121),Z4058⟩,⟨(R u7 Z713 7),Z2154,Z3325,(R u7 Z713 7)⟩,⟨Z1032,Z2394,Z3620,Z1032⟩,⟨Z1390,Z2766,Z3884,Z1390⟩⟩,⟨⟨Z441,(R (R (R Z1760 u66 66) u97 97) u100 100),(R u57 Z3118 57),(R (R Z4109 u36 36) u100 100)⟩,⟨Z770,Z2205,Z3386,Z770⟩,⟨(R u7 Z1145 7),(R u57 Z2490 57),Z3715,(R u7 Z1145 7)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z2803,Z3963,(R u124 (R u90 Z1435 90) 124)⟩⟩,⟨⟨Z496,(R u37 Z1907 37),(R (R Z3183 u30 30) u58 58),Z4147⟩,⟨Z868,(R u37 Z2294 37),Z3458,Z868⟩,⟨Z1198,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3778,Z1198⟩,⟨(R u94 Z1534 94),Z2863,Z3990,(R u94 Z1534 94)⟩⟩⟩,⟨⟨⟨Z155,Z1566,(R u121 Z2937 121),(R (R Z4038 u36 36) u100 100)⟩,⟨Z577,(R u121 Z2102 121),(R u124 Z3302 124),Z577⟩,⟨(R Z966 u67 67),Z2368,Z3589,(R Z966 u67 67)⟩,⟨(R u121 Z1274 121),(R u37 Z2716 37),Z3868,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1630 u30 30) u64 64),(R u124 (R (R Z3099 u116 116) u122 122) 124),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u7 Z720 7),(R Z2164 u122 122),Z3337,(R u7 Z720 7)⟩,⟨Z1076,(R Z2408 u39 39),Z3651,Z1076⟩,⟨(R u90 Z1421 90),Z2771,Z3940,(R u90 Z1421 90)⟩⟩,⟨⟨Z455,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u121 Z3137 121),Z4132⟩,⟨Z775,Z2220,Z3424,Z775⟩,⟨(R u71 Z1165 71),Z2541,Z3733,(R u71 Z1165 71)⟩,⟨(R u124 Z1439 124),Z2811,Z3971,(R u124 Z1439 124)⟩⟩,⟨⟨(R Z515 u3 3),(R u37 Z1912 37),Z3231,Z4152⟩,⟨Z883,Z2325,Z3509,Z883⟩,⟨Z1205,(R Z2615 u59 59),Z3801,Z1205⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z2881 u64 64),Z3994,(R u94 (R u90 Z1543 90) 94)⟩⟩⟩,⟨⟨⟨Z184,Z1584,(R u121 Z2944 121),Z4044⟩,⟨Z602,(R (R Z2140 u44 44) u58 58),(R u124 Z3309 124),Z602⟩,⟨(R Z996 u28 28),Z2379,Z3610,(R Z996 u28 28)⟩,⟨Z1341,(R u101 Z2742 101),Z3876,Z1341⟩⟩,⟨⟨(R u71 Z365 71),Z1641,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4073⟩,⟨(R u71 Z742 71),(R Z2169 u122 122),Z3353,(R u71 Z742 71)⟩,⟨(R Z1100 u30 30),Z2435,Z3666,(R Z1100 u30 30)⟩,⟨Z1425,Z2784,Z3951,Z1425⟩⟩,⟨⟨(R u90 Z472 90),(R u37 Z1875 37),(R u121 Z3144 121),Z4136⟩,⟨Z790,(R u124 Z2259 124),Z3433,Z790⟩,⟨Z1184,Z2560,Z3757,Z1184⟩,⟨Z1463,Z2821,Z3975,Z1463⟩⟩,⟨⟨Z535,(R u101 Z1937 101),(R (R Z3236 u59 59) u64 64),Z4157⟩,⟨Z922,Z2333,Z3519,Z922⟩,⟨Z1225,(R Z2620 u59 59),Z3826,Z1225⟩,⟨Z1553,Z2887,Z4002,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1558,(R u57 Z2924 57),Z4011⟩,⟨Z547,(R (R Z2034 u36 36) u39 39),Z3260,Z4167⟩,⟨(R Z940 u3 3),Z2342,Z3534,(R Z940 u3 3)⟩,⟨(R u57 Z1251 57),Z2651,Z3833,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z270 u5 5),Z1597,(R u124 (R u121 Z3029 121) 124),Z4050⟩,⟨Z652,Z2148,Z3321,Z652⟩,⟨(R (R Z1022 u82 82) u116 116),Z2388,Z3617,(R (R Z1022 u82 82) u116 116)⟩,⟨Z1384,Z2762,Z3881,Z1384⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1734 u33 33) u36 36),(R u57 Z3112 57),(R (R Z4106 u36 36) u100 100)⟩,⟨Z764,Z2197,Z3382,Z764⟩,⟨(R u7 Z1139 7),(R (R Z2460 u44 44) u64 64),Z3708,(R u7 Z1139 7)⟩,⟨(R u90 Z1432 90),Z2795,Z3959,(R u90 Z1432 90)⟩⟩,⟨⟨(R u90 Z485 90),(R u101 Z1901 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4142⟩,⟨(R u1 Z827 1),Z2276,Z3443,(R u1 Z827 1)⟩,⟨Z1195,(R Z2567 u58 58),Z3763,Z1195⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z2856 u103 103),Z3982,(R u94 (R u90 Z1531 90) 94)⟩⟩⟩,⟨⟨⟨Z61,Z1563,(R u57 Z2928 57),Z4016⟩,⟨(R (R Z571 u28 28) u44 44),(R u121 Z2093 121),(R u124 Z3296 124),(R (R Z571 u28 28) u44 44)⟩,⟨Z948,Z2348,Z3575,Z948⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u37 Z2706 37),Z3854,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z334,(R (R Z1627 u28 28) u30 30),(R u121 Z3039 121),Z4061⟩,⟨(R u7 Z714 7),Z2156,Z3327,(R u7 Z714 7)⟩,⟨(R Z1046 u5 5),Z2401,Z3632,(R Z1046 u5 5)⟩,⟨Z1391,Z2767,Z3885,Z1391⟩⟩,⟨⟨Z444,(R (R (R Z1761 u66 66) u97 97) u100 100),(R u57 Z3124 57),(R (R Z4110 u36 36) u100 100)⟩,⟨Z771,Z2217,Z3388,Z771⟩,⟨(R u7 Z1146 7),(R u57 Z2493 57),Z3716,(R u7 Z1146 7)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z2806,Z3964,(R u124 (R u90 Z1436 90) 124)⟩⟩,⟨⟨Z499,(R u37 Z1909 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4148⟩,⟨Z871,Z2299,Z3495,Z871⟩,⟨Z1199,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3780,Z1199⟩,⟨(R u94 (R u90 Z1537 90) 94),Z2869,Z3991,(R u94 (R u90 Z1537 90) 94)⟩⟩⟩,⟨⟨⟨Z158,Z1568,(R u121 Z2938 121),Z4041⟩,⟨Z581,(R u121 Z2106 121),(R u124 Z3303 124),Z581⟩,⟨Z970,Z2374,Z3591,Z970⟩,⟨(R u121 Z1276 121),(R u37 Z2719 37),Z3873,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1631 u28 28) u64 64),(R u124 (R (R Z3100 u116 116) u122 122) 124),Z4070⟩,⟨(R u7 Z722 7),(R Z2166 u122 122),Z3339,(R u7 Z722 7)⟩,⟨Z1077,Z2414,Z3661,Z1077⟩,⟨(R u90 Z1422 90),Z2772,Z3941,(R u90 Z1422 90)⟩⟩,⟨⟨Z458,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u121 Z3138 121),Z4133⟩,⟨Z776,Z2221,Z3425,Z776⟩,⟨(R u71 Z1167 71),Z2542,Z3752,(R u71 Z1167 71)⟩,⟨(R u124 Z1440 124),Z2813,Z3972,(R u124 Z1440 124)⟩⟩,⟨⟨(R Z519 u3 3),(R u37 Z1915 37),(R (R Z3232 u59 59) u64 64),Z4153⟩,⟨(R Z885 u26 26),Z2329,Z3510,(R Z885 u26 26)⟩,⟨Z1213,(R Z2616 u59 59),Z3820,Z1213⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z2883 u64 64),Z3995,(R u94 (R u90 Z1544 90) 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1585,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4045⟩,⟨Z605,(R (R Z2141 u44 44) u58 58),Z3314,Z605⟩,⟨(R Z1017 u82 82),Z2381,Z3613,(R Z1017 u82 82)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2753,Z3877,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z366 71),Z1657,Z3105,Z4074⟩,⟨(R u71 Z748 71),Z2170,Z3372,(R u71 Z748 71)⟩,⟨(R Z1102 u30 30),Z2437,Z3670,(R Z1102 u30 30)⟩,⟨(R u124 Z1427 124),Z2786,Z3952,(R u124 Z1427 124)⟩⟩,⟨⟨(R u90 Z476 90),(R u37 Z1885 37),(R u121 Z3149 121),Z4138⟩,⟨Z801,(R u124 Z2261 124),Z3434,Z801⟩,⟨Z1187,(R Z2562 u58 58),Z3758,Z1187⟩,⟨(R Z1469 u30 30),(R Z2829 u39 39),Z3976,(R Z1469 u30 30)⟩⟩,⟨⟨Z538,(R u101 Z1939 101),Z3241,Z4158⟩,⟨Z924,Z2335,Z3524,Z924⟩,⟨Z1232,(R (R Z2641 u113 113) u116 116),Z3827,Z1232⟩,⟨Z1554,Z2900,(R (R Z4005 u36 36) u100 100),Z1554⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
